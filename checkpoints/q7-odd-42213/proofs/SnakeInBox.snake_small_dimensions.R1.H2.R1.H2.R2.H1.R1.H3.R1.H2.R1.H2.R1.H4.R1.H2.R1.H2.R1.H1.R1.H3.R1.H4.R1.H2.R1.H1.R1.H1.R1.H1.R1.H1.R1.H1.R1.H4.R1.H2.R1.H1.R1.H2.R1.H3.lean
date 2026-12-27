import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884323) (lf 57349) (lf 57349)) (lf 10846892702916925472774) (lf 1695939) (lf 1859763)) (node (node (lf 110511187370119) (lf 13422649416) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 1728595) (lf 3440927)) (node (lf 10268876933) (lf 106115288604825) (lf 6510321749) (lf 3244363)) (node (lf 990895282853150860) (lf 55531042021381) (lf 128108608413863) (lf 3441021))) (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 14027432077) (lf 140754200477928)) (node (node (lf 13758505101) (lf 125359358771296) (lf 13758505101) (lf 13758505101)) (lf 35737416572945) (lf 46734814781461) (lf 3162411)) (node (lf 5838675991) (lf 35738221977645) (lf 6510338135) (lf 3473751)) (node (lf 53328528744465) (lf 1630279) (lf 128108474212521) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 100949364644900102929432590) (lf 25636487262)) (node (lf 7674638256168252850316) (lf 483379) (lf 1540282755446358086) (lf 3424567)) (node (lf 18143619768341) (lf 1441187618913386528) (lf 1585320401457348640) (lf 3375461)) (node (lf 417827) (lf 7896134315035445444742) (lf 7315693613) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 6510223437) (lf 3383707)) (node (lf 29138736029715) (lf 846777897163571364) (lf 6376087579) (lf 3227973)) (node (lf 828746454143238280) (lf 1597507) (lf 13060772240729089523746) (lf 3473779)) (node (lf 88255274414894044026257412) (lf 128106595147913) (lf 7449747505) (lf 12886237248)))) (node (node (node (node (lf 548883) (lf 16644333688) (lf 548883) (lf 548883)) (lf 783718705347707014) (lf 1925339) (lf 16712130775)) (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 6107619411) (lf 3309861)) (node (lf 117108257235077) (lf 864792845361676440) (lf 123709890978005) (lf 3178833)) (node (lf 1288047087359016974) (lf 117111747322053) (lf 8781695141208057757862) (lf 3359103))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 101716168335497) (lf 15906611405) (lf 140754200363192)) (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 3309867)) (node (lf 188435) (lf 11658630518499585720364) (lf 6376087639) (lf 3375457)) (node (lf 12953329817) (lf 12027628456416746422278) (lf 1117020815994978472) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 125357211287616) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 14966972615) (lf 3162371)) (node (lf 1543675923) (lf 12550824083) (lf 12617996332616565440534) (lf 3391803)) (node (lf 10330320810210796666888) (lf 1441187618913386528) (lf 141302345490653) (lf 3506533)) (node (lf 1466531) (lf 44535120453701) (lf 7315693645) (lf 117657945423896))) (node (node (node (lf 40133852209159) (lf 1884355) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 6510223377) (lf 3227925)) (node (lf 46730922074117) (lf 846777897163456660) (lf 14832853147) (lf 3211591)) (node (lf 1270064576834265106) (lf 811075) (lf 59930162274341) (lf 3375481)) (node (lf 125906229469349) (lf 936859236700815496) (lf 202317522141232) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 6241787981) (lf 3080313)) (node (node (lf 110511187435657) (lf 15772319828) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 14698586323) (lf 3309863)) (node (lf 14295670933) (lf 1414163272303001626) (lf 15101305045) (lf 3391829)) (node (lf 1318945) (lf 125907571875973) (lf 136904835916005) (lf 3473791))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 128105521160329) (lf 5436465223) (lf 25502253148)) (node (node (lf 113261375774854) (lf 136354743648356) (lf 113261375774854) (lf 113261375774854)) (lf 106114751766673) (lf 120960574963908) (lf 3375413)) (node (lf 5838659591) (lf 106115557138605) (lf 778319) (lf 3490145)) (node (lf 15101075617) (lf 113812943986823) (lf 876643) (lf 15436218384))) (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 14966972559) (lf 3260675)) (node (lf 10403094675) (lf 1387141674136125476) (lf 1108007568553951382) (lf 3375425)) (node (lf 1261025489527668744) (lf 141300197728417) (lf 141302345474209) (lf 3408241)) (node (lf 55528357437477) (lf 12101424440460528091144) (lf 1957999) (lf 10201423896))) (node (node (node (lf 40134925950981) (lf 1925315) (lf 40134925950981) (lf 40134925950981)) (lf 15906218125) (lf 123709085573265) (lf 3408153)) (node (lf 10182981044251920580612) (lf 170427658059798) (lf 14698569883) (lf 3375433)) (node (lf 14832378011) (lf 1859779) (lf 13134568224772871192612) (lf 3473785)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 679987) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (lf 1333091880732508196) (lf 7315628109) (lf 3080313)) (node (node (lf 7379454313395251101828) (lf 15436791894) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605737) (lf 14698569875) (lf 3424553)) (node (lf 1677910035) (lf 1548349) (lf 1826911) (lf 3539285)) (node (lf 4362346513) (lf 125908377182341) (lf 136904835915945) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 6375989319) (lf 208914457788476)) (node (node (lf 82209907429036952849072136) (lf 16643981419) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 120960574849172) (lf 3506485)) (node (lf 117657945956498) (lf 864795044787683500) (lf 122610177982670) (lf 3195235)) (node (lf 123708011454609) (lf 127008023109831) (lf 2056427) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 5436465225) (lf 3416479)) (node (lf 12013756563) (lf 101716973740197) (lf 1794139) (lf 3506497)) (node (lf 101715094462601) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3539313)) (node (lf 55528894341157) (lf 114912455614661) (lf 131407344877774) (lf 11275624488))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 123709085524113) (lf 3522841)) (node (lf 117108257235091) (lf 136902151184565) (lf 53332555817045) (lf 3490121)) (node (lf 846764701211852940) (lf 55531042054213) (lf 1062977070778040484) (lf 3219847)) (node (lf 1368103) (lf 1695949) (lf 2023635) (lf 15033720928))))) (node (node (node (node (node (lf 286725) (lf 1335403) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 1794255) (lf 1728691)) (node (node (lf 110512261111943) (lf 15772221512) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 5839167571) (lf 3522847)) (node (lf 12147957909) (lf 136902151184553) (lf 6510321741) (lf 3293515)) (node (lf 2214813719) (lf 97926090784102505085681668) (lf 127008828350631) (lf 3473789))) (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 14832738501) (lf 1153058410315186360)) (node (node (lf 11610988677) (lf 15436873824) (lf 11610988677) (lf 11610988677)) (lf 4362477609) (lf 51132995510293) (lf 3195179)) (node (lf 1677910023) (lf 4362575925) (lf 6510338127) (lf 3539287)) (node (lf 53330676293657) (lf 47834058006599) (lf 136904835670185) (lf 9664225296))) (node (node (node (lf 1105927) (lf 116561118134336) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 14027448519) (lf 141303956119745)) (node (lf 7674638256168252850312) (lf 417811) (lf 1540282755446358038) (lf 3473719)) (node (lf 13745439023113) (lf 175926223011888) (lf 12986944728738600452128) (lf 3391845)) (node (lf 811043) (lf 8486430125394151096454) (lf 893005) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 6510223433) (lf 3211535)) (node (lf 46730922074131) (lf 846777897163571348) (lf 14967087323) (lf 3260741)) (node (lf 828750302635278472) (lf 565315) (lf 15504023779) (lf 3506547)) (node (lf 99517413531813) (lf 128106595131529) (lf 7315529777) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 16577781975)) (node (node (lf 110511187370117) (lf 125358553464916) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 5839151123) (lf 3326245)) (node (lf 117110136316053) (lf 1116998273120764072) (lf 15101305051) (lf 3211601)) (node (lf 1288081172622163990) (lf 125907840344261) (lf 9076843046387410583718) (lf 3383707))) (node (node (node (lf 4630683653) (lf 109963242962996) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 15906480269) (lf 16846119099)) (node (node (lf 1140973575) (lf 15436906596) (lf 1140973575) (lf 1140973575)) (lf 106114751783081) (lf 12544200348022960848916) (lf 3326251)) (node (lf 5838659603) (lf 106115557187765) (lf 778331) (lf 3408225)) (node (lf 15100813465) (lf 12027664488512300269574) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 15436611648) (lf 4764852231) (lf 4764852231)) (lf 1532079) (lf 16040714439) (lf 3187075)) (node (lf 1812111379) (lf 837768498751226002) (lf 118211661586583) (lf 3178813)) (node (lf 1261025489527685140) (lf 141300197728441) (lf 141302345490641) (lf 3539301)) (node (lf 1859747) (lf 44535120437257) (lf 7315693613) (lf 123155503644696))) (node (node (node (lf 40134925950983) (lf 876611) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 101553310987325458780586000) (lf 3277077)) (node (lf 46732801155093) (lf 3422871575) (lf 14967070931) (lf 3227975)) (node (lf 14698111123) (lf 1614019) (lf 1603340847750594628) (lf 3408249)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 202317387923504) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 7315529805) (lf 3080313)) (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 3288719401) (lf 14295916691) (lf 3326247)) (node (lf 117110136283269) (lf 12685107355) (lf 15101305037) (lf 3424597)) (node (lf 2214797329) (lf 125908377247941) (lf 128108608659657) (lf 3506559))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 6376005711) (lf 25502253116)) (node (node (lf 1187857) (lf 1884267) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 120960574963860) (lf 3391797)) (node (lf 118207768879251) (lf 12953559221) (lf 123710025195735) (lf 3514795)) (node (lf 106113677861009) (lf 127008023060679) (lf 1941739) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 3293443)) (node (lf 12013707411) (lf 1387141674136125460) (lf 1108003719927611542) (lf 3408193)) (node (lf 84122774184073) (lf 106115288670369) (lf 1153045214564942032) (lf 3441009)) (node (lf 29139809902597) (lf 1477220814650114056) (lf 909391) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 123709085556937) (lf 3424537)) (node (lf 10182981059645083369476) (lf 20804059158) (lf 16846119067) (lf 3408201)) (node (lf 14832607387) (lf 1613893) (lf 1603340847750348836) (lf 3506553)) (node (lf 6641602578041397330052) (lf 647235) (lf 203416228479026) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 14027432133) (lf 141303956299961)) (node (node (lf 7379454317793297612932) (lf 14362173526) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703017) (lf 1744981) (lf 3457321)) (node (lf 47830433718291) (lf 35738222026805) (lf 6510338139) (lf 3359063)) (node (lf 6509830161) (lf 7822338331541218279556) (lf 128108608430249) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 7449731143) (lf 25636487262)) (node (node (lf 114910844690577) (lf 16644923512) (lf 114910844690577) (lf 114910844690577)) (lf 434227) (lf 1761367) (lf 3522869)) (node (lf 117657945956486) (lf 12819316910) (lf 1843297) (lf 3228003)) (node (lf 1335331) (lf 118211393151111) (lf 1941613) (lf 92369177608216))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 6510223439) (lf 3449251)) (node (lf 14161240211) (lf 101716973740181) (lf 6376104027) (lf 3522881)) (node (lf 6789122479188201341064) (lf 9445602264933595545760) (lf 1153045214564843680) (lf 3359091)) (node (lf 55528894275589) (lf 128106595147973) (lf 131407344681134) (lf 12080021539))) (node (node (node (lf 84122371432583) (lf 123158724870216) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 1008921229322191048) (lf 3277083)) (node (lf 12147925139) (lf 101716973658265) (lf 6510321755) (lf 3539273)) (node (lf 990879889287708812) (lf 46734143692805) (lf 1044961022799544484) (lf 3375485)) (node (lf 3154452519) (lf 1679555) (lf 2023603) (lf 15301640227))))) (node (node (node (node (node (lf 548871) (lf 1925283) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 1925327) (lf 1126035161941164210)) (node (node (lf 84122371432581) (lf 136352864600136) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 6107603027) (lf 3178789)) (node (lf 14295441557) (lf 136902151184537) (lf 6241820749) (lf 3342667)) (node (lf 6375612439) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3506557))) (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 15906480325) (lf 140754200477880)) (node (node (lf 13758472325) (lf 15033262176) (lf 13758472325) (lf 13758472325)) (lf 3288670225) (lf 1531274456545771588) (lf 3244331)) (node (lf 47830433718279) (lf 4362575917) (lf 6510338127) (lf 3178845)) (node (lf 53330676293649) (lf 43435608825863) (lf 1049465172316979368) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 14966989007) (lf 17249009856)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 1540278906820018198) (lf 3506487)) (node (lf 18143619768329) (lf 175926223011872) (lf 1585320401457250336) (lf 3424613)) (node (lf 1351843) (lf 8486466157489704943750) (lf 892973) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 53331750363153) (lf 3457297)) (node (lf 46732801122323) (lf 828761849185206420) (lf 14832853203) (lf 3293509)) (node (lf 828750302635262088) (lf 581699) (lf 8634112179769926238370) (lf 3539315)) (node (lf 125905692598437) (lf 128107132035209) (lf 202317522370640) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 1679437) (lf 2039929)) (node (node (lf 110512261111941) (lf 15436775508) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 102157552558725185994768402) (lf 3211559)) (node (lf 12147925125) (lf 1116998273120665752) (lf 14832853205) (lf 3277139)) (node (lf 1288081172622163982) (lf 125908377215173) (lf 9076870068535266164902) (lf 3408255))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 128104447385737) (lf 8707854109071898083468) (lf 138004414546106)) (node (node (lf 9961593105863934074886) (lf 15301697636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 1531274456545656852) (lf 3457327)) (node (lf 188423) (lf 12953559227) (lf 6376054863) (lf 3440993)) (node (lf 12953329809) (lf 118211393167559) (lf 893035) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 12885778496) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 13893165199) (lf 3227907)) (node (lf 5570207763) (lf 1482805) (lf 1108007568553951430) (lf 3309885)) (node (lf 1261021641035644936) (lf 106115557105825) (lf 141302345490593) (lf 3285391)) (node (lf 1351717) (lf 1477224663142154308) (lf 130307497500845) (lf 125354526933016))) (node (node (node (lf 22541666164741) (lf 1925187) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 123709085573321) (lf 3293461)) (node (lf 46732801122309) (lf 20804157478) (lf 16846151899) (lf 3293511)) (node (lf 119859250946194) (lf 1630403) (lf 1603340847750594596) (lf 3424633)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 811091) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 6241755205) (lf 3080313)) (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 14698602707) (lf 3375401)) (node (lf 1237015) (lf 12550824091) (lf 14832804045) (lf 3473749)) (node (lf 4362346521) (lf 117111747289221) (lf 128108608659625) (lf 3539327))) (node (node (node (lf 13221568645) (lf 15436513332) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 7449747535) (lf 25502122044)) (node (node (lf 26939175854089) (lf 1925350) (lf 26939175854089) (lf 26939175854089)) (lf 864788446912544936) (lf 117112082825364) (lf 3424565)) (node (lf 118207768879239) (lf 12953559213) (lf 123710025162959) (lf 3539297)) (node (lf 123705863905425) (lf 118210990497927) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1712209) (lf 3326211)) (node (lf 10403111059) (lf 1387137825643986964) (lf 1108007568553853078) (lf 3440961)) (node (lf 101715094462613) (lf 141300197695665) (lf 1013431976714698912) (lf 3457393)) (node (lf 55528894308389) (lf 1477224663142154248) (lf 909359) (lf 136349643374616))) (node (node (node (lf 40133852274697) (lf 16644595832) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 114912724066449) (lf 3473689)) (node (lf 10268876947) (lf 106115288703145) (lf 9224371956933029675162) (lf 3424585)) (node (lf 14832607393) (lf 46734412161093) (lf 128108474179749) (lf 3539321)) (node (lf 8412490009117514285188) (lf 745539) (lf 2056439) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 15436415016) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 14832771277) (lf 136905775456441)) (node (node (lf 9731940485) (lf 15772336214) (lf 9731940485) (lf 9731940485)) (lf 35737416605713) (lf 51132995625029) (lf 3506473)) (node (lf 1677910023) (lf 4362575931) (lf 6510338139) (lf 3408215)) (node (lf 6510092321) (lf 8412634141899923931268) (lf 136904835899593) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 7449862223) (lf 3129454)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 52232641470535) (lf 3359031)) (node (lf 117657878806662) (lf 1581121) (lf 53332690051153) (lf 3309923)) (node (lf 303139) (lf 127007486173319) (lf 893029) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 53331750395977) (lf 3514795)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 6241869907) (lf 3547567)) (node (lf 720660063086346376) (lf 9445602264933595480224) (lf 1153045214430625952) (lf 3391859)) (node (lf 88253503491431971867082756) (lf 110514274869385) (lf 7449976913) (lf 12080930868))) (node (node (node (lf 110510650499207) (lf 125357748158536) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 941365585509941392) (lf 3293467)) (node (lf 14295408787) (lf 136901614280873) (lf 6241869909) (lf 3162443)) (node (lf 990895282853200020) (lf 55530236715013) (lf 1062975421309026468) (lf 3391869)) (node (lf 2751782919) (lf 1794253) (lf 2056419) (lf 15302156388))))) (node (node (node (node (node (lf 286739) (lf 16643981347) (lf 286739) (lf 286739)) (lf 127005338427527) (lf 1794243) (lf 16712130791)) (node (node (lf 110510650499205) (lf 117661971955796) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 5704933395) (lf 3227941)) (node (lf 99516071190661) (lf 136901614182553) (lf 12839366271999406669900) (lf 3359055)) (node (lf 6375530511) (lf 97926681115943859833552900) (lf 9076870068535266394278) (lf 3539325))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 13758931085) (lf 136905708339384)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477585) (lf 1531274456545771540) (lf 3260715)) (node (lf 5838675991) (lf 4094074925) (lf 794719) (lf 3318163)) (node (lf 10805780625) (lf 47833655336967) (lf 1117020816129196200) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 16040730831) (lf 17248813248)) (node (lf 1204243) (lf 12148170899) (lf 1540282755446259734) (lf 3522871)) (node (lf 18143619751945) (lf 175926222913568) (lf 1585320401323032608) (lf 3457381)) (node (lf 1368227) (lf 1646665) (lf 7315497005) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 1884227) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 5436416017) (lf 3178773)) (node (lf 29138736029701) (lf 846776247694688404) (lf 16846135515) (lf 3342661)) (node (lf 1269787) (lf 680003) (lf 1876069) (lf 3252619)) (node (lf 99517145063557) (lf 1044949476249747652) (lf 202317522370608) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 5436448837) (lf 3080313)) (node (node (lf 92919001391241) (lf 14227955796) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 14430150867) (lf 3227943)) (node (lf 14295408773) (lf 4094124083) (lf 123709890928845) (lf 3375445)) (node (lf 1288081172622131214) (lf 117111478853765) (lf 9076870067985174806694) (lf 3441023))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 128105521225897) (lf 1695823) (lf 7315628093)) (node (node (lf 113809185431687) (lf 15772450916) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766697) (lf 121510330671253) (lf 3178801)) (node (lf 712727) (lf 12685107381) (lf 778327) (lf 3473761)) (node (lf 15100813457) (lf 127007486189767) (lf 909419) (lf 125353990062096))) (node (node (node (lf 4764917767) (lf 15772155968) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 16040845519) (lf 3252619)) (node (lf 10134659219) (lf 33538661720085) (lf 999917328870719638) (lf 3350935)) (node (lf 1261025489527685128) (lf 141300197728433) (lf 141302345474257) (lf 3375473)) (node (lf 29140078370853) (lf 12101424440460528091144) (lf 130307833036972) (lf 15436283928))) (node (node (node (lf 40133852209157) (lf 1597547) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 114912858284177) (lf 3375385)) (node (lf 10182836929063844724740) (lf 20804157462) (lf 14967070875) (lf 3342663)) (node (lf 10805797005) (lf 1728707) (lf 1603336999258325028) (lf 3449251)) (node (lf 125905692565637) (lf 1044949476249747592) (lf 811059) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 7315497029) (lf 3080313)) (node (node (lf 6198790635083801870468) (lf 125358687682646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4362477615) (lf 14430134419) (lf 3408169)) (node (lf 1677910035) (lf 16845856923) (lf 1008927827197329612) (lf 3490133)) (node (lf 6509830169) (lf 125907840311429) (lf 136904835915977) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 5436465167) (lf 208914457788476)) (node (node (lf 44533509398543) (lf 16644882552) (lf 44533509398543) (lf 44533509398543)) (lf 797232803100295312) (lf 990909030104334484) (lf 3473717)) (node (lf 83573018345606) (lf 12685058221) (lf 123160269373646) (lf 3162467)) (node (lf 123708011454617) (lf 127007083520135) (lf 1925347) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 53331750412361) (lf 3350935)) (node (lf 12013723795) (lf 1387141674136010772) (lf 9076798001593970114710) (lf 3473729)) (node (lf 101715631349911) (lf 141300197695649) (lf 1153045214564941984) (lf 3482023)) (node (lf 55528088969221) (lf 1477224663142137864) (lf 131407143362735) (lf 11274616867))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 123709085556881) (lf 3490073)) (node (lf 99516071190675) (lf 106115288703129) (lf 1810525) (lf 3457353)) (node (lf 14832279693) (lf 55530505183301) (lf 1062977070778040516) (lf 3187075)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 2023651) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732491784) (lf 15906513101) (lf 141303956185273)) (node (node (lf 11611021453) (lf 136353804124246) (lf 11611021453) (lf 11611021453)) (lf 4362477613) (lf 51132995624981) (lf 3522857)) (node (lf 204823) (lf 4094124085) (lf 6510338135) (lf 3424599)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 136904835899561) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 7449731087) (lf 3129438)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 52232641470487) (lf 3408183)) (node (lf 1253401) (lf 35738221944865) (lf 1585320401457348688) (lf 3342691)) (node (lf 319523) (lf 127008023044231) (lf 7315693645) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 5436448841) (lf 3547567)) (node (lf 1220629) (lf 101716973625493) (lf 6376087635) (lf 3178821)) (node (lf 828750302635278484) (lf 9445602263833815416992) (lf 1859683) (lf 3424627)) (node (lf 88255274378863047984037892) (lf 114912455614601) (lf 7449976881) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 15436677192) (lf 92919001325703) (lf 92919001325703)) (lf 11142328842871013425166) (lf 1008921229322190992) (lf 3359007)) (node (lf 117110136283283) (lf 136901614280857) (lf 53332555767885) (lf 3195211)) (node (lf 990895282853200012) (lf 55531042086981) (lf 1062977070777794724) (lf 3416479)) (node (lf 3154436103) (lf 1925325) (lf 1859795) (lf 1884195))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22f6339876f0e59 0x22fe08681e705d1 0x5e2460c4830985 0x18c2461c26904d6) (w 0x23163a2865b0f02 0x231e2de83790ae6 0x131a464c77f0e85 0x53c33786610e36)) (q (w 0x29e21380a69197 0xb4a466c521098d 0xb8a467c2bb01d6 0x1c6a468c33305ee) (w 0x235637888d38f16 0x19bc46bc78b0d79 0x52c46dc2ef11b3 0x18fa46ec0eb0576))) (q (q (w 0x1dfc3be48df8a4e 0x18c4471c72b11c3 0x2a473c54111cb 0xbb2474c06700da) (w 0x1a940ef823f03f6 0x1934325864f0d0a 0x161a475c00b0c92 0x5b2476c5fb0c02)) (q (w 0x23be0bd81810626 0x23c632d878f0c7d 0x17c426148f38e3e 0xf407e801e91eb) (w 0xbba47bc4b10966 0x23ee09788f98576 0x1e2247ec483094d 0x24063bd88ff8f16)))) (q (q (q (w 0x130a481c12f0989 0x4bc297890591e6 0x17e426a49078906 0x14d41d684cf899e) (w 0x24261c784b489ab 0x23843a8490b8226 0x243e2f28631121b 0x2032466c1211199)) (q (w 0x1902488c851060e 0x189a489c6610f12 0xbdc406491585fa 0x1e2c3b4491785f6) (w 0x12ca48cc6130f12 0x1db430a491b8216 0x247e396891d8cb6 0x2442490c77f0da5))) (q (q (w 0xc044114923860a 0x1ca2488c9111246 0x1514491c7890f16 0x19843ad85f2924b) (w 0xbec17f88228eb7 0x19843c4863e924f 0x1ad2495c6d11253 0x168c31446b58ede)) (q (w 0x24be2f6856e925b 0x15da498c77f0e21 0x244c39449338b42 0x24de1d9858a926b) (w 0x1b6449cc7330e61 0x1aca49ec5451277 0xecc269493f9242 0x1efc18187d49283))))) (q (q (q (q (w 0x1c4a4a1c9110f76 0x1ae416a49458ede 0x18fa4a3c7170cba 0xbd43df4925924a) (w 0x12c24a4c9170f76 0x1dac30a494b8712 0x253e388894d8cb2 0x254e24189518952)) (q (w 0x249c40583071075 0x7a44578252924f 0x133a0f1c1c503c6 0xbf44964955876a) (w 0x256648e86d492af 0x1b441a3495b868e 0x18f44aec7890cc2 0x258646b86d092bf))) (q (q (w 0x1aca4b1c5fb05c5 0xaec16a894d929a 0x259e13d82ec92cb 0xbb24b4c3890971) (w 0xaec16a496b8d7a 0x25be3c5874e92db 0x245c41283011015 0x247e48f8544922f)) (q (w 0xfdc35487270e05 0x18243124971847e 0x25d6442887912e7 0x3fc4bbc2c705c5) (w 0x25ee07f801e92f3 0x7a21fc43f0c75 0x195c355497d876a 0x1dfc3b546ab847e)))) (q (q (q (w 0x123c259497f8d66 0x260e2f7856e9303 0x18fa49ec93d068d 0x261e2a189859246) (w 0x262608181051059 0x262e28685150815 0x1cc432e86d9068d 0xfb420d83ee8e63)) (q (w 0x98e1318252931b 0x7a4c7c77f0d65 0x12a243ac80910ea 0x1d5c38a4947928e) (w 0x26462b784a90e8e 0x188a38bc7330e2d 0xdb44be499385fa 0x22540db884492fb))) (q (q (w 0x6ac0d48846932b 0x7140e38238932f 0x266e3b7876c9333 0x14cc4aa499d8daa) (w 0x26860d5815c933f 0x1e22354c6a9047d 0x19042f4896f92de 0x26964b7863c9347)) (q (w 0x269e24c816b09e9 0x5924d4c5d10c81 0xd124d5c1a90206 0x1ad43c049ad92c2) (w 0x23de4c588f68d6b 0x18d24c5c76f0f01 0x44c4bd49af8d6a 0x26c624788f692f7)))))) (q (q (q (q (q (w 0x1acc32c86d30689 0x18124d9c2d30d67 0x43c25c49b589ce 0x102c00f85150712) (w 0x26de47b84910926 0x102c4b4c51512d1 0x2440ae49b98922 0x115403283f09377)) (q (w 0x26fe1cc84b4937b 0x18b2359c6b305a1 0x2706126824b09da 0x1dea480c9010c65) (w 0x1e2446f49c391ae 0x270c17649c58cc2 0x18fa4e3c6351387 0x19844b549c98a32))) (q (q (w 0xa24140835892d7 0x272e4d682ec8513 0x1df24e6c5790f99 0x4040b249219242) (w 0x1a643b786d4939f 0x274e1c6857a93a3 0x26e2315c62b0c09 0x130247bc8f70222)) (q (w 0x198438d89b98a3e 0x23de0e388f68e37 0x71c1b683af136d 0x7a4eac7d300c6) (w 0x12cc268803d019e 0x123c27384ed0962 0x824125862c93af 0x276e0ce854093b3)))) (q (q (q (w 0xf024eec1cd0431 0x18c0e3836d1362 0x23c647886c093bf 0x278e28f89e185da) (w 0x277a4f2c4f70961 0x1dbc38f49e78fa6 0x18fc260878f0e3f 0x147c4f185f113d3)) (q (w 0x1f241dc89e693d7 0x27540fc83a113d6 0x279e3b786f493ab 0x27be1ea89ed8e5a) (w 0x7e44f549f18a8a 0x1b063b786c093e7 0x1bd41ea49f58f1e 0x1dc3cb49f78cb6))) (q (q (w 0x27ee3b3864c93f3 0x1f324fec00b0d4a 0x16ec2de83730aee 0x1df437a8631079a) (w 0x173a4ffc6590cb6 0x28062bb857b04da 0x173c133826d0479 0x27ce1d089f29407)) (q (w 0x1dbc34c4a058f92 0x1c02503c7530d33 0x27ee1fb800b13f6 0x18d2472c8e50a7d) (w 0x18d2504c6590efa 0x2802505c54711c6 0xaec1684a0d8732 0x28463be8632941f))))) (q (q (q (q (w 0x1c3a509c7670e01 0x1dfc3794a158e36 0x6441a34a178e22 0x286e2f782ec9433) (w 0x2f250ec2bb05d9 0x149c2a24a1f8142 0x288e0ea856e9443 0x24960ce85271249)) (q (w 0x15aa32ac6570ca9 0x1d0c25286578bda 0x1dea3a1c6590e22 0x289e3188a25938a) (w 0x71c1044a298b76 0x237a516c0631457 0xcf43234a2f8f1a 0x1e4c49c853e9463))) (q (q (w 0x28d646f85271467 0x14fc39589ff0e59 0x118c28083a10a4e 0x27543e385830b02) (w 0x1964395854093ab 0x1df40ce89ff8a4e 0x25da51bc3230c6a 0x22fc00f897781f6)) (q (w 0x28ee0ea82189473 0x27543e283b31409 0x27a628f89e893ab 0x281633087891391) (w 0x278251ec1f91439 0x181c3104a3f8a4e 0x15ca521c5811483 0x16f43184a4583aa)))) (q (q (q (w 0x29263bd8634948f 0x210249dc93b0689 0x26ca525c84906f2 0x3ac15d81a30646) (w 0x293e2318546949b 0x822528c2a3068d 0x18ca529c281044a 0x17143194a559242)) (q (w 0x284632c8a1094af 0x1a7452cc7330df1 0x118c10e83d514b7 0x177c3194a5d8546) (w 0x19e632f867894bf 0xaec51f4a6182a2 0x298a532c82d14c7 0x1e41ea4a6783f2))) (q (q (w 0x29ae234854494d3 0x1292536c1a3068d 0x25143c04a6f86f2 0xdcc31884ad14e3) (w 0x29ce2bc857b0b76 0x29d6327864d0015 0x17c432d8713094d 0x26bc31a82d30f02)) (q (w 0xb542f884a694ef 0x297603c8a5c94f3 0x21f253dc37907a5 0x68c5284a7d8b7a) (w 0x53a528c8131082 0x27fc3be4a7f80e6 0x2a0603c83d293ff 0x2a0e41583791065))))))) (q (q (q (q (q (q (w 0x3ac542c32314ed 0x2a2620b8630950f 0x2a2e40983791035 0x1a7a4ffc9ff0c61) (w 0x197c363469f8cbe 0xf3a546c2ed0d8f 0x20ca547c54713da 0x16f440d4a918b7a)) (q (w 0x2a562ef863c9527 0x19743c4869d043a 0xf5437886f90cc2 0x16f443e807908c6) (w 0x1a7623183d48cbb 0x3ac4b64a9780f2 0x140451485769533 0x2a762318a349537))) (q (q (w 0x1aea54fc5011056 0x1c6454c8aa18cbe 0x29cc25681cd1547 0xdcc2808a9f01d6) (w 0xdec43e4a739536 0x27f411f4a9b8702 0x196437983cc93fb 0x2a0c318877d08c6)) (q (w 0x29cc533882b1522 0xecc2c185810742 0x1812539c9d50a02 0x125c16383fd13b2) (w 0x15e401f801f0736 0x18c0e3836d0aee 0x28a62808a2893b3 0x7a41cd83ff13b1)))) (q (q (q (w 0x28a42bb8579007e 0x1604303836d14e6 0x160e1d9849b0b06 0x2a3a4ecc9ed0a8d) (w 0x118c1e64a2988ca 0x1a96352823e951f 0x2a7e3188a71094d 0x29f2552c9c50e1d)) (q (w 0x1e043188a93152e 0x1c4c32c865b0de6 0x18c2389c5010e22 0x1bcc32c877d0cba) (w 0x197628080790d3a 0x824144819102a1 0xfda144c333038e 0x174c32787018e02))) (q (q (w 0x85447485e70c9a 0x1d443a2856d0512 0x1e0432c865b0ce2 0x29f41bf86310efa) (w 0x197444087eb10fa 0x14ec32382f903f2 0x12142f684ad06c6 0x140438984a7090e)) (q (w 0x140438984ad1516 0x196e1998a388513 0xa22195c32b04a5 0x29cc32382f90cb6) (w 0x71c29d83a106da 0x290c1d989d500c6 0xae451f42898b06 0xbe4199858385c6))))) (q (q (q (q (w 0x196e0fc853b0c8e 0xcbe19b832f04a5 0x37c521865b14e5 0x248431c42898512) (w 0x19763ab87548cb7 0x1bca389c3790799 0x232434b47559192 0x17ac32f87588efb)) (q (w 0x9a4171465f8db6 0x2a2e07582d494e7 0x1bda46ec11f11b9 0x2a4e33a86f78eae) (w 0x2882553c09d0301 0x1d43ce4aa9832e 0x47c1794aab80f2 0x19c2557c6bd155b))) (q (q (w 0x7e45574ab19262 0x192c324800a955f 0x192e03c821a8c93 0x129a51cc2fd1471) (w 0x196633886590e22 0x19d4388c7570d35 0x120c1d089e89567 0x6f40e08a8a93d3)) (q (w 0x2ad629d86469517 0x24562c086071229 0x2ad455bc2f90c4d 0x299c41785810c0e) (w 0xa261448a4313d2 0x1b4a2c1c1f90b05 0x53a4f4c3451412 0x23a40058a438246)))) (q (q (q (w 0x19ca326c64f0c9a 0x19ce36a864f8ede 0x294a474c9eb105d 0x147c4794a53838e) (w 0x2aee15d82f09573 0x211440b8a5d10f1 0xdb41d788f694bb 0x181c31348f780c6)) (q (w 0x26c61dc89b0957b 0x297255fc3990af5 0x7e41d082f913e6 0x93447b891513aa) (w 0x14ec199864691ef 0x181c2c088f70c46 0x27ce2f884c491ef 0x71c1b689b111ed))) (q (q (w 0x188247bc24d00c6 0x16044d8c6070c8e 0xbe42c14a5d8a76 0x18c4bd88f714ba) (w 0x53a2c1c36d038e 0x1e40a746738ce6 0x24542c1820891ef 0x1502104c063038e)) (q (w 0xcbc51c45838a3e 0x53a48ac1c70406 0x1984337897b823e 0xecc43b8079155e) (w 0x7e41d089eb110e 0x245440a89d50346 0xa241b680631122 0x181c55b49158412)))))) (q (q (q (q (q (w 0x82448a88430b02 0x75410d42098512 0x198435e82f0922b 0xa240fc8a648cc3) (w 0x26dc1e042898412 0x26de03181c706da 0x277a4eac0650185 0x53a4dbc9b70766)) (q (w 0xe6425c49df9526 0x28e628f881693d7 0xe840fc8a6711d1 0x1cd2474c3b90412) (w 0x29762a080df14c2 0x8245338839136d 0x2f2104c28911d2 0xaec4f04289810a))) (q (q (w 0x1d5c3618a1c91d3 0x1e2c34a469b8d36 0x241c42146bd8d7a 0x189a530c845136f) (w 0x14ec3238a65860a 0x188410485810c0e 0x18a2104c5810c0e 0x123c2684581860e)) (q (w 0xc5c18a860494cf 0x17141938632862f 0x2ade04e8288955f 0x592189c3130671) (w 0xbfc3134339812a 0x2b0e3c28a469583 0x94a195c3310655 0x179a196c32d066a)))) (q (q (q (w 0x1754149863b12de 0xd1c4b082f28663 0x2b162128578866b 0xdcc25c4ac78af6) (w 0x2b2e22185549593 0x862566c5110892 0xcc1f84acf8d3e 0x2b4e24784b495a3)) (q (w 0x18fa56ac78b0e81 0x17bc2b64ad78a5e 0x1d1456dc2d515b3 0x1e0436e876f0d76) (w 0x128c16a46bb8f0e 0x18c42b685730bde 0x7543bd86b10e82 0x1e410e4add8b7a))) (q (q (w 0x26964d285e695bf 0x15f2570c4cd105d 0x2b543c44ae38c02 0x2b5632186248f13) (w 0x181c2c885630b15 0x2b9e50b83d695cb 0x1d12574c64312e5 0x15cc3198aeb9316)) (q (w 0x2bbe29a84cc95db 0x2bc624a85330999 0x1e9a579c49709a5 0x15f257ac07900e6) (w 0x7d41704af786e6 0xd7a57cc245058a 0x7341744afb8362 0x2bfe22585da95fb))))) (q (q (q (q (w 0x602580c75507a5 0x165c3134b0384d6 0x2c1e3b78752960b 0xb92584c78f0c79) (w 0x2c2e08381650066 0x18de2558a710c6d 0x155a3a2c76f0e89 0x273a586c5330a16)) (q (w 0x16f43194b0f8116 0x2c4e1d0858e9623 0x16f45764b158ba2 0x25bc2f54aed86f2) (w 0x1d1e3ab874692df 0x2c5e0b1803102bd 0x189a58cc4f70971 0x1bd258dc6070b22))) (q (q (w 0xf5c2f586f5960e 0x1db258ec07708ce 0x262e30786351316 0x130c58fc8d30ed1) (w 0x18fa590c4830c1e 0xcc1744b239232 0x37c57e4b258062 0x98e141826295fb)) (q (w 0x183a141c0590b15 0x1be637c87330ee6 0x12d2593cb1f0c1d 0x24342f54b298216) (w 0x14bc5904b2b8c62 0x2cb630082e09643 0xf5a597c37307ad 0x18041724b3188ce)))) (q (q (q (w 0x2cd6305858e9667 0x2a59bc48f1651 0x14cc26746558caa 0x2cee2338b2a9673) (w 0x156a59ec07707ad 0x1da43074b3f88aa 0x2d0e1db83ee9683 0x1db2539ca7305c9)) (q (w 0x3409e476d960e 0x16f452a4b07801e 0x2d1e2a88164968b 0x17aa36dc6dd0db5) (w 0xdc0c04b4988ce 0x2d3615287969697 0x1eba5a7c2a50f51 0x5409c4b51854a))) (q (q (w 0x119c3cb41398276 0x2d4e28c85568277 0x1a0a5aac0350969 0x240431f46838dba) (w 0xfdc50986e08dbb 0x1b862de85c3070a 0x4f2480c95d15ad 0x9ac0fa495d858e)) (q (w 0xe40534a13806e 0x284e0e28a12814f 0x18b2165c1c90595 0x16d42ec462d8b72) (w 0xf161b683c48bb3 0x15921e1c36d0785 0xdb41e0456586e2 0xe7e1b5839e8783)))))))) (q (q (q (q (q (q (q (w 0xe721cdc36b0735 0x71c105439d86d6 0x176e2da85da8417 0x7d22e7c5b30b9d) (w 0x7140f941f5838a 0x7de0e281f683e7 0x189a5abc6090c41 0x7141314b598c12)) (q (w 0x2bfe2da8afe84c7 0x802468c10311a1 0xd9c2464201837e 0xe1e1b18386891b) (w 0xeaa1c2c3630709 0xd941d443ab86ca 0x7760de81dc8753 0x15821c1c3630705))) (q (q (w 0x6f40ef45618b62 0x7860de81e083bf 0x2ada4d5c2f71355 0x181c5824ab7834e) (w 0x280e2d98a02960b 0x10fa57cc24f15f1 0x101c4eb443f8a5a 0x2c761528b1c93af)) (q (w 0x23aa370c5ad0dc1 0x194c00548eb837a 0x2e328800a8ca7 0x8fa328c6a1047d) (w 0x1a9c11f46a18d46 0x9fe356827e847f 0xfda188c6c90621 0x1bfc1fb46a38dfa)))) (q (q (q (w 0x1ab638183f68d4f 0x11021fbc70507ed 0x1c3424644418e0e 0x1b2639d8560891b) (w 0x158237ec73f0ac1 0x1cf42b046ff8e72 0x158639b85608e07 0x17ca382c75d0be5)) (q (w 0x1d942f947078ebe 0x1cde3b185f28e1b 0x19fa2f9c7610be5 0x1e2c220467f8f16) (w 0xc463bf83108883 0x1992382c77f0e09 0x1d5c13f46658eae 0x1c1e3b7870684ff))) (q (q (w 0x194233bc7330ced 0x1ddc35146518eee 0x15863bb85608d47 0x1a9a350c7790d41) (w 0x1de437f46a78ef2 0x19a63b386688dff 0x1a3a343c7670d0d 0x1d9c375468f8ece)) (q (w 0x1b263b386c88dd7 0x2a371c74d0dc5 0x1d3411f400b8e9a 0x19b6393866c847f) (w 0x1b9233ec7270cf9 0x1c9c37646e58e4e 0x194e39386528ddb 0x1a2a356c7270d59))))) (q (q (q (q (w 0x1b3c349468b8d9e 0x1b3e438801e8d27 0x7a200c401003d 0xdac00f436f86de) (w 0x1c9e3f2801e86d7 0x7a399c86f003d 0xdb400f436186c2 0xdc61b8801e86db)) (q (w 0x7a1fdc3fb003d 0x204400f4407880e 0x1cee432801e8e73 0x7a39ec855003d) (w 0x20fc00f473f90b2 0x1d5e42e801e8e9b 0x7a3aec869003d 0x218400f475f8f86))) (q (q (w 0x1d8e414801e8ec3 0x102a00fc7a5003d 0x1fa4205401d803a 0x4e009840a8ecb) (w 0x1d9200cc0190815 0x2014367440b900a 0x15960e585648d9f 0x1cca0ddc1bb0e4d)) (q (w 0x1f9c1b047279006 0xdc60e5837086c3 0x1c0a37ec1c30df9 0x70c2b047038386) (w 0x1bfe0e186fe8ac3 0x1ce2364c1c30d91 0x1ff439d47338fb2 0x1cee3f6873c8e73)))) (q (q (q (w 0x1d3239ec7f10e7d 0x1fd43ab473f8fc2 0x1d5e400875c8e9b 0x1d823aec7b90ebd) (w 0x1f743b1475f8ff2 0x7e3cd801e8ec3 0x1b823b1c5f513ad 0x75456d46e186c6)) (q (w 0x1d9e2dd857c8ecb 0x12d427b85ff0c72 0x260c168476f8972 0xaf44fe477783aa) (w 0xcc0fa42bf857e 0x1dda3bcc2e514e6 0x21d23bbc98f1192 0x22ec0098019003a))) (q (q (w 0x1e2e464856c8eff 0x2a843a28ad905a1 0x16f431987870f02 0x1b1c177479b83aa) (w 0xaec56b87a58f2a 0x25fc16947c3825e 0xb923f2c2bb0c22 0xd123f4c1e9058e)) (q (w 0x2d22408c613133a 0x20fe15388298b7a 0x131c24583a714e9 0xa9c4ad48558986) (w 0x21760f382e490b3 0x17aa430c49306d5 0x1db6233860f0eda 0xbba432ca070bd5)))))) (q (q (q (q (q (w 0xae41774869823e 0x21c60d18a4e90df 0xb824bfc11509a5 0x2be416289838076) (w 0xba45098180933b 0x281e470863093af 0x27ee243848513f5 0x12b256cc46307ad)) (q (w 0xf5a558c1511562 0x7342b749d993b2 0x129406f85ed05d2 0x2b6e49888c9095a) (w 0x2676162899d05c5 0xab615882ad04a5 0x16a2158c11914e9 0x18fa57cc58f0766))) (q (q (w 0x11841fb4b498a36 0x178431e4b5b88b6 0x2d7e28e854096bb 0x18645b0c9c50ed1) (w 0x157c57c85868c33 0x8340fc820f0ada 0x75c16089fc95f3 0x2be24fec21b05da)) (q (w 0x223430585d10bbe 0x8542b64af99116 0x48c08c85ef13fa 0x177c57c82f305da) (w 0x223c42b87ef1116 0x179a10ac29b0526 0x8624fec5ad0b5e 0x129a57cc1bf037a)))) (q (q (q (w 0x48c32a4b63890a 0x5440a780e901c6 0x464071814a96cb 0x1b4033865496cf) (w 0x2dae5b38b6516d3 0x151427f852307ed 0x2dac5b6cb5b0a8e 0x2d24491854096df)) (q (w 0xfda491c4f90a36 0x17ac2f485bf0ba6 0x2d6c397865d16e3 0xbba5b9cb6b16de) (w 0x1aac32a82c10232 0x75c0e881fd03f6 0xbba5bac21f043a 0x2de608c8b778586))) (q (q (w 0x2da65bc8b6916e9 0x235c3968b6d0e22 0x2dcc33786750c9e 0x19e45b24b759246) (w 0x2df608b814a96f7 0x12a25bfc7110ee1 0x13e45af4b8181be 0x2e0e4c2854096bf)) (q (w 0x29d25c2c5f105dd 0x2dec036806716ce 0x19e45af870116b6 0x2dca5bdc46108b6) (w 0x2dce49186d50c9e 0x2dc25b6cb5f16d9 0x2da65b48b4916b6 0x48c5b8c00b0cd5))))) (q (q (q (q (w 0x87c5bc802901e6 0x19e43638151029e 0x4442594b878d3e 0x2e2e29386409713) (w 0x2e3607f811306c1 0xf5a5c7c9c90999 0x44c2594b918dea 0x6400e873e9727)) (q (w 0x15a42f54b958026 0x1e423183d7043e 0x1e41bc83d6972f 0x2e6e0fe82f09733) (w 0x2e7604e80870189 0x290a5cfc4610a8d 0x7041764a4380ce 0x70c2b687fa9743))) (q (q (w 0x10f42f24ba3837a 0xac609182b0974b 0x1e545d3c6830315 0x2eae28086309753) (w 0x18c25d6c5bd0ad5 0x1dac4708501152a 0x2a5630b876911fe 0x1b1c54a82150c79)) (q (w 0x1dac46487750d3e 0x85630b876911fe 0xd8c1b48bad10c5 0x2ebe2808546952b) (w 0x2eaa5d8cb111115 0x1b2c1944bab8b7a 0x2ece0a282f28d97 0x28825dac6a30d95)))) (q (q (q (w 0x27f434f8af916f6 0x17a421e85449443 0x2d6e4fe8b5b07ee 0x2a543b989391441) (w 0x19743ba876b1192 0x8540cb86170ee2 0x18c429e8b229443 0x222c5bdc5bd0bd6)) (q (w 0x8543b588e11442 0x85630b87710cba 0x12dc21380390739 0x2e22510c1110302) (w 0x178c2a34bb7891e 0x13dc5c445e38c62 0x23840cb85e31773 0x185c3b587731272))) (q (q (w 0x2dea2f1c215091e 0x1dc432e876b11c2 0xb043824b7b8c2e 0x19c5bc86549777) (w 0x14745c38b5b00da 0x2be424d86c7059a 0x1dd43b8865d0d3e 0x24e42a384610a82)) (q (w 0x178c0cb86170ee6 0x1dac4648a95042a 0x8542478bb90c2e 0x118630184b2842b) (w 0x6b40c08a1305ce 0x140444381110666 0x1eac422863109ee 0x16f410682a50546))))))) (q (q (q (q (q (q (w 0x85444b8b7b112e 0x85630b876b11c2 0x22c42f1ca25148d 0x2edc4494a25842a) (w 0x227c51284f70a02 0x9e431e4215842a 0xd9c1b184a4944b 0x2dee015857296b7)) (q (w 0x1332384c6a30e11 0xbca5dcc60b0766 0x16b43184bbd84ea 0x2f0612c8638977f) (w 0x2f0e2e4837f0e85 0x18c25e2c31d0c69 0x2dc40794bc78b92 0x1b4074815081e7))) (q (q (w 0x2f263a3877096e3 0xe0a5e5c6790ee9 0x75c5bd4bcd881e 0x105420c857296f7) (w 0xe0c1d583d4979f 0x1c0437386ef09f2 0xba227cca750caa 0x2f2c30b4bd18666)) (q (w 0x2f561d9858497a7 0x3ca5ebc48f096d 0x10dc2a24bd98192 0x2f6e01f836a886f) (w 0x5425eec62f0ae5 0xc741a24bdf80f2 0x7400c873897c3 0x96c5e04be38026)))) (q (q (q (w 0x75c036821e9783 0x2f4e5e9814a97cb 0x2dfe30b8b7f043d 0x2c8a5f3c1ad1441) (w 0x7145ed4be98a32 0x2fae08a84ce97b7 0x185a5f6c519099d 0x213c5ca4bef8eea)) (q (w 0x103c2098742972b 0x4541d08bec97e3 0x16b42d8856a97db 0x2fd600e836c97e7) (w 0x53a5fbc4130c61 0x643a64bf9917a 0x2fee44e801d0026 0x27b62a289ed07ad))) (q (q (w 0x2ff61a389d10439 0x151a5ffc6db0689 0x24ac1a249ef93de 0x300e24284a49803) (w 0x19e43808b790c99 0x1cd41be83770d8e 0x193603c854713b2 0x2b2602c2b910d1)) (q (w 0x24ac1a34c078cc6 0x302e33c814e9813 0x30361eb811f13bd 0x303e33a86f707ad) (w 0x193628d85230c99 0x12c20a837d09f1 0x63c5bc83d707aa 0x19d433f88d70dee))))) (q (q (q (q (w 0x1e408f814f0cde 0x13e6575856a8097 0x2ab2608c8d705e5 0x123c5dc4c138d8e) (w 0x305e1fc8536982b 0x237a60cc3b307dd 0x30765568c1b93ea 0xe7260fc09d0181)) (q (w 0x308625984b50846 0x4dc611c00f01fe 0x123c26884cd00c2 0x23645bc4c258c12) (w 0xfdc53a8b6b184f 0x2dc453a4b6b8e02 0xf4a5b3ca4316ce 0x4c1ce4c2986e6))) (q (q (w 0x12cc25a84231857 0x309609f8c24985b 0x1c0252aca550689 0x53a617c5230a36) (w 0x309e1588a75184e 0x19fc3968437031d 0x47c0a7866f0c9e 0xd064e88340886f)) (q (w 0x27c42a2843b1269 0x309c5b58c2f08ae 0x27464918a9b06ea 0x12c425a84f714b9) (w 0xe844bf4a5d891e 0x27b24bfca81029e 0x3ca5b5ca5d06e6 0x193c0c5814b0196)))) (q (q (q (w 0xd1c36886d50cfe 0x21dc6128519023e 0x1fac033806d059a 0x1e442082a310a6) (w 0x8345b98a50984f 0xa8c42988810fd6 0x21f46138b739082 0x1fac5ec4c2780f2)) (q (w 0x5445b98be510a6 0x7f43278699029e 0xa8c5288bfd0daa 0x834166887d1082) (w 0x19745cb4a51984e 0x1b5436b869913ce 0x2dce151888b068e 0x5441eb84a310e1))) (q (q (w 0x1b6432789e71272 0x2dcc1a384630daa 0x2dce10a8c250546 0x1cbc426883d16d9) (w 0x2d9423183d70dee 0x118c1eb86fb0cf2 0x1f7c41e88431496 0x29446138c2516e6)) (q (w 0xa8c49e4b65842a 0x118c28c8b6a96db 0x210c1bc89ec96d7 0x118c5b6884916d6) (w 0x309c5288b650a32 0x110c23d4a51842a 0x7240e282e096cb 0x2db637483aa96d7)))))) (q (q (q (q (q (w 0x180c08a83a109ad 0x1bcc171814f07a6 0x2ac456d80df0ce2 0x14044ff4ab186f2) (w 0x1d624ffc87714fa 0x12a56dc5eb170e 0x1fbc03c8527086e 0x12e2318857111e)) (q (w 0x12c21bc64d11c9 0x118c42b888f0fde 0x2ac2025c88b0b7a 0x2742326c0790a02) (w 0x151c39a86791486 0x218c231850113b2 0x1e432688ad0ff6 0x1824025833313fe))) (q (q (w 0x85461289ff05f2 0x13dc5db404b94a2 0x276653e8a270c9b 0x1cb433c89e712fd) (w 0xdcc32685410e6a 0x123c4ec807914ba 0x3ca4bfc5190c12 0x53c0a880c9009e)) (q (w 0xdf439a87ef0cf2 0x15144f8836306f2 0x2766166846313da 0x19e40a7804f13a1) (w 0x27b42a289f10e6a 0x1fec431888b08c6 0x27fc03c89d9115a 0x854025851912fe)))) (q (q (q (w 0x14042de87428097 0x12e0cb804a92ff 0x27461d683b517e9 0x149c4ecc2a31811) (w 0x1b4446b82ee93db 0x289e07f836c93ff 0xd22528c48f1215 0x196e19285c50cb6)) (q (w 0x133a52ec9210691 0xe7c1f64ab18766 0xa345154b73931a 0x15925c3c58b0b0a) (w 0xd41f34b978b6e 0xe7c1f34bd987de 0x2dbe49c8b6e97eb 0xb8a612c0ff0969))) (q (q (w 0x219c5ba49839306 0x1a6432e8af913fa 0xa8c1a386d50dae 0xf6c612836c93fb) (w 0xf6e528848f076a 0x4da5bac05507d1 0x133403083db0036 0x212a1edc48f14ce)) (q (w 0x4fc1ed851913b2 0x22324ecc5970c12 0x18842cb89d913fa 0x8540258609156a) (w 0x2ad431085971156 0x212c10a804b0c12 0x182455a86210b2e 0xdba4ecc04b042a))))) (q (q (q (q (w 0x24d42a049fd892e 0xcac4ce862c926b 0xcae2dc89c109da 0x1e5430286c710dd) (w 0x200408f863f0656 0x4fc1ed8519172e 0x189c2cb848f041a 0x2dba195c60905f2)) (q (w 0x146c3c387850cf2 0x14042de88e70c62 0x223443388b30ffe 0x189c2cb832b1156) (w 0x12c30489d905f2 0x602025c197042a 0x180c173432b8142 0x19745b443db9426))) (q (q (w 0x1b5c46b88ff0d32 0xa8c1a386d10daa 0x225c44d885b0fe6 0x21be02588450346) (w 0xb8c3d5860317cd 0x2b6c1998111054a 0x10dc27b8501110e 0xb3443c807908c6)) (q (w 0xbe444d885b0fe6 0x225c2de821510de 0x17e425944378096 0x165c55e889891cf) (w 0x85443782f9086e 0x176a025c04b1132 0x14044634215888e 0x12e0cb804a886f)))) (q (q (q (w 0xd1a437c6ef0755 0x4441734295852a 0xddc2e4856a918f 0x284e5ad885693b3) (w 0xeaa55ac3a10999 0x2b6e1eb83cd00d2 0x214a5b4c11f031d 0x2dbe1b28363079a)) (q (w 0x2d6a292c5250a89 0xc8c3194b97929e 0x33c009836c97cf 0x12c425a850f0a12) (w 0x3540b64c2780c2 0x30c649c8772985f 0x1e32619c46d0ab5 0x5dc05e4c358e0a))) (q (q (w 0x26962de89a482ef 0x22c61bc10702c9 0x1de63bc81649873 0x2e462338b91107d) (w 0x11f231bc5ed0c6d 0x15c1414c3b810a 0x16f427c86388507 0x118c48f4c3d8646)) (q (w 0x30fe0428164923f 0x189a620c08106dd 0x11241e14c438b3a 0x182424b84d309a2) (w 0x311e09a8162988b 0x7d2624c12f1181 0x592625c03f0aea 0x313e0af8c4d80aa))))))))) (q (q (q (q (q (q (q (q (w 0xfc0b2835105d1 0x1b7c1c24c51806a 0x29cc0fa43858c92 0x14fa62ac2e518a7) (w 0x188a62bc60f1862 0x16f45954c598c0e 0x3d4080873298b7 0x1614104858698bb)) (q (w 0x317e2b185788413 0x31862c885630aed 0x822631c48f09a5 0x319630385910ac6) (w 0x1952633c5d30c75 0xfdc42a811b024a 0x10fc220411b8e02 0x10fe47f85d30746))) (q (q (w 0xf9a220c6870e01 0x123c2584c698766 0x31b65398c4a98d7 0x2cc2637c38d0961) (w 0x1bc41ea4c7180ea 0x31d646984c498e7 0xd2263bc6570951 0x18f25e0c3251782)) (q (w 0x2dd426a49199232 0x12bc287801908da 0x129a257c3b50a12 0x13125bac4db09be) (w 0x1d43d14c79824e 0x31ee0c881af029e 0x31f6354867d02d1 0xd1c05a829d0312)))) (q (q (q (w 0x6c40a787a3107a 0xa763f18191035e 0xd9463fcb2718f1 0x2f243074c8186ce) (w 0x253c2524c83952a 0x321e46b8768990b 0xaec1778c898c26 0x32362b186049917)) (q (w 0xb4a647c5270315 0x4dc2684c918576 0x324e30484f109de 0x1afa64ac3230f35) (w 0x4541778c978e0a 0x13c41b4836709a2 0x326615d860909de 0x13a427784f3134d))) (q (q (w 0x327632185569937 0x327e258803d0965 0x209c17f8c9b1925 0x4fc09b4c939932) (w 0x182427784d101aa 0x6dc64e4c9989e2 0x2c3c61d85549937 0x100c08081ab02ca)) (q (w 0x328627484ef07fa 0x2ea2651c19d13d9 0x209a5d4c8df0a4e 0x1e8c15d80851356) (w 0x2ea43c6819b0e0a 0x217c651883d11be 0xd8464c87c11942 0xd9c268811501aa))))) (q (q (q (q (w 0x13bc278816706d2 0x273a0cdcc930c12 0x16644334c998112 0x1824652c6271943) (w 0x66e0cd880f1926 0x2f6a5adc50116b5 0x324e17482e3058e 0x203a653c1a30295)) (q (w 0x32a617e814f00f2 0xf4a655cb8d0965 0x1322656c36306ca 0xd94657c52f11e6) (w 0xd82658c12706ce 0x327c2598cb381a2 0x216a65ac4e909e2 0xd945474cb79962))) (q (q (w 0x32e637b8a8f86c6 0x28545ad4cbb8e42 0x1f0250ac36706ca 0x32f60cd8cb70202) (w 0x18f265fc1ab0aad 0x1dec52fc34314be 0x1c143ad86d30f1a 0xda41b382bb0646)) (q (w 0x155461d81649983 0x209c17f81ab1872 0x30ee64d883d1982 0x32f461d8a1510bd) (w 0x13a427783fd0806 0x1f0465a885710b6 0x31920cdc19b196e 0x269c1b04a158ba2)))) (q (q (q (w 0x13a427784f30336 0xd940978cae8337 0xd9463c4c3b86ce 0x26e442d4caf86ce) (w 0x32ce0848cb2996b 0x1c6e309871b0ed1 0xd8265bccb30965 0x253c5ad4cbd820e)) (q (w 0x184c382876a929f 0xaec1b483671987 0x331e4a78856998b 0x66c664ccc510e5) (w 0x1d6c15c88d09997 0x209c5a0836906ce 0x332e0cd88731996 0xe42e78ae305cd))) (q (q (w 0x60464180a3006e 0x5ac19981b106c2 0x1dac49884a901be 0xff41b183670c26) (w 0x320442d40a389d2 0x28c655885682d7 0x12e2051c4e909e2 0x209a571c10f071e)) (q (w 0x21cc0518ccd998a 0x47c64740a38336 0x59c30987750d06 0x1f04051885f032e) (w 0x28e0cd88731996 0x323e068810f06c1 0x332e3088bc90ad5 0x240e1b383651205)))))) (q (q (q (q (q (w 0x32da667c1af0aa9 0x301a668c4e909e2 0x62419286a1016a 0xd145f08bbd029e) (w 0x1b6c36386790d06 0xfcc309895b0eea 0x654002886b0fc6 0x19142ab40b5823e)) (q (w 0x13a427781ab180f 0x2d60b380b499a7 0x20f46698cd58f82 0x334e0cd88730146) (w 0x240a66bc1151915 0x184c66cc76911a6 0x33443e04cdb90b6 0x217c4a78857016a))) (q (q (w 0x21cc051883d19a6 0x7a417440a38336 0xd9438d419b85f6 0x2e9c391471b86ce) (w 0x2fc0b780c2974f 0x115405b87a3011e 0x184c3b989390a8a 0x1a0c0c680a90522)) (q (w 0x67436d834702ce 0x1a841608cc28153 0x203c15080ad0cc6 0x63412c82770152) (w 0x1b6c3418345068e 0x21ac3f1836707e6 0x6740b38369000a 0x217c054c52717de)))) (q (q (q (w 0xd9c5dd40b7907a 0x1d6c524416f86d2 0xda41b382bb0646 0x9de2478cb6831b) (w 0x2b2a524c60b10cd 0x2944774acb8a6a 0x21b41b080131777 0x32de03283d297df)) (q (w 0x2b2c5f780d502ba 0x214c1b18365171e 0x1da43b988ff14b2 0x2e3e0d58a490c26) (w 0x1e8c42cc19910b1 0xdbc0d588ef013a 0x2e3e3f38b8f092e 0x2e3c668c0df12a1))) (q (q (w 0x9dc42b836306ce 0x14d4236855484ef 0xd840808bee971f 0x182c5ea4bef971e) (w 0xa840cc895a99a7 0x24440787a319bb 0x34406a815d012a 0x9de0d5827717de)) (q (w 0xd9c1b28ba70991 0xd9c1b284c4974f 0xd8c1b28cb697df 0x240e481885a996f) (w 0x28c41e80b704ee 0x8842c34277964e 0x740098360964f 0x2e5e27b8b9699bf))))) (q (q (q (q (w 0x144442b4ce190ae 0x2dc13b8b97972e 0x18545e4856e816f 0x7340f8827790c6) (w 0xd8c1b0833305d2 0x2f2617b8cb306d2 0x2f265e480d911a1 0x214a671c1a902bd)) (q (w 0x1be465b4ce5996e 0x33a630584d299cf 0x33ae1b483631445 0x2dc6708bc91999) (w 0x33b613681f29793 0x32cc66c898110b5 0x6a404581649967 0x3546728cd986c2))) (q (q (w 0xbba672c15f02ca 0x182c4a04cef822a 0x33c615d87049283 0xd9c67282f7104e) (w 0x6a43b98a5906d2 0x215c5c080b70ed6 0xd9c3b589311966 0x2de3098bc906c6)) (q (w 0xd825c0c0d11979 0xb8c17482c703ce 0x7a417a82e89793 0x32b637c8cac9967) (w 0x18b265ec38d0969 0x158c3058605062e 0x3640b580a310ce 0x1f040f8836101b6)))) (q (q (q (w 0xd8c0e68277016e 0xae4661416b86d2 0xda41b3833305ce 0x254442b416b82d6) (w 0x5ac06f8b8d04ef 0xfb20b5c36306ce 0x31fc42d49518766 0x2fd65ec8bf498ff)) (q (w 0x33520b5c16b1999 0x2de0b5883d016e 0x184c3ba86c710d1 0x1ddc38e416b8576) (w 0x454413880f098a 0x57417f83070632 0xd9c1b281650302 0x14845d344c586c6))) (q (q (w 0x2dba5d3c191025e 0x218c2ce885308c6 0x1c5437b874719d6 0x330e1b18367094a) (w 0x4040c0802f02b9 0x24f6293893c99ab 0x260a672c31502d9 0x11c42ad498385f2)) (q (w 0x33d6550874a99e7 0x33de268844909a5 0x2e0a67cc60909a1 0xbfc1714cfb8346) (w 0x33fe61d885a99fb 0x21a2680c2f905c5 0xc144b94d038576 0x325e64b8d029a0b))))))) (q (q (q (q (q (q (w 0x2902683c6c711f5 0x1a5c10f4d098b2e 0x12cc21184b49a17 0x214c51487a29a1b) (w 0xd94032808b010a 0x6943d14a2986c6 0x209a514c0851452 0x2e9c0b282ff031a)) (q (w 0xd8464781671452 0x123c42d80b710e6 0xaec65c85f2831b 0x33644688853104e) (w 0x323c1b48367060a 0x13144314a298c06 0x12e41cc80350072 0x20f45d3818d09ee))) (q (q (w 0x59c247885b1452 0x2dc4398361191e 0x288c67a82d0831b 0x209c15d832303aa) (w 0xc1c17f883d101e 0xd44318165060a 0x12cc25a81710732 0x21cc1b48363031a)) (q (w 0x6361b08c8f016e 0x68c191893b10e1 0x339417344c58f82 0x2f6c0b984c5104e) (w 0x214c0c684b309ee 0x28c64784b5071e 0x31e2262c85f06c2 0xd941b3893b9976)))) (q (q (q (w 0xfa41d788669453 0x14542a3801308aa 0x214c1c784b909ee 0x1ca40a780651452) (w 0x31e439188d30cf2 0x1314247885b024e 0xd9c43683650346 0x6343e08361191e)) (q (w 0x1c72262c85f0146 0x209c63c82bb0e0a 0x123c0b9885b1306 0xd9425a84b90c06) (w 0x216a4c1c36906ce 0xd9c1b2848f1276 0x209c15d85f29277 0xda41b383031792))) (q (q (w 0x1bcc4648cea974f 0x203c0258a81104e 0xd945148cb9174e 0x12cc0b9886306c6) (w 0xe641c788531276 0x323c262883d1306 0x21cc0c687c106c2 0x2ea20c6c85f016e)) (q (w 0x27a2262c11f032e 0x28dc41e493b8646 0x13143e0815f060a 0x12cc27b80d502ce) (w 0x13143e0498381b6 0x5c44c1882719fa 0x36c06c84b302e6 0x21cc0b38c8f031a))))) (q (q (q (q (w 0xd1206cc85f016e 0x2a945ad40db93fe 0x338a0b8c85710be 0xa841a34173860a) (w 0x36606c8170831b 0x5c617f8cc1104d 0x30bc1b083151615 0x6ac5c0815f01aa)) (q (w 0x5c60b88cc1104e 0x20f418ac30515a9 0x182467f417182e2 0x18a20b8c171098b) (w 0x18fa4c1c3050c86 0xda41b38519186a 0x2c6c54a49e98576 0x28c0b84a2990ce))) (q (q (w 0x28e06c80b710e6 0x166452c8a81101d 0x189c51488670e92 0xd94658885b0c12) (w 0x2c14433417186c6 0x29020b8c17110a6 0x2a544338a378b22 0x209c15d875b0e82)) (q (w 0xda41b3864305f2 0xf440c88b3e954b 0x1d2436d8a59068e 0x214c03c8a950e96) (w 0xd9431085910b2e 0x2c2e151860706c6 0x64422a84f70aa9 0x1e0c1a385eb0c62)))) (q (q (q (w 0x23243a386db0ea2 0x218c2de8a950e96 0x2e060ca8346967f 0x2e043e04ba78db6) (w 0xecc42d4ba98146 0xbcc56f812710a6 0x1b4436a88d70d32 0x17442c381f91752)) (q (w 0x2e1c5d387950c7a 0x2c2c30f8b3f0ac6 0xbf4303880f0546 0x20f4660882710ce) (w 0x28c3e08171154a 0x5c605b887301b2 0x2e025d3c1270991 0x1b6c4078ba98546))) (q (q (w 0x18fc413879505fa 0x1464552883d13d2 0x1e344648a289793 0x14645e48a298c7e) (w 0x36405b887302e2 0x2e9a051c0a30f82 0x340a05bc36706ca 0xaec64b40d98d8e)) (q (w 0x1cda0b8c36906ce 0x1cde1b483670576 0x2c025d3c50f0971 0x165c4298a9500f2) (w 0x30be2b3836306ca 0x30d6266806109a1 0x2a9441e8b0b10cd 0x2f244b94aa592e6)))))) (q (q (q (q (q (w 0x16444334aa5954a 0xa8c28c8b3f1617 0x190c30f883d1452 0x32e438a4aa5954a) (w 0x16744294c8f96b6 0x1c544138cb90096 0x1c562808b5b1986 0x165c2b2831702d9)) (q (w 0x30d427780150b3a 0x164454a45658c12 0x2d6e37988c910ce 0x1594429807907a6) (w 0x217c38a8857091e 0xd8c4368365154a 0x203a2b2c4bb0146 0x15962b287159942))) (q (q (w 0x58c30f85130aad 0x64647885f0356 0xed402c83bb10a6 0x21b461a84cf092a) (w 0x2a9642b81350c12 0x146454a89290e81 0x34323a0cb0b154a 0x13bc1dd8019020a)) (q (w 0x1d042478c3509a6 0x21b42b287c1026a 0x133a2b2c6090146 0x11545b743bb8776) (w 0x18242478c348e83 0x1cde39b8826954b 0x176a647ccc11079 0x162c2c28207089e)))) (q (q (q (w 0x111424a8018992f 0xfbc4c684d3099e 0x32c602b805f0c12 0x13bc2c6844f0a6d) (w 0x18242698c3500be 0x1f0265cc5ff077e 0x134c61a81351792 0x18242ff8cb90c4e)) (q (w 0x325c2674cb9877e 0xefc65dc58b00be 0x32e465d4cc18c12 0x28c2b28867077e) (w 0x17c26945658c12 0x15ec2e681f29973 0x1f0454b880e8b9b 0x32ee1b283050606))) (q (q (w 0x2cfa661c2f90e6d 0xfba5e4c2a31792 0x16141038cd9842a 0x2f242b18ae50506) (w 0x2b0417e87c1101e 0x181c2cb83b7160a 0xf4c46a8c7899cb 0x12a2687c07919d7)) (q (w 0x34461b1836701d6 0x15da2b2c56519fd 0x147c31f4d13871a 0x159438d88729a2b) (w 0x1be637c8a8e8e37 0x149c0c5891d0d01 0x21cc3e08167032e 0x1a063e0811f0aca))))) (q (q (q (q (w 0x572054c0a910e5 0x24761b1836719a2 0xd5e0ae835702c1 0x331c17b810b19c5) (w 0x2a441e8cc5104e 0x1a0442d813510e6 0x2a62b280a30e36 0x1a0627884e90965)) (q (w 0x133c4f48103104d 0x20409a83b502ba 0x27a608288568e37 0x1f040d5871b19b5) (w 0x2a442f8873016a 0x2fba38dc0a30aca 0x4d442d8613163e 0x24744f44b1f822a))) (q (q (w 0x1dcc52c8cb702ba 0x12ca48ecb1f0c26 0x6ac48e4b1f8a22 0x1c6c42980b50f82) (w 0x159443980a910be 0x12a44f440b58146 0xd8c1b3815d01be 0x4d45f7885a8e37)) (q (w 0x24c4469871b022a 0x6dc30a876b0ed2 0x26ac666471b99ce 0x1c6e38d88530102) (w 0x216c1da8be9099d 0x27a638d87c11902 0x209a5f7c4730aa9 0x32de2888bb702e2)))) (q (q (q (w 0x3316239838b07d1 0x129427b8b8f0032 0x184c641876b1262 0x215c1b1836710da) (w 0x30d265bc1b1196e 0x32dc27884ef1492 0x18438d87c10272 0x2d441e89e900aa)) (q (w 0x159443980a910be 0x144450940a38146 0x27242aa413989ee 0x29643a0813909e3) (w 0x1da43b9893111fe 0x28c0d886130ed6 0x2a442f80b5107a 0x5f2051c56510e6))) (q (q (w 0x31ea054c1b10666 0x6541a240b5823e 0x1c6e0be83190acb 0x13dc06f80a9104d) (w 0xd9c50984a91a22 0x12e24f4c85706c6 0x31ee0858a49871a 0xa7265bc1ab0ab9)) (q (w 0x1e8c08f829502de 0x24c44f4883d035e 0x1dac36d86790d06 0xfd4004886b0eea) (w 0x5be24d81910146 0x3dc163849701b9 0x267c00c429d8266 0x124c259499f89aa)))))))) (q (q (q (q (q (q (q (w 0x338e2478940998f 0x337e436801919bd 0x267a1ddc1350775 0x20409a83b5198a) (w 0x33162c98866933f 0x267e436899f19b5 0x15f4673c2710b9d 0x124c1b781f10082)) (q (w 0xe340858b290bfe 0x15fa688cc7b0a1e 0xfc268bcce7198a 0x346e2368d19998a) (w 0x41c0f88d170081 0x267c051829d06c2 0x37408a8b209a2f 0xd8407b82c70932))) (q (q (w 0xf142b1857b03e2 0x33141f68d1710b6 0x215c68d80a319be 0x3763f3899f1a22) (w 0x37606e84731a31 0x2c861b0829d19b5 0x267c05180dd0722 0x336e2498cbc81bb)) (q (w 0x267c06e808b1641 0x1c6c41e40dd8146 0x5bc36d893113d2 0x28c30987750ed6) (w 0x1f0424d8ce10936 0xd8c1b38cd101ba 0x123c25784b08e37 0x21b41b28b8d18fe)))) (q (q (q (w 0x331450044af86ce 0x12e465e850f0bfe 0x1c6c42b838d095e 0x320c43680dd0f82) (w 0x12be2478b1e81bb 0x5bc38dc4f709e1 0x1d0425788571426 0x216c49888ff14b2)) (q (w 0x32043b587690ee6 0x15520b7c0dd0c2a 0x119c3d181b5140a 0x284c5b784f708aa) (w 0x1da43b9893114b2 0x374429860f0ed6 0x240a06ec16f0f82 0x234c5cb891b091e))) (q (q (w 0x1f0406e86110ed2 0x44413b40dd82de 0xd8c1b380dd01be 0x14cc29a8cde81bb) (w 0x37606e8ccc82df 0x155213bc08b07d1 0x14e23a0c5130356 0x1464514490392e6)) (q (w 0x323a3a0c2ff0e82 0x209c65b899f8c86 0x1f023a0c5130e82 0x374439874102e2) (w 0xfe417c890282e3 0x143c509490387fa 0x1cc4074a1389ee 0x6bc42987a312ae))))) (q (q (q (q (w 0x49c1b288cb016a 0x24c4509855d0322 0x2dc391871d0cf2 0x219a05bc7410f82) (w 0x32a442948cb8b2e 0x654494866f1196 0x18244b98621023e 0x240c41e80b710b6)) (q (w 0x2de28c87410f82 0x62c192827b18f9 0x15945f08aad16d2 0x1b1c341811f032a) (w 0x20f431f87950db6 0x1f8c28c80b70c86 0x1f041fa800910d6 0x2840bf40b78e82))) (q (q (w 0xa9c3d18513035e 0x28c2b283470632 0x21cc321883d032a 0x5a40c4427b81ba) (w 0x8fc331867b015a 0x21ac3f183f30d42 0x6541fa8009000a 0x2b61928a568013)) (q (w 0x243478a7f0401 0xb0413e80ad0d4a 0x193c4348aad0c7a 0x19fc46b88ff11c2) (w 0x9ec36886d30daa 0x21ac3f1811f032a 0x21cc321883d000a 0x21cc3a087c101ba)))) (q (q (q (w 0x144c2a9400581ba 0x5c441380b7000a 0x1f02002c0dd10e6 0x164443182ff185e) (w 0x6c4184400990ce 0x4e42ae40b78356 0x288c3a48717016e 0x16444318009104e)) (q (w 0xda41b1820d10ce 0x189438a80dd10e6 0x21cc26280dd10e6 0x49c47c400981ba) (w 0x4e62628620816f 0x2606e88730012 0x173a0b7c16f19fd 0xa8c59f417184de))) (q (q (w 0x9ee2c88599101e 0x1d8c1cd800f026d 0xecc4368a010fce 0xee466f849509a2) (w 0x2f242b18cc1170e 0x1f0431382fd101e 0x219c303827b1582 0x30ec42d899f104e)) (q (w 0x24321883d02de 0xfce00280dd10e6 0xfcc1fac50b09e9 0x2e1c1dc8cdf092a) (w 0x158c61d885b1982 0xbf43e0880f1792 0x181c13d86271582 0x20f4413816f10ce)))))) (q (q (q (q (q (w 0x140048643133e 0x1606e88730146 0xc64004c2a30685 0x37c41e80b502fa) (w 0xd9c24d84a913d2 0x1bec33c86db0146 0x11541e786f31262 0x1e41b28363000a)) (q (w 0x12446558736816b 0xf3c52c80b510ae 0x1e4285836306ca 0x30d205ac00508aa) (w 0x23541e743f3892a 0x2d41f9885b18f2 0xd8c1b3836500f2 0x2b0205ac00508aa))) (q (q (w 0x267c413886704f6 0x326c41e81ab0aae 0x1f0428580dd10e6 0x2b0205ac853016a) (w 0x18844cf88271196 0xf645c3427b9196 0x2f244338a0119ca 0x189c321883d0612)) (q (w 0x9ec3e088cb0c42 0x374439886d016a 0x219a05ac20d000a 0x1a7c10e81f90b1e) (w 0xa9403b83d10df6 0x111c22188530f46 0x2d466f846d08e2 0x1422a836306ca)))) (q (q (q (w 0x219c5728a94816b 0x1a7c464821d03f2 0x1dc1e886fb0de6 0x110c42987a3054a) (w 0xd9466f846d08e2 0xfd213dc45506c6 0x28c05a85fd0bfe 0x374439800504f6)) (q (w 0x17d42fc83f4816b 0x21cc13d80b50146 0x2d60b7800501ba 0xbf41818c8f104d) (w 0x2d440780dd10e6 0x5be06e88730c4a 0x329213dc5990c4d 0x5bc4cf882705fa))) (q (q (w 0x2d440780dd10e6 0x5be6508620816b 0x2d21e7ca5916dd 0x2d606e8873098a) (w 0x23244338c611529 0xf4603b83d10de6 0xf421fac9e70da9 0x5ba1e8c36306ca)) (q (w 0xf44407416f898a 0x115406e887302de 0x11cc429841f0836 0x1405a84770f46) (w 0x219c6308b3e82df 0x190c2a5883d054e 0x107c23b87a302de 0x21cc00280b50836))))) (q (q (q (q (w 0x2a3c42f400581ba 0x214a05ac6f7000a 0x12a05ac0b51196 0x217c17f87c1195e) (w 0x181c31240dd800a 0x1c842d280dd02df 0x2c2c10688cb016a 0x288c1e78748816b)) (q (w 0x209c433859110c6 0x118c1b48363016a 0x1442f88cb10a6 0x3761838972816b) (w 0x2d609c80b50e29 0xb4209cc2a30bd1 0x2d6c5b743cf8646 0x1451880b487a3))) (q (q (w 0x330c52c8cba898b 0x20f4313800510be 0x182442983d1098a 0x216a1e8cc3b10b6) (w 0x28ba262cc3b16b2 0xbe441382bb0e0a 0x1442f836906ce 0x14262c4c50c8e)) (q (w 0xf461e888cb016a 0x118c42988cb0989 0x2d4002885f07a2 0xf4624b8940816b) (w 0x18245c38cb10b15 0x158c262c5970766 0x198e08289808bfb 0x31233dc6c711f1)))) (q (q (q (w 0x26f42a3467f8142 0x37c27b819702a2 0x19e449c8cbd0962 0x1dd43b9838d091e) (w 0x184c662885710b6 0x1be4429894f1902 0x2d4439800510be 0x1be605a88731906)) (q (w 0xfba38ac38d07cd 0x11141f44737875e 0x1d0609a84cf0102 0x1d8e09a813306c1) (w 0x26fa3f1c0b51991 0x24741b0486b8212 0x21cc65e839910a6 0xa74247810b016a))) (q (q (w 0x1be43e08b370146 0xbdc4ed883c9197 0x1f04002885f02ca 0x2041b0483d8df2) (w 0x232c41e8035073a 0x123c14e8b371a1a 0x13042a0885b0322 0x217c051836706ca)) (q (w 0x1be43e0810b000a 0x20f6040815c8983 0x23563b1839d06c2 0x32b4407821105e5) (w 0x59408a82fb0ade 0x294401a885302ba 0xd8c465886311aa 0x23243ba86c706d2))))))) (q (q (q (q (q (q (w 0x2d443986130ed6 0x343459b80a3053a 0x1be43e0810b091e 0x1be40d387c090c7) (w 0x1d8c4aa836091ab 0x1e8c23288531216 0x218c0c8854711aa 0x217c051848f053a)) (q (w 0x146437c87c1000a 0x234c3b989390982 0x2d443986130ed2 0x217c1b38365196a) (w 0x184c3b488d3000a 0x1f8c41380b510e6 0xf0c26640a389ee 0x28c6428856853b))) (q (q (w 0x21cc1b1836709ee 0x232c65a40a3816a 0x1da4469836711aa 0x29641e684650f46) (w 0x21cc1b1860f0ee6 0x31ec4298365016a 0x217c05186f90f82 0x253c42f40a3800a)) (q (w 0x1605a8873000a 0x28c05a8c8310e5 0x21cc666800510ae 0x42c4c04005816a) (w 0x2d61c68c6a8147 0x1342260c3fd182d 0x33b42bb46f9892a 0x336a3b1c5ff0af6)))) (q (q (q (w 0x2040b147a381f2 0x1f8e0d5815e8f83 0x14da429ca050ed1 0x42c172485789c6) (w 0x232e47f8ad690c7 0x240e30788d58ed2 0xb92485c5190aa9 0x7ca48ec1e901ee)) (q (w 0x23d4178494f84d6 0x4c00e873c92af 0x1cf24cfc8910032 0x27f24dec0f7020e) (w 0x182c26784d1077e 0x3d4080873c937f 0x27a614385da93b7 0x161c2c4860b0781))) (q (q (w 0x106426d83f6940b 0x288e01f81f29427 0x1952514c5bd1995 0x1d72518c0e501da) (w 0x1f4c0098019003a 0x11b4239801894af 0x34c16d82ca94ff 0xa432a8a1285b7)) (q (w 0xb4431a82d30c66 0xafe15f82d2951f 0x252a54ac3270c69 0x1af457c494b8a1e) (w 0x7040df82a305da 0x1f5c17c87df1617 0x7041e74b2185fa 0x6fc51f43cf837a))))) (q (q (q (q (w 0x190c3fb8b3f8382 0x296e52d83d696b7 0xd1c032819102b9 0x235c38886d1042e) (w 0x1f5c15182ed0d86 0x6f40e081bf060e 0xa9c3988a6a842f 0x57c0c881a70f32)) (q (w 0x1f5a398c51f042e 0xa9c1518799011e 0x1f7c06f87308f33 0x29ae0df8bfc8e63) (w 0x1fc0448c450375 0x1f5a0ddc0950b32 0x182431381bb14d6 0x1e64032815f0322))) (q (q (w 0x6ee06f821702c2 0x1f7c0dd87310fe5 0x85c3f141bb96b6 0x2d6c3ef81bb0fee) (w 0x1b441a141bb81be 0x7040df82ed11ae 0x1f6c2cc8ac0842f 0x85c58583230fae)) (q (w 0x1f7c3cc87ff0c0e 0x263c1e7421796b6 0x4540df82f30d7e 0x1fda398cb5b0fbe) (w 0xbfc0b28b3f0356 0x6ec10b87310fb6 0x1df45d141bb81be 0x1fec15185bd15f2)))) (q (q (q (w 0x85e2cc85910fae 0x1fec2de88c51745 0x6f40df864a8e63 0x1e66089885c8c97) (w 0x54242ec3790add 0x532462c6131796 0x6544084a6b8242 0x2da62b787fa967f)) (q (w 0xbb25b7c07302a1 0x7040df8b8d9912 0xa8c57c4b97900e 0x2f2630182e495f3) (w 0x6fc30a8c8705e1 0x123c65e4bcb8382 0x2f2e0938bca982f 0xf325eac56317a9))) (q (q (w 0xbfc4b94417882e 0x7040df896a985f 0x27d64fa863c92d7 0x1ffa61dc4250735) (w 0x18243138217842e 0x140451a4c7d9642 0x16443ff4c7f88c6 0x31fc3f7864d0e62)) (q (w 0x32063048b210c4e 0x1cc4280864d0fdd 0x189c64087eb0b3a 0x1fda640cb210c12) (w 0x31f43ef8c8115d2 0x181c3ff4b219642 0x1ffa63ec6430c4a 0x31f43ef8217157a)))))) (q (q (q (q (q (w 0x1b1c3ca8ad698fb 0xbfc3db812705e2 0x6fc63e8b210fe6 0x1e2c34b4c7d8382) (w 0x18ec50a87fe8f17 0x147c36387951903 0x323e28f863a9907 0x1fcc0e081bf13c5)) (q (w 0x2e5c63e87f71642 0x23f628088fc93c7 0x2c863fd85bd1745 0xe0a5d1c4850e09) (w 0xc2b7856d0b92 0x19ac37181c3037a 0xc0e082d501e2 0x278c3ed81bd000e))) (q (q (w 0x1fec4c7813f1192 0x1fbc08287eb197a 0x161c22583c08007 0x1fdc641839c800f) (w 0x454288803505e2 0x5cc25981651a1a 0xf1c0e081bf096a 0xe0e3ef8b970352)) (q (w 0x1f7c1c18305172d 0x1fbc0828003079e 0x1f6c3828481131e 0xe0e081c313c6) (w 0x1fec64084631465 0xdcc3fb856f0a3e 0x12cc25a84f70a22 0x17921c1c1c3037a)))) (q (q (q (w 0xf3c3ed466b8ba2 0xe3425b43cf93c6 0x32f41b98b688dc7 0x1fee0e181bd096a) (w 0x201c3fd83830fd5 0x1edc16a80df1796 0x70438284810006 0x278c3ed81c3037a)) (q (w 0xe464898f0fde 0xf3a0e1c1970b05 0x1afc5d04383931e 0x15da001c1bf0006) (w 0x241c0014583883e 0x1fee032821a8007 0x14fa27fc4ff173d 0x1a6c57c4a338a3e))) (q (q (w 0xb540dd87b68d37 0x1f6c0de81c11516 0x37c56441bb93c6 0x2da6222855c95f3) (w 0x2e5e4f18a8b0fb5 0x118c03c8a5b0c95 0x1fac2ce873094b7 0x13dc28887f714b6)) (q (w 0x37c25a84b306e6 0xb5400187f3091e 0x1fcc0de81c116ae 0x7064f187db0006) (w 0x7043218a630fed 0x7064f187db037e 0x7060e083cf0fbd 0xe341f683b30ffd))))) (q (q (q (q (w 0x1943f58b210b3a 0x6f40df821b0c96 0x1d1c38880030fe6 0x1afa0dec1c10d6e) (w 0x1f6c0df8a1d0706 0x2d6418187df13c6 0x6f43eb80030fe6 0x7042cc87fe8383)) (q (w 0x34120dec1bd0fae 0x1fcc10b87df16b6 0x7060de87b70006 0xc1c3ef8b0b0fad) (w 0x1edc0e0862714ca 0xc3f98609037a 0x7064b586b0837b 0x7040de81bb0fdd))) (q (q (w 0x37434d87d68377 0x1f6c0df8a8b0f6e 0x1fbc00187f313c6 0x3760dd81c1037a) (w 0x6ec0018d050fe5 0x1eda001c0dd0fbe 0x6f43f78003172e 0x321c50e40038382)) (q (w 0x5920ddc61101bb 0x4cc1e841bd8112 0x201c0df81ba8383 0xe4f187db0006) (w 0xe720dfc03f0735 0xda43814217884e 0xf3e1b486c88707 0x15821e8c3690df9)))) (q (q (q (w 0xda437f456186d2 0x10ae2158ce686d3 0x26f2325c48f19f1 0x181c104469b8216) (w 0x1b263038c8c8413 0x247237ec5ad1425 0x14145e146ff85f6 0x1cc600a8c448e07)) (q (w 0x314214ac1990529 0xa7c32d47b7807a 0x10fe296843e8cb7 0x16262c485f70b19) (w 0x308a2c6c2c70dfd 0x10445f846ff8926 0x1ede17b87b68faf 0x2fda3edc411178d))) (q (q (w 0x116421f47df8a0a 0x208c04987b4887f 0x208c04188748fd7 0x1fce0678af28fdf) (w 0x1f123fbc1d512c9 0x12923ffcaf513f2 0xc1c2480795ce 0x2ca46368862870b)) (q (w 0x42c31285f90bf6 0x234c4ab491d85fe 0x33d42b7496b91ae 0xc3c17649bd85aa) (w 0xfc2ba839c93c7 0x27e64578be28aeb 0x289a509c5ed13b1 0x296e2598a278226)))))))))) (q (q (w 0x12921a4cb450691 0x19541c283f709fa 0x2a2425243858006 0x298e47089310a0a) (w 0x30fa0f0c25703c1 0x3dc0af4a89820e 0x314c4314a8b8266 0x6dc0b24af38216)) (q (w 0x2c862de876c9617 0x11a444182ad0f4d 0x7400f42ad88c6 0x2d163d980190026) (w 0x27ea5adcb690aad 0x170c25384ad06f6 0x5b4c0030c5e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,67),(3,4990047236500344315685013342699654),(4,175926223011881),(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(37,8412530502476195242009),(81,990910129817165977),(83,108313439240333),(84,8302025731202339782804),(86,25501900845),(90,1031445275377049801),(91,170430141210649),(108,29058572313),(109,292766964483620886),(110,25300475942),(121,207993875794582045163639586820),(141,3813571724292565617873350145786860462323998724),(156,1657385141381111849),(157,684626313633931288),(181,8120606745),(183,140754200355000),(184,15906472125),(185,1121502420356219028),(187,66800826099900788803485832),(198,1441187617638187025),(205,8449455562006065258644),(221,8120606758),(222,6789163015433339699333),(223,954875284611965093),(224,1040449724912705683),(225,1585320401323089945),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599706152964),(241,6863004042621361627236),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(256,1324083581899038726),(260,9187550532977523703905),(261,126455515504774),(266,16040730798),(267,1026930679424852100),(287,14794766160564486242338),(305,1053947328648847525),(315,7674750867053080682629),(317,1121531562649125033),(319,15680227885003563122702),(321,9076843046387410083975),(324,62870046267194771252543621),(330,175926222905361),(334,609136020754357694537387278470),(342,60453412261710758964633681),(344,14647012050794166018052),(351,419245489656327939787882393938688118669316),(357,102266662445202),(365,102266997989525),(392,1878034033922162714),(393,864795044384964763),(394,1121531562246545561),(395,1108009767241474203),(405,8117490733720645304465),(406,1053948428361777314),(407,1053946228801650850),(408,59379936518185),(410,292760366608547862),(412,7416419872882147139732),(416,1337604827483865120),(420,454899300519247904),(427,9482495732737499103368),(432,80273342496835),(436,26374602851),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(449,27112800355),(450,3791270980090854567143082680981641310079336452),(451,11953940565911115702276),(461,954875284611965060),(462,1026932878649892996),(463,1026937276964839556),(468,1468216364308684806),(469,1468220762757849094),(477,999917328669024391),(480,963883583378350214),(481,1035941177416278150),(482,1035945575865442438),(487,26643038307),(488,27381235811),(493,68916557090809215412502669),(505,1108007568822427783),(506,2695489),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,119860593524899),(523,12101555048698482335814),(533,1941645),(539,454916894383218724),(543,227054990254153),(544,10810269458237556883522),(560,120960574709908),(582,14757800630218742456338),(599,123709488275604),(608,15034212557),(610,75264266387692935362191528),(615,122060220711062),(618,1013428127551529110),(632,1720498767479308448),(636,1715930838434857028),(639,1585320400853245984),(658,1585320400517718048),(688,26106167395),(690,175926223011865),(698,1049450876786745509),(704,1153058409375146137),(705,8560320698774741164228),(708,1071984270166769830),(710,1031423831812808851),(742,4807505549463016331527576549130372),(743,15906472108),(748,16040902862),(749,16040706222),(753,6778789980),(761,233103042428978),(766,75264266387694584629633192),(780,991329),(789,9076816018191502762162),(790,16846110906),(795,32644649999299481734447124),(804,14351864145614343290884),(805,1121518367436087446),(806,118211795656797),(807,3449113),(808,14352044302795457003554),(809,14942159955973048942596),(810,15089733908562725355524),(811,1603340847750471748),(812,1265562078530912276),(813,50581897322528),(814,3481969),(815,176478864670768),(816,227052506890262),(817,120960709206169),(818,3481873),(820,3252501),(821,202326179414096),(822,3318037),(825,1445673074249875464),(827,3514649),(828,3547417),(829,29058572310),(830,3318043),(831,7674768869354546274440),(832,120410818699412),(833,3547423),(835,3252517),(837,3350821),(839,3252519),(841,3350823),(844,3449129),(845,815235655193903188),(846,1477234008990990344),(847,3547433),(848,14499618255385133416482),(849,14352044320389790793794),(850,14610298719827390726178),(851,14499618272979467206722),(852,14905446625006743552034),(853,15089914065743839068194),(854,14942340130748496445506),(857,2398346974700297814048),(858,3121461),(861,14056905428455328612372),(862,2548009),(864,3449143),(867,3547447),(868,9224493560170953719986),(869,14314961665113761153068),(871,129202415255684),(877,3547457),(878,7248527420),(880,4021795574920931483652),(881,8449599694789079015572),(882,3318085),(885,3252551),(886,3318087),(890,3023177),(891,3481929),(892,1108007568822427798),(894,15053034108739421585474),(895,1026937826452086931),(896,14610298737421724516418),(897,229254953082957),(898,229254751731762),(899,231453774987314),(900,12433582936723997425730),(902,237501088940082),(904,3481897),(905,12101519022650443767878),(906,8560320691627848442054),(907,3514709),(909,1720498766673608797),(911,3449175),(915,80273342496875),(920,9187514494832574906515),(921,756685010740740136),(923,8560329696078257004680),(924,1026900988382969956),(925,900800198816596040),(926,954843394345042004),(927,864771401797632064),(928,64987400661665223802036359),(929,15385071001765033975876),(930,3449189),(931,3481957),(934,963850593599782998),(938,2924873),(939,126453636186244),(941,227055728476210),(942,684627416702812184),(943,1008886589873487968),(944,810728206269186100),(945,70126147096801536703266948),(946,107605761626495690282967060),(947,1031448572636463213),(950,544994933439070225),(951,114856402431550014348230716),(955,15385039458423552778281),(956,564556275180358766082282168468),(958,2924841),(959,1117012568181407864),(964,3137893),(965,1337628469735735332),(972,7859141737249454235781),(973,55529364168745),(977,1031441426146336915),(978,25703104534),(987,9482513769128321556613),(992,7416419867933875028103),(993,712757),(1003,1878056575655616589),(1005,208913987936333),(1007,208912914194509),(1009,1013411081497002132),(1010,66524480446484),(1012,8449437547607555735699),(1013,9150490359409638965264),(1015,74960817064825511073480744),(1017,1108003719121903763),(1019,544991083806138388),(1021,1333140808999944228),(1023,900803498021822473),(1027,27808430166968156451012616),(1032,66524816048160),(1044,1657380193108885521),(1054,7416311777694326096007),(1055,1657380193109024785),(1065,3088607),(1066,8052963392049551181626759792738308),(1067,123160269398222),(1068,8120705041),(1070,13134536697925339783204),(1072,7859263343234412232836),(1073,7859141737249454194841),(1074,163284725137456),(1076,20804157465),(1077,1031441426750316677),(1079,1837515932202229766),(1080,12986944727637813633049),(1082,1116972980930379896),(1118,2892057),(1119,846777897163497605),(1120,1540282755446382614),(1121,779213455983067284),(1122,544953148775759880),(1123,959370086871089316),(1124,3416421),(1125,3383383),(1126,1540284404713701401),(1127,1387155418501259289),(1128,106115020243097),(1129,3383639),(1130,3088471),(1131,3383607),(1132,2547993),(1133,18858000406),(1134,46732801212441),(1135,3129441),(1136,3416445),(1137,3121505),(1138,486442092378947664),(1139,135804451725460),(1140,6308667430),(1141,421967749281312230811522458248172875595780),(1142,1071984270166614182),(1143,8117549265121833009292),(1144,2547806),(1145,2809950),(1146,1540282755446104086),(1147,10330505466592283009046),(1148,20804182038),(1149,20804460597),(1150,1531277205459083284),(1151,3383679),(1152,47833118277664),(1153,991319),(1154,51682885648406),(1155,712789),(1156,959382182840926341),(1157,1013430876397371487),(1158,3121521),(1159,60480388038736),(1160,833250051756654632),(1161,27716862046),(1162,10920927384338228887560),(1163,833250047998459944),(1164,991342),(1165,990909030104211609),(1166,77380439983340797851664537),(1167,544988887534608416),(1168,3121473),(1169,53332421550112),(1170,6510215233),(1171,833250051756556328),(1172,3383390),(1173,2629726),(1174,1153058407294894249),(1175,1603336998251692068),(1176,3416405),(1177,8707894651363880632489),(1178,495449291633688608),(1179,74357498236005668642955430),(1180,3514721),(1181,50581897388064),(1182,436893148682518560),(1183,2629941),(1184,1040449725517078678),(1185,833231906056503320),(1186,3449173),(1187,25692699239112873404039188),(1188,833265441161150488),(1189,1013427028241260745),(1190,2531449),(1191,810740302977540228),(1192,8560329699926145007752),(1193,544983389372448788),(1194,999917328266346631),(1195,12618969113984703447062),(1196,2629753),(1197,66524815949856),(1198,963869838073323654),(1199,60477501997088),(1200,2629943),(1201,1112492474403037332),(1202,66524010545172),(1203,170427658133519),(1204,117111747322004),(1205,1860038328989302806),(1206,169328347742228),(1207,210563725131824),(1208,2150158270771006118241827568320546),(1209,140754200223928),(1210,9445633786827888050248),(1211,103366442524819),(1212,959370087072440467),(1213,153933775577096),(1214,7933005284632488460420),(1215,1878056576460955716),(1216,120960709206164),(1217,1121523865665151129),(1218,2891870),(1219,436900847076114464),(1220,84122639433780),(1221,8120926268),(1222,1044947826982305928),(1223,3416373),(1224,30528992889958886600376340),(1225,9445854497302006636713),(1226,7895931627206777421888),(1227,88520954478656),(1228,1044936279962443912),(1229,3449209),(1230,8412562077158187901096),(1231,981901280825409620),(1232,1013394038865428616),(1233,60479448416304),(1234,7382802480),(1235,1126021967399051411),(1236,25637544030),(1237,106115020038280),(1238,170978420686880),(1239,20737392700),(1240,1121523866068058304),(1241,2398346974700297781268),(1242,9076816019291618558130),(1243,116561118158912),(1244,1540284404713799750),(1245,7416311777694326096017),(1246,30528992813381748808515604),(1247,8523395679379461947524),(1248,16846151855),(1249,25568886822),(1250,3383393),(1251,50581561819174),(1252,3129567),(1253,292766964483670048),(1254,71335183664417008480190488),(1255,828750302635163781),(1256,579421832775745762476176982148),(1257,8560320698775009566884),(1258,7674638256168252850185),(1259,564567155771016743521914978452),(1260,1603336999258398793),(1261,954847243642388564),(1262,1333156202632519718),(1263,1481701871268839432),(1264,6308642854),(1265,170428396429350),(1266,117112082825309),(1267,3449161),(1268,16040706225),(1269,1031445275242299525),(1270,53330676359200),(1271,29319845686892427106058248),(1272,29319919473868721944264712),(1273,1540278906014556182),(1274,2547822),(1275,1896059428487610376),(1276,1026940575633997924),(1277,2150145892881844370974053398265860),(1278,968389929234120836),(1279,21542354966),(1280,8634121187518869766340),(1281,8744801638214412869768),(1282,589329584920792348176835461254),(1283,27985281116),(1284,27985150012),(1285,436899746759016480),(1286,70730720768154581729902725),(1287,169328817643556),(1288,27985281084),(1289,1603336998251765833),(1290,1121523316177100897),(1291,2793801),(1292,175932665503792),(1293,20804558886),(1294,20804182054),(1295,7674768860557446594696),(1296,564567156693471051244407005344),(1297,887308094182588581),(1298,25635987503),(1299,7859209291242790887558),(1300,66527232278596),(1301,95668787273862),(1302,109413085282471),(1303,3407969),(1304,123615801299355078483943430),(1305,1585320401323090000),(1306,6510313552),(1307,140754200355045),(1308,963862685744357416),(1309,10920927384338698674214),(1310,20805115957),(1311,6509969446),(1312,140754200363239),(1313,1261030437799796743),(1314,13134568224770857803817),(1315,25502195804),(1316,1031445275242733716),(1317,8412616123095850721344),(1318,436895897461628953),(1319,1585320401322975264),(1320,968391031363379333),(1321,101716705206406),(1322,59377990467616),(1323,981897982155882520),(1324,3514697),(1325,66498779337645340180627590),(1326,1715907196182986784),(1327,1720583986340175932),(1328,117661972824128),(1329,229253879316557),(1330,1121531562716307609),(1331,1108007568553975958),(1332,12101424440460527869977),(1333,1261055726097432584),(1334,1441205211434975257),(1335,12544240884268099321929),(1336,3121493),(1337,828761849185280148),(1338,14647012050793696116740),(1339,414377898989232148),(1340,102770058275970783453151252),(1341,12101519022649973981192),(1342,125357748232264),(1343,8634089656273023344775),(1344,12101392913613734617113),(1345,8412616116498780954676),(1346,414377899324776468),(1347,414377899324776473),(1348,6789217058628868120709),(1349,7932928713543084351635),(1350,29058547750),(1351,4237560833211062959279851192376234543274934278),(1352,125356406054964),(1353,2695449),(1354,208913383727149),(1355,12101501001654193168409),(1356,1387155418031357977),(1357,1026930671908069381),(1358,6510313545),(1359,486439342995816468),(1360,3547445),(1361,1535774205734584345),(1362,1121518367436087431),(1363,8117414157133011886213),(1364,193520556703769),(1365,756683907134595081),(1366,20804059161),(1367,25501802541),(1368,1040453574143320214),(1369,2433305),(1370,1108007568553951303),(1371,936832844864536709),(1372,23019135063),(1373,170427859386390),(1374,136904768807096),(1375,8560320698775009263749),(1376,1121531562716209305),(1377,28723421276),(1378,8560320698774472663204),(1379,1044961022799618212),(1380,120960574455877),(1381,8302025743298712887456),(1382,1013427028039884960),(1383,1950085029682266148),(1384,8560226109437798293637),(1385,118211795779732),(1386,1121531562246545592),(1387,3129431),(1388,1477234008990973960),(1389,812187196398708364145649549337),(1390,1855538577518534697),(1391,10920801280799883444249),(1392,74357129206533206764601396),(1393,120960574890117),(1394,1121523316177813670),(1395,1535771458297954312),(1396,1121520016703365304),(1397,3121509),(1398,454910296508039204),(1399,9076811512392852299974),(1400,1108009218089869510),(1401,564565040003244952883033219204),(1402,900799093062967305),(1403,1062975421308764229),(1404,120960573808661),(1405,9445746381770938843312),(1406,846777897162416149),(1407,16040648878),(1408,1607825203843858440),(1409,8117414164280978440340),(1410,136904701452472),(1411,14362534021),(1412,3440750),(1413,8301904129062719357064),(1414,1153045214363574432),(1415,905324690909896837),(1416,25502195772),(1417,9076870067985174544455),(1418,9076838540034976899143),(1419,828750302635278469),(1420,117111142907997),(1421,136904701681848),(1422,486428896494166033),(1423,123709354033300),(1424,544991085148373009),(1425,991326),(1426,846777897163235461),(1427,609138438975003871658112262309),(1428,959382182505652377),(1429,59379802570800),(1430,1022420481855627428),(1431,1477288985042165768),(1432,1477220814515478536),(1433,1022418282630906004),(1434,8781690634858913120422),(1435,968391031027835033),(1436,1013430327111630998),(1437,486439342190231569),(1438,12101424440460393652241),(1439,66524816048153),(1440,3375225),(1441,8560329696077853819015),(1442,981897982155816976),(1443,77681785940469776760602760),(1444,25636380763),(1445,8117414159882596286597),(1446,684626311486185496),(1447,954842291477291049),(1448,1026899886588960809),(1449,1153045214430232671),(1450,959382179284066437),(1451,140754200363223),(1452,136904768676024),(1453,1153045214430617760),(1454,25636249649),(1455,1585320401255964704),(1456,3088481),(1457,1531274456948449300),(1458,1008921229187940551),(1459,983009019136208714960434626585),(1460,56494400865974703510676314020347281414),(1461,103366442524835),(1462,1765458338164301830),(1463,10330361346455935025169),(1464,10330559509787811454981),(1465,70126110207819738898301060),(1466,1531276106215890964),(1467,20803928083),(1468,20803952659),(1469,13134568224769045602309),(1470,1261025489527668755),(1471,544961945942654984),(1472,175926222913561),(1473,53332622934048),(1474,20804427798),(1475,74357498236005667501834374),(1476,120960574963893),(1477,25636487265),(1478,8120582182),(1479,8302025743298712903840),(1480,3726571103049885032456),(1481,990909030104211589),(1482,981897982156210240),(1484,99135643833552435346219033),(1485,1396143375027191815),(1486,7674750854956036792453),(1489,1878054926790860850),(1490,1657384042876239951),(1491,1013427027905642644),(1492,175926222856217),(1493,208913988067413),(1494,195719848542276),(1495,1585320400853270560),(1496,1711493216954122300),(1497,1396136777420578825),(1498,17614096554156082120664081284723015724),(1499,120960709206197),(1500,1040453574143393993),(1501,66498963782546636447826053),(1502,170427591024662),(1503,25502244956),(1504,14020966698481915109408),(1506,208913383825467),(1508,950360688592978068),(1510,11953868506667541897220),(1511,1603336998922854436),(1512,869295895300309140),(1513,544953148775776276),(1514,74357719601440902503653577),(1515,990910129817288852),(1516,1044949476249747589),(1517,108312969494662),(1518,13134536695175419764772),(1519,10330505466592283009044),(1520,175926223003680),(1522,10920927381589449711621),(1523,208914457567285),(1524,1826937),(1525,122060220710935),(1526,118203875909655),(1527,8302034753246612496544),(1529,195720251220036),(1530,70126110207823587592184006),(1532,1589788262325731336),(1533,981902380337037398),(1534,2398292924906894262280),(1535,238048629981216),(1536,51681409073184),(1537,1531274456948449348),(1538,20805214233),(1539,9150598492536652169376),(1540,51681408974880),(1541,1950076232515371016),(1542,2951807851951869337608),(1543,1265555480655724552),(1544,27716272150),(1545,29058449433),(1546,1040453574143418569),(1547,1031442526463664276),(1548,8560329699926614810760),(1549,2547809),(1550,6509871129),(1551,7674638256168252850309),(1552,8412674679794329354372),(1554,959382182505652371),(1555,4746640984655217755168260771561623),(1556,1477288984572379144),(1557,70730573144651400432124101),(1558,579424855201015800836289790100),(1559,1153058408234393753),(1560,3088737),(1561,9445746397715132653728),(1562,1108007568553951367),(1563,6789217058628868046981),(1564,7416419879479216906373),(1565,1067469673342738564),(1566,3726683706234910548021),(1568,63778253305456582278062212),(1569,1121531562515046584),(1571,7932928701997742358663),(1572,188022797295701),(1573,1049447026616762533),(1574,6789122479188268449927),(1575,828750302635262087),(1578,68915560935102388437680260),(1579,544988887534764112),(1580,1153058409375654072),(1581,55531511873584),(1582,756688860038086696),(1583,1062977070912282788),(1584,1121526065091354820),(1585,1108003720128938134),(1586,1121527164602982497),(1587,25636356175),(1588,8560329699926614810820),(1589,120960709206212),(1591,1031445275242807497),(1592,1477220814515544081),(1593,1855527031841275912),(1594,1860034480363323414),(1595,107606942218116409841975316),(1596,1540278906820018201),(1597,8449599694788474871961),(1599,6510256201),(1602,544986138151632964),(1603,3088695),(1604,2547833),(1605,8120606742),(1607,210014103674967),(1608,169328817643540),(1609,7268863942938726662278),(1610,55529699713065),(1611,74357498236005669179801735),(1612,828755250907390085),(1613,9187491980684071280793),(1614,9187491980684071280800),(1615,120960574963845),(1617,6510092329),(1619,10330613566177009647636),(1625,8449478083853298245780),(1628,9076766473646993891463),(1630,1031441426750709908),(1631,1153045214564941977),(1632,9187523510829668032647),(1635,120960574455955),(1639,1013431976714698897),(1641,8781695141208057897161),(1642,8117414157133347471493),(1643,10134429749),(1644,8818588612860923199624),(1645,1031441426146295955),(1646,66524815892497),(1649,1040449725718405270),(1652,1040449725517054102),(1653,26297162171447533184950280),(1655,20804984882),(1656,229254751731765),(1657,9445746397715132317841),(1658,2924853),(1659,1108003719927685270),(1661,436900847075991577),(1662,9187325324955051303060),(1664,9187347846801680384148),(1665,20804182041),(1666,1153058408234492057),(1667,29058850869),(1668,140754200355017),(1669,1873523836016951304),(1670,117112082899092),(1671,26297162171447533185081369),(1673,8707908163813708046537),(1674,25636380759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5e13a827d0bd1 0x12325cfc8c90ec9 0x27fc1a1448d89be 0x1fa437f49ff8576) (w 0x18c2674ba181fe 0x1642674bc380be 0xecc5784bc780aa 0x14b44b84bcb8c16)) (q (w 0xd0a5f1c0030a52 0xa7c5f8c7870db6 0x11c40094bf7815a 0x10442a04c2388ee) (w 0x1d0c3b54c3f8a8a 0x192600186488e87 0x27ea005c0030015 0xc32a49fb8006))) (q (q (w 0x29d60018a748cab 0x1aa2329c0030ca5 0xc35546a98006 0x1a9600186a48d57) (w 0x1a82328c0030ca1 0xc11f46a18006 0x21560018854847f 0x2d9a4b8c00312e1)) (q (w 0xc0794b678006 0xac600182b081e7 0xafa08dc0030235 0xc54742bf8006) (w 0xe0018a30951f 0x1cca518c45712e1 0xddc2b54c4581fa 0x40443a437792e2)))) (q (q (q (w 0x1a441004c5181ea 0x164c5ea46918ca6 0x314e32986a897ab 0x205a636c46310f1) (w 0x1e5263ec89703aa 0x2ffe0ce88df17fe 0x32060ef86530d11 0x1d7a641c07f02c5)) (q (w 0x229c00e80130032 0x328632a83f6991b 0x2872196c32d15f5 0x75416a4afb93ea) (w 0x8ec0198234994b 0x4ee09d87c48477 0x602654c1b70ab9 0x15aa655c27104de))) (q (q (w 0x2f1c0ae4b019602 0x1c942834cad826a 0xf0c26745078d46 0xa46404725937e) (w 0x2872640c2d105a6 0x13f44b8891904fa 0x32be193831f0a0a 0x174c31d84330bc9)) (q (w 0x1dc432e876911fe 0x8141df858a9963 0xdd46504cb58c16 0xe3c08484b8996f) (w 0x12e401883e89977 0x75421b4031871e 0x2c4e0fc8b12886f 0x1dac550893114f1))))) (q (q (q (q (w 0x6fc2bc4a798eea 0x16dc2d983ff0aee 0x29a45898ade837f 0x344a589c5b70b6a) (w 0x330e2db85b30b26 0x1b7a662c5110aad 0x128c5e6827d0ca2 0x15cc2f585e7004e)) (q (w 0x197451d821f0eca 0x1a7c55088c9140e 0xc7c3ba876b0ee2 0x16f43cd8617064e) (w 0x37c4b64cc983aa 0x287408a821102b6 0x332e03282bb05de 0x16dc2da822b164d))) (q (q (w 0x161c0318584964f 0x2f6c5938c4b199b 0x17ec30182c7096a 0x16d412382e905c6) (w 0x16d46664cd18b6e 0x2c845a24cdf8b6e 0x10141ff82910566 0x1bac1d44b218812)) (q (w 0x2c9461b43a98e02 0x18445678774986f 0x338630a88ba959f 0x57a672c1d513f1) (w 0x33c0b24ce781ea 0x73457b4ced82c6 0x296410f83d719f3 0x18543ba87730d3e)))) (q (q (q (w 0x53a67fc5b70b66 0x3ac0a64d118326 0x345e293853e9a27 0x33b40b181350d9d) (w 0x1c26384846a9a33 0xa72621c6091885 0xa763048aa5091e 0x25c268dc4f70c69)) (q (w 0x40c1724d1d8b8a 0x5940848d189a3f 0x348e2fd88d09a43 0x2c2a608cc110d29) (w 0x244c3b44d258212 0x37c3f249138c22 0x34a626d89709a4f 0xce2695c8ff0c79))) (q (q (w 0x294c3144d2d8216 0x34c668488b49a5f 0x13dc06f8ac91121 0x281c3b28a990ae6) (w 0x87c34b898f1192 0xbe441c81d50b7a 0x279c58947658522 0x17ac3ac87530d3e)) (q (w 0x190c64682ad0ea7 0xa443b285bd0c4a 0x27e43038251100a 0x10141ff84090b22) (w 0x22d42cc882100f2 0x190c69747659106 0x161c66f8209114e 0x181c2db85b50eca)))))) (q (q (q (q (q (w 0x190c6984765916a 0x1d942cb8209114e 0x1d9645a85b70b6a 0x334c564c9031139) (w 0x22ec2da88b50b6e 0x10142048a570eca 0x49c4b54b1387fe 0x182c44e851f1a5f)) (q (w 0x16d42c4858503f2 0xacc3d94d318b6e 0x29a41ea882100ea 0x34cc1d08d309a67) (w 0xab43b4877314b2 0x9444028c8d0c1e 0x22d4204840507fe 0x34c63b288bb1106))) (q (q (w 0x7e430a8c130ee9 0x22ec2da88b50b12 0x10142048a570eca 0x49c2634c1387fe) (w 0x7e450283bf113a 0x20842ad8adf0a32 0x119c3d982b30372 0x234c52c8d3308aa)) (q (w 0x1dd43b487730d3e 0x16dc20282910c2a 0x22ec44185b5116a 0x304c1d08d310eca) (w 0x10142048a571626 0x7e45564b1387fe 0x94440282ac9827 0x87c67c83d2855b)))) (q (q (q (w 0x208467cc5a900f2 0xa4423387b30566 0x1dd434f85b70b66 0x1dcc52c88831a66) (w 0x1d9445d8b130c2a 0xffc202840914ae 0x34c627b86309627 0xe8458983b31591)) (q (w 0x102452b87651176 0x2c4e45a83ff080a 0x16d43058c130b1d 0x1dd43638ac90b6e) (w 0x1d9445d88b50c2a 0x33fe03c8cfe9593 0x102452b8b131591 0x220a564c3ff080a))) (q (q (w 0x20842db85b319f2 0x13f428087089627 0x18c4384c86d0b56 0x17ac3eb843511c2) (w 0x10244fc85bd0bce 0x1dc432e840507fe 0x22423ebc6170ed6 0x20e417487d70222)) (q (w 0x27e41e381cd03aa 0x33e620283ff0812 0xedc17085fb0b1d 0x3fc08986cf03ea) (w 0x33442db85b5048e 0x332441c4d358b26 0x20842d582911a6a 0x10242c989f9078e))))) (q (q (q (q (w 0x224269ac40507fe 0x2b3c0fc8d350fae 0xa441e3859319f2 0x22ec45a8355069e) (w 0x10142048a570eca 0xadc059882107fe 0x2ce564824d048e 0x20e23ebc11f0299)) (q (w 0x182c170889d016e 0x2c4c1d0858f0bf6 0x1e40fc821f039a 0x2084059888315be) (w 0xd3c2db85b50522 0x1dd434f86c706aa 0x22d430b877314b2 0x295c3b288bb1592))) (q (q (w 0x2ce1ff84050812 0x16544418b2113f1 0x1d9445d80b30b36 0xffc202840914ae) (w 0x49c55d40b3916a 0x182c170889d1072 0x16140fc82210bf6 0x119c69983a10b12)) (q (w 0x16dc2da82b3168a 0x1b1c0598355069e 0x185c3b98a590eea 0x1d9445d88b51592) (w 0xffc202840914ae 0x15e467288389577 0x7e40e688ed05c2 0x208403c821d043e)))) (q (q (q (w 0x185c3ba869f1576 0x16dc2d985b50522 0x22ec5648355069e 0x10142048a570eca) (w 0xd3e05988b507fe 0x28aa476c5bd0bcd 0x232c44e4abb99be 0x2cc1a7888319a6)) (q (w 0x2d0445a85b50b6e 0xffc52b87651176 0x3232059c409080a 0x15da1a7c9830412) (w 0x32323b2c5b70b66 0x37c0b281b70a02 0x1d941b984a9094a 0x330c4488301012a))) (q (q (w 0x101420488b50166 0xd41ce4ac987fe 0x41425c8165159f 0x239427b85011122) (w 0xffc20489f90b7a 0xab428f8b21880a 0xadc0d98315191a 0xd3c2c885990b2e)) (q (w 0x184c45d8607060a 0xffc12685b5048e 0x22d42db8409080a 0x149c5904b418166) (w 0x6cc18a8c8d055a 0x16442cc8597056e 0x16d41238305069e 0x182c05985b7049a))))))) (q (q (q (q (q (q (w 0xffc202840917f6 0x2f544414315916a 0x2d0418a8ce099bf 0x7542bc88ae9683) (w 0x16dc2d9821f039a 0x15e4511857699cb 0x16dc2d982471447 0x2274241889099f3)) (q (w 0x16d46698cc31592 0x1dac49888b50b6e 0x8842bc4ac99682 0x119c1e683a10b12) (w 0x1d941b98ac91106 0x22d42db85b30b6a 0x2d145a0877314b2 0xffc20484050566))) (q (q (w 0x1dd43638a3c8443 0x8e2564cb410ecb 0x281402c800d03ee 0x16d41238ac90b12) (w 0xc0445a85b7080a 0x88616682210166 0x334c564cad71139 0x23fc11085b50b6e)) (q (w 0x88645a8b410ed2 0x16f42f583cb1489 0x339467c89f91992 0xd3c45d82211042) (w 0x10141ff85b50522 0x22d42db85ab0812 0x23243ba869f0166 0x2d043b8865d0ed6)))) (q (q (q (w 0xf1c6644221859a 0x20842d585670b52 0x122c382434f9176 0x1aac35483d10ca6) (w 0x1c41688327063e 0x1dd4550876b0422 0x332606482ee8797 0xb3c6648a8f0c7d)) (q (w 0xaec47f886d0b56 0x122c1e787049993 0xb4c18f88eb0d4a 0x87c0e781d31992) (w 0x164c441843f0796 0x7ec0fe834f115e 0x1da445a886d0b56 0x1dd4550869f0d8e))) (q (q (w 0xaec410876b11c2 0xaec3ba86c705da 0x229c5f4855a869f 0xf2e1ea869d08aa) (w 0x194c1e780cd0e09 0xc9c18f86a90d4a 0x844038896d05a2 0x3740fd81fd0796)) (q (w 0xecc44185a90ace 0x2fec305858f0742 0xffc2da8291069e 0x16dc2d58409080a) (w 0x2a843b588b510da 0x20843b98a590eea 0xd4c18288bb0576 0x8845a080b306aa))))) (q (q (q (q (w 0xadc0d98cca819b 0x2cc12682471042 0x2d043ba86c71542 0x33bc0b1434f819a) (w 0x1dd405982bb0d8e 0xdd41e943539682 0x137c24683ab0e02 0x18fc2e98705097e)) (q (w 0xe0c377863d05de 0x29d432986550016 0x1ec04286ce8017 0x220c00580c706a6) (w 0x7540e988af0b26 0x3740fe834f043e 0x22d443685ab0522 0x1da447f86c70ed6))) (q (q (w 0xaec066877314b2 0x88441082b70366 0x91c5a087750d3e 0x2d043b280b3049a) (w 0x31e09584c28017 0x2d142cd88291105 0x1dc432e82910566 0x2c2ca89f91682)) (q (w 0x10141ff84090442 0x41c367400b916a 0x23545a040cd81ee 0xccc61b40dd913a) (w 0x20140db8a8b06da 0x2c41c82f701ba 0x3dc0ad41078166 0xadc1b681b30266)))) (q (q (q (w 0x6fc2be859503e2 0x1941b98379115e 0x229c15683d5079a 0x2014123849b020e) (w 0xe842db85b3049a 0x2cc005883905ee 0x220c5a0877314b2 0x41e45a80dd0766)) (q (w 0x334427b83191315 0x41c448869b0146 0xc5441c88bb05ee 0x37425d80b30016) (w 0xefc06e4107916a 0x28aa06ec8b5020e 0x40c41c410780be 0xba20dfc0b30016))) (q (q (w 0x7340df815b069a 0x17c02b88210432 0x16140fc82271456 0xbdc34f8d230b1e) (w 0x2c5a088390eea 0xa442db824d0b6a 0x2e06e88b50166 0x2b22059cabb0b0d)) (q (w 0x2ae426340dd8c16 0x3d41b641bf8a3e 0x8860d3815d0202 0x2dda156c19512b5) (w 0x14442ac42b78256 0x93412382b4862b 0x166467042478016 0xd3e4948768869b)))))) (q (q (q (q (q (w 0xd3c1a3818505e5 0x2c427829103f2 0xd4e3ba86c70db6 0x1b1c0938b8518f1) (w 0xf2e3b488d30eea 0x16d41a980dd0b0d 0x184c3b488ff0b6e 0xefc1e5889c81bb)) (q (w 0x3ec081836d0fa6 0xba41d08805117e 0x2c9c2c783231072 0x8bc11385b70b6a) (w 0x1dd436d83430632 0xa4412380dd069a 0x20e2113c00b109e 0x8ac2fd82e10646))) (q (q (w 0x1b6c1a18319044e 0x374117834d0eea 0x2c42782470522 0x161c11286268017) (w 0x2c45d86070b32 0x2e12385b70b6a 0x22d206ecb231175 0xa40ee400b8016)) (q (w 0x974130856c844b 0x8ae49f8342844f 0x91e16881d5115d 0xb821a6c4fd0c61) (w 0x322417943538bf6 0x102603c821e8797 0x15e225fc0631971 0x2ca26fc5b70b66)))) (q (q (q (w 0x2d5c44e40b38c0e 0x9342da80b28b53 0xc0c059c8b50b6e 0x16a44d680b68d37) (w 0xc8c18387d30346 0x1a6c42782fd1072 0x188428888e68ecb 0x233c169889101be)) (q (w 0xbf441c83230576 0x1a6c4278765114e 0x16a234dc3070fa6 0x1a6c35888d7016e) (w 0xc1c17e87d31072 0x22d22d4c6290166 0x16d432188a70412 0x190234dc5a90b6e))) (q (q (w 0x49c55c88f50f4a 0xc8c5ff47658a3e 0x235630388b49053 0x16dc2da8a3d0b0d) (w 0x2c443c386c7116a 0x189a473c8390646 0xbf4059493f91aa 0x213c47380b3927e)) (q (w 0x16a449f861b0d36 0x88c2c388b48d37 0x22bc26f80b319f2 0x16a449f861b0d36) (w 0xf5a059c5b70b6a 0x10fc4f3811b06fa 0x16ac3bd878111a6 0x6a459044df90da))))) (q (q (q (q (w 0x220c23185670a3e 0x1b3c03d8d188b53 0x6ce0d98a8b1512 0x13dc28080a31121) (w 0x6cc3d982a51656 0x348456784b48367 0x224424781a9020a 0x22740d98839086e)) (q (w 0x16f42b383ff0b52 0x34020d9c88308c6 0x2a5a230c11108c2 0x25c421f83a30de2) (w 0x118441c8327063e 0x224426f8b110632 0x13dc28084fb0a06 0x16ac28f833111ca))) (q (q (w 0x1e423185bd10da 0x13341d08a9688c3 0x239450385190de6 0x12c226fc4630b7a) (w 0x137c27b8c9f073a 0x20e421b8891091e 0x1f4c230889d0096 0x165c41088830366)) (q (w 0x159c05983ff0b32 0x2b5445341b3916a 0x22d20d9c8d50366 0x16a645784df8b22) (w 0x28ca0d9c0b30366 0x166445a461b88c6 0x235605988210d37 0x1d4a473c10502bd)))) (q (q (q (w 0x8342b385a50b7a 0x16fc4b847539106 0x290c329493f8b82 0x193c3548b7917ca) (w 0x1b542ea88d70d32 0xc941a389a50da2 0x21b42d58349063a 0x23540d9884f0546)) (q (w 0x26b605984df115e 0x18fc47988f50f49 0x26b2519c12711e7 0x26b60d9884f032a) (w 0x28f63188a7114dd 0x13dc41c810313ad 0x18c40c883190646 0x1b6c47083470686))) (q (q (w 0x29c631f87950f1a 0x1f4c2de82a30a5e 0x235410688af135a 0x17aa55dc1b3109e) (w 0xc9432e897108be 0xd1c1a486d7063a 0xd262de886d0b56 0x40c5448cad0d9d)) (q (w 0x6440cc8a8b0f66 0x17542e9852b0692 0x220c53889a50a32 0x1f4c15180b30b2e) (w 0x325441c85bd135a 0x213c46a820d115e 0x2aec44e88b50366 0xd2618c83428367)))))))) (q (q (q (q (q (q (q (w 0x6ce05984df0365 0x281c06f83731631 0x7542de82d5148a 0x91a26fc8c9131e) (w 0x1b4c4c788b50b22 0x7f421d83aa848f 0x1d4448a83d50bca 0x137c37686970de6)) (q (w 0xc9c44882930d52 0x16f43a98461063e 0x1e4231879b086e 0x16ac45a85971106) (w 0x20843e980b30c3a 0xbe441c82bb0606 0xcec1ae44378366 0x229c3cd83190362))) (q (q (w 0x2c128824d086e 0xc0c41080b30c3e 0x16a40d982f91072 0x1a6c059435d8166) (w 0x11865f88b10886f 0x1a645bc8be514e9 0x1b4436a81fd11ae 0x1a940ca834717fa)) (q (w 0x1754230831d064a 0x22bc4418079134a 0x21b42d585910b2e 0x208415187d30166) (w 0xd761ae884f086e 0x22d221bc05d0785 0x91c1a1435d86ba 0x20e419182bb0546)))) (q (q (q (w 0xc1c17f884f1042 0x2cc0d9835d060a 0x6ce1bc84a88167 0x37c123c5110971) (w 0x137e15e82d086bb 0xde42d4c4fd1805 0x74414c821e8c3b 0x1bb6071814c8d37)) (q (w 0x1d4e0eb83810add 0x2356294852d0e01 0xd1c4d6c1950fa5 0x22ec30b87750db6) (w 0x29c641082a30166 0x37255dc5dd1231 0x115448580dd8166 0x6443b8865d0bd6))) (q (q (w 0x23842de863109ee 0x22ec45386170ed6 0x11e42aa490b8166 0x2e64567c8831593) (w 0x229c43685ab0a0e 0x2c663d984f70322 0x2f3c514820f1435 0x23243638b19082a)) (q (w 0xa94658877314b2 0x16f431884db0a32 0x185c3ba876b11c2 0x286e05988bb0fa6) (w 0x286c58cc5e11231 0x22ec410890b01ba 0x33fc441490b8166 0x2cc45d8cc31437))))) (q (q (q (q (w 0x1e403987089643 0x13f44b8825d043e 0x1c26208886d0b56 0x7344a98147043d) (w 0x15dc2bc889d06e6 0x16cc2da859319a6 0x254e05988bb0b6e 0x185c3ba869f1436)) (q (w 0x2c8444880b31176 0x2aec3194a1b8fa6 0x22ec30b876b11c2 0x1e40a64b278166) (w 0x127c4a981851106 0x1ab418783830e0a 0x177431884db0e12 0x1f7c59389190baa))) (q (q (w 0x1a7c33c886d0b56 0x22d450d843311c2 0x185c3ba876b115e 0x1c263e980b31176) (w 0x19541c182c30eb5 0x12f401486ad07ee 0x182c44e8a6b0a52 0x2c4c1d080510b1e)) (q (w 0x7e410f81cd0af2 0x220c56f807908be 0x10cc38488911986 0x16d445a80dd1436) (w 0x21b42db85b30b56 0x296434f86790ed2 0x22ec30b87750ee6 0x22bc3e988210166)))) (q (q (q (w 0x177c48c44bd9216 0x1dac47086330e13 0x254e05988bb0c2e 0x25c450dc30f10d1) (w 0x24642ef863109b6 0x1b1c43685ab12a6 0x1dd4149829b01ba 0x1f4c30b876b11c2)) (q (w 0x337a4a9c0b31176 0x10e444e8a690c16 0x18c2589c5b50a5a 0x2d062e18b278a0a) (w 0x238406e8b1312a6 0x185c3b5877314b2 0x22bc3e980b31176 0x144425b4953916a))) (q (q (w 0x182c44e8a6b01be 0x86c0fc858f0bf2 0xe841b9857d039a 0x220c03c8a6907ae) (w 0x22d44a988911986 0x19e42db85b30b6a 0x1dd43b98a590d3e 0x2cc45d88a70c2e)) (q (w 0x12f448588af0fa6 0x22ec25e8b191042 0x2d9c38044bd8166 0x21b42d5852b0b6b) (w 0x1f4c30b87750cf2 0x220e06e80b31176 0x242e21985d30bd1 0x3744858b411105)))))) (q (q (q (q (q (w 0x1dac3b8865d11c2 0x220e05988bb0c2e 0x16f42ee8b21115d 0x25c24a9c8b50fa6) (w 0x254c48c4a698a56 0x208425e88831122 0x141a4a9c0b31176 0x18c42f584db0822)) (q (w 0x220c06e890b12a6 0x1974470886d0b56 0x22ec30b876b0ee2 0x220e25e88210166) (w 0x254e05987091175 0x18c426d85050b69 0x16ac06e89531962 0x1dac470867910da))) (q (q (w 0x2cc45d86170eea 0x1c2444149538fa6 0xf5a384c0b31176 0x16ac2834b1380f2) (w 0x2c4c5674b1990da 0x136c58c84150822 0x18c469880dd0a32 0x6e44a987091962)) (q (w 0x12f444182a50f66 0x238452c8a71109e 0x208430b876b0ee6 0x229c05988bb0fa6) (w 0x1c260fe8a74897b 0x2d7c2da47b38d4a 0x220e29380dc8b6b 0x136c31844bd897a)))) (q (q (q (w 0x29c618f863292a7 0x17543524acf92e2 0xd0a590c2b11633 0x1841e04b4592b2) (w 0xbbc15c860496bf 0x16e42478a67022a 0x78c2be45b98b6e 0xa7c1a141e3915e)) (q (w 0x3725ffc325170b 0xac41774c378a5e 0x16f41b981e29913 0x93426d89531806) (w 0x12f42db85b304a2 0x1a8434641e381ba 0x32e661b889c9807 0xcee199833b06b1))) (q (q (w 0xbd40058251049a 0x182c45a4359897a 0xd62661c8910b72 0x26b64d6884f0322) (w 0xa5c2ef8b2712e1 0x21b42d581e312b6 0x78e05988bb015a 0x182c0f185b91121)) (q (w 0x2f8431e85d3116a 0xd620f1c0dd0a32 0x78c42788a70362 0x1b1c49888e111fe) (w 0x1dd43b587690db6 0x32e405988bb0c22 0x300c10041e3935a 0xbbc02685d506b3))))) (q (q (q (q (w 0xc9c18f8a1d0c7a 0x8343e985ab119e 0x1dd455086c7097a 0x22ec308876911fe) (w 0x146466182bb0166 0x78c41c8cb901ba 0x22ec30887750d8e 0x8820f1c8830166)) (q (w 0xecc1df847d010a 0x191445a855b137e 0x2cc20283ff100a 0x78c31f8519099e) (w 0x1da447f8c37113a 0x88605988bb0c22 0x29d4352832517ed 0xb0443685ab03fa))) (q (q (w 0xbcc13e82ef0586 0x4cc3678021022a 0x6f225ec1e3026a 0x1b3c25e882105f6) (w 0x88409a8133019a 0x213c31e87750d8e 0x22ec308876911fe 0x78c61b889d0166)) (q (w 0x1b3a066c1e30356 0x78c0b18b17178e 0x6dc17b833a837b 0x2c128824d019a) (w 0xd40b2400b83c6 0x18446838774819b 0x13400185068443 0x18f421e84db0dfa)))) (q (q (q (w 0x287431f87e505de 0x18cc31a84190576 0x1b1c47088ff0646 0x18443ba876b0ed2) (w 0x20e443685ab109e 0x2cc45d88a70016 0x94608789ea849b 0x1943548a25043d)) (q (w 0x394076815d0ca6 0x21b42d580df059e 0x23fc3ba869f03c6 0x2cc45d86110ed2) (w 0x2c3e188388677 0x11f40428724897b 0x1554656815d07be 0x18d43f284f701be))) (q (q (w 0x22ec20283ff100a 0x78c26781b70166 0x5740fe87fa87bf 0x78c06f82cf0676) (w 0x22ec30887750d3e 0x26fc45a433b8166 0x33bc0f188050202 0xf742bf43ff8576)) (q (w 0xd42be43e187c2 0x75445783e10e4a 0x16cc2028805039a 0x299a1f0c4cf0b6e) (w 0x22d444884058c16 0x5741f0896d0676 0x78c55083ff195a 0x1dd436382bb19de))))))) (q (q (q (q (q (q (w 0x22ec00588390c22 0x3d40de433b8166 0xcec410830102be 0x33bc1ef8327063e) (w 0xaec25e889d1392 0x1da436388e111fe 0x6dc30887750ed6 0x78c0058839049a)) (q (w 0x2e05988bb114e 0x29d2059c4f70c35 0x6741a241bd8262 0x78e30b87750db6) (w 0xb42126c10902c1 0x2a841a18a1d041e 0x33ba19dc6db0d8e 0x6a447343df8576))) (q (q (w 0x374293800a87c3 0x3761bc892e8017 0x8da1ffc1a50319 0x3b453a44bd83ee) (w 0x19c092814c8b57 0x10e421d863a824b 0x16ce28981808873 0x2e522dbc5cb0c65)) (q (w 0x87a2dcc50b0a26 0x19c0a646cf80e6 0x1bf6151821c80cf 0x78610d81e10439) (w 0x1aa22dbc3250b6d 0xccc4eb47d38582 0x18ca3fdc2f70206 0x6a43fd4805863a)))) (q (q (q (w 0x8c014821e8ff7 0x16c62d8875a9043 0x20e6218843b0bc9 0x75415d81cf11d5) (w 0x21b63568382909f 0x1a921c1c3830eb5 0x1c02441c29b0526 0x137a448c50509fa)) (q (w 0xbdc17444df863e 0x229e01b894e913b 0xe9e1d3806b07a5 0x94a457c02307ad) (w 0x2c50642538016 0xcbe005832e916b 0x98a45dc00b1401 0x2c00942638016))) (q (q (w 0x6600580188027 0x30b200ec00b0039 0x2c61548e78016 0x24be0058c2691d7) (w 0x13124a7c00b13a1 0x2c2fe44c58016 0x26b60058a7e8bfb 0xcb24e8c00b1845)) (q (w 0xb043ad400b8016 0x27ae0098760865b 0x211a500c2a30bd5 0x28363e588310ff6) (w 0xf9a365c6510d95 0x142c52b4a7f8b36 0x27ae00c89ea97ef 0x4540af4c03803a))))) (q (q (q (q (w 0x4c00e87329847 0x30ae35583d0984f 0xb4464082570685 0xc6c19086a8985b) (w 0x11ae23585ea986f 0x15ca65cc31d1021 0x4043af4cc38b7a 0x107c1f54cc981ea)) (q (w 0x3ec086875c9997 0xc840ec82d099a3 0x309e00c8c2699bf 0x330a670c29712b5) (w 0x33c3b04ce58946 0x32de1bd8cb699f3 0x33fe07180e90ca9 0xf5a683c5d50c79))) (q (q (w 0x17542f34d198822 0x3940768c529a43 0x34ce12e81de9a47 0x162a69ac4110799) (w 0x161a003c599000e 0x166441a4d3795fe 0xde403a8b909a73 0x31662cc8c589723)) (q (w 0x285631d8a151069 0x1dfa486c90d1621 0x2ae44604d3b8a16 0x34fe0938d3d8a3e) (w 0x10fe21f83a318e5 0x173a264c3a10991 0x31ce2bd8579084a 0x15ca29cc5390aa5)))) (q (q (q (w 0x17442c345538b82 0x34826a1c63d1a83 0x1afc1774d45944a 0x9ee303827a9a8f) (w 0x15ec2bc803d1875 0x17dc2fd82e5007b 0x3526494877a9877 0xe2c0b84d4b948e)) (q (w 0x170c68e4d4d8af2 0x142c289801c9a3b 0x2b0e38b8ac29a9f 0x33b43b04d51894a) (w 0x18f26a9c1ab161e 0xa5c1a34d5584fa 0x303e607814e9aaf 0x34ea6acc39b1175))) (q (q (w 0x353c4f54d3b8a26 0x59c0c549eb8a16 0x62e14b8d2082cf 0xf12690c0690299) (w 0x356e1f683f10886 0x2f9a6aec5d10b11 0x11cc3bf4d5f8bbe 0x1b6c5508c2c9ac3)) (q (w 0x358e1e8870c985b 0x17dc2bd4d658006 0x35a637987129acf 0x82a6b5c8d7016d) (w 0x99c2e7420b8502 0x35b661687948503 0x35be28284fd12e1 0x35426b8c59f0c4d)))))) (q (q (q (q (q (w 0x177454f4d5186f2 0x14fc2808483191e 0x1c3c49888ff0e56 0x147c2808483094e) (w 0x6842348546953f 0x35d62808d509ae7 0x1a0fbc23b03ed 0xe846ae40078c0e)) (q (w 0x357615383468477 0x197c1a14d77834a 0x35e618c81808cbf 0x17aa6bdcaff18c9) (w 0x26a41044d7d867e 0x213e0e9884e9aff 0x2dba6c0c0771661 0xd8c65b4b6f8342))) (q (q (w 0x32de2e8820886c7 0x15ea6c1c59d0c41 0x162a6c2c39103e2 0x2544cc4d8780be) (w 0x3626395853e9333 0x1cea6c5cd370b15 0x363600e80130032 0x34ce54c8d33119d)) (q (w 0x8ea69ec12f1a79 0xa1415a423b83f2 0x30da05ec0c5017a 0xcc2bd4c378ca6) (w 0x6ac5a94d8f806a 0x73e0e782d09b23 0x2b7a553c101154d 0x8ac1694d938d3e)))) (q (q (q (w 0x4144ed422b8576 0x2f563058bd493b7 0x34b21b3c36713f5 0xd941d449fb85f6) (w 0x34762d68d1c8753 0x10fa49fc5ad127d 0xd9c1c2443f88b2 0x2da62d68b68870b)) (q (w 0x2d4a535c07914d5 0x24c40d94b538322 0x364e6c986fa9a5b 0x36560cf807502a1) (w 0x1f525afc44b16bd 0x2041f74d97832a 0x11cc23680129b33 0x36760e982d49b37))) (q (q (w 0x367e1db820715c9 0x30a25cfc98f173d 0x22f40a54c298742 0x65c29081210a8a) (w 0x368e01d84b89b43 0x6026d2c399157e 0x274a6d3c09d021e 0x12f26d4c5630b26)) (q (w 0x2afa25ec9e90482 0x1c026d5c56303d6 0x130c42a84891426 0x36b620d839c9427) (w 0x18ea6d7c2bd05a5 0x8ee466896b0476 0x2b924b5c0fd0ec1 0x23fc11d4d379a6e))))) (q (q (q (q (w 0x8ee28f812711a6 0xdaa62cc30318b1 0xe4c2058019003a 0xdbc25b4db18732) (w 0x6400988eb003a 0x68c4084db38816 0x36de0fe80f29b6b 0x124c248840b06d9)) (q (w 0xebc1db838f0712 0x165c1f783f10966 0xa0c0e3836e9b73 0xf742ff84930b16) (w 0x36e425984b9006a 0x726dcc6070b2e 0x30c443849a7934e 0x199c07848718c1e))) (q (q (w 0x2c62333c0050c92 0x117c2f585e90b8e 0x1f322e3c7011106 0x2c660e681d51b52) (w 0x2872063c48b018d 0x11442aa4c3183f6 0xe644e88db30512 0x124425c83950072)) (q (w 0xa9c3ce4db38966 0x36043d04dbb8546 0x36f623e85549b03 0x36fe20d84470031) (w 0xe0a5cdc1311735 0x2be416b43838ca6 0xc1c13d42d78eee 0x2bde2dd8af68eef)))) (q (q (q (w 0x370618282ff1049 0xf52314c91d0c51 0xbfc314491d93be 0x277e1b98a448c53) (w 0x370e0eb837d0add 0x32826e2c2c118a5 0x1ffc10f4dc78912 0x102c1b74dc98546)) (q (w 0xa940398d0a9b97 0x373606f814c9a17 0x27ba6e7c12f11e5 0x2dac3ee49ef80ee) (w 0x373e2978dce9ba3 0xf6e51083db0301 0x2b621aac3550185 0x25c26e9c07106fa))) (q (q (w 0x164c1f84dd58536 0x376608284b89baf 0x15f42bf85630b4d 0x87c1b985bb039a) (w 0xa9403b8b3d0bd6 0xe8c509457f878e 0x2542d083f08b4f 0x4ac0de4a13871a)) (q (w 0x1cde2378736837b 0x15ca59ec5a113a5 0xdba6edc025004e 0x1641f34ddd8026) (w 0x6bc5644ddf87e2 0x1b3e15286ce9593 0x15f22d3c5a7098d 0x1aba6f0c1f10732))))))))) (q (q (q (q (q (q (q (q (w 0x49c0df46af8ca2 0x28042b4821e837f 0x1c4423182a315b2 0x1b426f1c65d0dee) (w 0xc6c16848cb9196 0x1a4434681db0d42 0xbbc0988cdf0402 0x1b1c5508a1d056e)) (q (w 0xde44bf46a18576 0xecc2cd858a92ff 0x26f42f8899099bf 0x9324c8c1d506f2) (w 0x123c266424d8116 0x379e1bc8bf29bcb 0xc8c3c386db0ac9 0x6c464e4de997ce))) (q (q (w 0x37ae2cb8584993b 0x37b61608d1d0c65 0x199a3d9c1fb0f65 0x199e0028a751122) (w 0x23fc3c38d5f0c79 0xb4c11586b11542 0x13434842d38576 0x1ecc15882f09bdf)) (q (w 0x37c615d80e101ce 0xac43a3837d1985 0x37c4652814d0d6e 0x1e6c193831f0d4a) (w 0xaec0ea80791862 0x161c51685848d6f 0x31262978c48945b 0x31de5418c771065)))) (q (q (q (w 0x37c60e481cb0c09 0x37ce0ca81930f41 0x1fd26fac9070e79 0xeb42664df79206) (w 0x245413a821e9bf3 0x37e213ac1d500f2 0x1ffc4094df98a6a 0x14d46194dfb9556)) (q (w 0x1ce0398d109867 0x267e5fd8907133d 0x182c26685ff0b1d 0x37f62ff84cc9a23) (w 0x3442679c53519e5 0x3409b4dff8ba2 0x134c27585369c03 0x148c63344eb899e))) (q (q (w 0x54401384ac9c07 0x24c439a867901d2 0x16f46404e058e56 0x8c0a54c818b8a) (w 0xc745f1414b829e 0x2f143524e07864a 0xd411b4bc19782 0x1612704c1eb0af6)) (q (w 0x382e30385630b22 0x20aa706cdc11075 0x12c2048c79f0122 0x3634707cdb10a1e) (w 0x73e19381ce9c23 0x864208825d12e1 0xa8c36542198bd6 0x2ef210cc2190536))))) (q (q (q (q (w 0x10464ad8613190e 0x53c160804718a5 0x104417782f30296 0x1dd43638b790cf2) (w 0xdbc26644118c26 0xc641734bbd86da 0x15fe233857e990f 0x87a709c5910af5)) (q (w 0xd0615080770682 0x37a270ac3230685 0xd45014e178b7a 0x386602588169407) (w 0x26464c885ed0365 0xecc0e381cb0b15 0x20ba70dc7f50c16 0x16441ce4e1d9206))) (q (q (w 0x6043b084270506 0x41466a84b902ba 0x17fc2fc83190a22 0x142c2054e1f8926) (w 0x72c0e38b348817 0x7140e48d1e966b 0x1ff42c88c729a3f 0x72c0e28243192a)) (q (w 0x71c6c5880098e7 0x388630482490396 0x13406480290d21 0x31ce63987328d23) (w 0x4400d88010b32 0xbfc68f4e23802e 0x388471187dd1a3f 0x5c008801b0e7e)))) (q (q (q (w 0x71c6bd8ae49c43 0x16644cc4d7b8492 0x71c00b8007060e 0x164469b49998396) (w 0x20044cc8c729a6f 0x20247108d1f0ec2 0x4400d873f0f72 0x144c2054999802e)) (q (w 0x31ce6d8839c8817 0x34d268fc5110961 0x10642834d35882a 0x6ac2058c069c43) (w 0x2c8c46f85190ff2 0x184c3b488ff0c1a 0x37dc4008b350772 0x34ae6958768980f))) (q (q (w 0x301c711c5d11231 0x2cd61d98b34980f 0x1daa712c2a308c1 0xe72713c60f1422) (w 0x346c2594e299a1a 0x2fba68dcc9101be 0x301c4cc4bef8a26 0x3942d549998f72)) (q (w 0x301e24384a68b57 0xc141f04e2b81ca 0x38be27b8a469c5b 0x59255ac5191569) (w 0xc8c6e84e3181be 0x7145634e338632 0x2b1e2bc85cf0396 0xa8c54b83f5068d)))))) (q (q (q (q (q (w 0x7143b343f58346 0x2e944b847678396 0x1f9c65c85030c5e 0x136c0d188111006) (w 0xa5c14f87710cba 0x185c3ba86db14da 0x247c438833d1332 0xcf44cc81a308c6)) (q (w 0xe841fa873290e3 0x6c2c3858f0b32 0x72c0e380170022 0x181c4d4833d1332) (w 0x151439488ff0eae 0x5c008801b0a4e 0xcf44cc81a308c6 0x163a1fac8711012))) (q (q (w 0x71c303866b8cd6 0x21d2438c4630396 0x16fc43889a98c1e 0x1d443b587011002) (w 0x232424483a10746 0x169c26184c710aa 0x1f9c00b80110036 0x11344ea45a79006)) (q (w 0xe841e084430d3a 0xa441528871003e 0x1c39985bd0bd6 0x71c00b80110036) (w 0x12ec23183c70396 0x2024390865d0dee 0x1d5c46987690c22 0x4400d85450322)))) (q (q (q (w 0x234c3948463002e 0x23243a88870800f 0x16f4514856b1012 0x17b41d0837d1002) (w 0x1c26184c70b4e 0x6c6bd8756800f 0x1c3fe80170022 0x7141218ac6800f)) (q (w 0x2c8c43a45a78396 0x5c00d8011000e 0x16fe4818874800f 0x1a76280897f1b11) (w 0x35ec39c8e2d0fe2 0x118c00b80110036 0x49c40087b9022a 0x16fc1fa87e1000e))) (q (q (w 0x1e00b80110036 0x14fc27b89db0965 0x118c30787731272 0x1c3a6873d091e) (w 0x215600b801b0022 0x1b1c56c814505dd 0x185c3b98a590eea 0x278c10781de828b)) (q (w 0x1b9c13c86510d16 0xe1c2f585e50dbe 0xdcc20a802d0ece 0x32444b6825d028a) (w 0x1b1c2b384631006 0x1dc432e87751542 0x2f5a0a2c2bb0c2e 0x51e06f8147165e))))) (q (q (q (q (w 0x5143ee8333118d 0x24e429f84f7028e 0x185c48f877314b2 0x72439e88550eba) (w 0xfd43f08463038a 0x6c00880070e9a 0x140429f4145802e 0x51430a87731272)) (q (w 0x25fc3b5414588c6 0x6c0a287390c22 0xaa2107c0170022 0x17ac2f282790d5e) (w 0x25b40ec85bd063e 0x76640187f71922 0x7643ee83331441 0x21543ae81a1028e))) (q (q (w 0x13dc107873d091e 0x296449c865d0a7e 0x1dcc3b881911542 0x1ce4308891f0eea) (w 0x1f8423183c7028a 0x44003874d07ea 0x1d5a0a2c0170036 0x4400d85a70b22)) (q (w 0x51e0a28809002e 0x1fc40d0c4630d39 0x4400d81470e72 0xff431641d9802e) (w 0xf1c12784b1073a 0x18242478df10022 0x93e4708a46841f 0x13dc29f82798e56)))) (q (q (q (w 0x202423181d9041e 0x1ce4003874d028a 0x5c008801b028e 0x3ac4c840078a4e) (w 0x51e2e18630828b 0x20042cb86071b15 0x76612481cb038e 0x183c3b488ff1715)) (q (w 0x1d344008b350ba2 0x21d400387ed1206 0x83e00b801b0022 0xaa62c989031c35) (w 0xe1e30b8a070ed5 0x24b21fac2a91001 0x764107468b8606 0x1a2a003c0070fda))) (q (q (w 0x29043ab41d98c86 0x4400387f90c86 0x1d5a107c01b002e 0x5c008820f0b2e) (w 0x181c3ab420f8036 0x5c008801b0c4a 0x1a2e00387f90c86 0x5160ea8aa30289)) (q (w 0xc7c07380e118a5 0x283c65281cf03fa 0x1a7c5508275122a 0x1e40ea88030fce) (w 0xd7465242758576 0x1f9c35b435d8576 0x1ae446b86771006 0x29141b9835d0d62))))))) (q (q (q (q (q (q (w 0x1fe42de82750e96 0x1ccc0a2873d000e 0x1d84182875d0606 0x83c39d868b05f2) (w 0x5c00d80110e72 0x5c0088756841f 0x190c1078a370036 0x34da107c0070ff2)) (q (w 0x71c6c542758c0e 0xd7630382490396 0x2c0437985ed1a59 0x4443f883791502) (w 0x72418c82e701be 0x11844cc8079038a 0xa8c2de8c950fba 0x4400d820f0e7e))) (q (q (w 0x165c39d83a1002e 0x1ce41ae85990e66 0x71c0e5824904ea 0x1a2e00b80110036) (w 0x373234ec2150ab9 0xc6435282e70562 0x1a7427b8639178a 0x7140e481fb1432)) (q (w 0x1fe440187e70492 0x32543ee85bd000e 0x1d4447086790db6 0x1a7c34d8be515be) (w 0xa8c2e888ed0eb2 0x5c008801b0e7e 0x18e6107899900f2 0x18e430f8e330685)))) (q (q (q (w 0x174447687590db6 0x1ccc151868b0b1e 0xd742cb85990e76 0x72c0e382750e72) (w 0x6c107873f0492 0x71e30380170022 0xe6c213841b0189 0x10ac20f80c4841f)) (q (w 0x6bc107857d0b9e 0x6c0e38756841f 0x83a0e3c0170022 0x83e1868231045e) (w 0x440e38b3f10e9 0x262a117c0170036 0x71c43a84790e36 0x6c400b801b0022))) (q (q (w 0x1f5a118c0070ff2 0x37c399835d80f2 0x7246e882e705ea 0x19e419982cd038a) (w 0x23fc118873b0eea 0x8bc3f0860f0ed2 0x5c00881c710ea 0xfd43f642318036)) (q (w 0x374417a87330afe 0x8c400f8b110ffa 0x1a7c4708a590cba 0x1dd43b587730ee2) (w 0x8bc3f083330c1e 0x440e38875059a 0x1cea117c0170036 0x1ccc40082a906ba))))) (q (q (q (q (w 0x72417380df05ea 0x185c3ba8679038a 0xb3411783191ba2 0x6c00881c710ea) (w 0x365400f4231802e 0xc342d0873b041e 0x19e4118873f027e 0xb9c06f86170eea)) (q (w 0x72412185a71ba2 0x1c3fc81cb038a 0x440e38875059a 0x8bc18c80170036) (w 0x4646ed8c528397 0x2f4c0a88ce10246 0x1dd433c88030fce 0x21d430b876b1192))) (q (q (w 0x5c00d8011038e 0x16f4192831d032a 0x5c008801b0e7e 0x18c42518a28841f) (w 0x18c2118c5bd0bde 0x37c17342438946 0xc640e281c9041e 0x5c008801b0e72)) (q (w 0x83e18c8b6a8393 0x11e42ae80b106a9 0x19403c87ed171e 0x47c039814d003e) (w 0x1fe4124838709ee 0x1dd433c85bd000e 0x440e388750c2e 0x21a2039c0170036)))) (q (q (q (w 0xbd439980730462 0x23840e481b1041e 0x185c3ba876b0d8e 0x71c43a80070ff2) (w 0x5c008801b0e72 0x1ce3f8822f0396 0x2f42058c60b19bd 0x1ee44cc82f70206)) (q (w 0x14445db41c5838a 0x1c3fc80730393 0x71c43a8df7038a 0x1e00b80110036) (w 0x6c00b81c70b7d 0x335c53340738022 0x32bc25241c597d2 0x134454783630902))) (q (q (w 0x322c08a812d0252 0x1cec591852b0a62 0xaec40187e70552 0x24c43ba8aa10d8e) (w 0x182c0e287f111c2 0x1d345f486110ed6 0x72e00d8011002e 0x291c107ccb1195d)) (q (w 0x72c39c85bd1622 0x1b1c47081c50fe2 0x182c30887750ed6 0x1d8440187e71002) (w 0x21d4039874d000e 0x5c00d8011038e 0x46317820e800f 0x1d5a00bc6090999)))))) (q (q (q (q (q (w 0xdb4266801b8c16 0x716003807386de 0x87c15c81cd190d 0x1ccc15182ef0686) (w 0xbfc0b28065011e 0x1d840818b230efe 0x1b6c363869f11f2 0x134c08a863f0f2a)) (q (w 0x66452b801f0036 0x101c0e28519032a 0xdbc1fd840106da 0xfb200dc191000e) (w 0x14645de41c58126 0x6c00382a31812 0x1a46e241c78c12 0x53c0a58b7905de))) (q (q (w 0x135a0a5c64f0d82 0xdbc1b68519026e 0x72e304813f000e 0x17443ab85990b09) (w 0x1c1b683710c82 0x134c08a814a841f 0x168c0e2422f8c12 0x83c3c7822f1b1a)) (q (w 0xa9c14f8297003e 0x71c39981cb1812 0x101c1b087270c12 0xfec200836d06d6) (w 0x71600d800706de 0x47c20841c79352 0x1b6c0e5c347053e 0xd8439381c70eea)))) (q (q (q (w 0x7160e288750036 0x59419181030ec1 0x1ccc04781b5060e 0xd1c15382a3003e) (w 0x1dfc49486d1068a 0x295c00d85371646 0x101c20083fb038a 0x1c0398519000e)) (q (w 0x38c07486528037 0x161414685da803f 0x1e468941c58b16 0x134c6828136838f) (w 0x2e541b7836d0c86 0xfec20384010036 0x100429b8609000e 0x18245de8007080e))) (q (q (w 0x1464039420f800e 0x83c43a80071646 0x8be2cb8b8680e7 0x1004039890317f5) (w 0x926003840707f6 0x267a154c59d1175 0x101c1fd840100e6 0x1aec523430d800e)) (q (w 0xd762de81d506ab 0xfec1b882a90e72 0x12c427b84b501be 0xc34003836b06de) (w 0x92612488748553 0x10042038d8d0552 0x12c2154c00707f6 0xc36003836f06d6))))) (q (q (q (q (w 0xf9c1f6809308fd 0xd842d1824886c3 0x101c6c6836d06d6 0x1ccc00383fb0802) (w 0xaa618685110552 0x1cc1548df517f5 0x1c20083fb080e 0xc364838bfa8553)) (q (w 0x12d2117c607045d 0xdbc1b5899f0222 0xfec200840700e6 0xaa43b08361800e) (w 0x16f463089f88553 0x9a458143718b76 0x35a21faccab0afa 0x18ca2d3c46312fe))) (q (q (w 0x23840d98573059e 0x16fe1bc89311192 0xfec20080730619 0x347a186c007080e) (w 0x1cf4003836f06d6 0x27944724639861a 0xdac28f875706e2 0x2fec186873d06de)) (q (w 0x18e4646846300e6 0x1c20383fb0802 0x30d2124c2490552 0x14cc61a430d8a6a) (w 0x101e0cc890086e3 0x22ea31cc1951201 0xcc1f545838b06 0x15dc136841f03e6)))) (q (q (q (w 0x242c63343eb9176 0x1fc044874c8d17 0xadc05b80f28d3b 0xebc5fa46af800a) (w 0x15d425a46b78b2e 0x1aee17485759a1a 0x24c446480dd0949 0x1b7e7148b2881bb)) (q (w 0x117622e85030a8d 0x1d8a01fc03f1b45 0x1aca2a3ccbd071a 0x2d1c01f46b38646) (w 0x3852373c1090066 0x11246d8471b8546 0x123c4df84d309c6 0x113c26647278c16))) (q (q (w 0x2e1a39cc60b0b0a 0x1434009473b9b0e 0xee4577473d8a2a 0x3540bc473f8c16) (w 0x13a40b6475d819e 0x13a62498c2482db 0x6023b1c31f0f65 0x1be20bdc17b0626)) (q (w 0x158c70943138a66 0x1f8628684b28ecf 0x1c140eb848b1b8d 0x91a3f3c8c90ade) (w 0x3fc2594247820a 0x375c1e247ed8926 0x7ca1e2c00d0116 0x154406647f19186)))))))) (q (q (q (q (q (q (w 0x2182066cc9f096a 0x313c0b284b3006a 0x1ff60d58511048e 0x15d44314803820a) (w 0x5941b583e301ae 0x2ca42a8815f189e 0x154425c43e38966 0x29cc4318c4f1896)) (q (w 0xf8c301849306de 0x1b9c5e480cc87c7 0x6640c640cd87c6 0xf8e09984d2831b) (w 0x15d6419859d0e29 0x4a23fc44508fd 0x1ada373c94f075a 0x37ac0e283f9088e))) (q (q (w 0x111420e8c028e2b 0x22f447b480989c6 0x262425948558a8a 0x2b52430c49b09ee) (w 0x218e30688251c1a 0x91c0c08db3042d 0xc643cf89890356 0x238432e8633107e)) (q (w 0x20ac24d878d0f22 0x38ba41fc8330b7a 0x2b5c3c6883f11c2 0x218c247882f1066) (w 0xe4c5d348638bf2 0x230e2848c0290e3 0x300a463c4551655 0x1602480c47708e2)))) (q (q (q (w 0x28dc41a45818b3e 0x1b6c1a48180923f 0x18fc04c87950142 0x26fc07a851902ba) (w 0xfd40bd407380e6 0x4041a4c0a5072e 0xc4c601851300e6 0x202c15185630fba)) (q (w 0x2eea039c1ab104a 0x6021fac3fd0a26 0x2f6c01c857902e2 0xfd460188bb0a16) (w 0x1cc0998155041e 0x33042628b870772 0x158c3bb86070c86 0x20d458d81ab0b22))) (q (q (w 0x9045164073923e 0xf042bc844b0b9e 0x18445d839117b6 0x83e00785630e76) (w 0x158c10785130691 0x10ac0b8875c841f 0x1fc43b38579084a 0x184107876101aa)) (q (w 0x181c321873b02aa 0x6ac2c885630eee 0x1cc48f88351636 0xf04566839a81ab) (w 0x83e1418b8707ba 0x28b41f784470389 0xe6c3b08d9f076e 0x83c0ae810501ea))))) (q (q (q (q (w 0x158c3bb86071176 0x1cc41a81ab0b22 0x90413a420f81aa 0x10941e08a2300c6) (w 0xfe42b185910716 0xd242e68c608693 0x181c10783f9038a 0x20d42b185910eee)) (q (w 0x363c0ae407380e6 0x6ac06a80730202 0x1ce41a85910ac6 0x13dc3cf8b3b1055) (w 0x57466a80850116 0x136c10c40d58202 0x19743ca8a470c7e 0x1b0c36388e10e22))) (q (q (w 0xc742de82f30d7e 0x26942e985d508c2 0x1054283420f8546 0x15ac523848709ba) (w 0x1afc46488e10e0a 0x161c161855f05de 0x45410781f90f66 0xc942e885d301aa)) (q (w 0x26942de8319063a 0x202c15181ab08c2 0x14ec41b88270eee 0x209401080731066) (w 0x57206ac6071306 0x35441a43498202 0x30cc0ab84d481ab 0x133c1dc883489bb)))) (q (q (q (w 0x316a2e6c53502ae 0x17342ad84550546 0x249c03988330a6a 0x35430f8dc10c1a) (w 0x20bc2038dc08b9b 0x5da3f8c4f70b9a 0x27440ae855b08a2 0x1fc20bbc403010a)) (q (w 0x249c0bb879f0542 0x17345838dc10c1a 0x6ac27b80d50c3e 0x4041fa89ea82ef) (w 0x5dc0d582a1801e 0x1e7c0da8c9882ef 0x173615182a71016 0x5940428b3b0f3d))) (q (q (w 0x40441581770b9a 0x1cc27b88330b7a 0x5dc0b745cd8356 0x20d42e688250c86) (w 0x22c0068d5282ef 0x137458345cd82ee 0x6ac08082a102ba 0x5dc04585cd0c3e)) (q (w 0x165c41a417781aa 0x24342f542a181aa 0x60415284670632 0x16f4042802f0f3e) (w 0x29423e402f8202 0x2d6c18c8aa70302 0x187c15184610aba 0x20cc01781651b82)))))) (q (q (q (q (q (w 0x20ac0bb80d500e6 0xbe08081ab0542 0x1d142b585ed1479 0x202a052ca470f02) (w 0x35401781779a72 0x1c7c460882c805f 0x18fc3c78511025e 0x144c60140d58a32)) (q (w 0x3544178535025f 0x14646a540d589c6 0x20d2150c0731066 0x218c3b089ad1b72) (w 0x41425984930922 0x137606a802f00e6 0x174c18e83251add 0xcc42e6c9a508c2))) (q (q (w 0x18344938dc10546 0xa8c2e647f18b7a 0xa444b7863e8b9b 0x174c6b7486386be) (w 0xc646a48b10921b 0x190c2ae845510c6 0x35419885cd104a 0x20b43f881ab0b7a)) (q (w 0x20cc28c82a109ba 0x356413883700e6 0x19fa198cd391305 0x115422c879f0122) (w 0x179c2f28291054e 0x62c18e8d6f0ba6 0x238432e8b11015a 0x300c31f878d0f22)))) (q (q (q (w 0x241c41785350a66 0x16f428c8837104e 0x202c19888250356 0x20cc26e882d01aa) (w 0x32fc048c2a100e6 0x16f41538b2a81ab 0x202a150c4551066 0x20945958331054a)) (q (w 0x20cc2de879f0542 0x6ac2ad845500e6 0xa8606a809109ee 0x156c150850b1201) (w 0x35606a80910356 0xa8609a81330ec1 0x1f7415089bf1069 0x312441f882c8663))) (q (q (w 0x352c38f84f7160a 0x20bc56b852f0f1e 0x35432188250662 0x1cc419802f0122) (w 0x13dc66344dd906a 0x14bc4838d4b105a 0xcc4417876101ea 0x1cc419802f0122)) (q (w 0x262470f84b28cff 0x115459585cd105a 0x16f441b88270aaa 0x175423081ab106a) (w 0x1cc4198091134a 0x183426e89270546 0x1c7e06a8643104a 0x144441684831479))))) (q (q (q (q (w 0x16f4415871f09ee 0xbc0488331105e 0x2dca38fc0731066 0xedc040883d020a) (w 0xbc039867f0e3e 0x13740d5861f106a 0x12cc416467f81aa 0x352c3f885ff09ee)) (q (w 0x83c0fc852f0b0e 0x174433f811502aa 0x249c30f82a3134a 0x20bc41a860709ba) (w 0x35432188250662 0x1cc419802f0122 0xbe3068837104e 0x124c39d80610ec1))) (q (q (w 0x1b6c6bb40738bfe 0x11bc2a1879f0e6a 0x300c1d783ef08aa 0x308425984f70a1a) (w 0x5640ce80731a1a 0x181c5328627104a 0xa8441785210eee 0x19aa048c02f1062)) (q (w 0x1c84030805f0cba 0x124c26185bd0ec2 0x308423184810bfe 0x20cc04885971056) (w 0x20bc2908607022a 0x18601788310542 0x1cc39d8cbd16bd 0x18463285910ac6)))) (q (q (w 0x181c01788310542 0x11944f740618eee 0x110c144879f034a 0x1e7a039c3a1089a) (w 0x24a414486d107fe 0x133428c880908a2 0x300c4158073027a 0x13dc2868039071e)) (w 0x20c464f84b51a1a 0x3c3bb880b005e 0x29944128061001a 0x1ce303862702ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(3,163),(4,175926223011881),(5,77379554359465331444269218),(8,7647235979974953857566209170972725),(9,119860593524869),(11,1121518367436062918),(12,119860593524871),(13,968354193227153473),(14,119860593524883),(15,14942245541958624911366),(23,1121520014354227252),(24,8117526773515532419205),(30,70126147164364328548991125),(31,120960574595205),(37,8412530502476195242009),(48,5050891983989357192729174006071348),(51,10330361342607443001351),(57,41376927459826234929852759534185119796),(81,990910129817165977),(82,3984951634066867298372),(83,108313439240333),(84,8302025731202339782804),(86,25501900845),(88,8523413693780588830886),(89,1585388571379556425),(90,1031445275377049801),(91,170430141210649),(94,515041091128496350622567727240),(99,188022797295635),(102,42706175723165473023776247256733393044),(108,29058572313),(109,292766964483620886),(110,126034243351505880654315556),(121,25389877416323669033009156),(131,95668787273879),(141,465523892125557326400555437718122614956036),(146,10330568516986596392967),(151,8302030248547540434996),(156,1657385141381111849),(157,900803498022150168),(162,3726625148993387438105),(163,25502122061),(165,8539156908491013134474557767491606),(179,1288114711887609878),(181,8120606745),(182,121508518387858),(183,140754200355000),(184,15906472125),(185,1121502420356219028),(187,1121524412399910952),(189,66498004439271410741969036),(197,202317387800623),(198,175926222856209),(205,8449455562006065258644),(208,454916894987296841),(217,12544240880419607224340),(221,8120606758),(222,1787976885251268612),(223,53332152991769),(224,1040449724912705683),(225,1585320401323089945),(226,9076843046387410649286),(227,84627943648308485461057558),(228,123709488275637),(229,96718530158654020435312665),(231,1387137825644060713),(236,1121520015763841193),(238,10773132750418941878276),(239,10773348923201055662084),(240,732948758531360015135107252228),(241,66526963572796),(249,810742502202318980),(250,1026915284316102788),(251,4706083584322330994628697534021797),(256,1324083581899038726),(260,9187550532977523703905),(261,126455716831366),(263,262473816140708867960769658902),(266,16040730798),(267,1026930679424852100),(268,275397331484014561838581438164485018375809367177240614),(272,8120885301),(274,10773132750418941878293),(275,1603336999258267693),(277,292766964685078548),(279,75264155684696749931561094),(280,14020070487105212932117),(285,15238055566997742870553),(287,1806001728584532012),(289,1711427237733507093),(291,123709353918617),(292,9798992004),(294,7859218300090709098629),(295,27985223772),(296,125908847075461),(297,102266259734690),(305,105015844151461),(314,9187519006130528698534),(315,7674750867053080682629),(316,23690256476),(317,136904701313193),(319,15680227885003563122702),(320,15906472113),(321,9076843046387410083975),(330,175926222905361),(334,75264118773201901591314632),(336,7932910683750807928884),(340,80273342496840),(342,66524815949849),(344,1787965337627713540),(347,20804460563),(351,51177427936563469212387987540404125700),(357,102266662445202),(361,35738154868756),(363,8458527442285725207711897794977828),(365,102266997989525),(390,9076811512392852299911),(392,1878034033922162714),(393,1108009218089869462),(394,9445746397715535364256),(395,1108009767241474203),(405,8117490733720645304465),(406,227055728476219),(407,103915996954786),(410,292760366608547862),(412,7416419872882147139732),(413,15975173134797156794409),(416,22065294554935084726878225),(420,720660063086248069),(422,208914457780309),(423,3088478),(425,1112492474403037348),(426,3984951634064719511572),(427,9482495732737499103368),(428,32038674249289998237229062),(430,454914143456403476),(432,99515601305732),(433,262470492295739760873408970758),(435,32039670540121858879045636),(436,26374602851),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,9076811514592211124359),(443,3969679664935280474793129573946818688950059052),(449,1022568698620777765948815884292),(450,462801633311871894194208710472142482882564),(451,8121057372),(461,954875284611965060),(462,1026932878649892996),(463,1026937276964839556),(467,12101455965657785245703),(468,32039854985043498058178566),(469,1468220762757849094),(477,999917328669024391),(480,963883583378350214),(481,1035941177416278150),(482,4645201700444790253693602452676741),(485,8120483862),(487,26643038307),(488,27381235811),(493,4624934147632545862865663305187476),(495,20804984885),(496,959372835851280534),(497,9076766473646993776787),(501,4706086072896905533686336147751077),(505,1108007568822427783),(506,8301958159063772708997),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(514,1040453574143418518),(515,47833118277649),(516,10920801280799883427865),(517,123709890871459),(520,299613528476544790095561170966),(523,12101555048698482335814),(533,1941645),(539,1035941177416278159),(540,25636233287),(543,47834058006536),(544,10810269458237556883522),(558,1585320400316342304),(560,55529699770416),(565,7464758662494753747337017844695056),(575,1008928926104912016),(582,14757823148216879308818),(599,123709488275604),(606,39715392457665333125999239834773815428),(607,1108003719927357575),(608,15034212557),(610,9187519004480523280552),(612,12618469214426065682454),(615,122060220711062),(618,1013428127551529110),(623,169328750534692),(628,117111143178387),(629,9076807008792956420246),(632,1720498767479308448),(636,1715930838434857028),(639,1585320400853245984),(643,262472305979671137239970709570),(658,1585320400517718048),(668,77379554481081215631360206),(675,574473397090807682966138028164),(681,1603336997244870692),(688,26106167395),(690,175926223011865),(698,616558522538764722955323473972),(703,7464738912279247193432719708463121),(704,1153058409173819545),(705,1044961022799651012),(708,1071984270166769830),(710,1031423831812808851),(723,454916894383218758),(724,186923084324932),(725,14647097636781151133702),(728,227056332455986),(729,8301958174457740820620),(730,479164097754709432659233210419005488365593),(731,208913987805229),(732,1013431426019229760),(735,126034501646455309838393397),(739,8032745358954830512807285652668457),(742,262473817136923127631824928809),(743,15906472108),(748,16040902862),(749,16040706222),(753,6778789980),(761,233103042428978),(766,9187519006129790722216),(780,991329),(781,1585320401323089993),(782,1531279404750774345),(788,9445854479156642119833),(789,9076816018191502762162),(790,16846110906),(795,32644649999299481734447124),(796,47833118277657),(804,1751936540138848260),(805,1121518367436087446),(806,118211795656797),(807,3449113),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(811,1603340847750471748),(812,1265562078530912276),(813,50581897322528),(814,3481969),(815,486432744583692336),(816,227052506890262),(817,120960709206169),(818,3481873),(819,262471398731606831842753298436),(820,3252501),(822,3318037),(825,1445673074249875464),(827,3514649),(828,3547417),(829,29058572310),(830,3318043),(832,120410818699412),(833,3547423),(835,3252517),(837,210031417614384),(839,3252519),(840,19948973304261590716178453),(841,3350823),(844,3449129),(845,10920927390935567114248),(846,7895967656007152246870),(847,3547433),(848,8782545832198088770198963635994664),(849,14352044320389790793794),(850,1783483730447679532),(851,14499618272979467206722),(852,1819512527466643500),(853,1842030525603495980),(854,14942340130748496445506),(855,93694961131918700505513988),(857,292763116192956448),(858,3121461),(859,616563963442872296830263722185),(861,576944441355415021356473294996),(862,2548009),(864,3449143),(867,3547447),(868,9224493560170953719986),(869,32038895677780574549164076),(871,1333088032106160145),(877,3547457),(878,7248527420),(879,564565040962561214757110710404),(880,4021795574920931483652),(881,8449599694789079015572),(882,3318085),(883,8043748802220925706402),(885,3252551),(886,10330559500991047294984),(890,3023177),(891,3481929),(892,1108007568822427798),(894,1333101226581344264),(895,1026937826452086931),(896,14610298737421724516418),(897,229254953082957),(898,229254751731762),(899,231453774987314),(900,14647012054643396198404),(902,237501088940082),(904,3481897),(905,12101519022650443767878),(906,5050929127934815303013635968278726),(907,3514709),(909,175926222954537),(914,549710364806472495737670254724),(915,4685803661782613165132709253791876),(920,9187514494832574906515),(921,756685010740740136),(923,8560329695528098078856),(924,70126220951342273326080198),(925,74357498236005667501834391),(926,121510330744965),(927,1040455223410835663),(928,64987400661665223802036359),(929,13909331475868269846596),(930,3449189),(931,3481957),(934,963850593599782998),(937,13134536697925339521029),(938,2924873),(939,126453636186244),(941,227055728476210),(942,846764701010518156),(943,1008886589873487968),(944,810728206269186100),(945,2150098844510337037310529657520132),(946,60479649800217),(947,1121523316177797284),(950,544994933439070225),(951,114856402431550014348230716),(955,136904701190297),(956,564556275180358766082282168468),(958,2924841),(959,1117012568181407864),(964,3137893),(965,1337628469735735332),(972,7859141737249454235781),(973,55529364168745),(977,1031441426146336915),(978,25703104534),(985,262463237744544753136515039236),(987,9482513769128321556613),(992,7416419867933875028103),(993,712757),(1001,1819512526996881452),(1003,153933305774088),(1005,208913987936333),(1007,208912914194509),(1008,120410819149972),(1009,1013411081497002132),(1010,66524480446484),(1011,4649849670400700741269570183142878777490874374),(1012,8449437547607555735699),(1013,9150490359409638965264),(1014,120960574726291),(1015,74960817064825511073480744),(1017,1108003719121903763),(1019,544991083806138388),(1021,8412706195644597207193),(1022,8301994201055870787732),(1023,900803498021822473),(1025,1013427026496077977),(1026,208914457567291),(1027,27808430166968156451012616),(1028,1004424226965717044),(1032,66524816048160),(1040,1333091880732368901),(1044,6510092341),(1052,202317387915335),(1063,6287809440369762416709180925820934),(1065,3088607),(1066,240188780329932554224498057238),(1067,123160269398222),(1068,8120705041),(1070,13134536697925339783204),(1072,959382179619250228),(1074,163284725137456),(1076,20804157465),(1077,1031441426750316677),(1078,32040224014508261408079938),(1079,1837515932202229766),(1080,1031448024021835924),(1082,1116972980930379896),(1089,1783483730447704105),(1096,14610298739071461736514),(1102,7121289988698641997972),(1107,98967322140813),(1111,12101424440460393488389),(1114,8560320698775009591429),(1117,1044961022799610052),(1118,2892057),(1119,846777897163497605),(1120,1540282755446382614),(1121,68010231773583454718296116),(1122,544953148775759880),(1123,114906213613616),(1124,3416421),(1125,2629719),(1126,1540284404713701401),(1127,1387155418501259289),(1128,106115020243097),(1129,3383639),(1130,14610298740171107565634),(1131,3383607),(1132,2547993),(1133,18858000406),(1134,46732801212441),(1135,3129441),(1136,3416445),(1137,3121505),(1138,486442092378947664),(1139,68916815457832183499653268),(1140,6308667430),(1141,8412697195593711812805),(1142,202317522313264),(1143,8117549265121833009292),(1144,2547806),(1145,6308945942),(1146,1540282755446104086),(1147,10330505466592283009046),(1148,20804182038),(1149,20804460597),(1150,1531277205459083284),(1151,3383679),(1152,8302016732799110881332),(1153,991319),(1154,51682885648406),(1155,712789),(1156,959382182840926341),(1157,202316515500080),(1158,274854728687051448666814791724),(1159,60480388038736),(1160,833250051756654632),(1161,8121073758),(1162,10920927384338228887560),(1163,833250047998459944),(1164,991342),(1165,990909030104211609),(1166,24181209932196912868540424),(1167,1153058409173909556),(1168,3121473),(1169,53332421550112),(1170,6510215233),(1172,3383390),(1173,2629726),(1175,557137400726875964603970633879),(1176,3416405),(1177,8707894651363880632489),(1178,495449291633688608),(1179,74357498236005668642955430),(1180,3514721),(1181,50581897388064),(1182,436893148682518560),(1183,32946955232168386186657838),(1184,1040449725517078678),(1185,833231906056503320),(1186,3449173),(1187,25692699239112873404039188),(1188,833265441161150488),(1189,1013427028241260745),(1190,2531449),(1192,8560329699926145007752),(1193,208914457813083),(1194,999917328266346631),(1195,12618969113984703447062),(1196,2629753),(1197,66524815949856),(1198,963869838073323654),(1199,60477501997088),(1200,2629943),(1201,1112492474403037332),(1202,66524010545172),(1203,170427658133519),(1204,117111747322004),(1205,7859123705255805616180),(1206,169328347742228),(1208,262470492037476332793191841836),(1209,140754200223928),(1210,9445633786827888050248),(1211,103366442524819),(1212,959370087072440467),(1213,153933775577096),(1214,7933005284632488460420),(1216,120960709206164),(1218,2891870),(1219,436900847076114464),(1220,84122639433780),(1221,8120926268),(1222,1044947826982305928),(1223,3416373),(1225,9445854497302006636713),(1226,7895931627206777421888),(1227,88520954478656),(1228,12886237208),(1229,3449209),(1230,8412562077158187901096),(1232,1013394038865428616),(1233,60479448416304),(1234,7382802480),(1235,9224371956932157210771),(1237,106115020038280),(1238,1013429776953188487),(1239,20737392700),(1240,1121523866068058304),(1241,2398346974700297781268),(1242,9076816019291618558130),(1243,116561118158912),(1244,1540284404713799750),(1245,7416311777694326096017),(1246,30528992813381748808515604),(1247,8523395679379461947524),(1248,16846151855),(1249,25568886822),(1250,3383393),(1251,50581561819174),(1252,3129567),(1253,292766964483670048),(1254,71335183664417008480190488),(1255,828750302635163781),(1257,8560320698775009566884),(1259,564567155771016743521914978452),(1260,1603336999258398793),(1262,1333156202632519718),(1263,13134969048988199067689),(1264,6308642854),(1265,170428396429350),(1266,117112082825309),(1267,3449161),(1268,16040706225),(1269,8302030241950336450612),(1270,53330676359200),(1272,29319919473868721944264712),(1273,1540278906014556182),(1274,2547822),(1275,1896059428487610376),(1276,1026940575633997924),(1277,7859218298442515480729),(1278,968389929234120836),(1279,292766964685078550),(1280,1657384041869484073),(1281,71637415020259618061623429),(1282,589329584920792348176835461254),(1283,27985281116),(1284,27985150012),(1285,436899746759016480),(1286,564568365877355874538238672920),(1287,169328817643556),(1288,27985281084),(1289,8449568166842304110745),(1290,115461603283169070765817908),(1291,2793801),(1293,170428396429337),(1294,20804182054),(1295,7674768860557446594696),(1296,564567156693471051244407005344),(1297,71335183677961894102401192),(1298,25635987503),(1299,7859209291242790887558),(1301,95668787273862),(1302,74357719601440902301991080),(1303,3407969),(1304,17614238560735380151456110419145769004),(1305,6308945945),(1306,6510313552),(1307,140754200355045),(1308,963862685744357416),(1309,10920927384338698674214),(1311,6509969446),(1312,140754200363239),(1313,1261030437799796743),(1314,13134568224770857803817),(1315,25502195804),(1316,1031445275242733716),(1317,8412616123095850721344),(1318,436895897461628953),(1319,1585320401322975264),(1320,968391031363379333),(1321,101716705206406),(1322,59377990467616),(1323,981897982155882520),(1324,3514697),(1325,66498779337645340180627590),(1326,1715907196182986784),(1327,1720583986340175932),(1328,117661972824128),(1329,229253879316557),(1330,1121531562716307609),(1331,1108007568553975958),(1332,262472003194750851079660224556),(1333,10330568534579856220180),(1334,1441205211434975257),(1335,12544240884268099321929),(1336,208914457518133),(1338,1787965337157812228),(1339,414377898989232148),(1340,13909259409475521249300),(1341,12101519022649973981192),(1342,125357748232264),(1343,8523332621290513662121),(1344,12101392913613734617113),(1345,8412616116498780954676),(1346,414377899324776468),(1347,414377899324776473),(1348,6789217058628868120709),(1349,7932928713543084351635),(1350,29058547750),(1351,517280375147834833896466210006864568139782),(1352,125356406054964),(1353,2695449),(1354,208913383727149),(1355,12101501001654193168409),(1356,1387155418031357977),(1357,1026930671908069381),(1358,6510313545),(1359,53332153114644),(1360,3547445),(1362,1121518367436087431),(1363,8117414157133347430533),(1364,193520556703769),(1365,756683907134595081),(1366,20804059161),(1367,25501802541),(1368,1040453574143320214),(1369,2433305),(1370,1108003719926767687),(1371,936832844864536709),(1372,23019135063),(1373,8121065553),(1374,136904768807096),(1375,8560320698775009263749),(1376,1121531562716209305),(1377,22884950108),(1378,8560320698774472663204),(1380,1013431976714641553),(1381,8302025743298712887456),(1383,63140520562491190380812954459311554604),(1384,8560226109437798293637),(1385,118211795779732),(1387,3129431),(1388,1477234008990973960),(1389,812187196398708364145649549337),(1390,1855538577518534697),(1391,10920801280799883444249),(1392,74357129206533206764601396),(1393,120960574890117),(1394,1121523316177813670),(1395,1535771458297954312),(1396,1121520016703365304),(1397,3121509),(1398,454910296508039204),(1400,1108009218089869510),(1401,564565040003244952883033219204),(1402,900799093062967305),(1403,1031448570488528965),(1404,120960573808661),(1405,7382409254),(1406,846777897162416149),(1407,16040648878),(1408,32644723813290777401393160),(1410,136904701452472),(1411,14362534021),(1412,3440750),(1413,8301904129062719357064),(1414,1153045214363574432),(1415,905324690909896837),(1416,25502195772),(1417,12101424440460393652249),(1418,9076838540034976899143),(1419,828750302635278469),(1420,571992680866015859921358463000),(1421,136904701681848),(1422,486428896494166033),(1423,123709354033300),(1424,274854727690805659399717314564),(1425,991326),(1426,846777897163235461),(1427,208914457731149),(1429,59379802570800),(1430,1022420481855627428),(1432,1477220814515478536),(1433,1022418282630906004),(1435,968391031027835033),(1436,1013430327111630998),(1438,8449626716386238996644),(1440,25502064717),(1441,8560329696077853819015),(1442,66524816048176),(1444,25636380763),(1445,8117414159882596286597),(1446,684626311486185496),(1447,954842291477291049),(1448,1026899886588960809),(1449,1153045214429700129),(1450,959382179284066437),(1451,140754200363223),(1452,136904768676024),(1453,1153045214430617760),(1454,25636249649),(1456,3088481),(1457,1531274456948449300),(1458,1008921229187940551),(1459,119996218156275477900427289),(1460,6896289161862683844727422874451974),(1462,1765458338164301830),(1463,10330613552982870097937),(1464,10330559509787811454981),(1465,70126110207819738898301060),(1466,1531276106215890964),(1467,20803928083),(1468,20803952659),(1469,13134568224769045602309),(1470,1261025489527668755),(1471,544961945942654984),(1472,175926222913561),(1473,53332622934048),(1474,175926223011885),(1475,74357498236005667501834374),(1476,120960574963893),(1477,25636487265),(1478,8120582182),(1479,8302025743298712903840),(1480,3726625148994192613393),(1481,990909030104211589),(1482,981897982156210240),(1483,202315508604967),(1484,99135643833552435346219033),(1485,1396163716596441095),(1486,7674750854956036792453),(1487,15385071001762416369684),(1488,7859213796492960931987),(1489,1878054926790860850),(1492,175926222856217),(1493,208913988067413),(1494,195719848542276),(1495,1585320400853270560),(1496,1711493216954122300),(1497,1396136777420578825),(1498,17614096554156082120664081284723015724),(1499,120960709206197),(1500,1040453574143393993),(1503,25502244956),(1504,980563370873278206808215109664),(1505,122060220457095),(1506,208913383825467),(1507,122060220211335),(1508,950360688592978068),(1509,1040455223679312073),(1510,11953868506667541897220),(1511,1603336998922854436),(1513,544953148775776276),(1514,1071983720276877513),(1516,1044949476249747589),(1517,108312969494662),(1518,13134536695175419764772),(1519,10330505466592283009044),(1520,175926223003680),(1521,262472003526792244406432153644),(1522,10920927381589449711621),(1523,208914457567285),(1524,1826937),(1525,122060220710935),(1526,118203875909655),(1527,1013431975708008608),(1528,209461327659056),(1529,195720251220036),(1530,70126110207823587592184006),(1531,8302030241950336221208),(1532,1589788262325731336),(1534,2398292924906894262280),(1535,21475369005),(1536,51681409073184),(1537,981897982156111924),(1538,20805214233),(1539,1531274456545263635),(1540,51681408974880),(1541,1950076232515371016),(1542,2951807851951869337608),(1543,24181209923189713613799432),(1544,19931643926),(1545,20805115929),(1546,1040453574143418569),(1547,1031442526463664276),(1548,8560329699926614810760),(1549,2547809),(1550,6509871129),(1551,7674638256168252850309),(1552,8412674679794329354372),(1553,828750302635261975),(1555,981897982156013608),(1556,1477290092405530632),(1557,3911160158018880258092),(1558,71946493676246669232047892989447651334),(1559,1153058408234393753),(1560,170427859460137),(1561,9445746393866841956512),(1562,1108007568553951367),(1563,2150098845719558045365482201071620),(1564,7416419879479216906373),(1565,611612505554079163135789801636),(1566,3726683706234910548021),(1567,1585320401457225760),(1568,63778253305456582278062212),(1569,1121522215726686392),(1570,7859069662060277170216),(1571,7932928701997742358663),(1574,6789122479188268449927),(1575,828750302635262087),(1576,1116976830227726456),(1578,68915560935102388437680260),(1579,544988887534764112),(1580,1153058409308233897),(1581,55531511873584),(1582,756688860038086696),(1583,1062977070912282788),(1584,1121526065091354820),(1585,1108003720128938134),(1586,1121527164602982497),(1587,25636356175),(1588,8560329699926614810820),(1589,120960709206212),(1590,963880277930328145),(1591,1031445275242807497),(1592,1477220814515544081),(1593,65894316409826377138217092),(1594,1860034480363323414),(1595,7221379687042859955882811900461076),(1596,1540278906820018201),(1597,8449599694788474871961),(1598,8412679160296561352741),(1599,6510256201),(1600,6247252048802768575124178659852294),(1601,6789163015433339715719),(1602,544986138151632964),(1604,14648110946697108201476),(1607,210014103674967),(1608,169328817643540),(1609,7268863942938726662278),(1610,55529699713065),(1611,74357498236005669179801735),(1612,828755250907390085),(1613,9187491980684071280793),(1614,1121520017173348545),(1615,120960574963845),(1616,262470492037476332790507159556),(1617,6510092329),(1618,11363649242107862130708),(1619,10330613566177009647636),(1620,9445746396615688069273),(1621,1067474069577007252),(1622,8191322730618124664967),(1624,25300926543),(1625,8449478083853298245780),(1626,8560329705974398263431),(1627,9187523510829667180641),(1629,990909029500002437),(1630,1031441426750709908),(1632,9187523510829668032647),(1633,195719848296484),(1634,1153045214564884640),(1635,120960574455955),(1636,1008890439170834528),(1637,71637415024765417651994760),(1638,9076870068535266394247),(1639,1013431976714698897),(1640,815235105438089240),(1641,8781695141208057897161),(1642,8117414157133347471493),(1643,10134429749),(1644,8818588612860923199624),(1645,1031441426146295955),(1646,66524815892497),(1648,66524815941664),(1649,1040449725718405270),(1650,13134536695176560410645),(1651,828750302635278483),(1652,1040449725517054102),(1653,26297162171447533184950280),(1654,828750302635253896),(1655,20804984882),(1656,229254751731765),(1657,9445746393866841620625),(1658,2924853),(1659,1108003719927685270),(1660,6641507992001781465140),(1661,436900847075991577),(1662,9187325324955051303060),(1663,15089819494548301324294),(1664,9187347846801680384148),(1665,20804182041),(1667,3129391),(1668,140754200355017),(1669,1873519987390619665),(1670,117112082899092),(1671,26297162171447533185081369),(1672,8781690632659889864870),(1674,25636380759),(1675,193520556802128),(1676,12101482989454908489736),(1677,14020912721816571052085),(1678,4021795574920528740398),(1679,123709354033348),(1680,10330505457795518857223),(1681,2150145887743171664255145149112326),(1682,68009936535594184767242373),(1683,81921736933429),(1684,2150170654704944627616125928456236),(1685,3088494),(1687,1860038328989302809),(1688,25503178860),(1689,762659319474357767117593583620),(1690,1477231810236194886),(1693,1117016417478754424),(1694,6510272597),(1695,53332153114649),(1696,9076843046387410321519),(1697,14094420485381283397798),(1698,210031417851951),(1699,27917697046),(1701,6778765404),(1702,70126147164358281033916580),(1703,123709890871443),(1704,454914145604223049),(1706,25635971111),(1707,175926222905376),(1708,70126147164364328817721476),(1709,70126184003803232857030790),(1710,175926222782481),(1711,1711428885658640433),(1712,74961702832839809687953528),(1713,1945779346107678770),(1714,8762248562478077929305866529579014),(1715,1112516666678870180),(1717,227054990041113),(1718,63638818702590945026399098862695497734),(1719,262471398990104467996261335084),(1720,1121531562514907305),(1721,1585320401322582033),(1722,454916894383292489),(1723,175928370536465),(1724,990879888884990013),(1726,13577290070994813689889),(1727,115461603296707915851505758),(1728,99139001406682379873419305),(1729,1153058410315161801),(1730,8560320698774204096645),(1733,9076843046387410387110),(1734,981897982156275784),(1736,1153045214430175327),(1737,12138286389664713850905),(1739,1116976278525190177),(1740,8560226109437932413063),(1741,1013429776953188485),(1742,11363433067675876753413),(1743,9187519006128850985095),(1744,436896997979660308),(1746,8560320698775479427205),(1747,8117526762517664243845),(1748,1040457422299799716),(1749,8560329707623531487365),(1750,1026935627428962436),(1751,1387141674538803220),(1752,1031444175731146949),(1754,544988885588344857),(1755,207993875794613580256837255172),(1756,75264155657681749908463764),(1757,92368640942129),(1758,557140121178904981742852243600),(1759,1076480171736342663),(1760,1121498022309003316),(1761,13134536697924534214661),(1764,89467890033738355308830756),(1765,65894242622850078675615876),(1767,87),(1769,12101519029247043510277),(1770,2150158270771006118241827769663529),(1772,120960574849177),(1774,65894242622850079749456006),(1775,1044949476249731207),(1776,8707894651364685815941),(1777,128452095013246539533721608),(1778,1108007568553976006),(1779,1603340297994674249),(1780,59377990410265),(1781,75264709141078651300290758),(1782,114851273628640098161942574),(1783,19948973304261589776613380),(1785,105562780213273),(1788,9076811512392852299977),(1789,7379454317793766481929),(1790,1108010317802823878),(1791,8523395679381877997679),(1792,83573018345605),(1793,25636380751),(1794,13023815693936053395461),(1795,262472003526792244406902038574),(1796,70126147164344535259332741),(1797,1121527164602982598),(1799,69219305189672520399831245),(1800,567044548113797287115417518152),(1802,175926222954544),(1803,55529699713049),(1804,68916667739741308687400985),(1806,117659824758836),(1808,269902968640626434002379194434),(1809,1958009),(1810,55529699770409),(1811,8121057340),(1813,1531274456545533971),(1815,25503178853),(1816,828750302635163669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5465d841d07e1 0x8242258c030782 0x17fc24784910e76 0x20c4313815900e6) (w 0x343bb8607005e 0x16f4487407380c2 0x13dc2f188328123 0xbc41880730b22)) (q (w 0x2a9c18c863281ab 0x130c38e88e1034e 0x2c743cf85bd0a3e 0x120441783730b7a) (w 0x35425989810972 0x16442cb88331056 0x1ddc405806100e6 0x18608a802f1062))) (q (q (w 0x2472039cdcf105d 0x192c26681150742 0x303206ac48f0c12 0x14cc480415788ce) (w 0x4ba0acc5570aba 0x6bc0ac850b19e6 0xbc1068308825f 0x1e520accb5702ee)) (q (w 0x18fc0c9811f1816 0x4bc64e879f0a32 0xbc3de807909ee 0x352c48f8832834b) (w 0x247c54142898a32 0x110c2668481100e 0x144c288847d105a 0x119c144855b193a)))) (q (q (q (w 0x18240d8812f0f3e 0xbc3de8079078e 0x190c181880b034a 0x6960c98c0e825f) (w 0x1bd4500428988ce 0x252c6fc8c028663 0x1d721ffc609091e 0x159421382a90632)) (q (w 0x29fc5ec80830da2 0x152c2a6898d1252 0x25042668c030a32 0x1c542ff86211bf2) (w 0x182401787bd0ace 0x2f2c1ff83b30b2e 0x76641581d9104a 0x2f54101822919b1))) (q (q (w 0x20cc62182a995ca 0x20ac1d9859703b2 0x2c14321830883b3 0xbc2cb81d90c42) (w 0x18920ecc6091056 0x7643048643025e 0x5340c28b22825f 0x15ec2128a0287ff)) (q (w 0x20ca225c1eb0af2 0x238447f8a47142a 0x186c26ec72b0e52 0x150e03783d68a43) (w 0x14fc22a8a470ae9 0xecc41a457589ba 0x374c3f386f28cd7 0xe8c2f6811b06fa))))) (q (q (q (q (w 0x131c47a84c303fa 0xe8e09388d31a5e 0x2f92263c2c10f65 0x20b233fc1d70f16) (w 0x146439a80d5175e 0x1e447b88550cf2 0x1bd6684883481ab 0x20e41d4471d9076)) (q (w 0x15d457285031522 0x12241d08b9b03f2 0x233447a8957105a 0xf1c41b88c10986) (w 0x1c7e093851f106a 0x12cc1d480df0249 0x1e5427b850318ce 0x12241d086c70aea))) (q (q (w 0x233438f882d0902 0x1d3c55c88c10986 0x20d411d877b0cde 0x20dc1e3871d0c3e) (w 0x49c28f83031016 0x49641d83050f7a 0x29ac55c802b0235 0x1bc428184fb1626)) (q (w 0x1484231843f0cde 0x20dc413861f0476 0x1ef441a80790a3e 0x20ec181880b060a) (w 0x29ac57c8ad88057 0x13ec1d1866f0de2 0x20cc29084f70a06 0x20b441a802b146e)))) (q (q (q (w 0x494415890700f2 0xc0c4058837104e 0x20ec18287bd0a3e 0x15ac2af84c48057) (w 0x20d423187451056 0x16f452388e50f02 0x19ac2cb83e68237 0x20d422a84631056)) (q (w 0x16f408d88e506e6 0xac417883b0606 0x20ac2fe88348237 0x20cc26e853f08c6) (w 0xac41783030236 0x8442b7411b9076 0x232443481490bde 0x1e543c686c70cf2))) (q (q (w 0x45460e819711be 0xefc57284d31066 0xdcc3b084bf106a 0x12c464f80df01fa) (w 0x1404416848f1302 0x288a092c60909ee 0x52648782410b76 0x20bc09285270235)) (q (w 0x202c18287bd0056 0x291a015c83b0606 0x20bc470848f13ca 0x2784176851f0d7e) (w 0x74441689710582 0x15ac2b683731506 0x276441b88270b7a 0x86208dc82b1066)))))) (q (q (q (q (q (w 0x1e0c5238b1113c6 0x1d1c363869f0ea2 0x209c08d874b1192 0x174c41985bd106e) (w 0x46c2f78a3e8237 0x146c472411b8baa 0x20cc2de811b09f6 0x20d458d882b08c6)) (q (w 0x27da08dc83b0056 0x18c459587810426 0x147c325882e824b 0xbbc31f81150a32) (w 0x1bc416086c711fe 0xa6c1ea89710df6 0x174c41b88270426 0x49427d85030baa))) (q (q (w 0x27143a7412588c6 0x169c41681250bd6 0x46c58d88330b7a 0x2af42cb882b08c6) (w 0xe8441d802b106a 0x146428f8ae0824b 0x15ac3aa8b128423 0x218425887bd06e6)) (q (w 0x684416421389ee 0x157c10888e50426 0x7e4092858f0bfe 0x165c415811b08c6) (w 0x181c2e885bd157a 0xac41a8b1b1066 0x2c6c548411b9076 0x20ac23185e4824b)))) (q (q (q (w 0x4943c8865d160a 0x46c5c5883b0056 0x118c06a411b906a 0x20ec13d883481ab) (w 0xae08d880b0056 0x17aa08dc51f1465 0x17b427c41258536 0x2a0c2de8a6f148e)) (q (w 0x20d2108c3c71066 0x20ec0158831025e 0x4be57f8a2c8057 0xc5c30284f30c59) (w 0xae01580728427 0x181210cce0f1805 0x33c06984d109da 0x1c9c06b860481a7))) (q (q (w 0x34c25984b509ce 0x34e2b1860b091e 0x33e206bc0fd096d 0xc4c1b884b3193e) (w 0x123c39f82190a12 0x3c06942198c16 0x176c12582ca8477 0xefc276858f0c0a)) (q (w 0x182c24784bf186a 0x1d842868c9e8597 0x123c3ee823b0596 0x145425842cb8ac6) (w 0x123c1658c031b62 0x1ef40cb88548597 0x21ac15043179016 0x164c4158463062e))))) (q (q (q (q (w 0x133439c85190b2a 0xb2c67b83b9022a 0x182c24782191062 0x1a453a42cb8ac6) (w 0x149c62b431780de 0x11b45e58c028747 0x10fe28f8c568753 0x300c23684899062)) (q (w 0x20bc20e84f708aa 0x122225bc809182a 0x305441784b70a12 0x122640484f708aa) (w 0x20241d984e50999 0x20bc1d485170c16 0xea620e84891206 0x20ca244c41d13d5))) (q (q (w 0x2cc42f585690afe 0x1a7c52c865d043e 0x185c3ba87730ee2 0x183440582a500ee) (w 0x12fe127876a896f 0x16143058ad7105d 0x12fc41985630b2a 0x110c223876911fe)) (q (w 0x11c43cf84b70c1e 0x20ac27b84550912 0x2cc41544898752 0x183c3b989391062) (w 0x3792059c3a90912 0x145c059882f0c16 0x122423d8b650806 0x2ce1d4841d1012)))) (q (q (q (w 0x20d21d4c527130d 0x65c3de40b38166 0x28dc62d883288f7 0x24043cf82a7106a) (w 0x20942a784f708aa 0x142c059883b0056 0x115449244899062 0x2cc01588250912)) (q (w 0x12263048de48167 0x145a25bc5bd1401 0x107420184430912 0x139618c8da689bb) (w 0x158c2c9828d0b15 0x17642ed860b0766 0x13b604083e889cf 0x3102279cbdb07d9))) (q (q (w 0xeac1e944f98116 0x158c2ca8cb48a2f 0x153e2978d4a8a43 0x35a2b4c3bf19d1) (w 0x2c7a06bc38d0926 0x2d522b7c76101f2 0x123c2b785758212 0x15fe2b488348adf)) (q (w 0x15be247856f026a 0xa840a9803515a5 0xe8428c89f082a7 0x20c22c5c4d309a2) (w 0x31ca2b7c6190ade 0x2b4c68684e307ba 0x1643b080f91302 0x192c2ba84d319ee))))))) (q (q (q (q (q (q (w 0x123c2b7883b0c12 0x11941d4415382a6 0x11341eecab70f3e 0x13dc03081350786) (w 0x6742478c9f0166 0xbc418802b104a 0x20ec569838f1056 0xf72030c2a10212)) (q (w 0x1334271853708a2 0x2cc0ce882b00c2 0x2094418838f09ee 0x18240178ad3193e) (w 0x424247883b0056 0x2cc0c040618542 0xa4404e81a7018a 0x6740f1895b0632))) (q (q (w 0x94454886328167 0x20c40da851109ca 0x1dac47081090166 0x13840b440b38c22) (w 0x194c055818f0312 0x204419286a90cfa 0x2cc3cf8199052a 0x1a0c17782c10586)) (q (w 0x256430887750d8e 0x2ae0108837104e 0x20cc0e885cb0ad9 0xb0c3d988350596) (w 0xbbc17985ef0582 0x1dd43b586c71192 0x6a40b289170c22 0x4240108837104e)))) (q (q (q (w 0xa8403080ab104a 0x25c2030c153022a 0x4144d040ab8a3a 0x18441a785271062) (w 0x12ca059c06102a6 0x33dc24d898910ae 0x20ec304864b005e 0x18624780610166)) (q (w 0x25cc306802b02b1 0x20ac06a81768167 0x1ef40d18b570dea 0x1834015882500c2) (w 0x2cc418864b022a 0x15146f1872e81ab 0x202c419846300f2 0x165c2cc8a371056))) (q (q (w 0x68c06a8519106a 0x1ef45ab80b31062 0x1834015882500c2 0x5fc34181668167) (w 0x18fc08f83190f2a 0x12c40ca842714aa 0x14cc2a4854d1806 0x209403087bd0a32)) (q (w 0x20cc2de848f0e7e 0x183401586470432 0x33c1fd40d58166 0x123c64f8981073a) (w 0x54c21188c282a7 0x5c552864b125e 0x86439f83c701aa 0x191c24787dd03b2))))) (q (q (q (q (w 0x20d4059860d0056 0x356087896a8167 0x2a9432580cf06d9 0x9742b941538912) (w 0x59e30c883a82b3 0x144441881698166 0x15fa0bbc48f0966 0x5fe0bb80d5091e)) (q (w 0x64c3cf8901143d 0x15402d8bd30322 0x37c03087bd01aa 0x5dc0bf811507fa) (w 0x11ea0c4c0b31076 0x6244188bd300c2 0x1843de817f022a 0x5dc06f80b31076))) (q (q (w 0x14cc29a8c0280c3 0x30d430588348167 0x5a441880b301aa 0x186247817700c2) (w 0x10446da8259068d 0x185c3ba86db0346 0x327c0a9898081ab 0x115c2924169891e)) (q (w 0x3c08083f482ef 0x109c1cd417f8356 0x40c3e241898072 0x16f463b418f9056) (w 0x86646489311066 0xde42de86570365 0x8da14ac8c91262 0xecc27942378502)))) (q (q (q (w 0x125c09b42818382 0x179c0fc8d408543 0x37ec0a642cb843a 0xe3e2f689bc869f) (w 0x18aa1eec4991369 0x9bc17343fb8932 0xdaa137c1ed0af2 0x922228c57b157e)) (q (w 0x15f2228c45103e2 0x1bf440b445782e2 0x11ee0ca815088cb 0x3ee07d810d0491) (w 0x12265c081950ce5 0x1f1c270c9070f91 0x13ce483881689cb 0x6643d6451d902a))) (q (q (w 0x224c483889e8adf 0x124428684b08aff 0x2bfc125862c8bb3 0x62c4a989708bcf) (w 0x1d0c30b46058c7e 0x424200462b86f2 0x1f6c703410981f2 0x12de25b8b110baa)) (q (w 0x922325c1b919e5 0xba40f882e3058e 0x151427d8a308caf 0x6ca27dcc3f0a82) (w 0x1a24324801f090e 0x1506034806f0d0a 0x1a9c67f84850951 0x18ca324c6e90dde)))))) (q (q (q (q (q (w 0x96e192834304b6 0x34d43188413082d 0x1dcc52c876b11c2 0x16546d544138c1e) (w 0x19ae3048ac0882f 0x2a9a339c2f915d1 0x181c6f5467d834e 0xdc624a83708d07)) (q (w 0xfd21f1c49707c5 0xee439c43f5801e 0x137622284dc8deb 0x1b7a13ac56304e9) (w 0xfe435b46df8216 0x3761bc80dc8d6f 0xf6a1a7c13f069d 0x1d414443db8222))) (q (q (w 0x1bf65df8bc08513 0x60238ac6070e29 0x9a6453817b04d2 0x1c762158cab02f5) (w 0x92238fc3250821 0x21b438247218026 0x97c50745b18b62 0x1dd455083270c66)) (q (w 0x18d212fc76b11c2 0x11dc4fc472789b6 0x33fa397c55d16b6 0x1ce60a8814f0246) (w 0x1a432a8cff16f9 0x15c2037c73900de 0xa7c20845718b7a 0x5404d4411868e)))) (q (q (q (w 0x4d43af409b801e 0xc3c17747398266 0x158c2c989368e87 0x241c43b47558c16) (w 0x21dc3cc86de8ec3 0x18344ba89070b02 0xbfc31285fb0bf2 0xc746b745819056)) (q (w 0x1e663bb887e8f17 0x313c0b2803306c1 0x63c3eec1ab05d2 0xbfc09f831912ee) (w 0x2fc4319418f9056 0xbfc58d8a7d0fcf 0x204c151818f10fe 0x20ac32188410f32))) (q (q (w 0x16043148760831f 0x183417f818f12ea 0x143c6c6418f9056 0x19145ad45818a12) (w 0x1e6607e8cc68c53 0xbe4199864306b5 0x1fc617e827a86b7 0x1b603680e90299)) (q (w 0xb0c160825b0f65 0x20262e68a46900f 0x20f623885350aa9 0xbca20ac415028d) (w 0x201e00282ef100e 0x10ce21a84330c75 0x2ed231dc25f0c25 0x18c43a182610b86))))) (q (q (q (q (w 0xbfc312483f8c6a 0x31c4549814c90c7 0x14445c4407580ea 0x21b60cf8d5c90d7) (w 0x2e62453c06d0ca9 0x232442e43318662 0x1ecc34d81d10d2e 0xbbc17985ef0582)) (q (w 0x23060d58e3090bb 0x230e66085ff0ad1 0x1eca045c08b0691 0xd261518be50d36) (w 0x23365bc82ef0582 0x108e1f3842317e9 0x340a47acc1115bd 0x329447bc6b111ae))) (q (q (w 0x267413182e8921f 0x2b8a131c35b06be 0x2fbc373435b8a22 0x12442848c6e86bf) (w 0x17e42c88b86922f 0x346ac491f8bfe 0x158c0e28b8707f2 0x249e0e98654924b)) (q (w 0x15e40c481e502f5 0x5ee2b1871d18c2 0x158c6d4838d07d5 0xe2c6658576925b) (w 0x1b7c3018af2926f 0x246a36fcb051636 0x2f2248dc4910a12 0x15d608585750066)))) (q (q (q (w 0x129c242848706c5 0x4d43e0494f895a 0x255e3238c2e8f83 0x356002811f01a9) (w 0x98a4b5c75306cd 0x6c419982f90c86 0x7f411882f084c7 0x10c43808a750562)) (q (w 0x296430e8b991502 0x1b1c49888e10e06 0x18443ba876b0ee6 0x12c44a8263113e) (w 0x159c106889b10b6 0x38c07480df06f2 0x8c642280eb105e 0x1d1c131c7831621))) (q (q (w 0x1e40a0885c8c3b 0x1b1c4bd80e901c6 0x216c44d80790cf2 0x11ee33c807908f6) (w 0x21761bc874b1759 0x10c402786490755 0x226c42d8b991502 0xa54379464986f2)) (q (w 0x217433c814d0c92 0x6cc25685ed0a0a 0x25aa324c07906f2 0x1f5a42ec5ed13b2) (w 0x1e432487190cf2 0x29d44488a6e8c93 0x2a04218804f10ba 0x1bec38c874b1732)))))))) (q (q (q (q (q (q (q (w 0x38c074823108f6 0x3a61bc889b10b6 0x119238cccff10dd 0x17bc17886c30e22) (w 0x1440748079041a 0x216c5cc84310e32 0x8c423d86fb1502 0x1d2c5d683790c92)) (q (w 0xde4324823108f6 0x8c6030882c81d3 0x23242e582270c65 0xa8c31c447b91c2) (w 0x18e618e87e68b97 0x1292324c9531645 0x187438b831d1ade 0xd9c2af856b0e92))) (q (q (w 0x1442e8827d0b1e 0x2a0447681f90742 0x1d445f28adf0d36 0xa8c2de86970de6) (w 0x165c63444a580f2 0x1a6e69885548c3b 0x25c4372834d1799 0x8c2207c40f0d52)) (q (w 0x64c5b342318a02 0xc7416080da8dcb 0x234c4f982ee8df7 0x341c1ac47d791ae) (w 0x1f9e46b88ff05e6 0x1d9a1cac3950971 0x7e40e68ae51852 0x279c34c821d0812)))) (q (q (q (w 0x35bc0a3486f80f2 0x18fc18e8e070ba6 0x2ffc1a18d070c7a 0x51e36a87810f1e) (w 0x20d443786d51701 0xac412880b0546 0xbc3de882b0c1a 0x1a405687e69017)) (q (w 0x1b4c24486fb11c2 0x6545c0811f0da2 0x834415883700d3 0x1ef4306802b104a) (w 0x18c2244c80b005e 0x14c42ef87e79ade 0x1e043c7863f0c7a 0x65408f86fb0296))) (q (q (w 0x1224405c29f052e 0xac4128827106e 0x20b401787bd0c1a 0x20ac6e7882f00c2) (w 0x20cc56182108913 0x18fc2988d6e8423 0x2b440289539a0e 0x1bcc37888e111fe)) (q (w 0x240457883a10e26 0x16f4413883708aa 0x20cc5c8879f0422 0xbc3de882b0912) (w 0x20bc3048061105a 0x183401588251b9e 0x2c4406f8d788e27 0x86641988e10432))))) (q (q (q (q (w 0x28410c878d0c7d 0x1c4c2aa85190166 0x1e7c10884f7035e 0x20ac24488331722) (w 0x1ef4306802b104a 0x20bc030882d005e 0x76441a402f9b9e 0x373c417802f078e)) (q (w 0x6742938b82805f 0xc5c6ab86fc8167 0x2384653814f01c6 0x1cd439586db0cf2) (w 0x8c441840e3949e 0x2cc41841d9805e 0x18340158825005e 0x16da015c07303b2))) (q (q (w 0xbe192829914ba 0x29b20ecc647146d 0x38c15886a5052e 0x1cd436d865b1c0a) (w 0x293c39588e1178a 0x10c41d540e38346 0x33fc1e983d70dde 0x13dc05941438286)) (q (w 0x20c401581668423 0x9c0168b7e82cf 0x4962e28124804f 0x334a10cc5931259) (w 0x65438f42319bfa 0x348214cc565023e 0x12264a784318246 0x10422dbc511199d)))) (q (q (q (w 0x184c3ba86db032a 0x170c6be86328823 0x1774121465b88be 0x7e408a83ca8487) (w 0xac41d8d11099e 0x20ec30888530ba2 0xac41d8e1d0056 0x20d4015883b1232)) (q (w 0x3bc08a8b768dfb 0x6ac032802302ba 0x1c4e06f81670f7a 0x1c4c1ea824307a5) (w 0x1dd436386fd0742 0x1dcc52c876b11c2 0x90e015883b0c22 0x1a6e22a85dd0d35))) (q (q (w 0x127412c832d1add 0x175431986310bd6 0x1141b3449d8ba6 0x3474160832d05de) (w 0xf541e6837b093a 0x90c14a83cf0d36 0x17540b387bd0356 0x23843ba86c70ed2)) (q (w 0x19743b98a590ed6 0x2c8c28c86110ee2 0x20dc2e987010cd2 0xac41d8413104e) (w 0x532022c6fd0742 0xf4c208883f0946 0x1145bc8317023e 0x20ac209852b0e02)))))) (q (q (q (q (q (w 0x1cc03083b3105a 0xe8441388371646 0x19e436385d30dfa 0x29643b588e10eea) (w 0xac41d86110ee6 0x20d4015883b1232 0x11622684368057 0x12b43ef88af0ca5)) (q (w 0x28946b789710d52 0x6141b18be112b6 0x29644988129025a 0x1dd436d825b0ee6) (w 0x14ac298876b11c2 0x184c3b488ff0c7e 0x9f4531897080c3 0xbbc17985f10582))) (q (q (w 0x96c363891900c2 0x1dac47087750db6 0x23fc31f852b0a62 0x2a32030c6130ed2) (w 0x1b6c14c407383f6 0x103a0b3c6130eea 0x1814500865b03ae 0x19741a3856d0ad6)) (q (w 0x1dc436d88c911c2 0x227c30887750ed6 0x118418c832519fa 0x341c31e843d0b7a) (w 0xa8c42d889b0c7e 0x40c16085ef0572 0x227a121c2bb0056 0xd0c308831919fa)))) (q (q (q (w 0x1e543c786db1336 0xae415181030486 0x1192121c2bb0056 0x2f9411387b31766) (w 0x1a7c4648343068e 0x1e543c686db0d8e 0x17bc106885b1136 0x83a12dc2c10586)) (q (w 0xaec35287b30562 0x2ffc207c2c10586 0x226c36d869f17ca 0x1f2412d8d0710b6) (w 0x19fa208c2a30486 0x1d2c113840f0b7a 0x17bc42d889b0822 0x90c3e4825b1a0e))) (q (q (w 0x3a444342438546 0xa8c121846081d3 0xdc418680188487 0xc3653a85c684b7) (w 0x8c2188c2c10621 0x3c2118c60b0766 0x77c344866d056e 0x253446740f18052)) (q (w 0x10f46838970856f 0xe52207c63f0c7a 0x4d42b444118a1e 0x10de16184c68827) (w 0x25a425984911729 0x1196199802a889b 0x92224ec6431a11 0x2422263c10f01fa))))) (q (q (q (q (w 0x373c443466d821e 0x73c35a8a948cff 0x1bf660d8d028d6b 0x262a389c51f1705) (w 0x6c4662471f863e 0x1e7e4788d028e6b 0x13dc31789df0971 0xecc27682488c5f)) (q (w 0x20412444ed8382 0x2fba3dec08b02ba 0x1f0412447df97d2 0x922412cc391516) (w 0x14d42294827989e 0x3ac53c4453875a 0x11ee23d89709057 0x5b60bc816d0301))) (q (q (w 0x22520bcc0eb1119 0x23fc647482d9206 0x15e41c985ce905f 0x20c62c885630ece) (w 0x3664492483383e6 0x9d457f82151456 0x16442b18607145a 0xb7c16e8180842b)) (q (w 0x173c21484250ece 0x1cec2b442dd8856 0x176c5164835877e 0x2f9a41bc5cf0482) (w 0x288a41dce151242 0x173c1cd857903e2 0x81c1e083f91176 0x28b42c385850482)))) (q (q (q (w 0x20bc38742078ac6 0x285c25643c191fa 0x20be414802a8b0b 0x31821fdc3fb0039) (w 0x369445a83990852 0x288a429c5910ac6 0xe5c00948af8b9e 0x1e5c5a68406872f)) (q (w 0x241c44a44078f76 0x146424084cc916b 0x169c0d08d510742 0x44425c45a78a02) (w 0xa9443286ce91fb 0x2e7c06f862e854b 0x922317c8c9140e 0x240657188658f32))) (q (q (w 0x12cc6dc84911359 0x242608885111202 0x2f2496c4770ab9 0x60419b88ef0136) (w 0x6bc23b80a10a26 0x133c2ff873a8137 0x11de1dc85350e7e 0x1aaa066c10b0199)) (q (w 0x40c3bc494d864a 0x263c16b47798356 0x13dc50442d783aa 0x2ad448e42d785ae) (w 0x1e42c5811510aa 0x21560ce893c8b17 0x98a48ec04b0055 0x330c0c087470632))))))) (q (q (q (q (q (q (w 0x2c42131c3730072 0x118c51c854511c6 0x238e4708b108a8b 0x4a49ec5ff1281) (w 0x30024a0c5130a16 0x1ac42e496b832a 0xde437b874707ae 0x3ac1e0884490bb)) (q (w 0x1cf464f43c1949a 0x25d63218c5892df 0x8bc146805719b1 0x23b202bc56315ca) (w 0x47c144428d8546 0x80c15582348513 0x25ee181827a846b 0x7546528cf51985))) (q (q (w 0x239e39f88e692ff 0xe56009873d0729 0xa7c14b86a101e1 0xfba078c6c7000a) (w 0x8141f685891b7e 0xa7e48083b70106 0x4ac5508c810db9 0x1e5415d83230262)) (q (w 0x264c68a802b11e6 0x1430386470f7e 0x147c2cc820d0a76 0x1f243238b568257) (w 0x166418383030a76 0x4ae18383030256 0x1dec0fc88ff1a85 0xb42098c635138e)))) (q (q (q (w 0x1b6c550834301e2 0x170c46a40f18576 0x2c44319863f079e 0x3c43c387950e1a) (w 0xb4c15d80050902 0xb4c06f8b1f0646 0x295a078c02b0646 0x1cfc4c08d0d0a12)) (q (w 0x37c07887c9091e 0x4ac3e5832305a6 0xbf43e887c70056 0x8343068943060e) (w 0x2abc56740f184f6 0x126c3bb84e48257 0x140407844e581e2 0x2c442af89cc8d43))) (q (q (w 0x6444708cf10e3a 0x88c50e89cb0d7e 0x37c15d833d03f2 0x88e015832305a6) (w 0x1534392811501b5 0x175c0bd8e090322 0x9d43aa8587050e 0xcf430385630a42)) (q (w 0x1664520802b0576 0x23e46f78a1c81b7 0x11843c382970d8e 0x88c06d87cd1622) (w 0x37c07280ed093e 0x834002827b05a6 0xcf44cc80f10936 0xc8c2cc84e509ee))))) (q (q (q (q (w 0x1fc435087cb0056 0x5ee2f68c3c81b7 0x1c1c3e684a11879 0x18d42af85630f02) (w 0xaec2cc86070262 0xac19180f114ee 0x1f3206dc0db0fe2 0x3c62dd85bd18be)) (q (w 0x1efa06dc77701b5 0x16fa06dc0db12f6 0x16f41278295093e 0x36e3bb80da8447) (w 0x57a13dcaeb148d 0x37c44e835119de 0xac2f785ed0956 0x15cc522856b039a))) (q (q (w 0x291c3c089450e8a 0x22842de824f0d7e 0x2452143c3051636 0x73c26f80650f66) (w 0x3b434f8aa102ca 0x1d2c0d480df01ca 0xaec0ea8a4512fe 0x16f41438c2f0056)) (q (w 0x229440c887b06f2 0x2c6c58280051142 0x3b43d94287860a 0x32940e784df0252) (w 0x1b1c5508a1d05de 0xd460ea82bb000a 0x103a250c1350491 0x14ac2e184ab863e)))) (q (q (q (w 0x18fc31886b50c6a 0x1e543c382bb000a 0x36c574828689cb 0x174c0954287860a) (w 0x238432e8b970bca 0x16f43c6879111d2 0x1440f881b0c7e 0xac4948adc8b7f)) (q (w 0x4a432a45d78ce6 0x174c17781d307ee 0x7f4363869f043e 0x23a43ca80771346) (w 0x1cbc31f87af16a2 0x16fc2eb88ad10fa 0x146429984550576 0x19cc64d8ca90056))) (q (q (w 0x2c6c58280050c86 0x2143d645bf860a 0x5cc0b28b1d0e72 0x16f415d897f01be) (w 0x206443d8a0d06f2 0x13f40d485bf1142 0x2c6c14384f70a0a 0xcf406d8305160a)) (q (w 0x1ac2d58882850f 0x137c3d989151476 0x1d2c34f8aa1039e 0x25fc2b980e501da) (w 0xde415d80050b7a 0x1f143e685bf83aa 0x19cc24e8a370056 0x1f443dd87cb0c86)))))) (q (q (q (q (q (w 0x22d4143c0db050e 0x73c26f8d228baf 0x1b1c55080731736 0x14522897f0e96) (w 0x1ce0ea82bb0b7a 0x5be2eb864302dd 0xa1c0b7830509c1 0xc448894e82df)) (q (w 0x24c467883d1079e 0x190c3104287800a 0x138453287ca89c3 0x181c182862489c3) (w 0x272439a45d78c86 0x16f43cd862f0f1a 0xbe401580db0f76 0x1f3432186070c4a))) (q (q (w 0x175e2c885d70f8e 0x1afc2f2ccef07c1 0x206415d879b0c5e 0x2b4c58346a18b7a) (w 0x42c2ba87b706ae 0x1894350802b0dbe 0x1f2c44488a1060a 0x5bc27085910bae)) (q (w 0x22220b7c0db0c0e 0x101c3e444e1916a 0x14440e483db035e 0xac15184610632) (w 0x36c3dd87cd192a 0x1f3464a802b1212 0x20c21edc0db0f76 0x161c12081f913ba)))) (q (q (q (w 0x1a6431e85d1145a 0x181c36886d511fe 0x16da2ebc5910ac6 0xef40538c9708e2) (w 0x1a043018db104de 0x12cc0c084b908a2 0x1444088879902fa 0xd0c1a383190322)) (q (w 0x164458d83090bae 0x181c15183db0ac6 0x36c3dd87bf1332 0xb7c2d98d58814f) (w 0x31842bc818903e2 0x4ba1edc5910ac6 0x24941ed82dd0482 0x4be2c885630c0e))) (q (q (w 0x181c5168aff00ad 0x15521edc5910ac6 0xf640be8a5709de 0x31841d78d4f0716) (w 0xb7407d8b8706c2 0x36141ed82411b3e 0x158c06d8607025e 0xb2a0becb1b0b22)) (q (w 0x1ffc295890b1a3a 0x1974262863f1a0e 0x1b5c3e488ff0d32 0xd1c20386d10daa) (w 0x143038191035e 0x1eec15185910ac6 0x29c0be831d01b6 0xc8c01583190f96))))) (q (q (q (q (w 0x3c20bec16f0f7e 0xd0432f82dd839a 0x6440d787970276 0x36c3dd87c50546) (w 0x372416e82ca8277 0x16442b186070ffe 0x1a6406d87bb0546 0xb2e36b865d0daa)) (q (w 0x106c10f80650179 0x7c40f681890736 0x16ec0788c61039a 0x36c3dd82a30b22) (w 0x1efc16586d50d32 0xd0c36988e10c66 0x36c3dd82a3014e 0x2f63df85910276))) (q (q (w 0x36c05e83091635 0x1f244658008817b 0x1efc0be80bd0bfa 0x5bc3e580db0f76) (w 0x36c71287ba817b 0x4ee534863e81e3 0x1e34002845f0316 0xa342de8a01086a)) (q (w 0x3c4192831d0ea2 0x1efc3e880bd0f9a 0x3c606d87bb02de 0x14645f78bf70aa9) (w 0x6443e286b70c7e 0x280422a834701e2 0xa8c36987510f1a 0x1f3406d87bb0b7a)))) (q (q (q (w 0x1efc3e580a7017a 0x175440440f182de 0x5f61518005134a 0x2f43e680f111c2) (w 0x36c3dd87bf0fa2 0x5bc3e580a70f8e 0xbbc21b82f2814f 0x98c10b40bd800a)) (q (w 0xc6412381050302 0x3c62b381d50f36 0x6f45f184c90e29 0xe041bf86a50abe) (w 0x1cc19388d30eb6 0x142b3879b15ba 0x1ce15d85970906 0x7cc11783f90789))) (q (q (w 0x22bc239838b0ece 0x158c10a82411b3e 0x2b0401580731092 0x203442686070b2e) (w 0x2222039c843108a 0x218c01541bd920e 0x29c3038323042f 0x98e0b78647108e)) (q (w 0x98c2308a371141 0x36c40c82a30c8e 0xcea131c16f108e 0x89c1bb42cb8576) (w 0xcee6dd834285bb 0x6321a0c4a1137d 0x117c09d437792c2 0x35bc3bd8b2b11fe))))))))) (q (q (q (q (q (q (q (q (w 0x16bc2ea85d302fa 0x11844d28639064a 0x4ee15180050b7a 0x21417783770f5d) (w 0xae4163811506c2 0x1de43f18c4f02ca 0x4ee09d81ab0206 0xc644bb89890fb9)) (q (w 0xa8c09d888b08c2 0xc64230413b859a 0xd840428b251b76 0x1de46278165058e) (w 0x4ec40d81ab0206 0x218c58280cd031e 0x266430382cd1582 0x98c58d80db02de))) (q (q (w 0xf7c0af4085814e 0x29543c381910d8e 0xb4c06f85bd1622 0x7f4547413b8646) (w 0x18fc31e8a1d0ba6 0x3241b0c8d7131e 0x1b4436987870f2a 0xa8c38d82cb13fe)) (q (w 0xb4c09d88ad1036 0x21401582bb0646 0x36c05380051636 0x3242d68360810b) (w 0x1b4436987870f2a 0x1c6c16589ff1076 0xb4c15d80050546 0x6ac134413b8646)))) (q (q (q (w 0x206c2b185910af2 0x18d458885bb09ee 0xbfc015832317ce 0xb44683869086c3) (w 0x2a8447f88f9143a 0xd843c3877b0d8e 0xc8c16980df0276 0x21417f802b0576)) (q (w 0x5bc0538263000a 0x2b74421408581b6 0x16f43c688ff0c5e 0x8c4039413b8f36) (w 0x210c2df88410b2e 0x20343cd831f109a 0x1554236844c80e7 0x1cc288810501e2))) (q (q (w 0x18f468385190ba2 0x20340d5813b0c7e 0x29c13180db010a 0xec134407382de) (w 0x10a43b381ab03e6 0x90451188af084a 0x158c166849b042a 0x174457d403b8b22)) (q (w 0x90413a8a2d03f2 0xec42188531066 0x1cc42485630b22 0x36c04282cd0c0e) (w 0xee0b780a704c6 0xde4039c5bd0149 0xbbc47186be814b 0x275c08a82b90632))))) (q (q (q (q (w 0x6ac08187e30ef2 0x210442180a509ee 0x2c6c58280cd1092 0xac6e08ac110c6) (w 0x98c4cc86070076 0x36c0b78085014e 0x3e4209836a8077 0x123c4c08c6b193e)) (q (w 0x157c47f8d7e810b 0x37c65289bd0d62 0xaec25884b306e6 0x373c42240a783aa) (w 0x212409d88de819b 0x191c431802b146e 0x36c40686070a76 0xc9c3b140f18076))) (q (q (w 0x4cc4df413b800a 0x31fc445416f8682 0x37c0b9421590fa 0xbbc08a8aa1194a) (w 0x1fec01582bb0d8e 0x13dc2808085102a 0xc140038b1b01b6 0x5ce01d88df0f2a)) (q (w 0x25cc36f87b7166d 0x5cc6a54231860a 0x8520b9c03b0a4e 0x1b1c2f242158936) (w 0x13dc01582bb09ca 0x85444580850462 0xec0b9881b115a 0x1c58d80db160a)))) (q (q (q (w 0x2c944134085860a 0x26ac08183331516 0x21743c141738352 0x35d40488631087a) (w 0x118c28085bd0342 0x1e64626813c8123 0x13dc0d483e1020a 0x21f448388770a9e)) (q (w 0xc1458d808510f2 0x225a0d0c305160a 0x241c40b889b0122 0x2c6c042803b01b6) (w 0xd5a10ac1a1060a 0x1bfc0068575027a 0x189458d86df0216 0x28ba118c3050c0e))) (q (q (w 0x98e015879b0c5e 0x373c40b88870462 0xf1c04280db0b7a 0x3c40d0803b042a) (w 0x6846e788968343 0x3c41828b1b010a 0x340430186ba810b 0x1f22078c3330222)) (q (w 0x2443e385e30c9a 0xec3e880db0f76 0x2b4a0d0c0851b9e 0x1e0406f874513be) (w 0x7542de8a4706aa 0x1f1c0d08262842b 0xec3e885bd0122 0x24606d80850f76)))))) (q (q (q (q (q (w 0x68627b8a9d0075 0x8c62c882f916b1 0x2494280814915fd 0x181c3e385d10ac6) (w 0x31942c8808501b6 0x20d41b541498076 0x123c6358da50f32 0x16442b180db0c0e)) (q (w 0x1efc3dc82310292 0x118c6e787c9078e 0xec04280910f9a 0x3b409d40918342) (w 0x16f41aa414981ca 0x1f341ae802a8343 0x1eec58285fd05f2 0x1efc04887c501b6))) (q (q (w 0x8c601d80850a02 0xec1188a9f0f91 0x5243304231810a 0x1e6c08a82bb15ba) (w 0x1f342ff84d30056 0x17f426283b305f2 0x8c448387c9160a 0x36c3dd87d10c0e)) (q (w 0x2143df80910f8a 0x85427b80a68463 0x305424787cd0a32 0x165c06d87bb0bfa) (w 0x2c1417c802b0076 0x2443e282310f8e 0x9ea10ac0850f7e 0x157c053856d09ee)))) (q (q (q (w 0x323c2e882090bfe 0x16f43cd862f0f1a 0x20ca053c51f0b2e 0x36a44298c6104da) (w 0x1f2405387cd071a 0xbe40158b19042a 0x1f1411887c7160a 0x2143dd87bf0122)) (q (w 0x1f82042c03b01b6 0x373c3e440918922 0x8265628766814f 0x2b0210ac2831685) (w 0x225c2c880a70c0e 0x16ec41d42319b9e 0x67435981cd0af2 0x8c401582bb0546))) (q (q (w 0x205c44b85630b22 0x21401d80db1b9e 0x2c1463685ea8463 0xac36b82ff0cba) (w 0xa8c64a85bd068e 0x36c40b8231014e 0x29e01d8085033a 0x29a118c1030055)) (q (w 0x313c00d40a79b9e 0xbfc54581031512 0xec29d89568037 0xea131c085067a) (w 0x29c1318085105e 0x29c4f687ba814f 0xec042819d01b6 0x21649e84c48077))))) (q (q (q (q (w 0x29e151846310a9 0x36e40983791029 0x6e0d3801b0055 0x382a131c6471a11) (w 0x2f202bc59700ae 0x1eca134c6c71642 0x1a7c5bc82ed17ca 0x1e1c31c83250d8e)) (q (w 0x5f42de84610486 0x90e151889b000a 0x18f42e88c130b0d 0x2ea436888d711fe) (w 0x205c12188970ac6 0x1fc401d8845110e 0x181c2cb862705f2 0x25046a7836c8487))) (q (q (w 0xd066cd8bd884f7 0xea1aac1fb1c0d 0xd8601582430b96 0x23841778d071bd9) (w 0x1b4436988d711fe 0x26da1bbc0050686 0x189c17c824306c2 0xd8601586070b2e)) (q (w 0xd841bfc9071029 0x90e01582430fe2 0x15e2cb805717e9 0x19bc363806d100d) (w 0x1f5c39186d10ef6 0xd86241812718f2 0x27a42ed828f0181 0x294c14580c0851f)))) (q (q (q (w 0x25c1478589020e 0xfbc02b842700aa 0x152c2a683410c3a 0x13343238bcb08ee) (w 0x13141d980850bfe 0x1fc401d813f0486 0x165c31382f91a12 0xcd202bc02b0c0e)) (q (w 0x21ac02b40979b76 0x44c1b741078056 0x165c30382151b72 0x3772121c4930bfe) (w 0xa2e239846d135a 0x8bc28783af0025 0xa2c10a824306de 0x41c2ff84910926))) (q (q (w 0xac3f88607000e 0xfb202bc0570b2e 0x372a083c3b70506 0xbe413140138026) (w 0x8be30385970c4e 0x45409380851129 0x90e0d18712810b 0x15e0158057045d)) (q (w 0x2252042c0850075 0x8be40c887b1a1e 0xe6411781bf1c31 0x120424784b906e6) (w 0xe841248b930226 0x6fe3f687f10076 0x204c40d81a30a89 0x2ae4261422f901a))))))) (q (q (q (q (q (q (w 0xa3e02581270a3e 0x3894450422f845e 0xbe411788471032 0x247c1738bc90632) (w 0xfc3018481091e 0x1fc401d8b930226 0x6fe3f68249037e 0x6fc006839d11f9)) (q (w 0xd54230422f8b22 0x49c15188f51466 0x206443d88951142 0xec0028847114a) (w 0x49c48243558b22 0xd5414788171472 0x1204247822f081a 0xbe42c887f10076))) (q (q (w 0x3082117c6070c4a 0x6fc006822f0222 0x180c62a422f8b22 0x187c147c1111842) (w 0x6fc00687f1045e 0x373c44a41bf8b22 0x8bc08d8e18845f 0x189c17c89b086df)) (q (w 0xb7c3b343818c0e 0x6fc1c0439b8972 0x12cc16f8830837f 0x36c413a84910482) (w 0x158c22883bd00c6 0x2c6c1cd80070fda 0x25c06642758b22 0x15540c881af023e)))) (q (q (q (w 0x2b9464b844703f2 0xbe413a81c51c16 0x16442288b1b1982 0x1fb401d86070ac6) (w 0x25e0df80070fe2 0x20344208af519d5 0x1e5436d833a84eb 0x9d442242df8c7a)) (q (w 0x7d4173831905be 0x17444f48241017e 0x17403185871b16 0x187c14181c50742) (w 0x3417c803b0c0e 0xfe420d84270a72 0x12042ff8373073a 0x308425c80910c06))) (q (q (w 0x1fc404b81110392 0xac02b800d037e 0x29543938d1c80bb 0x1b44369892911c2) (w 0x2fe00283450df6 0x9cc05f819111dd 0x49c2178319065e 0x225a05fc0070076)) (q (w 0x1fc405f88171c4a 0xe400980cd0632 0x123c25c841105ce 0x44c01f86030922) (w 0x1fb402e82491726 0x15c0df82f9012e 0xfc5e4405d8056 0xdda01fcb930226))))) (q (q (q (q (w 0xfc14740bf8546 0xac3f8809700ba 0x64390403f80ae 0x25e17c80f080bb) (w 0x189a066ce191129 0x25e30382f9012e 0xa8c2de845f1655 0x21ec450884706aa)) (q (w 0x9e430d40f19032 0x3c412188411092 0x3082078c03b019a 0x3c42478cf71c02) (w 0x76437f805d1362 0x25c088850d0a2a 0x181c01f84f70a22 0xac3f8803b027e))) (q (q (w 0x3544450403f80ae 0x206a04bc88910f6 0x12c40988150b4e 0xd24176404b8976) (w 0x17c424386bf0d2e 0x22940028097049e 0x18e401d887b00f2 0x22242c888a10b7a)) (q (w 0x17542e640978546 0x211c15189a5012e 0x222445288191142 0xec00286070096) (w 0xfc02b85910fe2 0x378c33a40978056 0x210c44581a3029e 0x1d840938079120e)))) (q (q (q (w 0x25c066837f037a 0x15c01587f10076 0x201a04bc591007e 0xec09386d90d8a) (w 0xe9c0fe8d92819b 0xec36386ae81e3 0x31c25b828c837b 0x6f439187590f0e)) (q (w 0xa8c078800501e6 0x1df45f240c78076 0xa8c01d80c716f6 0x2f9405e40c78b7a) (w 0x1c440dfc32501e3 0x19bc33a8a1111ae 0x49c0638a6b0ce2 0x31e2de82a30076))) (q (q (w 0x19c433b88e10199 0x31e41e485ea819b 0x6f424587230eb2 0xec151800501e6) (w 0x83a0dec37d0b7a 0x33453581bd03fa 0x49c00280c706fa 0x210c445888f0076)) (q (w 0x31e2c8803f120e 0x3360368ab317c9 0xfc02b80c70ec1 0xc941348786818f) (w 0x11840be8639134a 0x2f920dec2a3000a 0x5f40de87870d3e 0x220443e803b14fa)))))) (q (q (q (q (q (w 0x1c620dec2a310ee 0xf540a881390876 0x7f44f3864f0cba 0xd1c5fe86d50dae) (w 0x4e61518079000a 0x144c6a7850b00b9 0x3a6074889683b3 0x129202ec01d00b9)) (q (w 0x174c22f817d11c2 0x16f44d283310b5e 0x181c1518379000a 0x6bc496417d8076) (w 0x2c34679805c841f 0x542121c1af041e 0x279c32783d30e32 0x2ff422c86d503fa))) (q (q (w 0x1e40028139068e 0xbac6b142698546 0x193c1b3814f00de 0x1b5436d81fd1536) (w 0x2ff4134845f08b2 0xa8c0ca8139068e 0x1e4002817d115a 0x233209cc03b037a)) (q (w 0x1b5446b8699023e 0x141a38bfd0da2 0x222c447803b00f2 0x4e401d81950546) (w 0x5f62c881bd0273 0x1e43d08df302ad 0x16e412141578076 0x120439f426999e6)))) (q (q (q (w 0x13dc2dc8d5104e7 0xa543a8883884eb 0x17b424f83671602 0x17ca13cc5050b7a) (w 0x1c62146c56b0e8e 0x1d4454084a91072 0x1d244648a590e2e 0x2a0458a88ec851f)) (q (w 0x275a16fc6f30ea2 0x238c14a831901be 0xa342af82df05d7 0x16f413a807304f2) (w 0x1e430382690c3e 0x10dc0fe81f902ae 0xec5f2840903a2 0x21342c888490fe2))) (q (q (w 0xbac34b8adf000a 0x55c134861f04ea 0x1644424803b0322 0x2d745cc428d8fe2) (w 0x1bcc3c6828d05bf 0x9a430f827505d6 0xec42487f10322 0x542146c59102ae)) (q (w 0x1bcc0a78a430286 0x50e03c80050ce2 0x9a430f827505d5 0x6bc2c888490fe2) (w 0x21140ab828d0286 0x5f442188411496 0xec01f8057018e 0x31e04b85910056))))) (q (q (q (q (w 0x25c0d782890f39 0xfc06d803b1026 0x1644063881b00ae 0x20320a1c02b0fe2) (w 0xec40a88131722 0x31c40d8057007e 0x53e01587f10b22 0x13dc121861f05d5)) (q (w 0x20544098097049e 0x164440d8057007e 0x1fc40a7879d0286 0xf3204bc0c70056) (w 0x1d4437984591072 0x13f42428d508287 0x50c56d845f07ee 0x1bc37786f30b7a))) (q (q (w 0x207c00280970ce2 0x36c01d88151026 0x31c40d8057007e 0x12ec01587f10b22) (w 0x31c01d880d032a 0x2054279802b0fe2 0xac3f8803f018e 0x25e28080e280df)) (q (w 0x2c22063c03f0cfd 0x181c103886f0ba2 0x31a071c2a30076 0x38c42240c7920e) (w 0x147401d80c701d2 0xac3f88057007e 0x6fc43e40c780de 0x249434c86c1017e)))) (q (q (q (w 0xe840a3852d0a52 0xd84151812711e6 0x2104440887910ee 0x14303851d018e) (w 0x1fc401d803f00ae 0x204a05fc02b00de 0x133a063c7f1037a 0xe5c3b340e38e76)) (q (w 0x644097414783e2 0xa8c00483470632 0x17446098a04825f 0x1b4446b88ff0c7a) (w 0x26c423b8cc1025e 0x158c40986070c4e 0x1fc401d8841018e 0x27042f38a2c818f))) (q (q (w 0x1c9416384970d92 0x1c18981470492 0x330430387f108ee 0x92c516412f8ac6) (w 0xff436485e70c5a 0x158c1248d59058e 0x20da0a7c607124a 0x7c40a3857907fa)) (q (w 0x330409784cb029e 0x158c323892508ee 0x4be52087f10c0e 0x1a209cc4bb0271) (w 0x4e440f88151016 0x1a63f8803b000a 0x9e42af828f0ad5 0x7e40fe85d10b0e)))))))) (q (q (q (q (q (w 0x1447a80cd134a 0x33603985bd00f2 0x1b2c3a586c70e85 0xb7a09ccaed1986) (w 0x1b0c36386f70f2a 0xa6c09c81d7017a 0x212452580cd0526 0x1a4406884d1086)) (q (w 0x181c01d84bb022a 0x1bc05f80c7025e 0xac3f88057007e 0x2e5407d809a819b) (w 0x11dc18988c302ae 0x211c40688431496 0x181c01d804b027e 0x26e3f880c7025e))) (q (q (w 0x26c063812f00d1 0x1bc01f8057019a 0x3282034c0bf0056 0x1be5b88a4309fe) (w 0x2a04353804316d9 0x275c379814301f6 0x141419981ad05d6 0x1cc3d684f709fa)) (q (w 0x20641bc85bd163a 0x21ec4508889114a 0xec00284bb0096 0x18943218b1b0fe2) (w 0x190c1b7860705f2 0x1a417c8b1b0c4a 0xac3f8803b0c0e 0x38a01fc03f00ae)))) (q (q (q (w 0x158c104404b9bfa 0xc6457e40578b22 0x232447182951986 0x1404052406986f2) (w 0x25e002809680e7 0x18c2009c0190025 0x347204dc0bd0b8a 0x24c44a740bf8ba6)) (q (w 0x3360a28818818f 0x26ca071c38f128d 0x2614554412f8636 0x71a09cc4630a4e) (w 0xac4178814591b2 0xaec00286a50f66 0x2284066887a828f 0x13dc32c834e819b))) (q (q (w 0x47c0a28d02829f 0xecc15485fc828b 0x7ca0abcb1b0b2e 0xe2c02b841f15a2) (w 0xf6c12088af1446 0xfc166864712f6 0x5f651b85630b2e 0x2420dec2c907f5)) (q (w 0x3c0be839f01fa 0xb6c1ee41bf803a 0x181c31384b1096a 0x221a0ebc4990b2e) (w 0xfc01d83c10eca 0x2c41148950840f 0x32dc10340b18b2e 0x4fc18480b109c2))))) (q (q (q (q (w 0x165c01f82cd0076 0xfc37e803a8163 0x120c63a8adc840f 0x225440c80851142) (w 0x13141d082071112 0x75c058897b0e2a 0xfc00e81bd037e 0x165c303862702fa)) (q (w 0x2c66b58adc810b 0x2c444484910cd9 0xfc44a88191142 0xdb437e817d0076) (w 0x1740e284c5076e 0xfc01d897b000e 0x98c04285970c0e 0x2c610a8b86810b))) (q (q (w 0x191c341897b088e 0x181c6848085075e 0x31f40d040858b2e 0x1404526884512f6) (w 0x2254443889701d6 0x13820d0c03b007e 0x5f40d0803b0236 0xfc3cf803a8237)) (q (w 0x181c1d984cd0a32 0x68628c879e82fb 0x225a0dec5ff02f9 0x3441b541bf8ae2) (w 0x3462588c9f09ea 0x1bf444a852f0f3d 0x2140de803f0076 0x34244bd8646810b)))) (q (q (q (w 0x75e4fa88f8837b 0x12c448085ff020d 0x181c08d83890a2a 0x12a083c0850b2e) (w 0x181c08383b30a6e 0x2141fe83f90b2e 0x357c0eb404b837a 0x235c47086d11c2a)) (q (w 0xec09380b70d7e 0x3ac1694085807e 0xc8c0428887016f 0x21601d803f14c2) (w 0x245c2c484bd0bb5 0xedc10280830806 0x14441ad8901053e 0xfc1668b050612))) (q (q (w 0x12c2cb803b027e 0x123c0be4085810a 0x17fc0d08016820f 0x41c01f803b0e2a) (w 0x165c04283b302ae 0x216239805c802f 0x5e025849d002d 0x14242878db111d5)) (q (w 0x37945338169125e 0x1cfc00380170c0e 0x4dc67b404b891e 0x181c007800d12de) (w 0x3e247803b027e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(3,163),(4,175926223011881),(5,77379554359465331444269218),(7,1121523315238412421),(8,7647235979974953857566209170972725),(9,981900731069595794),(11,16711999689),(12,119860593524871),(13,9187446906749612204084),(14,119860593524883),(15,14942245541958624911366),(19,544973491284549637),(21,1474612),(23,454899299512557600),(24,8117526773515532419205),(29,16711999512),(30,70126147164364328548991125),(31,16711999540),(34,126457260597391),(37,9187519003931237343445),(43,1121523316177871012),(46,14631420108),(48,4464589494132356431937),(51,10330361342607443001351),(52,15385413319317783224393),(54,10330559509787341668357),(55,3925312288806579684725954546577597605576122386),(57,55531847458889),(58,2693530893281627635729),(66,1013429776953229513),(69,905311496300576901),(72,14698586260),(75,3911146639524423540761),(77,114859390322147612306882564),(81,990910129817165977),(82,55531511914569),(83,53331213426729),(84,8302025731202339782804),(85,2150175607069564678944540112306220),(86,25501900845),(88,609136625549358433674800447656),(89,6510313537),(90,1031445275377049801),(91,382841706481360921),(94,11437458731452430729220),(95,4095668126205356752942),(99,1032474032692810695355735900166),(102,564568365139486111591265902617),(104,5071152112789361026919937648795782),(105,571997517233660919837176782980),(106,544993835538194457),(107,1031445275242733715),(108,29058572313),(109,7822320299544079278120),(110,15385039471619370197028),(113,30528513198035832360173588),(116,68916667879307815548166169),(120,6288279869675535454833924760608790),(121,25389877416323669033009156),(125,12147925126),(132,7859245309593845407878),(146,202315508588585),(149,7707583076475975388282831354896430),(151,2398342471100670410772),(152,74357498236005660387409970),(156,6510157849),(157,32038784961277988551409668),(161,1873556823916224580),(162,382846104058011673),(163,144293848102692641370713890090665956753412),(164,32039670441028920833007637),(165,8539156908491013134474557767491606),(167,4482907749202930784761005853556756),(169,75263823593770421912248452),(172,13134568224770857869357),(179,544993833457819673),(180,9187478468785342161058),(181,8120606745),(182,6936813529216345849996),(183,8523395679379461972100),(184,15906472125),(185,968380035106250905),(187,1585320400450560032),(188,1035944466084732949),(189,3726656679689344000053),(191,123708816695429),(196,116561655931021),(197,202317387800623),(198,175926222856209),(199,9187491968584946090036),(205,8449455562006065258644),(208,14965710873),(210,24181209923185865121734664),(217,12544240880419607224340),(221,8120606758),(223,107602810624823810203353124),(224,1040449724912705683),(225,1585320401323089945),(226,9076843046387410649286),(227,84627943648308485461057558),(228,123709488275637),(229,96718530158654020435312665),(231,1387137825644060713),(236,15101305038),(238,10773132750418941878276),(239,10773348923201055662084),(240,732948758531360015135107252228),(241,66526963572796),(249,810742502202318980),(250,1026915284316102788),(251,4706083584322330994628697534021797),(256,1324083581899038726),(259,16711999585),(261,126455716831366),(263,1153045214430601361),(264,14831853633),(265,1108009767241400475),(266,74357498236005668173193351),(267,1153058410314539060),(268,69823915650907828651458728),(272,8120885301),(273,1878056575655551029),(274,10773132750418941878293),(275,1603336999258267693),(277,292766964685078548),(279,15034138720),(280,10268876852),(282,70126220802706440843501732),(283,71637415020244223690834056),(285,69823915677937124003561619),(287,1806001728584532012),(289,1153045214430683281),(291,123709353918617),(292,9798992004),(294,7859218300090709098629),(296,125908847075461),(297,102266259734690),(301,9076811512392852275335),(303,25300475949),(311,70126147164347284642439316),(313,1040455223410810963),(315,7674750867053080682629),(317,8302030241950000758918),(319,15680227885003563122702),(320,574474001627504458328219648134),(321,9076843046387410083975),(323,8458027278237356873600597689278470),(325,68010121084113462272213138),(330,1878056575655550996),(332,11806461201007570853913),(334,75264118773201901591314632),(336,968389928563171462),(338,3984857030433857282065),(342,66524815949849),(344,1787965337627713540),(347,544982288182976537),(351,51177427936563469212387987540404125700),(357,1950094376806293545),(361,35738154868756),(363,15385543879723760132137),(366,3969679664935280474793129573946818689151483950),(390,500913258204175573393513694477280084017156),(392,229252201406490),(393,1108009218089869462),(394,9445746397715535364256),(395,14647043593583743614985),(405,8117490733720645304465),(406,227055728476219),(410,292760366608547862),(412,7416419872882147139732),(416,8560302679977648242821),(422,208914457780309),(424,15975357804924014862377),(425,1112492474403037348),(427,9482495732737499103368),(428,32038674249289998237229062),(429,123709353959557),(430,454914143456403476),(431,557140121105158536195325837472),(433,262470492295739760873408970758),(435,32039670540121858879045636),(436,26374602851),(437,887298196832829572),(438,896305396087570564),(440,1108009218089869447),(449,1022568698620777765948815884292),(450,462801633311871894194208710472142482882564),(451,8121057372),(458,981901830580764805),(462,1026932878649892996),(463,1026937276964839556),(465,66526963794000),(468,53332488618016),(469,1468220762757849094),(477,999917328669024391),(481,1035941177416278150),(485,8120483862),(487,26643038307),(488,27381235811),(495,20804984885),(496,959372835851280534),(497,1108003719121936531),(501,4706086072896905533686336147751077),(505,1108007568822427783),(506,1013422626838839429),(507,15053020595190753755202),(511,10330721634975880478728),(512,932334193106534532),(514,1040453574143418518),(516,10920801280799883427865),(517,123709890871459),(519,115456326888306464944242732),(521,1040449725516685447),(522,25501999173),(523,1040457422299537541),(529,70126110248358183530209478),(533,1941645),(536,1261048029516038151),(537,25636249679),(540,25636233287),(543,544988887400505424),(544,10810269458237556883522),(549,8560320698773063147653),(552,574473397570477072627467960454),(553,71939388270291888180371598),(555,8449626711438101291172),(558,1585320400316342304),(562,12953559092),(565,7464758662494753747337017844695056),(573,69288159465800236891168511194678378542),(575,1008928926104912016),(580,6896712543703496560642098813149204),(582,14757823148216879308818),(597,945818229869006560823437860908),(599,123709488275604),(607,25300869212),(608,15034212557),(611,14295408774),(615,122060220711062),(618,1013428127551529110),(622,9187487476534352683215),(623,169328750534692),(627,1076486219453022409),(628,117111143178387),(629,9076807008792956420246),(630,69823399119555766512722052),(632,1720498767479308448),(636,7785431311701242953865),(637,58488181990143065556479070402932736032),(639,1585320400853245984),(643,262472305979671137239970709570),(651,812187196398699354197279703046),(656,1040457422433755271),(658,1585320400517718048),(672,841887784256970507512711421961),(673,12101424440460393521157),(675,574473397090807682966138028164),(681,1603336997244870692),(688,26106167395),(690,175926223011865),(692,1040449725516660871),(695,1008885487811174433),(698,7859141737247776252037),(703,136353804877944),(704,8302030245798761529416),(705,1044961022799651012),(706,1481734860644581396),(708,1071984270166769830),(709,4990005140187388196255666880643097),(710,1031423831812808851),(724,186923084324932),(725,14647097636781151133702),(728,8458787373421662564530123048501298),(730,479164097754709432659233210419005488365593),(735,3911164653922932924457),(739,8032745358954830512807285652668457),(743,15906472108),(748,14698586308),(770,520014602449187916907711943316103573749804),(780,991329),(788,9150598491436268126368),(789,4464598510128979419209),(791,126038375494244780919398441),(795,32644649999299481734447124),(797,8120606765),(804,208915330334811),(805,9445746393866841890961),(807,3449113),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(811,8449455563656137965702),(813,14021182863018228719649),(814,3481969),(817,120960709206169),(818,3481873),(819,262471398731606831842753298436),(820,3252501),(821,1121523864993964185),(825,1121520016703365301),(828,3547417),(829,29058572310),(830,990895282383364229),(831,14363033684),(835,3252517),(837,210031417614384),(839,3252519),(841,3350823),(844,3449129),(845,14020538927991946600529),(846,7895967656007152246870),(847,3547433),(849,14352044320389790793794),(850,1783483730447679532),(851,14499618272979467206722),(852,1819512527466643500),(853,1842030525603495980),(854,14942340130748496445506),(857,292763116192956448),(862,2548009),(867,3547447),(869,32038895677780574549164076),(871,1333088032106160145),(877,3547457),(880,4021795574920931483652),(881,8449599694789079015572),(882,119996218156275477900369937),(883,8043748802220925706402),(885,3252551),(886,10330559500991047294984),(890,8560329705974398599375),(891,3481929),(892,1108007568822427798),(893,35738087587862),(894,6509994009),(895,1026937826452086931),(896,14610298737421724516418),(897,229254953082957),(898,229254751731762),(900,14647012054643396198404),(904,3481897),(907,3514709),(908,212951379308764085510406840326),(909,175926222954537),(911,66526627979317),(915,208913585365052),(920,9187514494832574906515),(921,756685010740740136),(923,8560329695528098078856),(927,1040455223410835663),(928,64987400661665223802036359),(929,170428396429334),(934,963850593599782998),(937,13134536697925339521029),(938,1040457422434017446),(939,126453636186244),(941,227055728476210),(942,846764701010518156),(943,1008886589873487968),(947,1121523316177797284),(950,544994933439070225),(951,114856402431550014348230716),(959,1117012568181407864),(964,3137893),(965,2150165700526935801829222154354732),(972,14765695123),(973,55529364168745),(975,6308667417),(977,1031441426146336915),(978,25703104534),(985,262463237744544753136515039236),(990,7416311777694326096018),(992,7933005276386017091719),(993,712757),(1001,1819512526996881452),(1005,208913987936333),(1007,1013422629590401145),(1010,66524480446484),(1011,7707583076475790920836596164313132),(1012,8449437547607555735699),(1013,9150490359409638965264),(1014,120960574726291),(1015,74960817064825511073480744),(1017,1108003719121903763),(1019,544991083806138388),(1021,8412706195644597207193),(1022,8301994201055870787732),(1025,1013427026496077977),(1026,208914457567291),(1032,66524816048160),(1040,1333091880732368901),(1042,7933005276387426435225),(1044,6510092341),(1045,13909259409475521249305),(1046,123159664599136),(1050,609136625549358437523694878855),(1054,8302025743298712567953),(1055,63144617609231732923879264087680909334),(1063,6287809440369762416709180925820934),(1067,123160269398222),(1068,8120705041),(1072,959382179619250228),(1074,120960574341252),(1076,20804157465),(1078,175926222725137),(1080,1031448024021835924),(1082,1116972980930379896),(1089,1783483730447704105),(1096,14610298739071461736514),(1102,7121289988698641997972),(1107,8296198800007641838038299002945542),(1114,123159664394325),(1117,1044961022799610052),(1118,2892057),(1119,846777897163497605),(1120,1013411081496887317),(1122,544953148775759880),(1123,114906213613616),(1124,3416421),(1127,1387155418501259289),(1128,106115020243097),(1129,3383639),(1131,3383607),(1133,18858000406),(1134,46732801212441),(1135,3129441),(1136,3416445),(1137,27985223740),(1138,486442092378947664),(1139,4685801187111571103467229456957588),(1140,6308667430),(1143,8117549265121833009292),(1144,2547806),(1146,2693440830086247030806),(1147,20737073177),(1148,20804182038),(1149,20804460597),(1151,3383679),(1153,991319),(1155,712789),(1158,274854728687051448666814791724),(1159,3726481021160122425364),(1160,833250051756654632),(1161,8121073758),(1163,1031448024424554697),(1164,991342),(1165,1013430326977274009),(1166,8412152194057900466201),(1168,3121473),(1169,53332421550112),(1171,123615100264526885496700934),(1172,3383390),(1173,2629726),(1176,3416405),(1177,8707894651363880632489),(1178,495449291633688608),(1179,70126147164360480325681288),(1180,3514721),(1181,50581897388064),(1183,32946955232168386186657838),(1185,833231906056503320),(1188,833265441161150488),(1189,1013427028241260745),(1190,15089914069593136513070),(1191,841831266642862133021270769670),(1193,115456326901822211628679212),(1194,999917328266346631),(1196,2629753),(1197,66524815949856),(1198,963869838073323654),(1199,60477501997088),(1200,2629943),(1201,1112492474403037332),(1202,66524010545172),(1203,170427658133519),(1204,117111747322004),(1205,51681409073177),(1206,169328347742228),(1208,262470492037476332793191841836),(1209,140754200223928),(1210,1121523315909337257),(1211,103366442524819),(1212,959370087072440467),(1213,136904701386921),(1214,7933005284632488460420),(1215,3726548576804404535316),(1216,120960709206164),(1218,2891870),(1221,8120926268),(1222,1044947826982305928),(1223,3416373),(1226,7895931627206777421888),(1227,88520954478656),(1229,3449209),(1233,60479448416304),(1235,9224371956932157210771),(1237,106115020038280),(1239,20737392700),(1244,1540284404713799750),(1245,7416311777694326096017),(1247,8523395679379461947524),(1249,25568886822),(1250,3383393),(1252,3129567),(1255,828750302635163781),(1257,8560320698775009566884),(1264,6308642854),(1265,170428396429350),(1267,3449161),(1277,7859218298442515480729),(1278,968389929234120836),(1280,1657384041869484073),(1283,27985281116),(1285,436899746759016480),(1287,169328817643556),(1289,8449568166842304110745),(1293,170428396429337),(1294,20804182054),(1296,564567156693471051244407005344),(1298,25635987503),(1299,7859209291242790887558),(1306,6510313552),(1307,140754200355045),(1315,25502195804),(1316,1031445275242733716),(1317,8412616123095850721344),(1319,1585320401322975264),(1320,968391031363379333),(1322,59377990467616),(1323,981897982155882520),(1324,3514697),(1325,66498779337645340180627590),(1327,1720583986340175932),(1329,229253879316557),(1336,208914457518133),(1338,1787965337157812228),(1339,414377898989232148),(1341,12101519022649973981192),(1342,125357748232264),(1344,12101392913613734617113),(1346,414377899324776468),(1347,414377899324776473),(1351,517280375147834833896466210006864568139782),(1355,12101501001654193168409),(1356,1387155418031357977),(1360,3547445),(1362,1121518367436087431),(1365,756683907134595081),(1366,20804059161),(1367,25501802541),(1368,1040453574143320214),(1371,936832844864536709),(1373,8121065553),(1375,8560320698775009263749),(1376,1121531562716209305),(1380,1013431976714641553),(1381,8302025743298712887456),(1385,118211795779732),(1390,1855538577518534697),(1391,10920801280799883444249),(1395,1535771458297954312),(1396,1121520016703365304),(1397,3121509),(1400,1108009218089869510),(1401,564565040003244952883033219204),(1403,1031448570488528965),(1411,14362534021),(1413,8301904129062719357064),(1414,1153045214363574432),(1415,905324690909896837),(1416,25502195772),(1419,828750302635278469),(1421,136904701681848),(1422,486428896494166033),(1423,123709354033300),(1425,991326),(1426,846777897163235461),(1427,208914457731149),(1429,59379802570800),(1430,1022420481855627428),(1433,1022418282630906004),(1435,968391031027835033),(1436,1013430327111630998),(1438,8449626716386238996644),(1440,25502064717),(1442,66524816048176),(1444,25636380763),(1445,8117414159882596286597),(1447,954842291477291049),(1449,1153045214429700129),(1451,140754200363223),(1452,136904768676024),(1453,1153045214430617760),(1456,3088481),(1457,1531274456948449300),(1460,6896289161862683844727422874451974),(1463,10330613552982870097937),(1465,70126110207819738898301060),(1466,1531276106215890964),(1468,20803952659),(1469,13134568224769045602309),(1472,175926222913561),(1473,53332622934048),(1474,175926223011885),(1476,120960574963893),(1478,8120582182),(1479,8302025743298712903840),(1484,99135643833552435346219033),(1486,7674750854956036792453),(1487,15385071001762416369684),(1488,7859213796492960931987),(1489,1878054926790860850),(1492,175926222856217),(1493,208913988067413),(1496,1711493216954122300),(1499,120960709206197),(1500,1040453574143393993),(1505,122060220457095),(1507,122060220211335),(1509,1040455223679312073),(1511,1603336998922854436),(1514,1071983720276877513),(1516,1044949476249747589),(1518,13134536695175419764772),(1519,10330505466592283009044),(1520,175926223003680),(1523,208914457567285),(1524,1826937),(1525,122060220710935),(1526,118203875909655),(1527,1013431975708008608),(1529,195720251220036),(1532,1589788262325731336),(1535,21475369005),(1536,51681409073184),(1538,20805214233),(1539,1531274456545263635),(1540,51681408974880),(1546,1040453574143418569),(1547,1031442526463664276),(1548,8560329699926614810760),(1551,7674638256168252850309),(1552,8412674679794329354372),(1553,828750302635261975),(1555,981897982156013608),(1557,3911160158018880258092),(1558,71946493676246669232047892989447651334),(1559,1153058408234393753),(1560,170427859460137),(1561,9445746393866841956512),(1562,1108007568553951367),(1563,2150098845719558045365482201071620),(1565,611612505554079163135789801636),(1566,3726683706234910548021),(1569,1121522215726686392),(1570,7859069662060277170216),(1571,7932928701997742358663),(1575,828750302635262087),(1576,1116976830227726456),(1582,756688860038086696),(1585,1108003720128938134),(1589,120960709206212),(1591,1031445275242807497),(1597,8449599694788474871961),(1598,8412679160296561352741),(1599,6510256201),(1601,6789163015433339715719),(1602,544986138151632964),(1604,14648110946697108201476),(1608,169328817643540),(1609,7268863942938726662278),(1610,55529699713065),(1612,828755250907390085),(1614,1121520017173348545),(1615,120960574963845),(1617,6510092329),(1620,9445746396615688069273),(1622,8191322730618124664967),(1624,25300926543),(1625,8449478083853298245780),(1630,1031441426750709908),(1632,9187523510829668032647),(1633,195719848296484),(1636,1008890439170834528),(1638,9076870068535266394247),(1640,815235105438089240),(1642,8117414157133347471493),(1643,10134429749),(1645,1031441426146295955),(1646,66524815892497),(1648,66524815941664),(1649,1040449725718405270),(1650,13134536695176560410645),(1651,828750302635278483),(1654,828750302635253896),(1656,229254751731765),(1657,9445746393866841620625),(1659,1108003719927685270),(1661,436900847075991577),(1663,15089819494548301324294),(1665,20804182041),(1667,3129391),(1669,1873519987390619665),(1670,117112082899092),(1675,193520556802128),(1676,12101482989454908489736),(1677,14020912721816571052085),(1678,4021795574920528740398),(1679,123709354033348),(1682,68009936535594184767242373),(1683,81921736933429),(1684,2150170654704944627616125928456236),(1685,3088494),(1689,762659319474357767117593583620),(1693,1117016417478754424),(1694,6510272597),(1695,53332153114649),(1697,14094420485381283397798),(1698,210031417851951),(1699,27917697046),(1701,6778765404),(1702,70126147164358281033916580),(1704,454914145604223049),(1706,25635971111),(1708,70126147164364328817721476),(1709,70126184003803232857030790),(1712,74961702832839809687953528),(1714,8762248562478077929305866529579014),(1715,1112516666678870180),(1718,63638818702590945026399098862695497734),(1719,262471398990104467996261335084),(1720,1121531562514907305),(1721,1585320401322582033),(1723,175928370536465),(1728,99139001406682379873419305),(1729,1153058410315161801),(1730,8560320698774204096645),(1733,9076843046387410387110),(1736,1153045214430175327),(1739,1116976278525190177),(1742,11363433067675876753413),(1744,436896997979660308),(1750,1026935627428962436),(1751,1387141674538803220),(1752,1031444175731146949),(1755,207993875794613580256837255172),(1757,92368640942129),(1758,557140121178904981742852243600),(1761,13134536697924534214661),(1767,87),(1770,2150158270771006118241827769663529),(1772,120960574849177),(1775,1044949476249731207),(1776,8707894651364685815941),(1779,1603340297994674249),(1780,59377990410265),(1788,9076811512392852299977),(1791,8523395679381877997679),(1793,25636380751),(1795,262472003526792244406902038574),(1800,567044548113797287115417518152),(1803,55529699713049),(1808,269902968640626434002379194434),(1809,1958009),(1811,8121057340),(1813,1531274456545533971),(1815,25503178853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c3cc85150039 0xaac0fb8234803b 0x35ca069c2410406 0xfa083cb6f117a) (w 0x764121411b8dfa 0x1a5c36787a70c96 0x29f443e81d5173e 0x190c4ba8a371026)) (q (w 0x5c01d803f10f6 0x2d6c240814e824f 0xfa09bc73f0c96 0x6920a7c03b028a) (w 0x2aac3ce8455023e 0xde4289820f0aba 0x2fac09b41579036 0x55c61385350772))) (q (q (w 0x5c0d88b0d029e 0x190c01d803f01d6 0x3ac0938017019a 0x1c02066c03f0076) (w 0x1afc0a181db1912 0x88c071850509fa 0xaec00285bd014a 0x229401d803f01d6)) (q (w 0x64c46e40e386f2 0x25d407188a0826f 0xfc0758127019a 0x23dc16a40cd8076) (w 0x112c6ac8057039a 0x126c00b82bb0606 0x158c01d803f01d6 0x2062071c0cd0b22)))) (q (q (q (w 0xec0758127028a 0x28da071c0e3007e 0x33407181278c86 0x1bd400e875e819b) (w 0x123c007897b106a 0x164409387f91112 0x7606686070ac6 0x308440c80df121d)) (q (w 0x2284247800f12f6 0xec01f82bb1112 0x38e00e80cd002e 0x347c0078dad0ab9) (w 0x49e00b848f0a22 0x15743d484550549 0xec02e81d9041e 0x205432181b1161a))) (q (q (w 0x13dc463414592ea 0x2d6c2ad8b4f029f 0x16f40a285350c96 0x20540ea81b10c86) (w 0x49c445803f12ea 0x7407186430362 0x1afc681401d819a 0x210442488430446)) (q (w 0x2de19180b6819b 0x29543c381410cf5 0x16f41698bb101c7 0x33419180b71116) (w 0x7401f80170076 0x49e19182d2819b 0xfc06681a10095 0x16645ab404b8076))))) (q (q (q (q (w 0xfc3238c951032 0x7402588a1108e 0xc24290836a8097 0x3c5ac8c6b0f32) (w 0x4c427b80b71112 0x181c3fc88470646 0xec15d82cd027e 0x16442b1801d007e)) (q (w 0x105c432400f8096 0x4c427b8cc1019b 0xaec2c885630646 0x1aca098c607007e) (w 0x356402b81cd032a 0x5c01d803f0576 0x270a0a2c5910ac6 0x16ec11b863303f2))) (q (q (w 0x1d9c02b8579006a 0xc8c098814503d6 0x16442b1803f0576 0x2d0455784aa80af) (w 0x263c4708795119e 0x1e7c35f86c70a56 0xec00288431a06 0x332098c84d007e)) (q (w 0xc2402b81310a22 0x16440078cc11636 0x81c00e804b0ac6 0xfc166803b027e) (w 0x1eac5cf8d0a801f 0x6425c820f01be 0x1e643a68dad0bb2 0xe5200ec8970a22)))) (q (q (q (w 0x7464f810f0922 0x205c63e88970b7a 0x25ec51b855d16b6 0x5c01d803f0a22) (w 0x76321800f0362 0xacc3d5811f00e9 0x166418180d30016 0x225c0748379102e)) (q (w 0x3ac32187f5059a 0xec00e8887007e 0x28dc00b800f10f2 0x2dc01f400b8c86) (w 0x2c42288870076 0x38c1694017801e 0xc8c01d85bd1622 0x3c0058845007e))) (q (q (w 0x18f40708d6c803b 0x333410685d105a6 0x2c6c3a683090086 0x225c2b1859104a2) (w 0x5c2888799003a 0x181c00588450646 0xaec166813f000a 0x2e01f800f0076)) (q (w 0xec005811b1129 0xaa005cdcf001e 0x2c425400f85fa 0x764838878802f) (w 0x1f3a01dc00b10fd 0x14443cc403f8016 0x15e1ef84d08097 0x291a03ac00b1119)))))) (q (q (q (q (q (w 0x228a05bc8e11ade 0x342a340cd8016 0x17e427c8ac11ab6 0xe342ce800b096a) (w 0x182457840d38f46 0x11cc2998c2681c3 0x38e619855d0aae 0x205a074c2f90055)) (q (w 0x123c6fc411b9b9e 0x2c40e41318c12 0x2c946278732828b 0x31aa081c9ab0206) (w 0xadc01541579b62 0x205a0bec3190666 0x252401541939206 0x5145918822834b))) (q (q (w 0x208a0ebc527037b 0x1d020ecc1451206 0x2f2c1a041db875a 0x80e0878c4483ef) (w 0xaa103cbb70055 0x72401541118222 0x826163802a8393 0x83e2ea8a250bd1)) (q (w 0xf5a114c2f70055 0x18a211ac41508be 0x4d467142378a22 0x93e4b3827e8497) (w 0xaa128c3370055 0x2344015426385fe 0x9d6170802a84d3 0xaa13cc2e50055)))) (q (q (q (w 0x42c015427f85c6 0xa26173802a8217 0xaa146c2e90055 0x434015428f917e) (w 0x3de07b802a821b 0xaa07fc0ff0055 0xbd401541138226 0xa9617d802a853f)) (q (w 0xaa0f3c1e70055 0xb1401542a985b2 0x7a60f4802a8567 0xaa0f6c1ed0055) (w 0xb3418441f183e2 0xb16166830a856f 0xaa0f9c2cd03e5 0x2cb401542c7966e))) (q (q (w 0xb4e599802a8593 0xaa16ac95d0055 0x288401542d98fd2 0xb7e37f802a85b7) (w 0xaa170cc7b0055 0x66c01542e39966 0x2a6054802a8337 0xaa172cc930055)) (q (w 0x294401542e7985e 0x28e051802a85d3 0xaa175c58d0055 0x2e8401542f594b6) (w 0xbe6579802a85ef 0xaa17dca270055 0xd4c01542fd93f6 0xc263fd802a85ff))))) (q (q (q (q (w 0xaa185ccd10055 0x30ec015432f92c6 0xcce4bb802a8663 0xaa19bcd850055) (w 0x2274015433b9bc2 0xd26335802a8683 0xfaa1a7c7ed0055 0x19cc0154353859a)) (q (w 0xd86274802a86ab 0xaa1b5c9790055 0x9bc015436f88a2 0x3ee07d802a84df) (w 0xaa1bbc6570055 0xb3410c437d9236 0xb362ba802a8433 0xaa1bfc8250055))) (q (q (w 0x1a4015417382e6 0xe065c4802a80d3 0x224a015c1030055 0x74c09d410380ea) (w 0x287464889650252 0x8c4611438991f2 0xbbc15c82688717 0x19e0918066871f)) (q (w 0x32c41a68d450255 0x23fc3b588e10b7a 0xe563b8865d0ed2 0x1a444b846505c5) (w 0x6c4118833910f2 0xc0444386130ed6 0x1d6c2b0868485c7 0x262c076849f03be)))) (q (q (q (w 0x1dd45508c91141e 0xaec10686130ed2 0x226c00843398c76 0x463ba86c710b6) (w 0x103a1cbcb75081d 0x18c42e1863f0a56 0x216c19c831f0022 0x1da447f876b11c2)) (q (w 0x221c171863b0c26 0x1c0c1ca40119136 0x216c44d80110673 0xb8c44386130ed6) (w 0x4406c87c88023 0x6fa171c6130eea 0x3ec0a682d90946 0x80402180470e9a))) (q (q (w 0x25c4346863304ba 0x14ac3538d1d107e 0xb04531817d051e 0x9f421e85ef0be2) (w 0x18f431f82ef05e6 0x1b1c42d889b067a 0x238446487750cf2 0x184c3b488ff0ed6)) (q (w 0x443e4820d110e 0x1f2408f82e3053e 0x23fc34540118022 0x5f63b8865d0ed2) (w 0xd441c4849f0b61 0x2a84363876b0576 0x14c428284fd0eea 0x184c3b488ff0c7e))))))) (q (q (q (q (q (q (w 0x1b94204846a837f 0x34743e481cd0536 0xb0413482891ade 0x1da43b585b10572) (w 0x19743ba869f0cf2 0x1c2c44886130ee2 0x216c282889b0d4e 0x127c06f846509fa)) (q (w 0x17bc43487c8851f 0x159c2de856b0612 0x1dd436384a3051e 0x13dc309876b1192) (w 0x19c453428f902e 0xe2a14dcb79023e 0xa6c3e4838f0452 0x6c468381bf051e))) (q (q (w 0x205c3ba86790d8e 0x18fc29883f70022 0x14ec309876911fe 0x221c27e885b0a0a) (w 0x10e41ea41bf9136 0x5241cb428f8866 0x18fc1308a1d063e 0x226c19e86ca8293)) (q (w 0xd9c1c1429b84c2 0xb662e988210192 0x2dd45b480270dc1 0x278c0fe82d9095a) (w 0x52414d8743061e 0x18fc68385df0ba6 0x18c452385c30c7a 0x216c44d81bf0c6a)))) (q (q (q (w 0x24c43ba869f0d8e 0x1da447f876b11c2 0x4440b88870c26 0x3b40e989648023) (w 0x143428a805c804f 0x39e0738d9c81db 0x12ca0a4c00b1131 0x6fe248837d1a4e)) (q (w 0x225a14dcc4f0e99 0xb66308876b11c6 0x30c406583111855 0x1d6c31a88170cce) (w 0x10c627825f0602 0x12cc24084930e9a 0x10bc3b783990a22 0xb642b3887100ba))) (q (q (w 0x238416881cd0052 0x1dac3b486c71542 0x1f9430880df0eea 0xcf44ca889b0576) (w 0x32e29d87c90022 0x32c08582290ff9 0x32e00887c90fea 0x440658509037d)) (q (w 0x241c44c40cb8f92 0x2162368084837f 0x34ec5868d610ab9 0x17fc65e425f9866) (w 0xfc402c82fb06de 0x2212168c36107ce 0xc744a642d997be 0xecc13b84ec85c7))))) (q (q (q (q (w 0x1be466b82f484ef 0x22dc247825b15e2 0x2f2c299880102d2 0x15ac298893e85eb) (w 0x17bc160863f1a0e 0x1b1c46488ff05de 0x18443ba876b0ed2 0xed426781151156)) (q (w 0x12c4259837301a2 0x5a445b82f50bea 0x13645e585331002 0x2d600280b5091e) (w 0x1d5c02d8e2308a5 0x22dc01884b3019e 0x1354236873f075a 0x172018c48f0262))) (q (q (w 0x123c4a58031016a 0x135459c80188063 0x96c1244019876a 0xc6288803080b7) (w 0x724005816b10a1 0x33e2738bd4816b 0xbba068c5fb04f1 0x4b417841318306)) (q (w 0x2f7406e418383fa 0x57206ec3791192 0x227a12dc081026a 0x13dc5a942f58292) (w 0xae435f82ec85f7 0xd4613e81ba861f 0x5821b0c6191129 0xbbc3d5811500f6)))) (q (q (q (w 0xae4104874d19ba 0xa3413f881703e2 0x184c3ba86c70336 0x1ee18c823105ea) (w 0x56a0cdc23102c9 0xbd440881910462 0x56e175869d00f6 0x17c11982911689)) (q (w 0xbac34e815b027a 0x17e03d82f503d2 0x205c004895905e9 0xa6a02fc07b00be) (w 0x1194104834103e2 0x17c422823104d2 0x17e02f88450352 0xb1203dc1051979))) (q (q (w 0x1020adc16106ae 0x1060f7857d04e2 0x56e2478b0702b5 0xc5444c89b91145) (w 0x18443b488d30352 0xe8445b848f0902 0xec4084836d02b6 0x16742c983e90892)) (q (w 0x1e8c27c8a1307e2 0x9320adc007071a 0xdb40ad82c5160e 0xfa41f8859d0762) (w 0x1e8c27c8a13071a 0xcea0adc007091e 0xdb4020815b0b9e 0x17fc1fc83b10212)))))) (q (q (q (q (q (w 0x1e8c00384f907d2 0x14540094041871a 0x37643d184910082 0x107c2e74041871a) (w 0xe3459e893303ca 0x22da0adc0410bfe 0x34c00984430432 0x1c020810512d2)) (q (w 0x56c24787a30922 0x8641d188a282c3 0x13dc20e80130886 0x1c020828b08aa) (w 0x37640b087a30922 0x228a0b0c15b071a 0x226427b8455087e 0x110c1f68593116e))) (q (q (w 0x42c20e80d30026 0xa2c0ad816105c2 0x124424784f90082 0x1ec3d1838d000e) (w 0xed45e383ec8027 0x1ee6e7889e8083 0x377c069c593116d 0xd6c025815b90ea)) (q (w 0x22a448b8085071a 0x3f607e8cda8097 0x4c3ea81970095 0x1f407e82488097) (w 0x2fe40e14087810e 0x1f5460b889f0242 0x22a427b804b0026 0x41c3f7404b8a22)))) (q (q (q (w 0x3f402580df021e 0x1f5427b85111152 0x41e3da80650026 0x56a090c4691b41) (w 0x41c06b838d021e 0xe3408384b9010e 0x12c25c4107810e 0x48444f404b871a)) (q (w 0x37c08788750082 0xf9445480fd0096 0xe340838085088a 0x1ed403280130faa) (w 0x2922020c403010e 0x274a025c04101da 0x164069838d06a6 0x35c08788750106))) (q (q (w 0x12c088804101da 0x12c2ff8c6e8097 0x922020c04101da 0x12e60b82e901fe) (w 0x3fc371842902e1 0x22ea02cc49306d6 0x16443a83b7126e 0x158c2c983370aee)) (q (w 0x10645b8041071a 0x12e202cc111182d 0xa22043c38d0222 0x10a40b880d78222) (w 0x3f40f685ce81fb 0xaa44e940fd8852 0x158c45b40ff8c02 0xe3407f80fd0aee))))) (q (q (q (q (w 0x10604380d30082 0x21e29585310a0d 0x34e2478105163d 0x80c61a860b1039) (w 0x12bc2478b230a32 0x12432a40fd8326 0x3f430c88188093 0x3fe0a2882281fb)) (q (w 0x35bc4c540fd81fa 0x17ac12c8d6e820f 0x17140834121870e 0x4340c041078c66) (w 0x95c507409d813a 0x2f2c04280b082b7 0xecc30585930ac6 0x2c429388188163))) (q (q (w 0x10c4fe4161837a 0x12ec1d083ab09ae 0x6c434d40438c16 0x207c68e8e270242) (w 0x238407e8815101e 0x185c3b8865d0ed6 0x18f41778d070582 0x149c29585311032)) (q (w 0x1dd436381bd0a32 0x208c30b876911fe 0xf52090c1150016 0xd6430280470bba) (w 0x163c1d08b41015a 0x174421e82c103f2 0x18f417782f31a0e 0x207c08a8121101a)))) (q (q (q (w 0x182c2b181bd101e 0x1dac47087750d8e 0x1dcc52c876911fe 0x204c30b87710cba) (w 0x208c07e881502c2 0x18440640478016 0x584409880f103e 0x2c41180fd102a)) (q (w 0x64e25183d28243 0x27408f8043029a 0x1e743748317035a 0xe1c3b686a70e02) (w 0x1b2c2e28259069a 0x19e440787d9103e 0xcf43b98a590eea 0x341c3b588e11682))) (q (q (w 0x205430b876911fe 0xb0c005882301fa 0x9a43dd84650582 0xae409080470a32) (w 0x246421e82c1020e 0x1da447f8d07037a 0x204c30b876b11c2 0x2054005882302c2)) (q (w 0x10e40f880f01fa 0x1a341b48ba30d4d 0xbb4177804d0402 0x11c15d8042808f) (w 0x2d0448c8d07087a 0x6f42b3880f103e 0x1dac47087750d8e 0x205430b876911fe)))))))) (q (q (q (q (q (q (q (w 0x10e005882301fa 0x182407083710785 0x10e021881c808f 0x386295853107ed) (w 0x6f4021852f102d 0x2c20180468087 0x203c40f8060808f 0x204c07f80fd102a)) (q (w 0x12141ba844080c3 0x129c256802d03be 0x1dac49880eb1056 0xbcc0ff86ca805b) (w 0xca2083c1230e86 0x41c00f86cd1436 0x203c40f802d0912 0xe1c4c582610ace))) (q (q (w 0x19e4363804309ee 0x184c3b589310eea 0x51441180fd102a 0x694104802a805b) (w 0xae3dd880d04d2 0x207c40e8273050d 0x10bc07e88150ace 0x287402688f88243)) (q (w 0xb40158121009b 0xc643ba876b0d8e 0x240c4c58613102e 0x20340a281b11046) (w 0x142c613842f00c2 0x204c02184f70a26 0x266c30780fe8057 0x118c68b872d005b)))) (q (q (q (w 0x204c015881909ee 0x16741a4402b8086 0x205c058881c8087 0xac0eb881903b2) (w 0x208c25f86108057 0x4cc3998b0f0c3e 0x14d41dd8c330846 0x309c373846d09aa)) (q (w 0x1f6427b85130a16 0x6ac015881b01fa 0x309c5e5881c80c3 0x2e3c099873307ea) (w 0x2c662e81ab00c2 0x22c39981c11039 0x1842058c1ab0162 0x187c2068823072a))) (q (q (w 0x1f045b980190462 0xed409a808104b6 0x18407180b1001a 0x2054407881f0356) (w 0x186015881b01fa 0x1dac4708bab1035 0x18440c802b0c2e 0x51441180fd102a)) (q (w 0x20617180e080c3 0x2c60158e2f1035 0x2f2c071c08509e1 0x238447f80b1103a) (w 0x208c309876b0ed2 0x75c40c81450362 0x48e28c81bc8243 0x67c0a2895b1045))))) (q (q (q (q (w 0x48c564879d1b76 0x75c40c80610f76 0x1e02030c121101a 0xb603080b1005a) (w 0x20140c58cb1016d 0x1dac47085bd015a 0x203c40f87710cba 0x206c07e88150c2e)) (q (w 0x97471340618056 0x232406d85c10ae6 0x206c07e86170ed6 0x13c17840b18056) (w 0x150400f8a7b00a2 0xc240ee87bb0d12 0x2054015881b101e 0x6cc111802901fa))) (q (q (w 0x15cc2f785ed09ee 0x1b1c06d856b0c56 0x1dac46489310eea 0x205430b877314b2) (w 0xac40d881301fa 0xb4030880d0162 0x3fc015881b0b7a 0xae13081588053)) (q (w 0xc04014c0290235 0x13e299877e805b 0x1864408de71159 0x2c609a89551109) (w 0x235c47f8d551439 0x3f60e487ca81b7 0x2ae27d81770155 0xf5c1e680230091)))) (q (q (q (w 0x12602883d28047 0xbda07fc61905e9 0xb5409e82f905fa 0x2c2c0af8c4f059a) (w 0x22544ca82310022 0xcf417a805f01fe 0x4d41f0411b8452 0x48e11e80288243)) (q (w 0x5ca09ec4650519 0xe7c0ed41458452 0x586300827e82b3 0x46a0b9c1e90051) (w 0x82413c411b828a 0x4d443a40f781ee 0x13040ac41458266 0x35c4014415989d6))) (q (q (w 0x46e6e7811a82ef 0x313c0b280330491 0x1fe03f80288067 0x9240c5c13319cd) (w 0x6a40cfcb0f0f82 0x241c17a83050076 0x4cc39841ad8c1a 0x4d464141bd8016)) (q (w 0x70c64c82488387 0x6b663f81ac8387 0x75e0058ae91145 0x75a0e1c1c30051) (w 0x183448382f5035a 0x346a03ac075060a 0x237a0d6c98f11c2 0xc141f081150f4a)))))) (q (q (q (q (q (w 0x1d608d82bb00ea 0x228c57487c305e9 0x1834005811b00ea 0x8e40144075860a) (w 0x7660e0824883af 0x1d40d487c118a1 0x27c3ae816c83bf 0x15ba04fc24504a2)) (q (w 0x2aec318416d833a 0x64422a855909ee 0x7a6005829c83cb 0x5ba0f6c40b04f5) (w 0xd9438c416f800e 0x2fe2ea80be83df 0xa20f8c62f05ad 0xabc01441ff860e))) (q (q (w 0x86615580288407 0xa2111c59f0051 0x165401442298b46 0x8e62d080288467) (w 0xa211ec59b0051 0xa7c01442458606 0x23e0478028849b 0xa2049c0930051)) (q (w 0x2240144095812a 0x20e04180288113 0xa20f3c1e70051 0x7ac0144205840a) (w 0x236046802883d7 0xa2116c22d0051 0x3c0144251854a 0xa610681f4801f)))) (q (q (q (w 0xad20f9c20d03e5 0x8342d241f5841a 0x266106809884af 0xb1212cc20d056d) (w 0x16b4207420d841a 0x98604283e684bb 0x189a134c1730af5 0x9ce304827183fe)) (q (w 0x87213dc09507d9 0x87600288211b6e 0x7e00f8c070ca5 0xa2e45c800b1165) (w 0x25c214dc52719f5 0x140c291853d041e 0x1f3c03a884a841f 0x14d4027429d8016))) (q (q (w 0x31402980c0809f 0x9ac01b81f280a7 0x4f201bc57d085a 0x159c1e740c18222) (w 0xe4240839d0eb6 0x60425986a5084e 0x349201cc319063e 0xc7c54740c58112)) (q (w 0x14242878a56827b 0x7c62de81f083e7 0x212a14fc3211709 0x2f6412440b5816a) (w 0x158c2738447042a 0xecc3058bd50b26 0x28744b0871a842b 0x9ce1118272854b))))) (q (q (q (q (w 0x12e20a9c10f02a5 0x1622154c5150726 0x2afa155c3b7040a 0x7ae119856303d6) (w 0x1561da805518c5 0xabe114800f0c4d 0x189a15ac39915a5 0x48215bc229048a)) (q (w 0x70410a4121805a 0xb361cc82c6858b 0x9e216ac129186d 0x94416f820902e6) (w 0x58c03f8cc88413 0x2240b2427982be 0x48c10581d685af 0xb7e18f8dae8417))) (q (q (w 0x170c26f892707ed 0x3dc12442e19a3a 0x8b603f8089045a 0x20420b6c16d068d) (w 0x22412442e9830a 0x48a178c07f05d7 0x8a133c26704da 0x72a011c0e50946)) (q (w 0x17a0e5c195000a 0x2bc02e405f84a2 0x14e02980c30142 0x1492050c1a9139d) (w 0x121c67840af88b6 0xfbc285835e8187 0x11e40498ac9035e 0x6ac0cd4093800e)))) (q (q (q (w 0x9b604a82510337 0x18e0eb80630415 0x8f413d839103b1 0x7663aa82050766) (w 0xa32102c0850ab9 0x15ec01e842502e2 0x158c11981730af2 0xbde2dd8a0684f7)) (q (w 0x2aa17cc24d04f5 0x33845f0845d064a 0x1dd436d819d03c6 0x2ae30787731272) (w 0xafa0f1c1a70655 0xe941ea42bf8b56 0xcb217ec45900d6 0xc24f86a507a2))) (q (q (w 0x29d215fcc91057e 0xc7c35283cf0186 0xa4c12740c3857e 0x1b1c3b881fb06a2) (w 0x93e15d86170eea 0x38ac53a871f0d49 0x7546724293800a 0x93c14980c30fee)) (q (w 0x232436387690306 0x9c3b58931000a 0x185c3ba8aa1039e 0x46409d40278576) (w 0xb2a061c1c715be 0x28740fd88f905aa 0x4ee15d86c70306 0x71c06182b11105))))))) (q (q (q (q (q (q (w 0x2bc2da40c3800a 0x2bdc1a640af89fe 0x93e47089310b52 0x4360868b4b0511) (w 0xf20fac28503e9 0x3ec1bb42858592 0x1d6a15fc4650527 0x49216ac2c3090e)) (q (w 0x47c3e7412588b2 0x73a180c84b0236 0x46c3e641cf8576 0xc1618f86348607) (w 0x72a181c3031091 0x3432183c6db114a 0x18f2184c48f0216 0xd4432043158b5e))) (q (q (w 0x4be15e812e8653 0x182138c22904e1 0x29d2030c3150f12 0x8cc2bc42bd8252) (w 0x29e05388848657 0x1464191896b0f9d 0x40c003800b02d2 0xcb43318102865b)) (q (w 0x20a4066432d89ee 0x171447f825c866f 0x127c6b2433b8da2 0xa94165822b03fa) (w 0xc8c64a82a30576 0xcea115c32d000a 0x6546f48565025e 0x2c43387cf01d6)))) (q (q (q (w 0x33b4124412f8646 0xa9604a8b0f0f82 0x7fc15281bd0385 0xcdc115812f0356) (w 0x4be19684fd0a0a 0x9242a682f1188d 0x260464f862501f2 0x7fc304848f02d2)) (q (w 0x106404340f9800e 0x22e46cb8de91802 0x20a419187d510e6 0x365c46e4087825e) (w 0x21e09787d5010e 0x13dc19e86450485 0x70e09788291152 0x1ed40cc82a71811))) (q (q (w 0x70e09785190386 0x70c2ab833d0c89 0x4bc45480870356 0x25ca043c4f71052) (w 0x1bf43e7412f848a 0x8ae06681c38016 0x2ba152c5011119 0x1e543c986791272)) (q (w 0xb7c1938970815f 0x1bf43ea42a79922 0x8ae115832d9152 0x55e299853502ad) (w 0x131c61a860b116d 0x13dc19bc48f0966 0x1a1c699433b8342 0x1e5468382a68683))))) (q (q (q (q (w 0x14c435f86c7131e 0x21cc45c879f1a06 0x224c28284fd01d6 0x150a153c7d50676) (w 0x1754486433b86f6 0x4be321812e86a3 0x327428c879f0f9d 0x8ac27b82a70016)) (q (w 0x8ae1538087002e 0x5ba153c0890289 0x404628815502b2 0x5561d9860b03be) (w 0x5940af813305e1 0x56611580871222 0x22a428086631125 0x58a0efc22b09ee))) (q (q (w 0x404628814500fe 0x77c0db891102b2 0x1fe04388510456 0x56611584f70cc5) (w 0x7ec0e782df1855 0x1e344748aa119e2 0x120428c863f0f2a 0x22e445b841302de)) (q (w 0x314408080df00fe 0x152c13b43538456 0x2214058837304be 0xd4c2df897f116e) (w 0x6dc45c80df18a2 0x21440ef82bb00fe 0x564449822b010e 0xde21080368163)))) (q (q (q (w 0x10ac0c4816f009e 0x1fc27b818119aa 0x22dc162856302b2 0x2c40438851036e) (w 0x23ba1a9c22b03be 0x5fc2108099002a 0x32a41218b5b08fa 0x57c18983530696)) (q (w 0x2c403f81b702ba 0x22dc16284f70c16 0x8ac043885103be 0xb7c01183f6802b) (w 0x18f422a83510a62 0x1e542aa81cf0c7e 0x1b1c027898f0dee 0xbbc0bf86bf0d86))) (q (q (w 0x221400a8115028a 0x6dc45c8005058a 0x141427e82bb00fe 0x22dc27b81591126) (w 0x21c428822b03be 0xc7c1938952802b 0x22c456e879b11fe 0x1fc0ac8893002a)) (q (w 0x4fc14e80051172 0x14fa00ac0870456 0x26bc6484023930a 0xc7c19386a480ff) (w 0x2a5c5f6853e810f 0x19c4379872b038e 0x55c19b40b188c6 0x291c06c878682b3)))))) (q (q (q (q (q (w 0x1f5400a81591162 0xd0206cc32d0a22 0x36c256808706f6 0x19c4337898f1262) (w 0xcea043c0eb00fe 0x7a0aec37b0b0a 0x1c5c35484ad06f6 0x3ac35886b901b6)) (q (w 0x14c406386be803f 0x21c218879f1a06 0x224c05280eb1172 0x36400a88850faa) (w 0x31e1ae88b0810f 0xcb400a851102b2 0x36406f8b1e81b3 0x51a06cc32d091e))) (q (q (w 0x36c07384a7090e 0x19c4337898f1262 0x30a0a3c2bb01d6 0x2a64073884f0d7a) (w 0x71c2188119003e 0xc9c18f82bb028e 0x97200fc0eb14ee 0x129c5a08631090a)) (q (w 0x19bc49888e111fe 0x29dc193831f0ce2 0x30e00a887301d6 0x268a073c9290e1d) (w 0x174c22c8a751106 0x39c256894f06f6 0x71c0c28117023a 0x21cc45c80c305b2)))) (q (q (q (w 0x3ac4428a77063e 0x36444980150faa 0x8f40494087810e 0x4dc28c87b5116e) (w 0xc444987d50f3e 0x172049c32d010e 0x94a061c4d50626 0x1c20040d9800e)) (q (w 0x45e00389be81cf 0x42208ec0070475 0x1c0b44109800e 0x51e00382d0826f) (w 0x25f20acc0071005 0x1c0a94169800e 0x2ee424b8214800f 0x224c07580c7116e))) (q (q (w 0x5419687d50062 0x21c04987d50342 0x24e1d981f6810f 0x58c0af80f505e1) (w 0x51417880a0818f 0x21c0d480c70266 0x2144043813f1286 0x68609682bc82a7)) (q (w 0x314425384810ad1 0x6741d440df81be 0x2ce00a80b2833b 0x28d20e3c9c50e51) (w 0x22144548463002a 0x24467b877e83bf 0x22c417782a9022a 0x149c3ca8d4b0d8e))))) (q (q (q (q (w 0x21a0fbc48f11be 0x86a115c1df01a6 0x18d40fe806b059e 0x23841438711094e) (w 0xbbc35f86c31262 0x14d424084cf022a 0xaec217873f0772 0x4040a280de80d7)) (q (w 0xc4c01b877e81bf 0x60445b85630c16 0x77c69d80870356 0x19f40278dbc806f) (w 0x62401b814502fe 0xc642dd80df0302 0x24c447086350c62 0x1ac69d88b10356))) (q (q (w 0x54c1158893014a 0x22e445b8885010e 0x1dfa01bc1df002a 0x1464189816f02fe) (w 0x1e34177863f022a 0x29403580370d7e 0x54c15d822b1126 0x22dc30588b9002a)) (q (w 0xde04381df110a 0x21c0ef80d31125 0x30b409682ee809f 0xaec31a87870d8e) (w 0x1ae43980150646 0x1ac1bc817b1aa1 0x221400a8a8501ca 0x1c6a027c037009e)))) (q (q (q (w 0x1ae19186351242 0xde00a8037009e 0x20a44548bcb0109 0x8f404a815307de) (w 0x22dc01b83b3010e 0x45447882ee809f 0xb140aa85270f7a 0xaec45488b70382)) (q (w 0x34e04380370352 0x54069810503ed 0xaec45488b70c16 0x2cc42840d3810e) (w 0x330a059c8a901a6 0x22c452381d515d6 0xdcc0278015058a 0x2cc5e5808504ee))) (q (q (w 0xde01b8087116e 0x2fc29381971269 0x23842538631090a 0x282c395831f1262) (w 0x65c0758463149e 0x65c0e38a4e809f 0x12b2043c7c710ee 0x307c61040b395ce)) (q (w 0x6443d884dd008a 0x4dc266800703d2 0xa4428c8a4f1ae6 0x1e1459588e51272) (w 0x118c2478a470b7a 0x1824005888d1156 0x9140bb80078a76 0x219c02740458c12))))))))) (q (q (q (q (q (q (q (q (w 0x5401b80450016 0x11601b800b0f9e 0x1c027c2230c41 0x2c4258a870c8e) (w 0xdc00a853b0c12 0xdc00587cf008a 0x11608782b4800f 0x118c30481970b15)) (q (w 0x236c03340d3891e 0xdd4380894f0562 0x2cc291851b1262 0xaec01180b102ba) (w 0x118c03c88b3111a 0x21c075800b000a 0x54003803f01a6 0xec01b4007806e))) (q (q (w 0x144409b4007800e 0x6b40a08d468047 0xc8c15d893b00fe 0x914323848f016a) (w 0x13e3048177009e 0x19e005812f1145 0x19c4258e171155 0x2c3e7800b009e)) (q (w 0x13e0038037002a 0x19e45580a51119 0x1824005824502ee 0x212c543888c80ff) (w 0x543e7807f0016 0xec02780370016 0x143c02e404f806e 0x212a03fc53502ae)))) (q (q (q (w 0x1fc011408780d6 0xdc00380cd008e 0x33432180868047 0x5401182570c42) (w 0x2c02780070c12 0x7c4464007806e 0x5400580051166 0x1e0038037009e)) (q (w 0xec003803f006d 0x67414e4007806e 0x1c00a8463027e 0xdc00588a3006e) (w 0x7a40848164803f 0x3e42a48551154a 0xbc40ff86090c4a 0x230431b4023837a))) (q (q (w 0x22ac1bc85bd187a 0x2c4258323111a 0x6f4178827300ea 0x5400f802303fe) (w 0xdc01d8007006e 0x39c09a8cf6803f 0x1ac03a80168047 0xdc003801f002f)) (q (w 0xadc4254007802a 0x191a00fc6090016 0x8a43048b57056e 0x1f3a01fc037000e) (w 0xfc018812702f2 0x1c01b800b003e 0xfe0e18036803f 0x2c023c0311145))))) (q (q (q (q (w 0x360c1ae88aa809f 0x212c446864301d6 0x1824027800b1146 0x2c00a803f0f9e) (w 0xfe003801f006e 0x310c0058c951155 0x1c00f833d04b2 0x15a00fc03f006e)) (q (w 0x1824138403f8a32 0xdc003801f002e 0x5603d8007802a 0x173a00bc5630655) (w 0x7e09185790406 0x5400580071131 0x56237805c800f 0xde04680830491))) (q (q (w 0xbd2003cdcf000d 0x5ac003404f920e 0x15c5b087ca80af 0x1a035c0070c26) (w 0xffc0a840758c32 0x1fe36d81ca80f7 0x14c4094813d06b1 0x18fc17781bb009a)) (q (w 0x23fc55782bb01b6 0x1da43638aa111c2 0x1430787750ed6 0x21e02b87d1000e) (w 0x23fc67081850651 0x236003860f0ed2 0xc6c18881310689 0xa7c026808d06b2)))) (q (q (q (w 0x1dac15d82ed05de 0x183c3ba86c70db6 0x272461a408d800e 0x7cc30584b3098e) (w 0x1da447f848f0e7e 0x2c63e780070c22 0x1ac05880270f8d 0x1c04387c90fa2)) (q (w 0x2d8c4b8405780ae 0x38448985d306a2 0x1ae00382df0d56 0x246202bcdcf00ad) (w 0x14cc02e40878b5e 0x29c471083048163 0xc7c31f87270a62 0x23e4174863e8167))) (q (q (w 0x1da447f87750d8e 0xd0a069c0070c22 0x34a06fc32102b6 0x18ec00340d38646) (w 0x2f2c0428c1881cb 0x11d400a40e7847a 0x92403e8052802b 0x83c1c34053973a)) (q (w 0x18f431f8b49017e 0x1dc432e876911fe 0xce43b5407d8c26 0x46008884481d7) (w 0x37e2029c01500a5 0x182c0678215092e 0x3e60168158819f 0x7e46a1410980ae)))))) (q (q (q (q (q (w 0x7b44d3410f943a 0xbc40508248824f 0x2860638133026a 0x9e201fc03f0c7d) (w 0x1b1c0d4805707be 0x3e4008412d8eea 0x1c2de8be7108a 0x18443b588e100ae)) (q (w 0x3e644b8007045e 0x1da447f83150119 0x682097c0070c22 0x123c42140218042) (w 0x2124426803f01d6 0x23fc3ba86c7000a 0xb4050403f8ed2 0x182c0d5803f0143))) (q (q (w 0x4bc003861100ae 0x314124403f81f2 0x31c4468133026a 0xc7c19385d5016e) (w 0x389c48c876b1962 0x22cc00380050c22 0x15c2de802d036e 0x4bc01f88ab1096)) (q (w 0xb4096403f81f2 0x183c097884700ae 0x42016c007007e 0xfe00388450212) (w 0xfe01f889b0119 0x1da436388ff021d 0x8cc00386110eea 0x15a062c5630c16)))) (q (q (q (w 0xfa050c1b70142 0x212a062c02d018a 0xfc06280d30142 0x2294046403f80ae) (w 0x47429b408d807e 0x4840b7824919ee 0x28630581eb091e 0x1ac070804d0005)) (q (w 0x3945a080db0c7e 0x2a8436388a5000a 0x1dac47089310eea 0x1c307876911fe) (w 0x23442380a11112 0x183c3ba86c707be 0xb401f822f1146 0x18646e78057000e))) (q (q (w 0x18641174003800e 0x45433d8774805b 0x1d40698846807f 0x1ae0828090809b) (w 0x834308803f02bd 0x6ac00380030c1a 0x4ea01fc057009a 0xc3088775000a)) (q (w 0xa8c10f81d3000e 0x1834106816300ca 0xc5434f81350356 0x1dd43b488ff0492) (w 0x40400380030c22 0x13401f805701ea 0x2c5c4e48116807f 0xaec17781151096))))) (q (q (q (q (w 0x1b1c02b860d041a 0x18443b488ff0eea 0x265c0038003007e 0xfc02b804d0a76) (w 0x23fc46f88a2807f 0x13600386110ed2 0x113c0ed8bd5073d 0x92c08b84eb0982)) (q (w 0xecc305800d026a 0xf7c4e48ab080cb 0x1da447f87750d8e 0x13602680070c22) (w 0x49a046c5191771 0x30c00c81690bea 0x2fbc267808b09aa 0x18fc47c8519022a))) (q (q (w 0x1b1c0db876911fe 0x13400386110eea 0x17200cc03f00ae 0x1034565888d00d6) (w 0x29c409584f71ade 0x4a426782e1070e 0x1464298852b022a 0x60c0d488f91146)) (q (w 0x1445988df0c7e 0x1dac470803f00ae 0x30c415d876911fe 0x1dd455081cf0d8e) (w 0xfe00380030c22 0xfc0038be90809 0x18443ba86c707be 0x842e3404d800e)))) (q (q (q (w 0x14ac05988f902de 0x21dc31f85190a62 0x1b1c00c8005111e 0x23fc3b588e10eea) (w 0x18443b8865d0ed2 0x13403a803f0006 0xc0138057000e 0x660038087000e)) (q (w 0x29643b488ff051d 0x56441640218ee6 0x1c00c805700ea 0x1c001860d041a) (w 0x4c0f88896804f 0x1dac00c800300ae 0xe201fc0070c22 0x30c406582470a22))) (q (q (w 0xaec3638769027e 0x1d411781b7039e 0x1dd455081051136 0x15c00380030c22) (w 0x1c1108019007e 0x640164027804e 0x74c09d402d800e 0xc6c35285ab12da)) (q (w 0x37c50e81fd0596 0x1444d8011110e 0xb46188aa10db6 0x18443ba86c7004e) (w 0x23ec00380030032 0x1c30887750d8e 0x82406880228007 0x4c085817304a2))))))) (q (q (q (q (q (q (w 0x1e00182cd091e 0x104c1dc83e30491 0x160c0a340138c16 0xc2b1838d0b26) (w 0x8e12680c08033 0x7c1b582830491 0x7ac134842502e2 0x182c2b18233002e)) (q (w 0x5e001824d02e6 0xfb200fc00300b1 0x12c11c83b50106 0x362013c003071a) (w 0x1fc3ba402d8432 0x3c0bb40398c1e 0x1541f6403f8006 0xe3402583b50b3a))) (q (q (w 0xfa025c0030c12 0x18643ea404d8c12 0x92427183f280ab 0xb3406880f700ba) (w 0x94400380a300af 0x2ac3e240598216 0x9c00287d10faa 0x28c1848056804f)) (q (w 0x9c0858251000e 0x1f22003c00302e6 0x162013c00300be 0xc184800302e6) (w 0x1efc00380fc80af 0x8c001802700ae 0x1e6e7800302e6 0x2fa02bc2c90af1)))) (q (q (q (w 0xe1c4c5851b063a 0x21840028b231232 0x215a02cc003091e 0x16445b816f0026) (w 0x14ec24780a3059a 0x214202cc0ff0006 0x16602c805f8c32 0x1ae00181c91145)) (q (w 0x92408e80131b61 0xb34163848f0826 0x8da009c06b0006 0xdf4438805d0356) (w 0x1640858013112a 0x3f2009cdcf0006 0xc02cc7c90c32 0x381c32d87c480d7))) (q (q (w 0x175400c8009068e 0x1f3c36d88e10cba 0x1dac3b88b231232 0x1ac30a82a30eea) (w 0x4c3e887d50f7e 0x162003c007000a 0x1f5448180030236 0x1e00180070236)) (q (w 0xbcc17781fb0fa5 0x16618388468027 0x225406a80231089 0x5c02c406b9136) (w 0x184c3ba86191146 0xc003817300d6 0x8e0018022802f 0x21e200bcdcf002d))))) (q (q (q (q (w 0xae406b40598392 0x8fc1e8848d0e0a 0x341c18c831d05c6 0x297c31f80ad16f2) (w 0x5cc24d8567062a 0x1b6c3b5800311c2 0x1da447f87750d8e 0x8c422406b8c1e)) (q (w 0x2112011c0030392 0x1ac0114075816a 0x5c6e7800302e6 0x4e44424017800e) (w 0x5c45480410047 0x227c0e48003000e 0x5e6e78003002e 0x166001805910f5))) (q (q (w 0x226430c804710fd 0xd3c1b88248808f 0x1cfc02285811c22 0x7c305861910f6) (w 0x7e0018047091e 0x7c023801910f1 0x14ac2d78dd48033 0x1ec5bc821d0582)) (q (w 0x14434863f1232 0x1a7c68386790d8e 0x18543b488ff0eea 0x8424d801f8006) (w 0x29643b588e1046a 0x11e03c86150ee6 0x7e0108235003d 0x1c00b80470031)))) (q (q (q (w 0x141c20a8d18802f 0x5e6e780168033 0x1c0e480231151 0x227c00180170082) (w 0xa74003cdcf002e 0xc2402d8646802f 0x2c3e78217037a 0x12c304848f008a)) (q (w 0xc00b833d000e 0x5e003860d05ea 0xc24782110701 0x724003800b1146) (w 0x8600381490006 0xec00581391145 0x2d2020c0070096 0xc003804106aa))) (q (q (w 0x1a00bc021002e 0xe02003c0170292 0x1a00bc0030a22 0x22410540079b9e) (w 0x94402a40218492 0x2ec23f40418006 0x18c5e183ef131a 0xdfc010812303ae)) (q (w 0x3dc0ec8239012a 0x297a010c00302e6 0x1b6c118828d0632 0x23fc3b588e10eea) (w 0x116001860f0ed2 0x5cc003827b116e 0x14ec01380410042 0x22da010c0550006)))))) (q (q (q (q (q (w 0x186444f87d5058a 0x860108619014e 0x18643ea811b10a1 0x240c010c0030042) (w 0x99413380568083 0x11e00181730246 0x1c0208d3d1125 0x11c01640218042)) (q (w 0x9d404182b30246 0x8e40b98465057e 0x224a016c003049a 0x214414d80070a02) (w 0x10630c8021005a 0x65c29380af0c7d 0x1445c80071126 0x10630c80210082))) (q (q (w 0x8a023c2f70af1 0x8630c80210082 0xc023830f0511 0xa32011c007007a) (w 0x1c0814041850a 0x84025c60d008f 0xc003804080ab 0xbd417387ce8083)) (q (w 0x2c29d8647120e 0x154001833d0c1a 0x88c02040558042 0x1060018173001e) (w 0x15602a829d0041 0x24e45bc8e0300dd 0x1b6446b88ff0c9e 0xd1c49186d10daa)))) (q (q (q (w 0x12c14582a30346 0xc3068c43001e 0x223469f889880af 0x2c002800700ae) (w 0x21fa02bc0550042 0x2234306828b012e 0x8402b800b000e 0x1194323405780aa)) (q (w 0xc232405b8006 0x3a462181be80c7 0xc025800b1096 0x12c09c887e8097) (w 0x15c02a80210016 0x12e00182748043 0xa2202ac00304fd 0xc14640578006))) (q (q (w 0x1be001811080d7 0x3ba03fc0030225 0xc0ee40838006 0x22e00181a48113) (w 0xb4a048c003058d 0xc16d40958006 0x28600180f2812f 0x81a051c0031239)) (q (w 0xc05440a78006 0x2ae00182e48153 0xbfa057c00305cd 0xc0f040b38006) (w 0x2ee001830a816b 0xcc2060c003065d 0xc19940c38006 0x31e00181c8818b))))) (q (q (q (q (w 0xd52065c0030691 0xc1b540d18006 0x356001826e81a7 0xdf206bc003031d) (w 0xc00d40d98006 0x36e00182628037 0x42a06fc0030461 0xc07d40e58006)) (q (w 0x1a6001806881d3 0x10a04ec0030139 0xc08340438006 0x3be001826881d7) (w 0x5ca007c003001d 0xc08d40f38006 0x3de001825081eb 0x27a07cc0030499))) (q (q (w 0xc0b0409f8006 0x3f600181e681f7 0x9b207fc0030459 0xc0cd41018006) (w 0x41e00182ae820b 0x9ea084c0030449 0xc17c410b8006 0x4460018302821f)) (q (w 0xa4a089c0030601 0xc08641158006 0x2cc6a68d668007 0x43624b82128167) (w 0x19f40f180b102dd 0x42a058c83d01be 0x1dd208dc00701ee 0xa6208ec613060e)))) (q (q (q (w 0x1dd448c86db0b5e 0x49e00281218c26 0x3e40318c050095 0x15603180548097) (w 0x4a631f81850e85 0x18fc1718b4101c1 0x1b6c47088ff14be 0x1dd43b587690baa)) (q (w 0x2bc45486131232 0x1f2c07a88470c8e 0x22940038889000a 0x8408e812b8042) (w 0x22a40078c42823b 0x7e43aa88a2825b 0x10f4160830c825f 0x14ac0368b7903fa))) (q (q (w 0x2ab431f88691232 0x1dd433c86c7023e 0x1dc432e876911fe 0xb442341318c1e) (w 0x4b40958021024e 0x43c451402d8042 0xb4003811d108e 0x16c311411d8042)) (q (w 0x18240208223001e 0x84016811d1152 0x1b1c0978aac805b 0x8409586130eea) (w 0x104098887a8083 0x8444488a5000a 0xb6095802d000e 0x8401680cd1151)))))))) (q (q (q (q (q (q (w 0x840038889116a 0x3dc07980448043 0xb63e780f51096 0xb43ea8273116d) (w 0x17543c5402d809a 0xe1c7138cb104aa 0x10942e786151232 0x1f443ea808b0b76)) (q (w 0x46c08585790f8e 0x158c067823301de 0x3cc0028007005a 0xe4016c021009a) (w 0x12c42540399166 0x185c3ba86c70072 0x13445b802d01e6 0x18cc6838080805b))) (q (q (w 0x1b1c28288e10f2a 0xbb401189e10d7e 0x2e3444988b910a2 0x3546c582b903f2) (w 0x10942e781710482 0x43c2bc80ef0b76 0x182c0678233007a 0x3cc026802d0ac6)) (q (w 0x8e0108005000e 0xb63e280d71109 0x1c2201cc8ff1a0d 0xf3c0d082f305aa) (w 0x10608c86ec807b 0x79450085c301c1 0x1974004834705c6 0x175428c86db11c2)))) (q (q (q (w 0x1dd43b587710b5e 0x185448c86451646 0xcf401080050c1a 0x1f9a022c0230546) (w 0x174c29580ad017e 0x257c0fd892911c2 0xcd436886d30df6 0xa8c08f8ba9032a)) (q (w 0x21fc02187cf0097 0x40c1458005116e 0x10e0118007008a 0x13600580cf1109) (w 0x10e02280210086 0x45404a817f08ad 0x313c0198099006a 0x6f40d5801b02ca))) (q (q (w 0x12c3e780df01b6 0x10c1e3828b000a 0x8c45b80070206 0x53a00dc021008a) (w 0x14ac2ad8557017e 0xd631e863f0a32 0x6ac6798d3b0485 0x2e40c386fa80b7)) (q (w 0x23fc332863f006a 0x6340cc86d10dae 0x16c3da807708ce 0xa2c02587d50356) (w 0x12e151833d0c8a 0x40c021801b0016 0x8c0028007008a 0x1b41c2401b8042))))) (q (q (q (q (w 0x17c41618a630262 0xf2c17787cf03fa 0x22cc425811301ea 0x159c5918531111a) (w 0x1b1c00d8005000e 0x1dac49887750cf2 0xe12021c0230c2a 0x1b42f881fd14c6)) (q (w 0x21a45568b790a62 0x1164988b23023e 0x6c42080f50f8a 0x19e400388771102) (w 0x18543b587750d8e 0x33c2b380050046 0x7a021c0210086 0x3d43e3801f80f2))) (q (q (w 0x238400d80071086 0x18543b98a590ed6 0x145a02dc0430046 0xf4000807106f6) (w 0x14ac2d787010dd6 0x2d0459189190a62 0x2964021805b0003 0x1da43b986c711c2)) (q (w 0x159c30a87750ed6 0xf601184bb000a 0x10e42180d11125 0x16e42580d1116d) (w 0xf400d8021009a 0x6c02d8020809b 0x4341244071807a 0x18c074809d0152)))) (q (q (q (w 0xee43da8d3b0372 0xd8c2c78b1d077e 0x14c429585d11a3a 0xae416081f903fa) (w 0x2de431f863d1a0e 0x235c47f8869155a 0x3d43ea88b90c16 0x49444840778016)) (q (w 0x1e54363809b017a 0x33fc53a80e10c7e 0x93c3514081823e 0x2d435f81cd0d0a) (w 0x7f417e82f30436 0x53403682350102 0x1a54378874f0082 0x47c03b877b0cde))) (q (q (w 0x22e42b180050ace 0x1e400380210086 0x6c42880f50faa 0x8c01e80710016) (w 0x1c33f401b809a 0x440b380268047 0x1400389031136 0x2ca013c01b0042)) (q (w 0xf6007803f0bee 0x1c43b88930472 0x3cc01e404181e6 0x6c2bf403d8472) (w 0x72026c027000e 0x9c020804d007a 0x6c011401d8036 0x12141b98c848047)))))) (q (q (q (q (q (w 0x18c42dd8d1d0aee 0x5f45ff831d06a2 0x22642b185931232 0x1b6c47080390012) (w 0xa8c3ba876b0ed2 0x226c00888790c22 0x1400380231206 0x7600e801b0042)) (q (w 0x6c00e804f008d 0x3c061803e803b 0x1c079804d0446 0x2010c01d078e) (w 0x1dcc36388e114b2 0x18543ba876b0ed2 0x1c2b38887113e 0x74010801b000a))) (q (q (w 0x373c0a440019b9e 0x57a000c01b0002 0x37c0d58105054e 0x6d4058400781ee) (w 0x210c07a87c68037 0x33dc0ba80c0803b 0x5d416b402182be 0x4d409980ab0492)) (q (w 0x39424780ed0042 0x8607b80910cc6 0x16f45ff880500f9 0x328c01087d48047) (w 0x1cdc42b80a68043 0x1fac45b8c15047a 0x21b43da80a3110a 0x429389290da2)))) (q (q (q (w 0x8630c80210272 0x8601086191125 0x1dac470889b0045 0x225c30887750db6) (w 0x14010889f0002 0x1f2c71786628043 0x43b588e11142 0x22543098775060e)) (q (w 0x8601088891152 0x84011c05f108d 0x14c0fa8ab68043 0x70400a8249013e) (w 0x5606f825b1376 0x8f414882810245 0x644451895b00ca 0x1eb404780f7033e))) (q (q (w 0x1a443d402790b2 0x3dc450876b004e 0x9e30980010f96 0x5424a808d1251) (w 0x16f43818604802b 0x5443d83790056 0x5b40948d2b0ba6 0x1dac47088c90d8e)) (q (w 0x22843b8865d11fe 0x1dd436d80090f96 0x64430987691146 0x9c00082a312b6) (w 0x1da447f83150c32 0x2601080050c26 0x184c3ba8619060d 0x24ac6bb40098012))))) (q (q (q (w 0x3dc0cf81a70f6a 0x22a43ea85271946 0x540398884802b 0x2445488b10042) (w 0x140414d40158002 0x8400480151152 0xd8444f40098046 0x1aa004c009002b)) (q (w 0x8e124802181fa 0x86124807f0041 0x152011c0e90045 0x21a415c802780de) (w 0x184c3ba86c701f2 0x82015c0f50f96 0xac444402181a6 0x532015c0090c32))) (q (w 0x21ec03c8dc30142 0x14640fe88a3182a 0x18fc5568b790bde 0x217c444811f10d2) (w 0x23243ba86790d8e 0x18443b488ff0ed6 0x3d43e580011142 0xae01586190012)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,990895284061208709),(2,67),(3,9150598488683864588328),(4,136354475802710),(5,2040039),(7,16711622696),(8,8301998720045908934720),(9,14906365385718871957526),(10,136354475982934),(11,15101239506),(12,517283698217826776600584415655599027011592),(13,69823768108488132276723857),(14,116553870213144),(15,940948383216996781815815807001),(16,959370087072055336),(17,846777894814400552),(19,117110941876402),(20,1026915284114505769),(21,9150593985082089455700),(22,1013419875374792728),(23,454899299512557600),(24,123709488275657),(25,6789145001034830217362),(26,115461861519560706993111088),(27,110510717607976),(29,16711745608),(33,8302003223645469179968),(34,567642501288336325099182599899501402857497),(36,12101392912512276561927),(37,5030594719707483091972736288301097),(43,103366039732372),(44,959376678235848776),(45,1035951623782727744),(46,14631420108),(48,125357748215893),(49,1581245),(51,1035953272848613449),(52,1878102206461943881),(53,103366442385556),(55,1745045),(58,8301994205448816295961),(61,1261074417795104776),(65,1243006692703223812),(66,123709689569481),(67,991339),(68,1315075283132653572),(69,101709120864280),(73,8560329705424642711685),(75,68916889244808477935108256),(81,1026874047126118425),(82,55531511914569),(83,14765711573),(85,887312493034242182),(86,25501900845),(87,140754200223897),(91,8458027278539588310483258397016108),(93,83572884029464),(98,12617973907),(99,15101255893),(101,136904768675993),(104,136904298913985),(108,123709756711065),(109,16711622809),(110,15385039467770274095140),(111,1253525),(112,1837526928459399234),(113,14094325903191166230688),(114,14295441557),(115,8523409190180961189928),(117,93695662018141301674024967),(120,6288279869675535454833924760608790),(122,1581209),(123,12416393256),(124,12953526312),(125,124807187726484),(127,1049439878515859496),(128,123708548259880),(129,14228062292),(130,123707407409288),(131,136905708085288),(132,1315075283132653589),(136,125351036977176),(139,1040453574142902404),(144,66524883197977),(152,36573917135932263890231321),(161,1873556823916224580),(164,16711860310),(165,8539156908491013134474557767491606),(197,968375085693083795),(201,99135348685643407501205512),(207,968384433152589977),(217,12544240880419607224340),(226,9076843046387410649286),(247,25995041419526863155535878),(256,1324083581899038726),(258,9445746396616359223456),(275,1603336999258267693),(286,128108608430120),(299,1049465172316979241),(303,77380403053824954267336824),(304,8560302679977648242884),(325,983147),(330,1878056575655550996),(334,16710631448),(336,968389928563171462),(338,126458065068125),(341,8781695141206379520040),(342,66524815949849),(366,3969679664935280474793129573946818689151483950),(373,689131016531525672),(378,14362280022),(381,1153045206041075745),(395,14647043593583743614985),(422,208914457780309),(424,33551602622931085042335788),(451,8121057372),(573,69288159465800236891168511194678378542),(681,1603336997244870692),(780,991329),(804,208915330334811),(808,1751958533056086060),(814,3481969),(820,3252501),(828,3547417),(839,3252519),(841,3350823),(844,3449129),(854,14942340130748496445506),(867,3547447),(877,3547457),(891,3481929),(896,14610298737421724516418),(897,229254953082957),(929,170428396429334),(937,13134536697925339521029),(985,262463237744544753136515039236),(1005,208913987936333),(1007,1013422629590401145),(1017,1108003719121903763),(1026,208914457567291),(1032,66524816048160),(1076,20804157465),(1078,175926222725137),(1096,14610298739071461736514),(1122,544953148775759880),(1124,3416421),(1131,3383607),(1136,3416445),(1137,27985223740),(1139,4685801187111571103467229456957588),(1146,2693440830086247030806),(1151,3383679),(1164,991342),(1176,3416405),(1208,262470492037476332793191841836),(1209,140754200223928),(1221,8120926268),(1252,3129567),(1267,3449161),(1315,25502195804),(1317,8412616123095850721344),(1324,3514697),(1327,1720583986340175932),(1344,12101392913613734617113),(1366,20804059161),(1416,25502195772),(1425,991326),(1427,208914457731149),(1440,25502064717),(1468,20803952659),(1469,13134568224769045602309),(1472,175926222913561),(1473,53332622934048),(1479,8302025743298712903840),(1484,99135643833552435346219033),(1492,175926222856217),(1500,1040453574143393993),(1507,122060220211335),(1509,1040455223679312073),(1511,1603336998922854436),(1520,175926223003680),(1529,195720251220036),(1535,21475369005),(1552,8412674679794329354372),(1589,120960709206212),(1622,8191322730618124664967),(1624,25300926543),(1663,15089819494548301324294),(1667,3129391),(1678,4021795574920528740398),(1684,2150170654704944627616125928456236),(1698,210031417851951),(1701,6778765404),(1728,99139001406682379873419305),(1736,1153045214430175327),(1767,87),(1791,8523395679381877997679),(1811,8121057340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x17bc3b5870308f5 0x14ac29888690582 0x23fc31e827d0c7e 0x1dd43638aad0ed2) (w 0x217c45080398c26 0x407a87cb114a 0x5430c80090056 0x14040538892802b)) (q (w 0x65c2938b8309ee 0x227c45480f50faa 0x25ca004c009002a 0x243238149001e) (w 0xae3048106802b 0x4247806f1841 0xa9405288aa807b 0x3401d803d0206))) (q (q (w 0x2c03180c50046 0x54015800f0c1a 0x2c45180010012 0x2430682f50012) (w 0x1f3c32380ae801b 0x3405180090016 0x28c14e400f8002 0x240078001067a)) (q (w 0x2400588a3001a 0x266e780090292 0xc407280d911cd 0x22006c001091e) (w 0x62c175400f818e 0x37c0d58105195a 0x1c004401581ee 0x8e07f8104800f)))) (q (q (q (w 0x1f1a01dc1ab033d 0x17241c38505018e 0x16bc01c403d8012 0x210a01cc0051232) (w 0x1d4421403f818e 0x45c5e382a08083 0x17c443440479772 0x19bc49888d70366)) (q (w 0x13608f814d0ce2 0x25a027c5c9164d 0x3d442640538c06 0x9ac01440558fa2) (w 0x1bc0c0800300ae 0x1bdc5cc40038002 0x214407a87d48053 0x1444029802680af))) (q (q (w 0x154a013c00100c6 0x64401a405383a2 0x40401ac2a3068e 0x238447f8a5f063a) (w 0x1dd43b587690db6 0x97a02fc0090c22 0x1914004805f0356 0xbec408405f867a)) (q (w 0x1960048b231316 0xe1c59184f71b21 0x1b644b82f50b7a 0xcf4322800500be) (w 0x2da02fc0010012 0x32c42ea831d064a 0x184448c8e270ed6 0x1f5401885bd0f8e))))) (q (q (q (q (w 0x17c3e487cd0fa2 0x17e00080050012 0x23fc01a80150011 0x1da418e85190db6) (w 0x18440328b230eea 0x224a00ac009000a 0x1c45b800d0096 0x140048015005a)) (q (w 0x24036833d0c8a 0x402f833d0c8a 0xc741928d28800f 0xf459185d50ba6) (w 0x16f41c389191c4e 0x1f243e687d10faa 0x1e0008005000e 0xbd400480db0075))) (q (q (w 0x8a006c0070c1a 0x36c065800d04ae 0x1c30682f50016 0x2c3e780010012) (w 0x52c3c74007800e 0x140908006801b 0x240d7825e802b 0x18f2016c33d0c8a)) (q (w 0x2e041a88297001a 0x2ffc0ca811f17c2 0xb444280a5001b 0x22c445c886d0f6a) (w 0x400480c71126 0x291c4028350805b 0x23fc470863d015a 0xd62de86d10da6)))) (q (q (q (w 0x22e40638893005a 0x2400280151162 0x21da00ac001000e 0x4455402d80b2) (w 0x21fc00680668077 0x54015800b006a 0x182006c001000e 0x40c01d800d0002)) (q (w 0x14306800b001e 0x3c2006c0150056 0x235c34c811f005e 0x1b4436a828b1156) (w 0x415181951752 0x54306800b001a 0xcfc462400d800e 0x17ac04480250212))) (q (q (w 0x19443ed8bcf0d0a 0x25c446488e10cba 0x1dac3b8831d064a 0x389c26d85d50ba6) (w 0x2c8c48c83870c22 0x226c42d8007113e 0x400688970b7a 0xbd200ac00d0292)) (q (w 0x1c00a82a3055a 0xcc0354007801a 0x1efc0d580df0316 0xfc01c80090116) (w 0x21242de8e270632 0x3600080070012 0x39c04989c9008d 0x64a00ac009047a)))))) (q (q (q (q (q (w 0xe1c100807b00a2 0x1c0468e8693062e 0x14c40708b790582 0x2ab431f8d070a56) (w 0x1dd433c86c710d2 0x1dcc52c876911fe 0x184c3b588e11682 0x1f34007888b115a)) (q (w 0x5443e800101ea 0x22ac309876911fe 0x400680f5000a 0xaac05d80aa802b) (w 0x8f45e583b304c2 0x9403487c4804b 0x24642e880c70f8e 0x3e407a80090f9e))) (q (q (w 0x1dac2de8e270632 0xe444640258c22 0x712015c0090062 0x11c3f9853501f6) (w 0xecc0738093006e 0xbe004860b047a 0xae07c80f50056 0x14ac3a185ef05b9)) (q (w 0x1431f811f10d2 0x32c4004853b005a 0x1dac46487750d8e 0x23fc3b8865d1a8a) (w 0x389c18c802b0ed2 0x5430880250b7a 0xdcc635402b801a 0x13dc0158bf3111e)))) (q (q (q (w 0x1dac46485bd070e 0x9401c80150c22 0x222a006c00d002a 0x1b1c1e38031008a) (w 0x18543b587750cf2 0x240038111115a 0x296400f40158002 0x1dac470887d0ee6)) (q (w 0x400381110c2a 0x44400a887d0262 0x340028007115a 0x6ac10240158002) (w 0x212c32287bf1796 0x1f7c02e401f8012 0x6c43e78b8f1796 0x1834004801f01ea))) (q (q (w 0x6c6c0401f800e 0x212c3df88411496 0x400480c7003a 0x20c06480128037) (w 0xa5406e8b7b03a2 0x7c00d80f50f8a 0xd3444886ad0cd2 0x154063801d009e)) (q (w 0x1b1c00280070012 0x1dcc52c88c90eea 0x2c4418c85bd1962 0x238400a8a4709ee) (w 0x4e00686150ed6 0x1c00480390081 0x2f2c0d880e28037 0x760048031111a))))) (q (q (q (q (w 0xb403c86490031 0x2429d8039003a 0x1dcc52c876911fe 0x291c27b85bd1962) (w 0x4c00d876b11c2 0x3430a8015000a 0x8c3df400d810e 0x15c06886090c4e)) (q (w 0x4e00380090116 0x445880d11091 0x2144005805a802b 0x6600480070017) (w 0x6e07c8063005d 0x2de410083170091 0x1c046a2868f155a 0x1bcc3a8878d0286))) (q (q (w 0x1a427e85050d7e 0x3c0218379014a 0x22e402d801b110a 0x4fc00c80d101f2) (w 0x542de80050026 0x4e0048007001a 0x1eca005c00b0011 0x17bc16082270ea6)) (q (w 0x2ab44348b791622 0x1e3436388c911c2 0x155428c863f0f2a 0x34445c84f70362) (w 0x37fa00cc009010a 0x1464556863d03f2 0x1e1c36383b31a96 0x64523877b11fe)))) (q (q (q (w 0x16c0188bcb0086 0x5400580d100ae 0xa200cc009000a 0x2ab447a86c30bc2) (w 0x38431e8cff03fa 0x141403c811f009a 0x3c021863f014a 0x6444280051172)) (q (w 0x24068801500ae 0x1c00680130016 0x116407581ee800b 0x279c0298b991502) (w 0x1b1c46488e3052a 0x143ca878d0f1e 0x2214007804306f2 0x34402b88b90032))) (q (q (w 0x3400a80130016 0xaaa002c0070012 0x3e40108027047a 0x180c00b400b8362) (w 0x22640d8800b0006 0x246427b83190ba2 0x2400883871c4e 0x225c2de8007108a)) (q (w 0x1417a8001000a 0x1b9e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h14 h15 h27 h28 h44 h51 h52 h56 h58 h59 h62 h63 h64 h78 h91 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4004 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z959 u51 51),(R u101 Z1894 101),(R u121 Z2943 121)⟩,⟨⟨Z176,Z4108,Z176,Z176⟩,(R u85 Z1156 85),Z2064,Z3463⟩,⟨(R u78 Z496 78),Z1437,(R u62 Z2341 62),Z3665⟩,⟨(R u78 Z723 78),Z1732,Z2630,Z3876⟩⟩,⟨⟨⟨Z35,Z4029,Z35,Z35⟩,Z1016,(R u101 Z1935 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u78 Z288 78),Z4133,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1199,Z2126,Z3517⟩,⟨(R u15 Z519 15),Z1511,(R u15 Z2389 15),Z3721⟩,⟨Z795,Z1765,Z2689,Z3903⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,(R u85 Z1060 85),Z1983,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z403,(R u57 (R u27 Z1248 27) 57),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨Z566,(R (R Z1627 u28 28) u31 31),(R (R Z2458 u44 44) u64 64),Z3775⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u56 Z2766 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u56 Z2025 56),Z3341⟩,⟨Z462,(R Z1336 u122 122),(R u37 Z2291 37),Z3635⟩,⟨(R Z615 u108 108),Z1659,(R Z2511 u51 51),Z3839⟩,⟨Z908,Z1854,(R u56 Z2869 56),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z983 u91 91),(R u101 Z1901 101),(R u121 Z3028 121)⟩,⟨⟨Z181,Z4115,Z181,Z181⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z3495⟩,⟨Z500,(R Z1441 u91 91),Z2356,Z3689⟩,⟨(R (R u15 Z745 15) u31 31),Z1749,Z2643,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,(R u101 Z1939 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,Z1203,(R (R Z2141 u44 44) u58 58),Z3524⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1521 u14 14),(R u63 Z2394 63),Z3758⟩,⟨(R u78 Z815 78),(R Z1788 u51 51),(R Z2699 u120 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4071,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z3317⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R Z2196 u59 59),Z3591⟩,⟨(R Z586 u28 28),(R (R Z1632 u28 28) u64 64),Z2464,Z3782⟩,⟨(R u85 (R u65 Z873 65) 85),Z1819,(R u62 Z2770 62),Z3930⟩⟩,⟨⟨⟨Z150,(R Z4090 u51 51),Z150,Z150⟩,(R u85 Z1107 85),(R u56 Z2031 56),Z3415⟩,⟨Z474,(R Z1340 u122 122),(R u101 Z2311 101),Z3644⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 (R u1 Z1678 1) 37),Z2560,Z3858⟩,⟨Z924,(R Z1866 u108 108),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R u37 Z1907 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z185,Z4119,Z185,Z185⟩,Z1182,(R u121 Z2096 121),Z3505⟩,⟨(R u78 Z504 78),(R (R Z1470 u31 31) u61 61),(R u78 Z2368 78),Z3708⟩,⟨Z777,Z1754,Z2675,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1035,(R u37 Z1959 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4145,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1222,(R (R Z2164 u108 108) u122 122),Z3563⟩,⟨(R u27 Z532 27),Z1537,(R u63 (R u15 Z2402 15) 63),Z3762⟩,⟨(R u78 Z819 78),Z1798,(R u37 (R u21 Z2719 21) 37),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z3323⟩,⟨(R u65 Z437 65),(R (R Z1310 u28 28) u58 58),(R Z2219 u108 108),Z3614⟩,⟨(R (R Z591 u28 28) u44 44),Z1648,Z2477,Z3827⟩,⟨Z896,(R Z1841 u52 52),Z2806,Z3934⟩⟩,⟨⟨⟨Z157,Z4094,Z157,Z157⟩,(R u85 Z1112 85),Z2046,Z3433⟩,⟨(R Z481 u14 14),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2320 101),Z3652⟩,⟨(R u78 Z701 78),(R u101 (R u65 Z1704 65) 101),(R Z2566 u58 58),Z3862⟩,⟨Z929,(R Z1870 u108 108),(R u57 Z2928 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1913 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z190,(R Z4126 u51 51),Z190,Z190⟩,Z1193,(R u121 Z2109 121),Z3510⟩,⟨(R u27 Z515 27),Z1500,Z2382,Z3715⟩,⟨(R u15 Z785 15),Z1758,Z2682,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1039,(R u37 Z1969 37),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z378,Z4156,Z378,Z378⟩,Z1235,(R (R Z2169 u108 108) u122 122),Z3569⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1548 u126 126),(R (R Z2434 u79 79) u127 127),Z3767⟩,⟨Z823,Z1808,(R u101 (R u85 Z2746 85) 101),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u56 Z2017 56),Z3331⟩,⟨(R u65 Z449 65),Z1316,Z2276,Z3618⟩,⟨Z599,Z1653,Z2485,Z3832⟩,⟨Z901,Z1845,(R (R Z2853 u120 120) u127 127),Z3982⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,(R u21 Z1133 21),Z2055,Z3439⟩,⟨Z489,Z1433,Z2330,Z3658⟩,⟨(R u78 Z718 78),Z1726,(R Z2589 u122 122),Z3868⟩,⟨Z936,(R u101 Z1889 101),(R u121 Z2937 121),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨Z177,Z4109,Z177,Z177⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z3467⟩,⟨(R u78 Z497 78),Z1438,(R u62 Z2343 62),Z3668⟩,⟨(R u15 Z725 15),Z1734,Z2636,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u101 Z1936 101),(R Z3100 u122 122)⟩,⟨⟨(R u78 Z290 78),(R Z4134 u51 51),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u56 Z1200 56),Z2135,Z3519⟩,⟨(R u27 Z520 27),(R u62 Z1513 62),(R u63 Z2390 63),Z3724⟩,⟨Z796,Z1770,Z2693,Z3904⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R u85 Z1061 85),(R u101 Z1985 101),Z3309⟩,⟨Z404,(R u57 (R u27 Z1251 27) 57),(R (R Z2193 u44 44) u59 59),Z3577⟩,⟨Z567,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2459 u64 64),Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R u62 (R u56 Z2767 56) 62),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u56 Z2028 56),Z3384⟩,⟨Z463,(R Z1337 u122 122),(R u101 Z2304 101),Z3637⟩,⟨(R Z616 u108 108),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3840⟩,⟨Z920,Z1860,(R u56 Z2875 56),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121)⟩,⟨⟨Z182,Z4116,Z182,Z182⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3496⟩,⟨Z501,(R Z1442 u91 91),(R u78 Z2359 78),Z3690⟩,⟨(R (R u15 Z747 15) u31 31),Z1750,Z2644,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z305 15),(R Z4141 u51 51),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1213,(R Z2142 u58 58),Z3525⟩,⟨(R u27 Z528 27),Z1527,(R u63 (R u15 Z2398 15) 63),Z3759⟩,⟨(R u78 Z816 78),(R Z1791 u51 51),Z2700,Z3908⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4072 u51 51),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3318⟩,⟨(R u1 Z411 1),(R Z1282 u91 91),Z2211,Z3598⟩,⟨(R (R Z588 u28 28) u44 44),Z1645,Z2469,Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),Z1831,(R u62 Z2771 62),Z3931⟩⟩,⟨⟨⟨Z151,Z4091,Z151,Z151⟩,(R u85 Z1108 85),Z2033,Z3417⟩,⟨Z475,(R u27 Z1355 27),(R u101 Z2313 101),Z3645⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3859⟩,⟨Z925,Z1867,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,(R u37 Z1908 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z186,Z4121,Z186,Z186⟩,(R u56 Z1189 56),(R u121 Z2100 121),Z3506⟩,⟨Z505,(R u85 Z1481 85),(R u78 Z2370 78),Z3710⟩,⟨(R u15 Z782 15),Z1755,Z2676,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u37 Z1960 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z353,(R Z4148 u51 51),Z353,Z353⟩,Z1225,(R (R Z2166 u108 108) u122 122),Z3564⟩,⟨Z542,(R u78 Z1538 78),Z2409,Z3763⟩,⟨Z820,Z1799,(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,Z3325⟩,⟨(R u65 Z440 65),(R (R Z1311 u28 28) u58 58),(R Z2220 u108 108),Z3615⟩,⟨Z593,Z1649,(R Z2482 u108 108),Z3828⟩,⟨Z897,(R (R Z1842 u44 44) u52 52),(R u63 (R u56 Z2814 56) 63),Z3935⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,Z1129,Z2048,Z3434⟩,⟨(R Z484 u14 14),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u101 Z2322 101),Z3653⟩,⟨(R u78 Z707 78),Z1712,(R (R Z2567 u52 52) u58 58),Z3863⟩,⟨Z930,(R u37 Z1878 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1932 101),Z3085⟩,⟨⟨Z191,Z4127,Z191,Z191⟩,(R u56 Z1195 56),Z2117,Z3512⟩,⟨Z516,Z1501,(R u63 Z2385 63),Z3716⟩,⟨(R u15 Z786 15),Z1760,Z2683,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,(R u37 Z1970 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z399,Z4157,Z399,Z399⟩,(R u57 (R u27 Z1239 27) 57),Z2170,Z3570⟩,⟨(R (R Z563 u79 79) u91 91),(R (R (R Z1605 u79 79) u91 91) u127 127),Z2435,Z3769⟩,⟨Z830,Z1809,Z2753,Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u56 Z2019 56),Z3333⟩,⟨(R u65 Z450 65),Z1317,(R u37 Z2278 37),Z3619⟩,⟨Z612,Z1655,(R Z2486 u108 108),Z3833⟩,⟨Z903,Z1847,(R (R Z2856 u120 120) u127 127),Z3983⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R u21 Z1141 21),(R Z2058 u120 120),Z3446⟩,⟨(R u78 Z491 78),Z1434,(R u62 Z2332 62),Z3660⟩,⟨(R u78 Z719 78),Z1727,(R Z2591 u122 122),Z3873⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),(R u121 Z2938 121),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4008,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u101 Z1896 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z178,Z4111,Z178,Z178⟩,(R u85 Z1158 85),(R u57 Z2070 57),Z3488⟩,⟨(R u78 Z498 78),Z1439,(R u62 Z2346 62),Z3670⟩,⟨(R u15 Z731 15),Z1735,Z2641,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u101 Z1937 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u78 Z291 78),Z4135,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u56 Z1201 56),(R (R Z2138 u44 44) u58 58),Z3521⟩,⟨Z521,(R u62 Z1515 62),(R u15 Z2391 15),Z3742⟩,⟨Z797,Z1772,(R Z2696 u120 120),Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4069,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R (R (R Z3312 u120 120) u126 126) u127 127)⟩,⟨Z405,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨Z570,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2460 u44 44) u64 64),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R u62 (R u56 Z2768 56) 62),Z3928⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u85 Z1104 85),Z2029,Z3395⟩,⟨Z469,(R Z1338 u122 122),(R u101 Z2307 101),Z3639⟩,⟨(R Z617 u108 108),(R u37 (R u1 Z1672 1) 37),Z2537,Z3841⟩,⟨Z922,Z1863,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z1905,Z3052⟩,⟨⟨Z183,(R Z4117 u51 51),Z183,Z183⟩,(R u85 Z1168 85),Z2086,Z3500⟩,⟨(R u78 Z502 78),(R Z1445 u91 91),(R u78 Z2362 78),Z3703⟩,⟨(R (R u15 Z748 15) u31 31),Z1752,Z2645,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1031,Z1957,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R Z323 u5 5),Z4142,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,(R (R Z2143 u44 44) u58 58),Z3540⟩,⟨(R u27 (R u15 Z529 15) 27),(R u78 Z1529 78),(R u63 Z2399 63),Z3760⟩,⟨(R u78 Z817 78),Z1796,(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z3321⟩,⟨(R u1 Z415 1),Z1288,(R Z2217 u108 108),Z3603⟩,⟨(R (R Z589 u28 28) u44 44),Z1646,Z2471,Z3823⟩,⟨Z883,(R (R Z1839 u44 44) u52 52),Z2798,Z3932⟩⟩,⟨⟨⟨Z155,Z4092,Z155,Z155⟩,(R u85 Z1109 85),Z2042,Z3418⟩,⟨Z479,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u101 Z2316 101),Z3649⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3860⟩,⟨Z927,(R Z1868 u108 108),(R u57 Z2926 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u37 Z1910 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z187,Z4124,Z187,Z187⟩,Z1190,(R u121 Z2102 121),Z3508⟩,⟨Z512,(R u85 Z1490 85),(R u78 Z2373 78),Z3712⟩,⟨(R u15 Z783 15),Z1756,Z2677,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4043 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1037,(R u37 Z1961 37),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z359,(R Z4149 u51 51),Z359,Z359⟩,(R Z1230 u120 120),(R (R Z2167 u108 108) u122 122),Z3566⟩,⟨Z547,(R u78 Z1540 78),Z2413,Z3764⟩,⟨Z821,Z1800,(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z2011,Z3327⟩,⟨(R u65 Z443 65),(R (R Z1312 u28 28) u58 58),(R Z2221 u108 108),Z3616⟩,⟨Z594,Z1650,(R Z2483 u108 108),Z3829⟩,⟨Z898,(R (R Z1843 u44 44) u52 52),(R u63 (R u56 Z2815 56) 63),Z3937⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,(R u21 Z1130 21),Z2050,Z3436⟩,⟨(R u78 Z486 78),Z1431,Z2325,Z3654⟩,⟨(R u78 Z713 78),Z1723,Z2583,Z3864⟩,⟨Z932,(R u37 Z1882 37),(R u121 Z2935 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4027 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1933 101),Z3087⟩,⟨⟨(R u78 Z284 78),Z4128,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1196,Z2122,Z3514⟩,⟨(R u15 Z517 15),(R u62 Z1504 62),(R u15 Z2386 15),Z3718⟩,⟨(R u15 Z787 15),Z1761,Z2687,Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,(R u37 Z1972 37),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨Z401,(R u57 Z1242 57),Z2181,Z3572⟩,⟨(R (R Z564 u79 79) u91 91),Z1606,Z2437,Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u62 (R u56 Z2764 56) 62),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),Z2022,Z3337⟩,⟨Z455,Z1325,(R u37 Z2281 37),Z3620⟩,⟨(R Z613 u108 108),Z1656,(R Z2487 u108 108),Z3835⟩,⟨Z904,Z1848,(R u56 Z2862 56),Z3984⟩⟩,⟨⟨⟨Z174,Z4106,Z174,Z174⟩,(R u21 Z1142 21),(R Z2060 u120 120),Z3447⟩,⟨(R u78 Z492 78),Z1435,(R u62 Z2335 62),Z3661⟩,⟨(R u78 Z720 78),Z1728,(R Z2592 u122 122),Z3874⟩,⟨(R u27 Z944 27),(R u101 Z1891 101),(R u121 Z2939 121),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,(R u101 Z1898 101),(R u121 Z3027 121)⟩,⟨⟨Z180,Z4114,Z180,Z180⟩,(R u85 Z1159 85),(R u57 Z2074 57),Z3491⟩,⟨Z499,Z1440,(R Z2351 u14 14),Z3680⟩,⟨(R u15 Z742 15),Z1737,Z2642,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R u101 Z1938 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1202 56),(R (R Z2140 u44 44) u58 58),Z3522⟩,⟨(R u27 Z522 27),(R u62 Z1518 62),(R u63 (R u15 Z2392 15) 63),Z3756⟩,⟨(R u78 Z814 78),Z1774,(R Z2698 u120 120),Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u101 Z1987 101),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨Z406,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨Z576,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2461 u44 44) u64 64),Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u56 Z2769 56),Z3929⟩⟩,⟨⟨⟨Z149,(R Z4089 u51 51),Z149,Z149⟩,(R u85 Z1106 85),(R u56 Z2030 56),Z3412⟩,⟨Z473,(R Z1339 u122 122),(R u101 Z2310 101),Z3641⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z2541,Z3854⟩,⟨Z923,(R Z1865 u108 108),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R u37 Z1906 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z184,Z4118,Z184,Z184⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z3501⟩,⟨(R u78 Z503 78),(R u21 Z1452 21),Z2366,Z3707⟩,⟨(R (R u15 Z749 15) u31 31),Z1753,Z2646,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1033,Z1958,(R u62 Z3178 62)⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,Z1219,Z2161,Z3545⟩,⟨(R u27 (R u15 Z531 15) 27),(R u78 Z1532 78),(R u63 (R u15 Z2401 15) 63),Z3761⟩,⟨(R u78 Z818 78),Z1797,(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),(R u101 Z1998 101),Z3322⟩,⟨(R u65 Z434 65),Z1305,(R Z2218 u108 108),Z3613⟩,⟨(R (R Z590 u28 28) u44 44),Z1647,Z2475,Z3826⟩,⟨Z894,(R Z1840 u44 44),(R (R Z2803 u120 120) u126 126),(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,(R u85 Z1111 85),Z2044,Z3432⟩,⟨(R Z480 u14 14),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u101 Z2317 101),Z3651⟩,⟨(R u78 Z699 78),(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3861⟩,⟨Z928,(R Z1869 u108 108),(R u57 Z2927 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1010 u28 28),(R u37 Z1911 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z188,Z4125,Z188,Z188⟩,(R u56 Z1191 56),(R u121 Z2106 121),Z3509⟩,⟨(R u15 Z513 15),(R u85 Z1493 85),(R Z2376 u126 126),Z3713⟩,⟨(R u15 Z784 15),Z1757,Z2681,Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u37 Z1962 37),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z363,(R Z4151 u51 51),Z363,Z363⟩,(R Z1231 u120 120),(R Z2168 u122 122),Z3568⟩,⟨(R (R Z559 u79 79) u91 91),(R u78 Z1543 78),(R (R Z2432 u79 79) u127 127),Z3765⟩,⟨Z822,Z1801,(R u101 (R u85 Z2745 85) 101),Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),Z2016,Z3328⟩,⟨(R u65 Z446 65),(R (R Z1314 u28 28) u58 58),Z2222,Z3617⟩,⟨Z597,Z1651,(R Z2484 u108 108),Z3830⟩,⟨Z899,(R (R Z1844 u44 44) u52 52),Z2851,Z3981⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,(R u21 Z1132 21),Z2052,Z3437⟩,⟨Z488,Z1432,Z2329,Z3656⟩,⟨(R u78 Z715 78),Z1724,(R Z2588 u122 122),Z3866⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1934 101),Z3096⟩,⟨⟨(R u78 Z287 78),Z4130,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u56 Z1197 56),Z2124,Z3515⟩,⟨(R u27 (R u15 Z518 15) 27),(R u62 Z1507 62),(R u63 Z2388 63),Z3719⟩,⟨Z794,Z1763,Z2688,Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨Z402,(R u57 Z1245 57),Z2183,Z3574⟩,⟨Z565,Z1620,(R (R Z2456 u44 44) u64 64),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u56 Z2765 56),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u56 Z2023 56),Z3339⟩,⟨Z459,Z1328,(R u37 Z2287 37),Z3632⟩,⟨(R Z614 u108 108),Z1658,Z2488,Z3837⟩,⟨Z906,Z1851,(R u56 Z2863 56),Z3987⟩⟩,⟨⟨⟨Z175,(R Z4107 u51 51),Z175,Z175⟩,(R Z1154 u31 31),(R Z2061 u120 120),Z3460⟩,⟨Z495,Z1436,Z2340,Z3663⟩,⟨(R u78 Z721 78),Z1729,(R Z2593 u122 122),Z3875⟩,⟨(R u27 Z953 27),(R u101 Z1892 101),(R u121 Z2942 121),(R Z4003 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
