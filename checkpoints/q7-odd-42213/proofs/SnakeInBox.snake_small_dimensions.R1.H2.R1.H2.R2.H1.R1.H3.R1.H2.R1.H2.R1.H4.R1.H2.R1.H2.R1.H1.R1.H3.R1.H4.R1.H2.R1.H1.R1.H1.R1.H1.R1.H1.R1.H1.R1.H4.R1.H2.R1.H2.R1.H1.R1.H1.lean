import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2670142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 56627600613383) (lf 44535120453641) (lf 1941739)) (node (node (lf 110510650499207) (lf 11275624488) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 16040845519) (lf 17181909238)) (node (node (lf 12147957909) (lf 138551351017536) (lf 12147957909) (lf 12147957909)) (lf 106115288703145) (lf 12617996332616565440534) (lf 3383707)) (node (lf 14832607393) (lf 106115288670369) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 745549) (lf 130307497500845)) (node (node (lf 11611021453) (lf 15301640227) (lf 11611021453) (lf 11611021453)) (lf 35737416572945) (lf 15101206735) (lf 2072701)) (node (node (lf 1677910023) (lf 2031683) (lf 1677910023) (lf 1677910023)) (lf 8254890043) (lf 14967070931) (lf 3440927)) (node (lf 6510092321) (lf 46734412161093) (lf 141302345490641) (lf 3260747))) (node (node (node (lf 1006706695) (lf 98965710602256) (lf 1006706695) (lf 1006706695)) (lf 828759099802157192) (lf 5436448837) (lf 16040730801)) (node (node (lf 7674638256168252850312) (lf 117659019165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 434227) (lf 5704933395) (lf 25636585582)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 11658900734477227950124) (lf 12839492372788973043788) (lf 3244331)) (node (lf 417827) (lf 117111747289221) (lf 55531981545509) (lf 3424599))) (node (node (node (lf 13355901063) (lf 92369177608216) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 8707854109071898083468) (lf 1666398938913718322)) (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 101716973740197) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 828750302635278472) (lf 16644833376) (lf 828750302635278472) (lf 828750302635278472)) (lf 16980091053) (lf 16980353229) (lf 3473719)) (node (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 1612349146651181126) (lf 3391845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 1477220814650114056) (lf 1941613)) (node (node (lf 84122371432581) (lf 12886237248) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 53331750412361) (lf 17181909176)) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 1108003719927611542) (lf 3277077)) (node (lf 990895282853200020) (lf 9445602264933595480224) (lf 1843297) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 12175328519692063703106) (lf 7449927727)) (node (node (lf 5301739535) (lf 1335403) (lf 5301739535) (lf 5301739535)) (lf 11879702697) (lf 14027432137) (lf 1711436586065690684)) (node (node (lf 5838659603) (lf 116561655005256) (lf 5838659603) (lf 5838659603)) (lf 12550824091) (lf 16846119067) (lf 3227941)) (node (lf 53330676293649) (lf 55530236715013) (lf 141302345474209) (lf 3211601))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (lf 876591) (lf 6241755205) (lf 140753462198480)) (node (node (lf 5570207763) (lf 11275165736) (lf 5570207763) (lf 5570207763)) (lf 417811) (lf 14430150867) (lf 210014909087838)) (node (node (lf 1261025489527685128) (lf 138552693194836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685107381) (lf 139103053766869) (lf 3178801)) (node (lf 1466531) (lf 8412634141899923931268) (lf 1603336999258325028) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 13087473688) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 7449747535) (lf 2023603)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 117112149942421) (lf 3227907)) (node (node (lf 12550627475) (lf 15772450916) (lf 12550627475) (lf 12550627475)) (lf 12819316910) (lf 6510338139) (lf 3178813)) (node (lf 125906229469349) (lf 127008023060679) (lf 131407143297191) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 110514274869385) (lf 13429788191944845393964)) (node (node (lf 110512261111941) (lf 13422362659) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 44535388905489) (lf 8389615675)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (lf 136902151184537) (lf 6376104027) (lf 3424537)) (node (lf 1288081172622163982) (lf 581699) (lf 1585320401457348688) (lf 3375433))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 1925325) (lf 16040911023)) (node (node (lf 113261375774854) (lf 16912449571) (lf 113261375774854) (lf 113261375774854)) (lf 11879686313) (lf 15101206729) (lf 141304224768189)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026805) (lf 68725987057755) (lf 3375401)) (node (lf 12953329809) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3375445))) (node (node (node (lf 4765048839) (lf 125353990062096) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 14832771277) (lf 140753461969072)) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (lf 837768498751226002) (lf 14430134419) (lf 17249050849)) (node (node (lf 101715631349911) (lf 14362173526) (lf 101715631349911) (lf 101715631349911)) (lf 12953559221) (lf 139103322218709) (lf 3391797)) (node (lf 55528357437477) (lf 47834058006599) (lf 129757741859012) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 7449862223) (lf 1859795)) (node (node (lf 10182981059645083369476) (lf 116561118134336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 828761849185206420) (lf 117112082825364) (lf 3326211)) (node (node (lf 10805797013) (lf 16644882534) (lf 10805797013) (lf 10805797013)) (lf 175926223011888) (lf 6510338127) (lf 3375425)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 1108012517094375590) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 110514207752328) (lf 16980484301)) (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 12396644407632502292496) (lf 16980599003)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 1116998273120665752) (lf 14967087323) (lf 3244315)) (node (lf 4362346521) (lf 1630403) (lf 1585320401457250336) (lf 3539273))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 828759099802173604) (lf 1794243) (lf 17248936173)) (node (node (lf 97317584773257) (lf 11274838056) (lf 97317584773257) (lf 97317584773257)) (lf 11879653521) (lf 8265082710607389065360) (lf 1153060609606779068)) (node (node (lf 117657945956486) (lf 138551887888456) (lf 117657945956486) (lf 117657945956486)) (lf 68723839311925) (lf 68725987057741) (lf 3506473)) (node (lf 123705863905425) (lf 125908377215173) (lf 6913040483) (lf 3490133))) (node (node (node (lf 13355786375) (lf 16644177936) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 15906480325) (lf 1007667)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125460) (lf 46734814781461) (lf 17249018049)) (node (node (lf 6789122479188201341064) (lf 125359358771296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980123837) (lf 16980386013) (lf 3522869)) (node (lf 55528894341157) (lf 56629748359175) (lf 129757741613220) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 15771828248) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 16040730831) (lf 16712130791)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 20804157478) (lf 1540282755446358086) (lf 3457285)) (node (node (lf 14832607387) (lf 16912449643) (lf 14832607387) (lf 14832607387)) (lf 106115691389105) (lf 778331) (lf 3506497)) (node (lf 3154452519) (lf 8486430125394151096454) (lf 893035) (lf 3309933))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (lf 3154436103) (lf 44535120437257) (lf 1958123)) (node (node (lf 92919001325703) (lf 12080021539) (lf 92919001325703) (lf 92919001325703)) (lf 11142328842871013425166) (lf 14966972559) (lf 140754200477880)) (node (node (lf 14295441557) (lf 13422362691) (lf 14295441557) (lf 14295441557)) (lf 106115288703129) (lf 1108007568553951430) (lf 3178761)) (node (lf 14832607373) (lf 141300197695665) (lf 123710025162959) (lf 3260741))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 1333088032240467976) (lf 647235) (lf 9298226494919463764140)) (node (node (lf 13758505101) (lf 15302156388) (lf 13758505101) (lf 13758505101)) (lf 11215841098488869093392) (lf 123709085573265) (lf 68727732019261)) (node (node (lf 47830433718279) (lf 2031811) (lf 47830433718279) (lf 47830433718279)) (lf 11585104750433446281242) (lf 16846151899) (lf 3490079)) (node (lf 35736342700049) (lf 55530505183301) (lf 123710025113761) (lf 3293515))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 6241787981) (lf 17248919761)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 6107619411) (lf 25636585566)) (node (node (lf 10330320810210796666888) (lf 14227955796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187765) (lf 123709890978005) (lf 3309867)) (node (lf 811043) (lf 125907840311429) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 1695823) (lf 2056439)) (node (node (lf 46732801122323) (lf 12080472116) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740181) (lf 12544200348022960848916) (lf 3187075)) (node (node (lf 828750302635262088) (lf 138553498501216) (lf 828750302635262088) (lf 828750302635262088)) (lf 9298023808194401697964) (lf 1826911) (lf 3506487)) (node (lf 99517413531813) (lf 118211393167559) (lf 1612349146651181094) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 1477224663142154248) (lf 68726792429645)) (node (node (lf 110510650499205) (lf 548899) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 44535523123217) (lf 2056315)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 136901614280857) (lf 1108007568553853078) (lf 3293461)) (node (lf 990895282450497676) (lf 9445602263833815416992) (lf 53332690051153) (lf 3227975))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101716168335525) (lf 1695949) (lf 7449731119)) (node (node (lf 9961593105863934074886) (lf 1925283) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460911) (lf 15101206733) (lf 1711436586065559612)) (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 16845856923) (lf 9224371956933029675162) (lf 3309861)) (node (lf 10805780625) (lf 55531042086981) (lf 1153045214564942032) (lf 3293521))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (lf 10994736881380318609442) (lf 7315497029) (lf 140753462198448)) (node (node (lf 1812127763) (lf 15771959336) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 14698586323) (lf 17249050873)) (node (node (lf 1261025489527668744) (lf 123159664394326) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021045) (lf 14832853205) (lf 3211569)) (node (lf 1859747) (lf 8412670170696942895236) (lf 13134568224772871192612) (lf 3277149))) (node (node (node (lf 40133852209159) (lf 109961363914776) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 5436465167) (lf 2056419)) (node (node (lf 46732801122309) (lf 12885450816) (lf 46732801122309) (lf 46732801122309)) (lf 101716973625493) (lf 121510330671253) (lf 3252619)) (node (node (lf 14698111123) (lf 16644866148) (lf 14698111123) (lf 14698111123)) (lf 1581121) (lf 53332690001999) (lf 3244349)) (node (lf 125905424130181) (lf 118210990497927) (lf 1108016365720846534) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 114362699792580) (lf 16980484325)) (node (node (lf 92919001391241) (lf 13423108168) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 53331750395921) (lf 1007707)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 6241869851) (lf 3473689)) (node (lf 1288081172622131214) (lf 680003) (lf 12986944728738600452128) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 1695939) (lf 16040714415)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 123709085524113) (lf 141304224653533)) (node (node (lf 118207768879239) (lf 13422649416) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311931) (lf 68725718605909) (lf 3408169)) (node (lf 15100813457) (lf 117111747322053) (lf 1153045214564843680) (lf 3391829))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 15906513101) (lf 140753327751344)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 14698569875) (lf 17249050817)) (node (node (lf 101715094462601) (lf 15772336214) (lf 101715094462601) (lf 101715094462601)) (lf 139101174472885) (lf 15101305045) (lf 3424565)) (node (lf 29139809902597) (lf 56630151028807) (lf 129757741858980) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 7449731087) (lf 1859763)) (node (node (lf 10268876947) (lf 117660629778496) (lf 10268876947) (lf 10268876947)) (lf 846776247694688404) (lf 990909030104334484) (lf 3350935)) (node (node (lf 12684894363) (lf 138553901154406) (lf 12684894363) (lf 12684894363)) (lf 175926223011872) (lf 6510338127) (lf 3408193)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 1108016365720617126) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 114362699792520) (lf 16980484269)) (node (node (lf 6198790635083801870468) (lf 14362632278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622097) (lf 123709085573321) (lf 16980598971)) (node (node (lf 1677910023) (lf 876611) (lf 1677910023) (lf 1677910023)) (lf 1531963) (lf 14832853203) (lf 3293467)) (node (lf 6509830169) (lf 1728707) (lf 1585320401323032608) (lf 3162443))) (node (node (node (lf 13221666949) (lf 9663963152) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 1925339) (lf 16040960209)) (node (node (lf 7674566190327676371080) (lf 13087604776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460881) (lf 1728595) (lf 1139548160517701820)) (node (node (lf 117657878806662) (lf 117661971955796) (lf 117657878806662) (lf 117657878806662)) (lf 68723839311917) (lf 68725718556749) (lf 3522857)) (node (lf 123708011454617) (lf 117111478853765) (lf 15504023779) (lf 3539285))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 13758931085) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387137825643986964) (lf 51132995510293) (lf 141303956119745)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685058221) (lf 139103053717709) (lf 3359031)) (node (lf 55528894275589) (lf 56630687948871) (lf 1892455) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 16644243480) (lf 40134926082057) (lf 40134926082057)) (lf 3288719375) (lf 14966972615) (lf 16712130775)) (node (node (lf 14295408787) (lf 12885778496) (lf 14295408787) (lf 14295408787)) (lf 20804157462) (lf 1540282755446358038) (lf 3482023)) (node (node (lf 10805747853) (lf 16913358972) (lf 10805747853) (lf 10805747853)) (lf 141300197744801) (lf 6376054863) (lf 3522881)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 909419) (lf 3342701))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 6912598055) (lf 1477224663142154308) (lf 1925347)) (node (node (lf 110511187370119) (lf 12080930868) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 8781650092566125265038) (lf 140754200477880)) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (lf 136902151184565) (lf 999917328870719638) (lf 3293455)) (node (lf 846764701211852940) (lf 7121298999747529801888) (lf 123160269373646) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508168) (lf 745551) (lf 1957999)) (node (node (lf 13758472325) (lf 15435874339) (lf 13758472325) (lf 13758472325)) (lf 11215908654132681342992) (lf 14027448465) (lf 68726792364093)) (node (node (lf 5838675991) (lf 16912449603) (lf 5838675991) (lf 5838675991)) (lf 12685107355) (lf 14967070875) (lf 3522847)) (node (lf 53328528744465) (lf 55531042054213) (lf 141302345490593) (lf 3342667))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 7315529805) (lf 17248919729)) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 6107586579) (lf 210014909087838)) (node (node (lf 1261025489527685140) (lf 15772319828) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953559227) (lf 139103322218715) (lf 3326251)) (node (lf 1351843) (lf 125908377182341) (lf 1603340847750594628) (lf 3490135))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 5436465223) (lf 2023651)) (node (node (lf 29138736029701) (lf 15772057652) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 1531274456545656852) (lf 3195139)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 12886466746) (lf 53332690034775) (lf 3522871)) (node (lf 125905692598437) (lf 127007486189767) (lf 1612345298024710182) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 1477224663142137864) (lf 68726792429613)) (node (node (lf 92919001325701) (lf 1335363) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 53331750412305) (lf 1024123)) (node (node (lf 14295408773) (lf 14362894422) (lf 14295408773) (lf 14295408773)) (lf 106115288604825) (lf 9076798001593970114710) (lf 3375385)) (node (lf 990895282853150860) (lf 1597507) (lf 53332690051105) (lf 3293511))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 101716705222823) (lf 1679555) (lf 13503516619794991923246)) (node (node (lf 96216999387271) (lf 2031651) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 712727) (lf 123158724870216) (lf 712727) (lf 712727)) (lf 9224227824150620029082) (lf 1810525) (lf 3211559)) (node (lf 12953329817) (lf 55531042021381) (lf 1013431976714698912) (lf 3342673))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 7315628109) (lf 130857723101360)) (node (node (lf 10134659219) (lf 16644374568) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14295916691) (lf 141304224751841)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 16980091067) (lf 16980353243) (lf 3244337)) (node (lf 1351717) (lf 8412670172895966150788) (lf 1603340847750348836) (lf 3293533))) (node (node (node (lf 40134925950983) (lf 116558433779736) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 6375989319) (lf 2056403)) (node (node (lf 10182836929063844724740) (lf 13087801408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 846777897163571364) (lf 120960574963908) (lf 3260675)) (node (node (lf 14698373275) (lf 138553766936676) (lf 14698373275) (lf 14698373275)) (lf 35738221944865) (lf 6510338135) (lf 3309885)) (node (lf 125906229502117) (lf 127007083520135) (lf 1108016365720846502) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 936859236700815496) (lf 15906676941)) (node (node (lf 110511187435657) (lf 14227767331) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 53331750363153) (lf 1007675)) (node (node (lf 1677910035) (lf 15302418532) (lf 1677910035) (lf 1677910035)) (lf 864792845361676440) (lf 6376087635) (lf 3490073)) (node (lf 1318945) (lf 811075) (lf 1585320401457348640) (lf 3424585))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 1794255) (lf 131407143362735)) (node (node (lf 44533509398537) (lf 98967321215016) (lf 44533509398537) (lf 44533509398537)) (lf 11879686289) (lf 14027399313) (lf 1153060609606910172)) (node (node (lf 83573018345606) (lf 15772221512) (lf 83573018345606) (lf 83573018345606)) (lf 68723570860085) (lf 53332555767885) (lf 3424553)) (node (lf 15101075617) (lf 125907840344261) (lf 1153045214430625952) (lf 3424597))) (node (node (node (lf 10134560903) (lf 9664552976) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 14027432077) (lf 1007715)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 8043744303020015894674) (lf 141304224555201)) (node (node (lf 101715631349909) (lf 16644751446) (lf 101715631349909) (lf 101715631349909)) (lf 12953559213) (lf 139103322218701) (lf 3473717)) (node (lf 55528894308389) (lf 56630687899719) (lf 125909249589412) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 14027448519) (lf 1728691)) (node (node (lf 99516071190675) (lf 123158187999296) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 120960574849172) (lf 3416479)) (node (node (lf 14832378011) (lf 2031723) (lf 14832378011) (lf 14832378011)) (lf 175926222913568) (lf 794719) (lf 3440961)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 9076870067985174806694) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 114362699776136) (lf 139104127590605)) (node (node (lf 7379382255801213173892) (lf 15033172003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605737) (lf 14027448521) (lf 16846119099)) (node (node (lf 204823) (lf 1925187) (lf 204823) (lf 204823)) (lf 4094124083) (lf 16846135515) (lf 3326235)) (node (lf 4362346513) (lf 1859779) (lf 141302345490653) (lf 3195211))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (lf 828755251310133384) (lf 1053962173398220994) (lf 16040960177)) (node (node (lf 7674638247921714299016) (lf 109962437656616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 12839366271999406669900) (lf 3162411)) (node (lf 303139) (lf 125907571875973) (lf 8634112179769926238370) (lf 3359063))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 15906611405) (lf 811059)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 17248821441)) (node (node (lf 828750302635278484) (lf 15033262176) (lf 828750302635278484) (lf 828750302635278484)) (lf 139100905971885) (lf 14832804045) (lf 3408183)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 61029808365607) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 16040714439) (lf 16577781975)) (node (node (lf 117110136283283) (lf 15772155968) (lf 117110136283283) (lf 117110136283283)) (lf 170427658059798) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 12684894357) (lf 16913465468) (lf 12684894357) (lf 12684894357)) (lf 106115557171377) (lf 778327) (lf 3547567)) (node (lf 2751782919) (lf 1646665) (lf 876643) (lf 3211631))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 6912532487) (lf 12101424440460528091144) (lf 2056427)) (node (node (lf 110512261111943) (lf 12885426211) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 1712209) (lf 16712122552)) (node (node (lf 117108257235077) (lf 14227767363) (lf 117108257235077) (lf 117108257235077)) (lf 101716973658265) (lf 1108007568553951382) (lf 3178773)) (node (lf 990879889287708812) (lf 9445602264933595545760) (lf 122610177982670) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 1333091880732491784) (lf 745539) (lf 7449927759)) (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 123709085556937) (lf 1711436586065690716)) (node (node (lf 188435) (lf 16913031292) (lf 188435) (lf 188435)) (lf 12819325083) (lf 14698569883) (lf 3178789)) (node (lf 53330676293657) (lf 46734143692805) (lf 123709890896033) (lf 3178833))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 5436448781) (lf 17248690353)) (node (node (lf 1812111379) (lf 126455112319016) (lf 1812111379) (lf 1812111379)) (lf 483379) (lf 102157552558725185994768402) (lf 25636487262)) (node (node (lf 1261021641035644936) (lf 16644735060) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472891) (lf 15101305051) (lf 3457327)) (node (lf 1368227) (lf 7822338331541218279556) (lf 1603340847750594596) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 10201096216) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 6376005711) (lf 2023635)) (node (node (lf 46730922074117) (lf 16644472884) (lf 46730922074117) (lf 46730922074117)) (lf 103916265447589) (lf 121510330785989) (lf 3219847)) (node (node (lf 1270064576834265106) (lf 15301697636) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12886466734) (lf 6510338139) (lf 3359035)) (node (lf 99517145063557) (lf 113812943986823) (lf 127008828350631) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 114912455614661) (lf 13429720636300764741676)) (node (node (lf 110511187370117) (lf 1597603) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 53331750395977) (lf 8389615707)) (node (node (lf 14295670933) (lf 15033172035) (lf 14295670933) (lf 14295670933)) (lf 136902151184553) (lf 1794139) (lf 3408153)) (node (lf 1288081172622163990) (lf 565315) (lf 53332689952801) (lf 3342663))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 1794253) (lf 16040911055)) (node (node (lf 113811198713999) (lf 2031779) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 5838659591) (lf 125357748158536) (lf 5838659591) (lf 5838659591)) (lf 1548349) (lf 53332555817045) (lf 3309863)) (node (lf 15100813465) (lf 97926090784102505085681668) (lf 1153045214564941984) (lf 3277139))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 14027432133) (lf 1153052362329948336)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 14698602707) (lf 141304224751809)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138605) (lf 123709890928845) (lf 3375413)) (node (lf 29140078370853) (lf 1630279) (lf 130307497435301) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 7449731143) (lf 2056371)) (node (node (lf 10182981044251920580612) (lf 109964048269376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 846777897163571348) (lf 120960574963860) (lf 3293443)) (node (node (lf 119859250946194) (lf 15772467302) (lf 119859250946194) (lf 119859250946194)) (lf 1441187618913386528) (lf 6510338135) (lf 3350935)) (node (lf 125906229436549) (lf 127008023109831) (lf 1071983720075411622) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 1035923583015338118) (lf 936859236700815496) (lf 15906676909)) (node (node (lf 110512261177481) (lf 14228414548) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 12396576851988690042896) (lf 8255135803)) (node (node (lf 1677910035) (lf 15435874371) (lf 1677910035) (lf 1677910035)) (lf 1116998273120764072) (lf 6376087579) (lf 3522841)) (node (lf 2214797329) (lf 1614019) (lf 12986944728738600452128) (lf 3457353))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 101716705222793) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 79724190736521) (lf 105564391079976) (lf 79724190736521) (lf 79724190736521)) (lf 12953460905) (lf 15101206673) (lf 1153060609606910140)) (node (node (lf 117657945956498) (lf 16644636744) (lf 117657945956498) (lf 117657945956498)) (lf 35738221977645) (lf 68725987057749) (lf 3457321)) (node (lf 106113677861009) (lf 112713432342661) (lf 1859683) (lf 3473749))) (node (node (node (lf 11208302727) (lf 15771762704) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 14832738501) (lf 1007699)) (node (node (lf 12013756563) (lf 109963242962996) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 1744981) (lf 17249018081)) (node (node (lf 101715094446217) (lf 138552827412566) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472877) (lf 15101305037) (lf 3506485)) (node (lf 55528088969221) (lf 47833655336967) (lf 1062975421309026468) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 10201423896) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 14966989007) (lf 1126035161941164210)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 3422871575) (lf 1761367) (lf 3449251)) (node (node (lf 14832328845) (lf 2031851) (lf 14832328845) (lf 14832328845)) (lf 1441187618913386528) (lf 6376087639) (lf 3473729)) (node (lf 1368103) (lf 7896134315035445444742) (lf 1925227) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 647245) (lf 139104127590573)) (node (node (lf 9731940485) (lf 15033720928) (lf 9731940485) (lf 9731940485)) (lf 35737416605713) (lf 114912858284177) (lf 1135045110511911098)) (node (node (lf 5838675991) (lf 1597547) (lf 5838675991) (lf 5838675991)) (lf 4094124059) (lf 14832853147) (lf 3359007)) (node (lf 6509830161) (lf 1613893) (lf 123710025212065) (lf 3244363))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 1679437) (lf 17248936145)) (node (node (lf 7674638256168252850316) (lf 116559507521576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 6107603027) (lf 210014909087838)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 11658630518499585720364) (lf 12839492374438441861196) (lf 3195179)) (node (lf 319523) (lf 125908377247941) (lf 1876069) (lf 3408215))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 15906480269) (lf 679987)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447603) (lf 1531274456545771540) (lf 1157563659344150720)) (node (node (lf 828746454143238280) (lf 15772418144) (lf 828746454143238280) (lf 828746454143238280)) (lf 16980091061) (lf 16980353237) (lf 3424567)) (node (lf 88255274378863047984037892) (lf 98530627489893313900199942) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 11274616867) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 13893165199) (lf 141303956299961)) (node (node (lf 10268876933) (lf 16644571200) (lf 10268876933) (lf 10268876933)) (lf 20804059158) (lf 1540282755446259734) (lf 3547567)) (node (lf 12684894349) (lf 106115557171361) (lf 778319) (lf 3178821)) (node (lf 6912548903) (lf 40136939708425) (lf 1007723) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea4bfc3d509f1 0x205c3eb49818abe 0xbd24c2c7111307 0x1b0a4c3c10b03ce) (w 0x12f427d49898d1a 0x1a9c32b84dc9317 0x263e32b86c2931b 0x13fa4c8c8210fc1)) (q (w 0x52438687010f7a 0x26562b784fe9327 0x265e16080e905b1 0x26661a8830305dd) (w 0x1e444cdc82d0f79 0xf5420484ff133b 0x179432e82fc933f 0x1bec37e87f10ec6))) (q (q (w 0x7fc27f87c30f8a 0x2686416875a8df7 0x51417d89a38e1a 0x269e07489a58582) (w 0x207a4d4c5751311 0x26b63ea89ab9042 0x62a4d7c5950d4e 0x224d8c45b08ae)) (q (w 0x5124d9c06900de 0xec1e449b5824a 0x1ad427684ef0c26 0x5ba4dbc4cb0d32) (w 0x61c0c689b9864a 0x26f64cd870c9377 0x26fe361865905f5 0x1bdc37e88310ec6)))) (q (q (q (w 0x13ea4e0c7c10f8a 0x3ec00e49c38cbe 0x271627684ef0076 0x1ad44e3c66d09dd) (w 0x272e16082fa9393 0x12f426f49cd825a 0x141c33e83f8939f 0x20b441549d18a0a)) (q (w 0x13f24eac81d13a7 0x276625e89d7825a 0x4b42be89c109f5 0x199c28549db897a) (w 0x160c1f185058a0a 0x27761dd84f08a17 0x47c4ca49df8222 0x278632a86c8932b))) (q (q (w 0x278e47f8313116d 0x2796380882b0d8d 0x279e4a48613127d 0x23d24f4c3090d0d) (w 0x24024f5c6cf0d9a 0x27ae4f589630db6 0x13ba4f6c6630d69 0x20b43d849ef8212)) (q (w 0x17824f9c7bd13e3 0x20843b949e193c2 0x27de18889e293eb 0xc3c34449f98d12) (w 0x27f640d879c93f7 0x278c4fb830d1199 0x27de41687d293c7 0x28062cc89ff9056))))) (q (q (q (q (w 0x202638088090cc1 0x280e183830b1199 0x1dc4380882b0d85 0x281e40b8752940b) (w 0x28263f888070f85 0x1722505c9a10e9d 0x20843d94a0d8cb6 0x1742508c7d5141f)) (q (w 0x27dc3de4a138c26 0x1f4a50ac4f913ef 0x1c043a749e593ca 0x28661f485f0942f) (w 0x1de450dc7db0fb1 0x1d4250fc599143b 0x1d4416d4a2193ea 0xfa42844a238dea))) (q (q (w 0x2194187887a944b 0x1afa4f1c9e310c2 0x209c3554a278d1a 0x28ae40b87b49453) (w 0x1ee437e875705b5 0x28be32b86be945b 0x20d2518c1e90ba9 0x1f542cd4a338dfa)) (q (w 0x28de50086c2946b 0x1b0251cc3b309d9 0xc4c4734a3b8d1a 0x1412501ca03116a) (w 0xc243444a3d87d6 0x29064168770947f 0x20ac380877106e9 0x1dc2522c6c11487)))) (q (q (q (w 0xdd417c8a479342 0x292e33482ee9493 0xbe2157c2af04b9 0xecc27a4a4d84fe) (w 0x29463ad82f8949f 0xb6a529c4b10b69 0x182435d4a558582 0x184c35e4a578a5a)) (q (w 0x1d0c3e887a294b3 0x1a1252dc24b0852 0xb341774a5d8cf6 0x72530c0fd14bf) (w 0xfac00e4a6381fa 0x299e1a986b894cb 0x1d1612586f30e89 0x1a1a271c98f09c5))) (q (q (w 0x13242774a698cf6 0x29b64c784f894d7 0x1ae2537c65d0b91 0x1a6c12e4a7186be) (w 0x287e50f837494e7 0x262253ac77306e9 0x29e62cb8a7793fe 0x29ee080810311b1)) (q (w 0x10f253ec55f09dd 0xdd253fc54b0aba 0x1f663ec86fd0ef2 0x2a0620c844f0835) (w 0x1d42541c26b04b9 0x248c00e4a859042 0x186435e4923915e 0x1382544c561150f)))))) (q (q (q (q (q (w 0x201c3db4a2d945a 0x17242708a8b8fca 0x43c1af82ee951b 0x2906520882a951f) (w 0x1ee2548ca430d8d 0x14dc43e4a938fb6 0x2a5e1848682952b 0x2a6646e81bb11a1)) (q (w 0x23ca532c39914c9 0x90254dc94b0376 0x71c11e4a9d856e 0x182435e4a9f838a) (w 0x2a8e2c08a3c9543 0x1b0a552c82d0fd5 0x184c3244aa78d26 0x2aae32c86c29553))) (q (q (w 0x1382556c6990a55 0x1d0c1254aaf8cbe 0x2ac62ac8a708e87 0x1942559c47d0c6d) (w 0x11643244ab58dba 0x146422b843c956f 0x2ae62d985b508f6 0x2aee269816b0a55)) (q (w 0x13ea55ec6250d8d 0x4040b14abf931e 0xadc11f4ac1835a 0x2b161ac838a9587) (w 0xf944954ac7835a 0x291c1b94ac987de 0x281e50388229597 0x208a4e2ca7f1389)))) (q (q (q (w 0x281c3554a7f902e 0x298e0888a62959b 0xdca567c4c91389 0x2b463a886f50ee6) (w 0x2b561608ad385b2 0x13d256bc51d0ced 0x742ae83b3021a 0x271426584cd087a)) (q (w 0x293e2ae8a4e95b3 0x193256dc4cb087a 0x2540ad4add8c46 0x1a3441186aa95bf) (w 0xb5c570c7530dee 0x1a343554ae38672 0xa5c0ca837695cb 0x2b4656882d695cf))) (q (q (w 0x26a2574c9a11039 0x1dc4575c7011056 0x1aac57482f895db 0x2bbe19c8ae98d1a) (w 0x2bc6436830b11b1 0x19644e885630d85 0x20ac17f82f90226 0xdd43b887010eb6)) (q (w 0x29463808a5095e7 0xbe257ac77106e5 0x27d440f4acb9596 0x2bde07f816293eb) (w 0x2be639a88170ee9 0x19da57dc3b90ba9 0x43c56d4afd8d3a 0x2b3416b4adb938a))))) (q (q (q (q (w 0x2c062b684f895ff 0x2b6a3dec7010f7a 0x197c16c4adb838e 0xe641f28ad89607) (w 0x2c1643c8063038e 0x2c1e10982570d3d 0x1ff2584c1a10b29 0x27f6316842913fa)) (q (w 0x71c1cc8acf07ed 0x1f145364b0b80c6 0x1d8c37b86fd1062 0x29b62b682f90ebe) (w 0x1f02586c8791615 0x2c464188b0f902e 0x196432f86c309f2 0x2c32536c56d14da))) (q (q (w 0xf3c536886f07de 0xdd2582cb0503ee 0x205c3ca4b0d8342 0x102c58ac7d71627) (w 0x29b258cc599162f 0x205c3af4b1b83ee 0xbe458fc831163b 0x20543744b218d86)) (q (w 0x2c9600487411647 0x2c9e0e382190425 0x2c6e43783cf1635 0x1e7a594c8170e69) (w 0x2c8e21480091646 0xb5a4d6c9ad0d55 0x20543cf4b2b8582 0x2cbe32a85c6965b)))) (q (q (q (w 0x1e4a3dec7bd0f61 0xdd2598c7b31042 0x18742e94b33832a 0x2cde19782ee966b) (w 0xbe259cc65d05f1 0x15d42cc4b3b8582 0xd341b0825c967b 0x2cfe0ea85c886c3)) (q (w 0x28da5a0c9ff0d85 0x1bc251bc1a10aea 0x28c443946f18de6 0x902379c39f074a) (w 0xc240f485d30c8a 0x1b6457788649463 0x197c17c4aef8582 0x1bd43ad87b309ba))) (q (q (w 0x1e443c98b438e02 0x2bbc43186f3080a 0x21f429b81f7079e 0x196c2e246f390da) (w 0x1bd43d987e109ba 0x2d16575881c8fc3 0x1a345a3c6090d4e 0x125441c82b90c9a)) (q (w 0x179c2f486f3090e 0x2c14436887d0a6e 0x2d260e382128de7 0x1b2c3798b4b80c6) (w 0x2d3641789a88de7 0x1bdc418862d0d81 0x2c8417c85710ebe 0x137c1d380ec969f))))))) (q (q (q (q (q (q (w 0x2d3c32f82c909ba 0x1b8c37387070ffa 0xccc125873d0e7e 0x207c35386ab04d2) (w 0x1b9e34685370f66 0x1b9e37386f51699 0x2194379827715de 0x21740fb85db0db2)) (q (w 0x21b443e853710ee 0x1642379c6cb160a 0x15d441a8aef9436 0x1f542ca4b059352) (w 0x207c0d085750dea 0x1f125a6c33915ca 0x2d4e3b18b518fb6 0x7452fc0f914bd))) (q (q (w 0x7541104b55930e 0x21ac1f48b1a96af 0x20c44c446f38de6 0x1f0627c87c10dee) (w 0x12f43e04b1b8ada 0x20ac2b189888f83 0x15d45904b598e02 0x2d762ba86c296b7)) (q (w 0x1bcc5afc6790d01 0x2d6e3468b5a8de7 0x17325b0c1cd05b5 0x20743554b6383aa) (w 0x287650e837296cb 0x28542ca4b678b2a 0x23dc1d288ee942b 0x69c19c8ad296d3)))) (q (q (q (w 0x2cea5b5c0e90582 0x16525b6c7010eb6 0x9b432449ad935a 0x27dc2ca4b6f8ca2) (w 0x2dc65a984fe93ef 0x2dbe3248b6f0c45 0x2dce142822d0425 0xddc5bac9f50d51)) (q (w 0xce45654b778672 0xbf25bcc2c1034e 0xb0427f8b7b96a6 0x62a5bec56d024a) (w 0x1bfc38b4b7f81ba 0x2d6a5c0c14b0e2f 0x2e1646c8b838582 0x102a5c3c1f71705))) (q (q (w 0x69c1ba4b8980f6 0x2e361d284dc9717 0x208a5c7c4870b35 0x1a9c2728b919456) (w 0x174c2ea8609073e 0x1aac32b84de9727 0x1bf441187b9172b 0x1d4e3a987570dee)) (q (w 0x1ee637586e90011 0x197c37b87b509bd 0x1d4c35582d91046 0xa341428388972f) (w 0x2e662438650851b 0xbf25cdc5750b29 0x1d40a44b9d8cb2 0x2e863ea8b9a973f))))) (q (q (q (q (w 0x44c2b184bb13a1 0x1ed40a4859509ba 0x1bd437b870f0faa 0x2bf25d1c81f1046) (w 0x1ec2044ba5899e 0x235c1d288de974f 0x3a419c8b969753 0x19343eb8b8e9757)) (q (w 0x1a9c3ca86090dee 0xe6403d8ba30812 0x20123cac537079e 0xcec5c7c3330e8a) (w 0x21fc4648acb169e 0x1a343ca8ba38d1a 0x18243264bad834e 0x166c3538baf890e))) (q (q (w 0x1bdc3ea88231763 0x14dc3d987b50dea 0x2d3c14e8b8e8f6b 0x24cc4488af31596) (w 0x12ec32f8ba3175a 0x1ed429b839909ba 0x512579c68d034e 0x1c04283870d0226)) (q (w 0xbe4590875b0ac6 0x136625d865f09b2 0x14dc3e9881d1761 0x1ff440d86e4969f) (w 0x15c42fd862d0012 0x1b0c36081c10242 0x20ac5c7c2f905fe 0x39c5a787010eb6)))) (q (q (q (w 0xe3c26c84df01c2 0x9dc14287b515e6 0x71c33c85db0426 0x1a342f4806303ee) (w 0x69c29b83ef07d2 0x17545d444d98de6 0xbe432f84dd073e 0x1ed45a787010eb6)) (q (w 0x1364184822b045a 0x179c2f481f71756 0x69c29b83e90d1a 0x112c353422b8de6) (w 0x1bd4214881f09b3 0xdd437587730f3e 0x9f431586e90ace 0x2436086c30492))) (q (q (w 0x1c04073882b171e 0x1a343da8b4f09be 0x4841c781a70a6e 0x197c0e082ff022e) (w 0x37459b424985f2 0x207c5d484df0d56 0x8a437a85d90f66 0x19141ba82130ee6)) (q (w 0x197c1248297050a 0x7dc0e382f9057e 0x14dc5d5839f034e 0xa5c1ba42298d1a) (w 0x8a2124c771169e 0x176c12487010eb6 0x17a4031868d034e 0x374272422987d2)))))) (q (q (q (q (q (w 0x1cd64c1873495e7 0x1d9239dc6ff0e75 0x260e17c87658dfe 0x1ed437a829714e9) (w 0xbe432f84dd0f66 0x7dc12487010eb6 0x14dc11481a70bd2 0x2c5420342298d1a)) (q (w 0xb3400e4a758b36 0x9724c3c2ef130e 0x8ac1144b37841a 0x2342114cb5f0de6) (w 0x3a452a422b8db2 0x1bfe37f875894ab 0x92a3acc7bb14aa 0x2e1c1154b25964a))) (q (q (w 0x1a9a5a7cb5f0452 0x11641e34b8f8c12 0x28c42e985d50066 0x2c1c33b4a3183d2) (w 0xf1c26882cd085e 0x17442e9803d003a 0x2c1e03181c70732 0x2d1e3468537168d)) (q (w 0x7a41e38431160d 0x2d1c2e885d3007a 0x179c33c8399169e 0x2c1e35083e909ae) (w 0x29d25a3cb150b35 0x1d4c16c4a75892a 0xce407487538cb2 0x1d041254ba39756)))) (q (q (q (w 0x137c32b86a69753 0x17125d5c7b1103a 0x2bac3d84bad8caa 0x1b645b484e515d7) (w 0x10a25d8c53707d2 0x8a45d8479f8f3e 0x2d6a5d8cb0716be 0x1e525d9c2ef057e)) (q (w 0x84c17e8285027e 0x1d6c3d984dd0cbe 0x1e443c987010dea 0xf3c45b807b0812) (w 0x14dc03181f7038e 0x1e5636c88ef16d2 0x2ed61ad834904b9 0x8345dbc309130e))) (q (q (w 0x2d3c36c88fd0f2a 0x71c1cc868d0452 0xfbc1f485e900c6 0x2ec406e8b0716be) (w 0x195c35542298de6 0x1bd43d9881f09ba 0x29c433782f28f2b 0x23a418488ce960f)) (q (w 0x5140a480e900f6 0x261e1848986969f 0x2ec63a888210e1d 0xb6a5dcc9910f25) (w 0x1bd43a887b3155e 0x2eee4c887328f67 0xbba5dec6cb16bd 0x3a416d4bbf84de))))) (q (q (q (q (w 0x2f0e52887d29783 0x1a025e2c11d134d 0x201c3cb4bc78d96 0x2f2606b82d08f2f) (w 0x1d6c4158aab05f1 0x16643e98bcb8e02 0x66c5e24bcd834e 0x2f4604f818c979f)) (q (w 0xdd25e9c5751799 0x66c59e4bd58eea 0x2f5e30f85d2967b 0x1d6c5ecc11d05fd) (w 0x5225eec70117b7 0x1c3a5efc2ff1346 0x52c2708be1941e 0x13725f1c0e700e2))) (q (q (w 0x7dc5ed4be58a6a 0x1b8c370800897b7 0x2d3c3b481210dc3 0x22c406e82ef0682) (w 0xb1c15f832f124a 0x1b8e16088e90592 0xe944678a3112d9 0x1b8c0a584e100f6)) (q (w 0x135c32f82c111d2 0x1ec11146e39272 0x23a451888cf169f 0x25b42ea81cd1782) (w 0x24e426b839f074a 0x2e9c4c388ce9463 0x71c1e7839901ba 0x2d524c3c93900c6)))) (q (q (q (w 0x1ec4678b558612 0x71c1cc89870296 0x261e0d3893900c6 0x12ec4c7856313a1) (w 0x3a44d384e10226 0x20c4518898711d2 0xe6417c875f0dee 0x261e0d3806303ee)) (q (w 0x197c37183a717c5 0xdcc130832f130e 0x1dc43c887b106ea 0x1c0438687310e9e) (w 0xfbc2f3839917b6 0x1b8e0d383e91272 0xa5c328848717a5 0x2f740d3877106ea))) (q (q (w 0x1b8e2f481f70dc6 0x1a0c1828bcf11d1 0x1b8c48086d90cf2 0x8a63798229177a) (w 0x1f1437e876305fd 0x1bf609284fd0dc7 0x1bcc25e81f7079e 0x1d3a4c3c22912ae)) (q (w 0x201c39b49d19336 0x13f2518c7130e6f 0x12f409289b5137a 0x1f1451986be936b) (w 0x28ce5bd84fc8f8b 0x1f025bdc1250582 0x2f840a24bc18ada 0xf3c58d4bd389be)))))))) (q (q (q (q (q (q (q (w 0x26841244bdd897a 0x23cc0d388f305f2 0x2f8e33c89e88493 0x261c5ee8b8711b6) (w 0x1ed426f4be78452 0x69c29b86590cbe 0x1ed434682488f6b 0xc14343424991e6)) (q (w 0x84c14282490f6b 0x7dc0e3867917ce 0x2e1c46d85e900c6 0x1bcc114898717ba) (w 0x71c5db82128493 0x2ece0fb8bb2976f 0x1bd45f3c81f15c9 0x69c5f4c3730ee6))) (q (q (w 0x2ecc197835111e6 0x2ebc5ce86a69767 0x1bdc3ad87d70b36 0x52438687110e02) (w 0x1ba44d980090242 0xccc12587410dd6 0x14dc40f8be70676 0x69c4a888991216)) (q (w 0x2e7609081488def 0x1bac37489b30012 0xccc12587410dd3 0x1c3c3b983730676) (w 0x23cc0d386f70dea 0x8344608bb3060a 0x39c5db8277050a 0x236c12480dd01c2)))) (q (q (q (w 0x22644a88953170e 0x7dc1cc8bdd1216 0x8a437985e900c6 0x1c42114c9870a6e) (w 0x1bae3ba8249902e 0x1c461ba86f7828a 0x8a23a0ca6d11b5 0x71c5b942298d96)) (q (w 0x26ce0fb82fe930f 0x1a025b9c56d1381 0x13ba114c6790452 0x2b6a5c3c0dd0a5a) (w 0x2b6e031839907ca 0x2b3a5d7c56d1799 0x2ef434f4bb387de 0x18c1cc83f7086a))) (q (q (w 0x2f761e285d4976f 0x13345f3c01d15ba 0xb7c1738bb70cee 0x71c2f385e90cf2) (w 0xa1412b824d177a 0xe641fb84750856 0xb7e031825915b6 0xbc45dbc2cd17cd)) (q (w 0xfdc23a842b14c6 0x7bc56e4be78732 0x13345f5c01d15bb 0xfdc23a842b0cee) (w 0xb7c5f382e50732 0x93412c828515b6 0x18c2f485e7177a 0x13f216fc679038e))))) (q (q (q (q (w 0x1a7c16f42e58cbe 0xfdc21a8257177a 0x18c12c8adb0732 0x18c0e383991766) (w 0x18c5d942df84b2 0x2ece12c8399038e 0xbbc17a82cd17d5 0x2ede1708bb697cf)) (q (w 0x133427885cf0c99 0xbcc56e801d03e6 0x179c2f48be7176e 0x2ef45f181c714c6) (w 0x10ac16f8285049a 0xe645d983f708ea 0xb7e031825915b6 0x5222f3c6eb0291))) (q (q (w 0xb7c10945e980f6 0xb7e03181c717c6 0x2d52531c56d0b29 0x2b6e0e3820d176a) (w 0x1c3456ec11d0291 0x1ec5aacbdb0e02 0x29b449d83e91252 0x1bcc0d381f7079e)) (q (w 0x18c4a28adb117e 0x2b6e16f82290732 0x1ed25d9c35105dd 0x2b6c4788bb78cf2) (w 0x52a16fc22905be 0x7541114adb81ca 0x1c043ad82fc97b7 0x7dc5c289488e03)))) (q (q (q (w 0x8a616f8bbd0452 0x27125c2c8fd1389 0x2e14187821304b2 0x132403181c70732) (w 0x2de44bd89c4970b 0x7dc0e38399170a 0xfbc34384c900c6 0x8a45de86f30cf2)) (q (w 0x2e0c5be8956938b 0x7dc3798bbd138a 0x2b641fb46f3879e 0x271603181c70732) (w 0x207c16c86590d55 0x2c2a37ac6f50ea2 0x13d23a8c9c507d2 0x1ec5ed481f878a))) (q (q (w 0x2b662b688c0938b 0xf3c0fb86f30e81 0x1f72585c3ef05be 0x2de62ca80dd1702) (w 0xb7c37988e50ea1 0x298a114c2291616 0x1b2c47442df8fa6 0x19e434382290616)) (q (w 0x1d0618587408de7 0x1bce33c86f30d01 0x2c823a8c0890175 0x20b43984b0b8582) (w 0x21325c0c75b16fb 0x1b2c3284b858356 0x23cc4ed88f097cf 0x2fb6188868697d7)))))) (q (q (q (q (q (w 0x1b1c2cc84690c59 0x1cfc40d87fd0aea 0x2b2c14e83310496 0x25e445881a106ea) (w 0x20b43e987710582 0x1d7c40b88310eb6 0x233c13b81f71676 0x240434383130426)) (q (w 0x176c03181c717da 0x2ef437982290cf2 0x1d7e18986888de7 0x1bcc5f7c1f716b5) (w 0xc4c3434bf18582 0xcac194867697e7 0x2fd604f87508657 0x58a192c32506c5))) (q (q (w 0xa841bb43638132 0x2fe6185868697ef 0xc4c10982770dcd 0x4f403181c703ee) (w 0x235c34388e31106 0x84e5fc822b17f2 0x23941098acf11b1 0x71c1f483ef17f2)) (q (w 0x18c1cc86790bb6 0x84e5f886f30452 0x8a41e781f70e81 0x19e4343821317e2) (w 0xd141aa825c8427 0x19e410986808453 0x8ae50582d88427 0xd161ba8a4705fd)))) (q (q (q (w 0xd562ea84590ba5 0xdda373c73b0441 0x132427846f38dee 0x1d0641687de8def) (w 0x19742e3475b8eb6 0x4745ef4acf85b6 0x2fee03d822497e3 0x2ff61ea857d09fd)) (q (w 0x1a0a3a0c7411055 0x17c25ffc6790dae 0x1032600c6790b76 0x1b6c52e4b319662) (w 0x29fe53f87e29807 0x160c2814c058d52 0x133c2c08502980f 0x262c4f984de9813))) (q (q (w 0x1ec03a884893e7 0xb2c0f982ec9817 0x6d41c54c0d84a2 0x189c3148a5a981f) (w 0x205c41886c09823 0xc41784c138fde 0x262260ac10502c6 0x129c2da4c178afa)) (q (w 0x205c3f14c198aaa 0x1f9e3ed87e68fc7 0x20aa545ca8b0b89 0x182435b4a17942e) (w 0x20ae4f8882a9837 0x16ca3f8c8070fe1 0x16d24f8c4a10b06 0x151c2d74c1d8aae))))) (q (q (q (q (w 0x2df43f54c1f8b02 0x2df60478af68fd7 0x1ab2610c57d12ad 0x1f92611c5cd14fe) (w 0x19e434347e5900e 0x309e08082f4984b 0x1ae2614c3cf0bc9 0x2c444c54c2b8ab2)) (q (w 0xbc01882f49623 0x30be30986b6985b 0x2a0a618c6d51561 0x2c4460b4a83850e) (w 0x17c2588c12d0afa 0xb2c5414c3380b2 0x30d61c582ef05ea 0xbb261bc10909e1))) (q (q (w 0x19cc1784c398ce6 0x30de2648c369877 0x194261ec4530b69 0x1bc40044c3f8962) (w 0x31060ff89708de3 0x17c2621c5810a09 0x1032622c5bb0cfa 0x7bc1784c4780f2)) (q (w 0x312e2dc85e29893 0xbc2626c3ed0835 0x2c09d4bbf977e 0x2d442804c4f801a) (w 0x1df43bd4c51906a 0x314e25b80c28ef7 0x31561ea85b90bc9 0xbc427883b903e5)))) (q (q (q (w 0x3166258841a98af 0x4da3f3c7e70e29 0x1fba09bc1390026 0x15442774139902e) (w 0x316e2b185ae8fdf 0xd1e1ab834704b9 0x27ca62ec5bb0bd5 0xcc27849f3897a)) (q (w 0x1c963be872498bf 0x1e023bec3ed18b1 0x2cb61d88429165a 0xe2a630ca43182d) (w 0x175a1a7c34f0566 0x180435b4c638cd6 0xe1c1778c350cde 0x9c40f94c3586a6))) (q (q (w 0x852632c1c5006a 0x7241684215838e 0x1a7e303869e85a3 0xfea31bc6030c6d) (w 0xe641fc43fb8732 0x16f61ce85bc87f3 0x13521fbc39907ed 0xe5c1e644d58736)) (q (w 0xf1e1cb83c6879b 0xf2a1e4c3970791 0x71c10b43cb872e 0x188e3008622842f) (w 0x7c20f9c1c503e5 0x7140fa41f1838a 0x2ace3018ab283eb 0x2f22633c67b0d01))))))) (q (q (q (q (q (q (w 0x7145414bc98652 0x31a636b86889507 0x18424ccc1011331 0x17e430746118bf2) (w 0x8260df82088c1f 0xec2263c393098d 0xe441ef43b1871e 0xf861c883e087bf)) (q (w 0xeba0eec1bd03b9 0x17ec31643af871e 0x77e0de81de8c5b 0x2b020f0c1bd03c1) (w 0x6ac5fa4ac18606 0x2ff608f8bfc97eb 0x2ae2635c12d05fd 0x96c6064ab9872e))) (q (q (w 0x31b60cc8bf0981b 0x30424dbc439136d 0x1bbc0044c118bf6 0x1b9637280088ddf) (w 0xaa004c6ed0011 0x1cf4125402b8df2 0x92e39f824a8ddb 0xc8a141c7470505)) (q (w 0x1e6c21443238ece 0x1cf63ce84288df3 0x10a239fc7a10851 0x1e9421447478f46) (w 0x131e3d784c68853 0x19823b3c80b0cc1 0x204c330479b901a 0x1e8640886608f3b)))) (q (q (q (w 0x1c7a330c80f0cc1 0x20b4191471f905a 0x1d9e41087668647 0xa0a015c8070055) (w 0x205c3cd4283900e 0x1c563ed87148f37 0x1bb2391c7db0e45 0x206437c46ed9032)) (q (w 0x1b9640d86e48df3 0x1cf2125c81b0495 0x2054394473d9036 0x1e0640a87808e53) (w 0x1e0a3c5c8150f15 0x200400447839002 0x1cfe400873e8013 0x1c2a382c7d10e09))) (q (q (w 0x1f4438d470b8fa2 0x1e163e887848e37 0x1eaa3c6c7d10f19 0x1f443e647a38fa2) (w 0x1bbe3e886ee8f4b 0x1c723a3c7d10e8d 0x10cc00e471d8ede 0xe6e1cd801c8867)) (q (w 0x721cbc3970039 0xe3400e476f923e 0xe661cc801c871b 0x721cec39d0039) (w 0x10e400e442d885a 0x1eae45d801c8873 0x723d7c9150039 0x242400e47cd920a))))) (q (q (q (q (w 0x1f6e476801c8fa3 0x72400c9270039 0x246400e4807921a 0x2036434801c9017) (w 0x72407c9110039 0x211c00e481191aa 0x6e00d843c803b 0x10f2409c88f0879)) (q (w 0x5c21e40118022 0x10f64558812802f 0x2f222dec1cb0b79 0x22a43b748138392) (w 0xe36446838c8edf 0x1eaa1cec1cb0739 0x228c3d747ab9102 0x1f3644987cc8f5f))) (q (q (w 0x1f6a3e8c8970fa1 0x22cc40047db9112 0x201e44d88069003 0x2032405c8a71015) (w 0x227c407480d90be 0x20464428810901f 0x26da00ec83d0039 0x7545674815885e)) (q (w 0x75453782d6902f 0x1df6042877c9033 0xb1616282c31649 0x206e25883b90839) (w 0xbc45df803103e5 0x2a144c888189043 0x5c00d89229033 0x1072416c9770022)))) (q (q (q (w 0xbea41ec4b1077a 0x1d9417d4847825a 0x305c447c83710d3 0xbc245dc12d0582) (w 0x23b60f488d5859a 0x17e4131844b14b5 0xbc2482c5c70b92 0x12842d5490983ce)) (q (w 0x24462668396921b 0x171248ac4f513de 0x47417d4919873e 0x249e2968594923f) (w 0x1b024dbc39f09e5 0xe41764a6f8c4a 0x2f2660682cb159f 0x632606c77f075d))) (q (q (w 0x2c8a637c2f518ca 0x1392638c4c1097e 0x1032639c14b17c2 0x7342e44b47968e) (w 0x137406e865b05ea 0x31d6507899109ca 0x2a145078aaf05b1 0x1ae41368a72955f)) (q (w 0x1d4c5cb426d8d7a 0x7ec1008b248ea7 0xe413981f283f7 0x1ae433782ed05de) (w 0x2f2417742018d7a 0x45c3dc4a738596 0x2a9e2b38aa6972f 0xbfa5e4c66d0a11)))))) (q (q (q (q (q (w 0x7fc6254c77843a 0x15a62b4859498f3 0x1ae2591c1171645 0x1644361852d0d16) (w 0x75c1638b2498f7 0xd0263ec22305f2 0x8823b4c6ed0ed2 0x1bc263fc1bf037a)) (q (w 0x52407380e10242 0x3840a24c818296 0x1a43784c83822e 0x320c6408c8580de) (w 0x321e4ff85949903 0x32262978567154e 0x1bc4163811705f5 0x7440fe81f90e8a))) (q (q (w 0x322e113822503ae 0x45c646c2c905f5 0x323c6428c8a991f 0x322e08a8144990b) (w 0x15a2648c52f09b9 0x17043b345698a5e 0x524113822505ee 0x274c4c784de8b83)) (q (w 0x16543ea87d3141e 0x137c32f82fa9927 0x1c3c3868a0f1342 0x1ae264ac11d028a) (w 0x243844c978d36 0x9407881210013 0x52c0a48227191e 0x326639d87170eca)))) (q (q (q (w 0x157c64dc10f09dd 0x150264fc4c9193b 0x1792650c6f90f92 0x32962dc8ca383fe) (w 0x10a2653c5750d8d 0x1cec6424ca9990a 0x156c51c4cab8eca 0x32be08884ee995b)) (q (w 0x4400b801b0fb5 0x32ce32c82f89963 0x32d603d83a50819 0x22e04f808b0185) (w 0x2e725aec69516b9 0x70417c4b9d80d2 0x228265cc1bf196f 0x32ee0de81c30b8e))) (q (q (w 0x5225cbc121172d 0x274c3864c7798ee 0x1c940c74cbd8d86 0x26fa660c837197f) (w 0x1f4c3b289bf93a6 0x33162cb8cc38fba 0x25e2663c5370b35 0x33262fc85ff0d52)) (q (w 0xf22665c0dd09dd 0x634279845b006e 0x17fc3534ccd821e 0x33462648c9a999f) (w 0x2e6a669c6910d55 0x33444a34cd59436 0x1b0266bc52d0a6e 0xe3c26e4cd984fa))))) (q (q (q (q (w 0x9f43634cdb8726 0x337e312864e99bb 0x88a670c0dd0295 0x1c5c0348149009a) (w 0x66c5cd4ce38e76 0x1be43fa86109737 0x17e4131844519cb 0x33962fc8ce499cf)) (q (w 0x32cc66c4ce984c6 0x1bb43a44ceb84f2 0x9c2e64ced854a 0x1e9e37c87a699df) (w 0xfa42814cf1892e 0x98c3084cf38cfa 0x33de16382f899eb 0x1d940a4821d05f9))) (q (q (w 0x9c0a54cf98e2e 0xe441c78ba699f7 0xa9613b82a499fb 0xbfa67fc62d0d81) (w 0x17e46674d0184f2 0x6fc0de8222999f 0x341613086ae9a07 0x341e30583ab0fc1)) (q (w 0x3c2669c33319a5 0x13c2f240098012 0x9f413c8c4a9a13 0x1bc073814a9a17) (w 0x13941d58c709a1b 0x1782687ccdb09be 0xeba688c46d08e2 0x243c3814b00f6)))) (q (q (q (w 0x1bc67d47878de2 0x52406286f099f7 0x87e10f81d70296 0x33d2684c04d1a11) (w 0x16e42e24d13888a 0x345e0b381909a2b 0x125a677c1d719dd 0x1732210c4250842)) (q (w 0x150268cc449089a 0x1cfc3dc87cb01c2 0x2c8c67c4d1b8f3e 0x173432e85fd19f6) (w 0x34646748cbb0b8e 0x1fea2fec71719c6 0x2c8e2fc8cf50e8a 0x32ee2ff85fb0d7d))) (q (q (w 0x23c2671c6950d85 0xd4417a4ce999a2 0x33ee13d819299f3 0x13ca68cc3e90bd5) (w 0xc7c0c84d1d8992 0x2e743dc8ba906e6 0x166423486be863f 0x9843544d1f8ae2)) (q (w 0x2eb43544d218c1a 0x348e2358598975b 0x52a692c03d072d 0xccc1b94d2780f6) (w 0x345e13d8d169a53 0x3482695c4950819 0x88a597c60d165e 0x186c0f94d2183fe))))))))) (q (q (q (q (q (q (q (q (w 0x34be01282229a5b 0x4400d80170f5d 0x34ce30786a69a63 0xf82682c2631a09) (w 0x28c4113478d8f1a 0x195468f4d358296 0x132408784f29a6f 0x34ee668884a9a73)) (q (w 0x32c2692c1c51a49 0x11143f04cb191fa 0x15c43614d3d8882 0x350634a86c09a7f) (w 0xe626a1c11d05f9 0x11144c64d458036 0x1fe43074d478882 0x20143164d498e8e))) (q (q (w 0x2e746418b24900b 0x1dec38b8d291a1a 0x296a592c29d0532 0x15a46698d4708ce) (w 0x1f74414859b0b2a 0xa7414c8b250f76 0x18243294b258a6e 0x1f642ca4d478d4e)) (q (w 0xa743a147d98a6e 0x157c4ab4d4b8532 0x4400b88069a9b 0x10326a7c9530036) (w 0x34a258ac599162a 0x8926a8ccd313ea 0x2b926a9c37515f2 0x1dec1b94d55865e)))) (q (q (q (w 0x35660fc8d529aaf 0xdcc3ba824915b9 0x352c6554d5b8666 0x10a420687991ab6) (w 0x14e42b8858b0e8e 0x352a6aec07b0a62 0x1dec64c87471a52 0x1b0c58a88370912)) (q (w 0x1bc677802a9abf 0x1ee4220844703ae 0x286c6478b9d0b36 0x209c3b287170fc6) (w 0x1a9c4148823104a 0xa745d48a5b0c16 0x182c214402b8532 0x26ac59486a7190a))) (q (q (w 0x1dc43b987751342 0x15c42b3802b06ea 0x1b0a015cd510d1a 0x335c0158447990e) (w 0x24844ba88ad0d1a 0x209647f895512d6 0xb3407e8bbf18ad 0x2c5c2cd4c5793be)) (q (w 0x28165028372962f 0xe7c38b8ce11a39 0x32162cc8b150fba 0x296a643c8370d85) (w 0x12fc26e4ce199c6 0x9243ba837299df 0x1e7c64786e89ac3 0xea41d187650e2e))))) (q (q (q (q (w 0x1ec2cd8b470fba 0x20dc38b8c808dd3 0xa6467084291942 0xafc48f4ce1853a) (w 0x251c41b8a8f0eca 0x22b4670852f154e 0x2a3e4be892112ea 0x2ca64d08b291951)) (q (w 0xa7436186950ed1 0x52a654c3730532 0x1a543624d638dd6 0xc7c1b984730ed2) (w 0x1c9438b877b1906 0xa643e989d30fba 0x25d445682d3053a 0x153441644739242))) (q (q (w 0x34326b2c5610d8b 0x11ce3ee84730e2e 0x1c946868c83063d 0x1b1c41b877b0e2e) (w 0x11cc2cc846908d6 0x25d44568299053a 0x1a6c35d431f9242 0x359e3778d4a88e7)) (q (w 0x251c29a831f151d 0x10a218fc97d193e 0x286c640859908d2 0x2a443ba87790492) (w 0x22b429a831f06ea 0x251c644892112ea 0xdd218fc97d193e 0x1f4c3bd89d31952)))) (q (q (q (w 0x15d418f85950fba 0x25d445682d30632 0x4f410c8955104a 0x26844df431f91fe) (w 0x26fe1ba8771104b 0x892547c5f51881 0x1e5c20647eb8fd6 0x2eec1114c418e26)) (q (w 0x327e2dc81ff0b92 0x2162654c40907c2 0xd4466684950362 0x14dc4a384c9190a) (w 0x1652642c9370a5a 0x15d46428ccd94ee 0x24dc03d831f12aa 0x159c2b886e8990b))) (q (q (w 0x47465e81488dd3 0x1ec29686b90d16 0x1c5c56e4cbd8da6 0x35a603d85930fba) (w 0x1b2438288030c59 0x7fc0fc86590156 0x64c5ec82fb0096 0x1c3438f89a113a6)) (q (w 0x1224025c11d0292 0x32f46b480ab892a 0x32144be83530aea 0x1c1618f893700f6) (w 0x321663c860919bd 0x11043538a7f0b89 0x268417f44418c16 0x179266fc70d197b)))))) (q (q (q (q (q (w 0x7fc2dc8c7908de 0x35ae3b28bd89ad3 0x335c6664d6d8fe6 0x35c6369897d1adf) (w 0x1a9a6b9c4c919e5 0x1f4c4d58aa5190a 0x1a3466b85950faa 0x35d664e897c990b)) (q (w 0x35c46b98971190a 0x12d415d896b0992 0x1afa642c07510b2 0x1f4c4e986510c4a) (w 0x335e3468cd70b2a 0xb2c01d803d05e5 0x186c30c825d079a 0x194432984170c62))) (q (q (w 0x2bc0604d7787d2 0x1a640d8825d105a 0x1ae430d86190d36 0x25dc457852d0d7a) (w 0x1e3c1ef4d798576 0x2a946408d690bca 0x16e43ee87d30e2e 0x1fb42f24d7b83fe)) (q (w 0x16e467883df1a7a 0x10863d684210f1e 0x35f60ff8d6d1ad1 0x3843878a0f1a1d) (w 0x35f421086f11902 0x7fc6bc8d7b0b26 0x25f41a98d7712e2 0x10864a38d7119ae)))) (q (q (q (w 0x25d445688af190a 0xff44b5892112ee 0x1bc03289550aea 0x12d418f82bb00d2) (w 0x3216382807510b2 0x17c42f5829104b9 0x1ae430d866b0d36 0x18bc4164d778d7a)) (q (w 0x19c426785610bd6 0x19f40a481130a1a 0x186431786c49af3 0x1ada362c6530ca2) (w 0x7dc34d85f30c7a 0xacc155822504ba 0x121c2c94d7b852e 0x1cdc6bd87d70d8a))) (q (q (w 0x14b46bc87130492 0x22bc33e83e91aee 0x2e722c9c35312ee 0x7fc5f84d798e2e) (w 0x164c6bec9711af7 0x25546b88d6f12fa 0x15d4382831f190a 0x321621585848b27)) (q (w 0x25526bfc3e90835 0x335c6ba4d819ae2 0xaec4aa84c91b02 0x22b44578421096a) (w 0x25ac490897712ea 0x1944aa857507fa 0xc7c15d806900de 0x1c1403a8859096a))))) (q (q (q (q (w 0x1274254882c8843 0x18f45aa85f299af 0xaac12e869b0d6e 0x146466b86c50566) (w 0x35bc4be83531aee 0x22bc33e83e91ae2 0x164c2108d7d12ee 0x255418f87050aea)) (q (w 0x108658f89a8863f 0x1464277459397b2 0x18bc0a1858501ba 0x7dc41b85f30e2e) (w 0x1b162c485931352 0xc7a382caa51851 0x2c943ec431f8336 0xf22592c5750fb3))) (q (q (w 0x2d5627784f108ae 0x1ada614c00d01fa 0x30a409a4d6f8d36 0x1324283850300c2) (w 0x8745ec4d718cf6 0x8763bd876506ea 0x329c29a846919e1 0x1f7441b85950b32)) (q (w 0x1d42ba8c89043a 0x35d603d89031266 0x14dc6bec02b1999 0x360e4d18c8e9b03) (w 0x1e7c21487b91902 0x35c46ba89289b0b 0x35d603d831f027a 0x361e4d4821d106d)))) (q (q (q (w 0x13246c38c9d1271 0x14b45384d8780f6 0x20dc2ca86c30d16 0x24e4365821d0fba) (w 0x22446c389290fb2 0x158c03d89031266 0xdd46478d669267 0x20dc3bd87651a52)) (q (w 0x24cc6ba4d679312 0x24ce03d88ef063e 0x259c3658b2512d9 0xdd24b3c9131142) (w 0x18346114b259ac6 0x3492611c1d10676 0x441e44d75802e 0x362609a85089b0f))) (q (q (w 0x13bc27884571b0d 0x362e09e8d709b0f 0x1e1a6c6c7650fe5 0x268438a8c8f173a) (w 0x241c44a87310e72 0x2dd65ba83729b1f 0x36462b885670e8d 0x1b0c6b38d79106d)) (q (w 0xccc6a58d911af3 0x89411185c316ea 0x22541d483a31b1e 0x363e34689071286) (w 0x1022015cd5d0055 0x2c4c6a58b9d0f1a 0x122416387171932 0x2f3459088371062))))))) (q (q (q (q (q (q (w 0x22546c7802b0d86 0x1e3634689071286 0x1bc43608b1f191d 0x159c40184290c5a) (w 0xe8c6b38d910ae2 0x16526aec68d0752 0x286c1b985cd0d4a 0x20d40eb877b1322)) (q (w 0x1b0c6b38837105e 0x7e40fe8d5d0056 0x241c4a188950f1a 0x75c6bc478d8d1a) (w 0x7fc6c78c9f0056 0x250c44a868d0f1a 0x87c111478d920e 0x1c5c39d8cab173a))) (q (q (w 0x356614c8d58843f 0x35762b885670f3d 0x1c5c39d8d4b0b81 0x20dc417865f058e) (w 0x1e7c3498aa71642 0x1bbc6ae8bcd0912 0x45c1d483a3172e 0x31f22e0cbdf0242)) (q (w 0x32643b2873b053a 0x3564247840d0f32 0x17045ef8121022e 0x75c3cc8ca89acf) (w 0x10a43c58b97043e 0x15c42b38d671aba 0x87e2e08bdf0242 0x26442e481d118f9)))) (q (q (q (w 0x20bc32e87650e76 0x31f63618b21106e 0x2b2c524826114b5 0x31f432c86950d26) (w 0x87c5e68489091e 0x2f7c08b81210b82 0x360c0a4421f9ab2 0x1e1a5e6cb970f72)) (q (w 0x20dc3b28717191e 0x11bc2448b188f0f 0x1e1c55386c70f3e 0xea41d18bcd1aba) (w 0x274c6a08d4a8f0f 0x2e9c3cc87911956 0x200c3c5862d07c2 0x15c46c88d5d0852))) (q (q (w 0x86c2fe4c7d8ace 0x1e643c98c991322 0x31f424786e9081a 0x7fc6ac85710ace) (w 0x17f610f81fd0f0e 0x18c412e831b0ed1 0xa5c32986510c36 0x1ba61b9837504c2)) (q (w 0x286c5538ca10b29 0x1ba43b8877913a6 0x2c542438489091e 0x25043c385fd0dd3) (w 0x356410f81ff03fa 0x241c3c689490d96 0x24fc44a89451286 0xb4c6c58929112e))))) (q (q (q (q (w 0x35c4478478d863e 0x24cc18f813d0f1a 0x1a541638b208f1b 0x18bc56485f29933) (w 0x1f5c69181929593 0x52438682490e3e 0xa845ea4ca9823a 0x32a40a4804b0492)) (q (w 0x32a62ba804b823a 0x1d0c214868f1845 0x38407386ef0de2 0x2d1c6398489091e) (w 0x3242655c3a50a6e 0x35446554c91897e 0x32d2655cd590a6e 0x26443cb85c51a26))) (q (q (w 0xb1c17c875d0ec2 0x75c5e687f71752 0x4841d285b9193e 0x29443984d1397be) (w 0x2ea411282c714a3 0x75c5e681d11a26 0x2f7c09083a5193e 0x89457c836e9a27)) (q (w 0x344c12382990682 0x75c0e88bcd0ed6 0x2f7c09083a5193e 0x340c5dd85c88ed7) (w 0x32ac57cc1bd0386 0x12246704bbb874a 0x2be429a8c7d162a 0x36125e6cbbb074a)))) (q (q (q (w 0x31cc244848f01ce 0x2ca25a3cc89168e 0x2c543b887750912 0x14d45e68c7d06ea) (w 0xe9457c8c89168e 0x2ca6528822295f3 0x35dc34c83ef1961 0x1b2c1af8a711512)) (q (w 0x19ec29685371202 0x23e45a388fd1112 0x2da45f881ff03fa 0x221c47588fb11de) (w 0x24cc18f878d1952 0x13c42968b788f1b 0x1b1a5a3c4c909da 0x158c0254b79906e))) (q (q (w 0x2ae0558b14979b 0x23bc2b18b47073e 0x1e344998bcd11e2 0x1b2c1af8a88968f) (w 0x2da42b180aa98fb 0x1e345a38bcd11de 0x1fac2f240ab9266 0x5223c6c5b903fe)) (q (w 0x1daa3f5c2251462 0x1dae5dd8af903fe 0x1dac09081fd17bd 0x24ce36c8a5c8ed7) (w 0x14dc2ca4a31860a 0x2d1e249859a95f3 0x2ae18f8a310155 0xace15982ab04b9)))))) (q (q (q (q (q (w 0xbb2518c4951629 0x14325ddc1c9038a 0x14b46684bcd879e 0x338615d838a9957) (w 0x3512055c19b0155 0x188a681c3e307d6 0x2e432682f304e6 0x16142814d138302)) (q (w 0xbcc63281849a47 0x60c15680be830b 0x34c6898185176a 0x1e8c3a14183859a) (w 0x182c306846b092e 0x333c3538597058e 0x26ac50d82fb0326 0x20bc41a87650e4a))) (q (q (w 0x26240df81f9106e 0x4742ba868d0b26 0x2040c18800830b 0x106c2c284810906) (w 0x25ec68185030a12 0x14b42a581851166 0x43c2788a6b0766 0xff433d82190b12)) (q (w 0x60e25a84c913be 0x140c4b2821d0d89 0x262468181ff106e 0x25b41d9854b0b26) (w 0x29ac451896911ee 0x474087818309e2 0x13244ef85750cf6 0x34ec29681848307)))) (q (q (q (w 0x135c0c1885110b6 0x1a9448c418387fa 0x17c41b984130b6e 0x1dec4c88ce907d2) (w 0x20bc29685371282 0x6140fb81ff106e 0x15d41fe85931312 0x25cc1e78ca4830b)) (q (w 0x8746bf841b0fe6 0x614480804b00ca 0x259c49f41858aea 0x21543ec446b91ee) (w 0x20ec425885b108a 0x11ac0c284b51086 0x19ec36585750306 0xe5a0c1c31f0156))) (q (q (w 0xecc2a5801b002e 0x25ec08784f114d6 0x61626489df1166 0x11ae3b889a105f5) (w 0x12c2ca821d0fb9 0x3f41cc404b8aea 0x1b1626489de843b 0x106a3d1c9f506ed)) (q (w 0x21561f587d98102 0x246654083cd0831 0x259e1cc854b0879 0x17c42f582911691) (w 0x2f561248bd493eb 0x31960898cc30b31 0x204652c4b50835 0x146424e858499d3))))) (q (q (q (q (w 0x6a689c5030836 0x164a69dc96f0a96 0x61469d8d4583fe 0x344c1f483e312ce) (w 0x26c2788a6b0766 0x8642c4813d021e 0x1b1426480b30cf6 0x1546898cd0830b)) (q (w 0x16240c283eb0a12 0x61636584c90cf6 0x24622dec6050b79 0xcc20946c58136) (w 0x161424e89678836 0x4d42848505099e 0x32a2362c6c5001a 0x351447c4ca980ea))) (q (q (w 0xfa465489011a27 0x34ee1e684129953 0x133c2c2842b093a 0x246402a85090a0a) (w 0x1b2c65486c50016 0x19ec10c8589027a 0xc7c05581850166 0x7fc6a940ab8306)) (q (w 0x61639a82248307 0xd12362c5751521 0x3f4278473583fe 0x2b3e56782ee9953) (w 0x1aea6a8c1ff0441 0x306a6b3c45308a2 0x2ac3404d71865e 0x1a7a055c31f0cf6)))) (q (q (q (w 0x13441cd4d798a3a 0x16544ff86be9b07 0x361636c868493ff 0xc7c33d87b50155) (w 0x28c0c640ab8336 0x1ec0158d5e9b17 0x14c429c85370d1a 0x1e1a015c1a71afa)) (q (w 0x14dc01585c103fa 0x242c44c82d31afa 0x24ac03d81a712a2 0xae05588f3129a) (w 0x7f44a787870dd1 0x254c2fe821f03fe 0x254448588991136 0x253403d8d5912ae))) (q (q (w 0x1b2c6ac876b034e 0xc7c169802b12ae 0x69c4a8890b1132 0x23cc4a6892b00f6) (w 0xf9c6a7402b8156 0x226c26684cb0736 0x13bc2968d7c843f 0x106c1d983bb043e)) (q (w 0x1d442684b5083a 0x2544485889900ca 0x1e344a745c1834e 0x352c02b83df1592) (w 0x1cf43a3841b0f12 0x87c01f8463093a 0xeec6ad88071a9e 0x199c26684cb0766)))))))) (q (q (q (q (q (q (q (w 0x14e429884ef09ea 0x254448588990a5a 0x17046be83fd034e 0x25444858899021e) (w 0x23cc0d3894d0056 0x69c6c0421f8156 0xf7c10f893a87bf 0x23cc4a8890b1132)) (q (w 0x87e055894d12ae 0x199c35c82e909dd 0xf7e34086890cc6 0x2f9c640829717a9) (w 0x118c24e86330852 0x1a6430d8d4f04ba 0xd7c53886bd0d36 0x24ec29a852f18fa))) (q (q (w 0x226c4a9852d07be 0x69c4a8890b1132 0xac10f804b0d96 0x2ac47981a7063e) (w 0x19e46a2894e8057 0xac18280ab0d06 0xc7c01586d9063e 0x2b3c69682ec8097)) (q (w 0x1a1433186690d6e 0x1b64025895706a6 0xac18280ab0432 0x1e3c1f0402b863e) (w 0xc7e03b8d2a8097 0x1224202846d0b31 0x170614d837487bf 0x17122fec10f05e5)))) (q (q (q (w 0x241a374c3a30c16 0x11641e4476b99b6 0x1e261f084048f0f 0x64a3c6cd110b31) (w 0x81417c4ac9823a 0x2e5c10382fc97ab 0x32063a18ba90dde 0x1e3423484650bc1)) (q (w 0x344614f83768f1b 0x772695c5730b31 0x39c2724d2d84ce 0xce43544d59875a) (w 0x357e1dc81f29ab7 0x16626bec6d90d11 0x165a6c0c1a5092a 0x126c2d94d8f8926))) (q (q (w 0x36563b3882e9b27 0xd961b2825706cd 0x58a1b3c47b07f5 0x30d26cbc08f020a) (w 0x1b4435a4c358daa 0x366e30986b49b33 0x58a6cec03d03e5 0x1641fc4d9f9042)) (q (w 0x30ce02b8c329b43 0x194a6d1c6150bb1 0x266c27d4da58c2a 0x195c27d4da78fa6) (w 0x369e6d385949b53 0x26b26d5c6090b89 0x2240b14dad8cae 0x36c636786849b5f))))) (q (q (q (q (w 0xe6a6d9c6cb0d09 0x11ec1fc4db5810a 0x19ec26885090a0e 0x57402a81629b6f) (w 0x357e1dd8d5e9b73 0xec6370877f0761 0xbc43bfcbbf03e5 0x36ee26584f2977f)) (q (w 0x36f630b81ed0ba5 0x17b2341c6790d05 0x174a6dfc5eb0426 0x16ec2e84dc18b76) (w 0x371626485089b87 0x36fa6e3cd5f09e9 0x36ca6e4c6790b76 0x17924f6c61313da))) (q (q (w 0x13242764a099412 0x373663a87929b97 0x1af26e7c3b909d9 0x12c43294dd18aa2) (w 0x37560858c489ba7 0x171a6ebc3a509c9 0x130c6d34dd98b72 0xdda2b2c5310aca)) (q (w 0x16ca682c33b1a0a 0x145426f4ddb8962 0x49427e4ddd8a22 0x52403b88449bbf) (w 0x59a6f0c1950366 0x2a0a6f1c7430e36 0x37961c58387064e 0x63a6f3c5bb0ced)))) (q (q (q (w 0xbec3b187230aea 0xb626f4c1130342 0x5946f44deb8582 0x1494293867b0a0e) (w 0x4d42834de98582 0x19ec29385251bdb 0x37c634687669bdf 0x1b3417d89250eba)) (q (w 0x5446f4890f0b5e 0xe4c28381131bde 0x147c2928527072a 0x141c06982c10cf6) (w 0x37a633d85250a4e 0x147c29285291575 0x37ce3cb84089577 0x13ba6fac6db0b5d))) (q (q (w 0x37b26fbc4ed0076 0x37a447583111576 0x37a633d85250a4e 0x37b63b087f10bc9) (w 0x234c1858abb1bdd 0x4f409a4abb9bd2 0x19ec292850701a6 0x6ec6fa4de98a4e)) (q (w 0x37d636b85ae9bdf 0x147c2928df9835e 0x12543ca8a349bf7 0x240c0c68845065e) (w 0x58c5be802d0112 0xb629b80ff071e 0xdd43b98a0f09b9 0xb40d588450542)))))) (q (q (q (q (q (w 0x24941c783930a6e 0xb633d81a11b66 0x28d64d485751981 0xb040448ac111a5) (w 0x20bc0cf8767108a 0x24944d4868d146a 0x243c01688eb1b62 0x241c6f488671bf6)) (q (w 0x44c069838d1bee 0x5941ca83930a0e 0x19ec28f85250a4e 0x23457b402d9576) (w 0x34c0ca838d026a 0x28d46d989249b63 0x59428381131b62 0x2aec33d85250a4e))) (q (q (w 0x219a016c02d1172 0xb44878de91bf6 0x2aee29b8cda805b 0xbd417782cd1a49) (w 0x1b3c1ac86b899b7 0x36ce0d381449b63 0xc240a4807b1171 0x15f44e085009bd3)) (q (w 0xe326fdc3930722 0x149c6fb84ef019e 0x4945b94dfd8a3e 0x37fe1c883931bbe) (w 0xe4c1c887bd1575 0x684096818e8f7b 0x2c042b687c70e4a 0x1ef449286cf11d6)))) (q (q (q (w 0xe4434086d7121e 0x241c48581650726 0x37223dec02d1bfa 0x15f46284e018c4a) (w 0xe4c1c8812d182e 0xe4c1c88dde98a3 0x243c36685ae9c07 0x1c940c781950342)) (q (w 0x4b42be85010f8e 0xe4c1c88c51124a 0x381628f852502ca 0x234c182810b1765) (w 0x1d940b5838d139a 0x2ece4758e030f8e 0x283c55d8db11249 0x37bc4878b010f7e))) (q (q (w 0x37f44838bb310ce 0x1ef43348e0511d6 0xe4c1c8802d1216 0xb628f85250a52) (w 0x16aa28fc99b13b1 0xeec27a47bd8962 0x4341c649d9821a 0xe444eb40cf819e)) (q (w 0x12dc2d849d78726 0x202457a4bb38da2 0xb6016892095eb 0x1f1a6d8c3e50bd5) (w 0x20245b24cbf997e 0xe541c982c10672 0x29605289ba96cb 0x37ea6f7c67d1a31))))) (q (q (q (q (w 0x32fc2804dfb825a 0x15f465fc3930722 0x6c008838c9bfb 0x241a703c4a11c0b) (w 0x6b40ae4e098aa6 0x383633e85089c17 0x383e1ca838f167d 0x1af2708c27303e1)) (q (w 0x6b40b14e1386b2 0x385e04c815e9c2b 0x289270cc11305f5 0xe446514a258cfa) (w 0x12ac7034e1b872a 0x37966f282f49c0f 0xbd416681e70719 0xc0417a4e1d85de))) (q (q (w 0xee42784e1f83d2 0xfa425889669c43 0x38961f484189c47 0x186469dc9671a75) (w 0x1f1a713cdd30962 0x157c6fb486990d2 0xe346ff890b0992 0x19b44dc86b89c53)) (q (w 0xe3436685511bee 0x13f440c87be9c57 0xcbc08988d31172 0x6340ad830b0626) (w 0xe3c1c9839102c6 0x4b42b78cbe9c5b 0x244c7168cbf832a 0x242c1e28033006e)))) (q (q (q (w 0x41c2af8a6b09ea 0x38ac4878e2910ce 0x42714c38d02ca 0x107420c84751ace) (w 0x13745078ba09acf 0x23ac0d0838f0726 0x1b9e37387e89743 0x248250fc575143d)) (q (w 0x1a6c0b74e2b8d96 0xb47158e2f8d72 0x241c5d0852d1372 0x2e8601689211c52) (w 0x26e436685591c5d 0x24840168ba1121e 0x2e863668ab09373 0xe3c1c8807714e9))) (q (q (w 0xca6194816e9c53 0xc1408581751bc9 0x1b3c337881314ce 0xc14567481386b2) (w 0xe1c193816e9bcb 0x38bc1ac86cf02ea 0x38ba193c3590d9e 0x242a715c3590d9e)) (q (w 0x266c7018e2f98ce 0x241c07484e10f62 0xc444338e2b0abe 0x204c6f288d3064e) (w 0xe3c1c9891d06b2 0x26e4367838d005a 0x1bfc3f443279242 0x141c23d85089027))))))) (q (q (q (q (q (q (w 0x38ae33d85069373 0x69c08e8cc30b29 0x24744dc801a9c63 0x38ce33d80d301b2) (w 0x1ae471ac6cd0b09 0x36433d85070856 0x38ce719856101a6 0xbba71bc1950319)) (q (w 0x37ec4854e398616 0x1712719ce331c77 0x187448986c30e82 0x6c2aa86bd0c12) (w 0x242c28385630b06 0xe3c48e86cd1bf6 0x38f606980d9072a 0x141c284847b0b09))) (q (q (w 0x36471e8dfb1216 0xc141774dfb81a6 0x38fe160891e9c7b 0x1d72720c31114b9) (w 0x2732721ce3f0ece 0x391628087c70eca 0x38cc331868b1bf5 0x1d8c5a889d69bf7)) (q (w 0xd7c46982c1108e 0x38ce399822693af 0x142423d8e350d01 0x34c06c867b0a0e) (w 0xc9c6fd89d71216 0x13c2193c921005a 0x21124ebc4ef08ae 0x23c044890314ea)))) (q (q (q (w 0x29d61c7839100ca 0x23ac6fdc68d16c9 0x29d40d488449c6b 0x37ec4694a758112) (w 0x29d465f81630616 0x33c193892502ca 0x13244858921071a 0x391e3338bec94eb)) (q (w 0xcc01b8e2d1225 0x29d429684f5078a 0x242c72388eb197e 0xe3406781650992) (w 0x204c16b4a759242 0xb0419c81d5167e 0xc2c47588b911a6 0x244c0b183110626))) (q (q (w 0x13c40ba83c50066 0xe541c78a7509de 0x33c4908327124a 0x20a45724a75871a) (w 0x121c15c80c2997f 0x69c71488450b36 0xce418a8a1d1c53 0x219c0d3836b05a6)) (q (w 0x234c19482f29c5b 0x5d40bb81791c5a 0x13bc2968d250066 0xeec4818a75124a) (w 0xb419380cf09e2 0x902194c90f071a 0x1f743bd8377052e 0x2b8c0ea88b91c52))))) (q (q (q (q (w 0xbd446982c10672 0x349448989030652 0x5d41e283bb0066 0x13c4296817902ee) (w 0x24941c680cf09de 0xc9c53a8867034e 0xa5c11d4177921e 0xb5c1bb81f7039a)) (q (w 0x234c160833916f6 0x1ec34388b91bd2 0x52403286ff0ef6 0xe4c6ef87c70e2e) (w 0xca609281a70722 0x14b42cd84870839 0xca448183bb09ea 0x1c5c3e9814900ca))) (q (q (w 0x4946ef87c71336 0x5dc33384c91216 0x24941c98391034e 0x29d4433838d019e) (w 0x5de4878921064e 0x377c1608df10f7d 0x5e44858de511a6 0x13c427a86750992)) (q (w 0xca61ca83930722 0x1a1c1bbc30f1171 0x377c3e1879719fa 0xe4433384c91216) (w 0x7dc5bd4ae38726 0xc3c70e823d11a6 0x1f0c3cb8cfd1172 0x2dee1c983911bbe)))) (q (q (q (w 0x1e5c67e837714d1 0xb04346866086ef 0xe4c1878e1d11a6 0x26447074661872a) (w 0xac5d388d30f26 0x242c1bb86611172 0x244c1c7839116f6 0x240c57184ef02f2)) (q (w 0xf141dd80331a4a 0x24940bb88eb0652 0x29d4433838d019e 0x5de4878921064e) (w 0xca608e819b1469 0x23aa1bbc33917d1 0x219c0ae8311169a 0x14b406981650652))) (q (q (w 0x219a330c0d909de 0x19844698e390652 0x35c277817902ea 0x594067817701b2) (w 0x243c19389251242 0x35e2358372819f 0x24944878aeb1575 0xc447054177920e)) (q (w 0x198615083748653 0x234c51ac1ff1675 0x29d6189830b1172 0x5da571c3e91501) (w 0x381a067c327019e 0x36544c44177923a 0xe4c2b18aeb8d1a 0x26225a6c2c1072a)))))) (q (q (q (q (q (w 0x234a419c7f11066 0x22e41848b7b969a 0x1a242b188331c36 0x383c45c48338dae) (w 0x20cc5af89169b2b 0x5d42d548338dae 0x20cc0bac6d70b66 0x6641ba483382ee)) (q (w 0x37a609285009bcb 0x33c490802d1065 0x37a2016c327124a 0x38fa067c3930722) (w 0xb0472143278eca 0x20ce34683950726 0x1e826f4c1b50b61 0x1a341ca83930582))) (q (q (w 0x386c0ff8d6c8f43 0x140c03085069adb 0x12ac25080169be3 0x16ba0bac91d02ea) (w 0xfc42824e078aae 0x382e3658c6687e3 0x383e33d84c91be1 0x1e8270ec339132d)) (q (w 0xe4c07484e11526 0x2a9470d47a1871e 0x243c29b876b0f62 0x133c707890702ea) (w 0xc2445c867b1be2 0x19ec34387a111a6 0x383c4838e0b124a 0x1fcc3b28a7482eb)))) (q (q (q (w 0x219c18988b91c36 0x5d633d868702ea 0x1e8633d8bf916f5 0x63c53ac7230ec5) (w 0x4745ec819916f7 0x1e844334e298ac6 0x247a3d0c1ff1c52 0x234a5bdc11d16f6)) (q (w 0x22e433d8b4d13d2 0x5d60ba81650f42 0x19ec3d0c6d90d01 0x1a8e35185c493d3) (w 0x5d60ba89e911d5 0xb40ba8bc71249 0x133c00b41758cf6 0x2a04284850508ee))) (q (q (w 0x15c02f867b0836 0x38a636b8680969b 0x12042c24e2d8cf6 0x37c402f85250be6) (w 0x19c41fa867b0a12 0x20ac4c44e399c5a 0x241c36589251576 0x141426485630d02)) (q (w 0x174a415c67b0a12 0x20ac4874e438c26 0x38e42f8805f1c5a 0xb40ba891707ea) (w 0x17c284402d8cf6 0x20ae0ce818e82eb 0x234a310c62103e1 0x2fe418989131b2a))))) (q (q (q (q (w 0x49431288671b92 0x264441a89c10d8e 0x19e434387bf16a2 0xe4c1c88b010ada) (w 0x10244ce8dde9227 0x1b5c487499d80f6 0xb448586811226 0xb9c2e949138cf2)) (q (w 0x1a043318ba09603 0x365633386809743 0x38e630986190791 0x135c3b5851f0f61) (w 0x1dc0a4451f8722 0x14b428f8e089c8f 0x149423b85868a3f 0x2492704c5af0b6a))) (q (q (w 0x6546fe4c5198a2 0x4b448781651c12 0x242c487851f1216 0x147c3668c508a3f) (w 0x147e016890f1216 0x22e4628c1ff14d9 0x1a246ff88670626 0xb44858dfd8722)) (q (w 0x244e28f8913122e 0x189442282b90ca1 0x10142f08487092a 0x37fe1ca838f0722) (w 0x2492704c56d1311 0xe4c1c886cb1636 0x392606e82d89637 0x242c28f8b1b1225)))) (w 0x40c53e402d805a 0x489c4c90a3f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,207993875794582045163639586820),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(21,8412530502476195242009),(22,16711376963),(37,15053002578593220976646),(69,7674750854956036792453),(82,66498963782546636447826053),(85,68916704633190422705152025),(103,1540282755446235161),(107,292766964483620886),(155,14362542231),(156,3449191),(186,9076766473646993891463),(187,1013429776952639555),(193,3800322039550977507336),(194,1589797059492626440),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(248,810742502202318980),(249,1026915284316102788),(250,1026919682631049348),(253,17614360195764927671581866039235985412),(256,633901773084911518939671339176),(260,10847144907794660253702),(265,1121523314164293729),(266,126455112851590),(267,126455515504774),(270,64382642513860942950875268),(271,623990695655914621581224386585),(276,1053948428361777314),(277,1400652473018236948),(292,3449113),(293,14499618255385133416482),(310,633901773306272447823716139170),(321,15680227885003563122702),(326,9445602263833211363488),(338,11216408561937858002960),(343,70729281728435107755532450),(345,1053948428160475298),(354,2150098842092411620113824656441348),(360,102266662445202),(367,1855536378965319712),(370,1540278906014556182),(399,12101501001654058819601),(401,15237560077027937501210),(402,9298023808193998979227),(403,29058572313),(404,1121502420356219028),(405,1108009767241474203),(418,292760366608547862),(419,9335106449725394895010),(423,9445602261634590810272),(426,125909249663140),(432,1139539361270186146),(433,7416419872882147139732),(434,1573055),(435,1035950524204638342),(443,563000535318700064),(454,80273342496835),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(471,11953868503918762827780),(472,2028429149014349121198275170451460),(483,954875284611965060),(484,1026932878649892996),(485,1026937276696404100),(486,1026937276964839556),(495,106397573627092320303743008),(496,12027736550504854511622),(504,999917328668999815),(507,963883583378350214),(508,1035941177416278150),(509,1035945575865442438),(528,20871880801),(532,15053020595190753755202),(534,923326993851793540),(537,932334193106534532),(540,986377388634980484),(542,119860593524899),(544,37783433323428591449022541),(547,549492487162134560),(565,21542354966),(569,1139540462862303419),(611,14757800630218742456338),(618,981902380739747986),(620,14020088513049064480837),(625,115464959982556156892053524),(642,122060220711062),(645,1013428127551529110),(655,139102516822169),(690,4612122917624860639254),(692,1585320401255964704),(713,68725986607129),(734,15436906723),(736,1441187618040840209),(755,1445673074249875464),(756,10330505466592283009046),(766,959370086871089316),(775,1639370194458083372),(776,1639378441399271468),(784,71637304344289428509073540),(785,1135037413527748780),(790,1648378493358686254),(795,131407076245678),(816,1441187617638187025),(833,140754200355000),(847,138555311210682),(849,107599010185718710017753149),(866,495449289687171104),(880,14351864145614343290884),(881,23018651670),(882,14499438098204019703812),(883,1607811458002108452),(884,13134644785966536564809),(885,2629913),(886,14352044302795457003554),(887,14942159955973048942596),(888,15089733908562725355524),(889,19647258394216945212899348),(890,15385147558008749203476),(891,118211795779732),(892,14352044320389790793794),(893,3800452665382594224150),(894,391858252255903769),(895,3547445),(896,227052506890262),(898,1860096054423994406),(901,3318037),(904,2398292919958219440148),(906,3514649),(907,3547417),(909,3318043),(910,3350811),(911,3383583),(913,3514655),(914,3547423),(916,3252517),(922,3800322039550977507350),(923,3481897),(925,3547433),(926,14499618272979467206722),(927,14794766178158820032578),(928,3137893),(929,14905446625006743552034),(930,15089914065743839068194),(931,14942340130748496445506),(936,62870046267194771252543621),(937,4612100396326377136148),(940,1535774205734584345),(941,2924855),(943,140754199847065),(946,3547447),(947,1878068121400131634),(948,307041168527758110209454997538),(949,186931204554819),(951,80273342496875),(957,3547457),(958,1040455222470844551),(959,564556275180358766082617671812),(960,3252549),(961,3285317),(962,3318085),(963,1067478469435760772),(964,6653437517734143567478510691319814),(965,3252551),(966,108211847827261846859669536),(970,15385147558010427047996),(971,3481929),(973,1896082519909613618),(974,1945622115810689074),(975,14610298737421724516418),(976,16712122561),(977,1715907196182986784),(978,3318109),(979,12433582936723997425730),(981,756685010740740136),(983,1026900988382969956),(985,15384967400829044949012),(986,136905708019893),(988,14647012050793696116740),(990,1153045214564942025),(992,563001636306985030),(994,188574432346206),(998,900800198816596040),(1000,954843394345042004),(1004,936859236700397703),(1005,864771401797632064),(1008,15385071001765033975876),(1009,3449189),(1010,3481957),(1011,2924825),(1013,14508622639543973983731720),(1015,1139534415078768788),(1016,3481959),(1024,1134987379439861884),(1026,1837529677708247086),(1027,963850593599782998),(1028,1860053722890649650),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1032,810728206269186100),(1033,2924853),(1034,9445872497405992804552),(1035,107605761626495690282967060),(1036,15385039458423552778281),(1037,1031448024021803144),(1039,1031445275242299525),(1040,68915560935102388437680265),(1042,27716730902),(1045,10551960984262709264401),(1046,136354073264332),(1049,68723973464089),(1054,1031448023215964293),(1059,20804460594),(1066,968388282584014983),(1076,23018749974),(1095,25703104534),(1117,8389320757),(1130,828761848245551251),(1142,8449437547607555735699),(1154,484578873986762150476164635482004518109218),(1156,6789217068525546537093),(1158,1153045214564942031),(1160,7859263343234412232836),(1161,139102651064473),(1162,544757999263912821904232202372),(1164,8412670171246765342852),(1167,20804157465),(1169,136349240836228),(1171,1585388571379613728),(1177,136903627645112),(1203,114362699792517),(1215,12618036868861838114889),(1216,1139548160517644476),(1217,29058547750),(1218,2892057),(1219,101716705206406),(1220,25636610142),(1221,1540282755446382614),(1222,114860497212369227316109380),(1223,25636356179),(1224,3416421),(1225,28412966809682178847457288),(1226,1540284404713701401),(1227,1387155418501259289),(1228,106115020243097),(1229,3383639),(1230,26297162171447533185081369),(1231,31133308234815862963617800),(1232,3383607),(1233,2547993),(1234,238708374114582548),(1235,382835107532316694),(1236,25636610145),(1237,3416445),(1238,37783433305411993916112928),(1239,37783433354953239219109920),(1240,923346238124015764),(1241,20805115926),(1242,3210116313278843133972),(1243,990909030103941189),(1244,1108003719927685270),(1245,8117549265121833009292),(1246,2810137),(1247,423374102322216982),(1248,23019110422),(1249,1540282755446104086),(1250,89464237222577360865640473),(1251,138003474981012),(1252,9445872506202152935572),(1253,20804182038),(1254,20804460597),(1255,1531274456680013844),(1256,2810165),(1257,3383679),(1258,3137917),(1259,117112082899092),(1260,120960574890117),(1261,712789),(1262,959382182840926341),(1263,959382182841196677),(1264,14094924821460748582982),(1265,101709120864280),(1266,23690330206),(1267,1067469668241670228),(1268,16711868609),(1269,1157562001754161216),(1270,9445872513349582553272),(1271,990909030104211609),(1272,1153045214095073440),(1273,3468402264857574031380),(1274,9076838540037124849798),(1275,1544788004811014176),(1276,1153058404072685608),(1277,140754200043689),(1278,274854729019115366590001463342),(1279,4501501003276764282912),(1280,1724931989905735712),(1281,101715093651496),(1282,549490835948273696),(1283,3121461),(1284,1544791303614152742),(1285,2548021),(1286,1603336998251692068),(1287,3416405),(1288,2892117),(1289,139103590695108),(1290,29319919527919614859722784),(1291,3137845),(1292,9076838540038265970854),(1293,3514721),(1294,194068164870176),(1295,436893148682518560),(1296,2629941),(1297,1878030185027371028),(1298,1040449725517078678),(1299,210015110414430),(1300,1927609368179343420),(1301,3449173),(1302,25692699239112873404039188),(1303,210014103650387),(1304,29319919442340773223342088),(1305,3210102802481169088534),(1306,170431214952489),(1307,67076719509569),(1308,990909030104408265),(1309,25636610158),(1310,999917328266346631),(1311,140754199945385),(1312,3137857),(1313,210560839188512),(1314,549499632041197600),(1315,2629943),(1316,292761466791313440),(1317,1112492474403037332),(1318,170427658133519),(1319,117111747322004),(1320,19931742246),(1321,1153045214430568608),(1322,1387155418031357977),(1323,1139548157295566941),(1324,1153060608197492924),(1325,2150158270771006118241827568320546),(1326,140754200223928),(1327,103366442524819),(1328,959370087072440467),(1329,1585320401323089952),(1330,7933005284632488460420),(1331,9445872513898734166197),(1332,16711868600),(1333,120960709206164),(1334,53332152991782),(1335,25637544058),(1336,1153060609606779061),(1337,8412562077158187901096),(1338,2547999),(1339,23690453086),(1340,4612122919274464018464),(1341,84122639433780),(1342,139102516822164),(1343,3121509),(1344,112713432350856),(1345,1053947328648847525),(1346,3416373),(1347,1153060607593390268),(1348,140754468577468),(1349,1535786853340037188),(1350,30528992889958886600376340),(1351,614092617205123017508533903399),(1352,495447640419729440),(1353,3514709),(1354,9297843613625530097688),(1355,1153058410314768553),(1356,6641553030194527731764),(1357,7895931627206777421888),(1358,869295894495002760),(1359,101166412488840),(1360,1153060607593250925),(1361,8302021239698682462343),(1362,3383655),(1363,25636380763),(1364,1153060608801546448),(1365,25636356147),(1366,9335052421375286984858),(1367,15384967400829514850324),(1368,1153060609606820021),(1369,131407076188334),(1370,1071980420332527792),(1371,1153052360450875589),(1372,77379886544987041975279776),(1373,1531292599292960835),(1374,25637544030),(1375,1720563080452825110),(1376,106115020038280),(1377,869295894495019144),(1378,9445872482560236716192),(1379,9445872482560236716185),(1380,1288081172622155790),(1381,292766964483670048),(1382,1391681012522254396),(1383,846777897163571333),(1384,2398346974700297814048),(1385,2398346974700297781268),(1386,292766964684947476),(1387,9076816019291618558130),(1388,963862685744357416),(1389,10330415389651463372805),(1390,153933775577096),(1391,7416311777694326096017),(1392,169882935853116),(1393,1040449725181534344),(1394,208915598639164),(1395,1441249198342676540),(1396,563000534983131174),(1397,563003835799978034),(1398,21542969441),(1399,1932097572764876880),(1400,9187433413538822389784),(1401,1531305793096949828),(1402,36875853429415544499879968),(1403,828750302635163781),(1404,12987070831177568526368),(1405,1031448573777617060),(1406,9076816018191502762162),(1407,37783433282875301464260644),(1408,8707894651363075236021),(1409,1387154318989631508),(1410,68725987049552),(1411,77380587498732848476881044),(1412,1585320401457348673),(1413,67076517961766),(1414,175928370536496),(1415,3449175),(1416,8389320789),(1417,3449161),(1418,29319919473868721810046984),(1419,29319845686892427106058248),(1420,29319919473868721944264712),(1421,1157561999942148163),(1422,3449143),(1423,3137847),(1424,67076517937190),(1425,307042075775525141743355133986),(1426,2398292919958219423752),(1427,95668719894569),(1428,225202523907325960),(1429,169328817643556),(1430,2150183033198643116711202311913476),(1431,114861087508175734845055012),(1432,1535771458297954312),(1433,175932665503792),(1434,1139536614974398628),(1435,70730683680981960566825122),(1436,20804558886),(1437,20804182054),(1438,193520556703769),(1439,13134536697924198768681),(1440,23690428510),(1441,15386444594703109750822),(1442,25569501281),(1443,12986944727638081798161),(1444,95668787273862),(1445,109413085282471),(1446,75264266315621596287787143),(1447,10920801276951391404057),(1448,3514711),(1449,2810167),(1450,8412674679794329354372),(1451,10920927384338698674214),(1452,27717787773),(1453,68725986705446),(1454,25636380731),(1455,17181909223),(1456,1387199398496583700),(1457,13134568224770857803817),(1458,4612235508163958808629),(1459,3579091739246523285536),(1460,8412616123095850721344),(1461,4612122914324849532953),(1462,27716395046),(1463,77380550686334786272362700),(1464,1400671166997774358),(1465,188572754436118),(1466,4612235516959917572128),(1467,37783433354935644281241632),(1468,28991930462),(1469,423365854911217689),(1470,905324690909896837),(1471,990895282450432021),(1472,2548009),(1473,68725986730022),(1474,963858841211682832),(1475,117112081981461),(1476,12101424440460527869977),(1477,1441205211434975257),(1478,12544240884268099321929),(1479,1711498158918287452),(1480,3121493),(1481,567044848352607465658708041748),(1482,114860497212360430753120276),(1483,14647012050794166018052),(1484,140753461706833),(1485,193520556802073),(1486,1261030437799796743),(1487,10330361346455935041553),(1488,1153060609539711157),(1489,4612100396326712680473),(1490,9076816018191838306482),(1491,12101392913613734617113),(1492,14610298719827390726178),(1493,15200680126069894455316),(1494,114861087508179586625601596),(1495,3579060207452061745177),(1496,2531609),(1497,9335065933273747423377),(1498,1053946228801650850),(1499,136904701386933),(1500,2924873),(1501,103366442524835),(1502,16980582631),(1503,68915560935102388437680260),(1504,563003285574426694),(1505,23689838630),(1506,46732801212441),(1507,16980582646),(1508,1130538760830238870),(1509,27716730918),(1510,9076798001593969721415),(1511,53332018634777),(1512,8117414157133011886213),(1513,27808430166941764950343700),(1514,170431214927919),(1515,1139536614974136484),(1516,20804059161),(1517,10920927384338228887560),(1518,1031448573777313925),(1519,171154379704025096),(1520,2793753),(1521,136904701288617),(1522,12544222866021097775172),(1523,1139547610896007344),(1524,563000535318757408),(1525,117661972824128),(1526,136905708019865),(1527,91817610321970),(1528,20892868616200),(1529,136905707823257),(1530,936832844864536709),(1531,11806208974137992675345),(1532,136905707921561),(1533,10920801280799883444249),(1534,1540287703248609305),(1535,136904701649080),(1536,1121523316177813670),(1537,1121520016703365304),(1538,1607853794636169276),(1539,9076811512392852299974),(1540,1108009218089869510),(1541,900799093062967305),(1542,14315051745353585434628),(1543,9445746381770938843312),(1544,274853821881965740856030101538),(1545,24093081710),(1546,6789217068524942598277),(1547,25636610135),(1548,9445872500153832251552),(1549,1153060609606516845),(1550,1153045213625295008),(1551,1153045214363574432),(1552,138552827412575),(1553,309521885785499986357414895657),(1554,16711999672),(1555,846777897163456665),(1556,8412674679794329624723),(1557,1153060609606820028),(1558,846777897163235461),(1559,1153060609606852796),(1560,1139548159779283125),(1561,1108012517093875847),(1562,626465669077027716290032435348),(1563,968391031027835033),(1564,1022420481855627428),(1565,1022418282630906004),(1566,9445800442560800989344),(1567,1153052361591693488),(1568,1265555480655724552),(1569,1013430327111630998),(1570,1040457422433992870),(1571,12101424440460393652241),(1572,8449437547608159715461),(1573,1612349146651205670),(1574,1040445876621869191),(1575,14362534021),(1576,463924093772152873),(1577,8301827554674377588872),(1578,13208332683068834390054),(1579,527425932757521644618452844691),(1580,123708548628616),(1581,1153045214430232671),(1582,1108016365720871110),(1583,959382179284066437),(1584,562997786539589664),(1585,1130533264211607716),(1586,680096876355780640),(1587,17181909207),(1588,16711950520),(1589,20804460582),(1590,35736678244360),(1591,564567155771016743521914978452),(1592,2150145892881844370974053398265860),(1593,27808430103891370167140360),(1594,1032498819066746063026261762116),(1595,93702081417513962265845782),(1596,1612349146651205673),(1597,945892584932029097195923554384),(1598,139104932700341),(1599,162730942472227),(1600,3456759802610970293227335504126470134083764228),(1601,1261054627055607827),(1602,123160269373645),(1603,28992028766),(1604,53332421550112),(1605,1261025489527668755),(1606,20803928083),(1607,20803952659),(1608,1531277205727518788),(1609,3579091739247865233428),(1610,414377897109954580),(1611,1153060607593251003),(1612,6308716582),(1613,120960574963893),(1614,139102516822197),(1615,3800484180132679155720),(1616,307041169708493863709275947074),(1617,1612345298024710185),(1618,110514207334536),(1619,25636487265),(1620,959382182505652371),(1621,118211795656797),(1622,1139527817807634633),(1623,990909030104211589),(1624,981897982156210240),(1625,20804755494),(1626,99135643833552435346219033),(1627,20804059171),(1628,2539555),(1629,25636462686),(1630,27716272150),(1631,237502900961340),(1632,1724930336477102102),(1633,23690199062),(1634,3579091739247529689110),(1635,12987070831176964505632),(1636,208924121587772),(1637,120960574963733),(1638,563003286044246048),(1639,208915598762076),(1640,120960709206197),(1641,1711436584052072507),(1642,235851754471456),(1643,136354073288905),(1644,210014908588079),(1645,7268863942938726662278),(1646,210013029539887),(1647,18857902102),(1648,9445602263833815285905),(1649,25636356155),(1650,37480722203628425615786028),(1651,37480722203630075017445425),(1652,110514207334535),(1653,210027525054511),(1654,262462633281657466569179283472),(1655,1531274456948449348),(1656,262470492148165809933201719312),(1657,1040453574143393993),(1658,1639378441399271473),(1659,20804231206),(1660,869295895300309140),(1661,10551960975468025610262),(1662,1477220814448566297),(1663,14094960856854770073646),(1664,170427591024662),(1665,579421832775745762476176982148),(1666,114859759342597481028755488),(1667,15385147562958699274317),(1668,1612345298024325127),(1669,1612345298225864751),(1670,10330559509787811454981),(1671,56494340006368608041272482465790869508),(1672,11806208974138261110801),(1673,69520318740568766043987993),(1674,1603340847884836932),(1675,5801467373239612131836729875496978),(1676,9076870067985174945993),(1677,1382790497486574173689316830798016512346079236),(1678,990910129817288852),(1679,14094897806459651350560),(1680,1333122117302255624),(1681,74357203029547646484857030),(1682,108312969494662),(1683,10330505466592283009044),(1684,1441220604597854240),(1685,1585320400517718048),(1686,10773389459995748507652),(1687,10920657160112907026437),(1688,8634103167071704154212),(1689,940944446718709452741915803692),(1690,14508622630536774728974344),(1691,14094897793815267631136),(1692,990910129817288885),(1693,8412670175095459225798),(1694,15385039471619370262605),(1695,210014908981327),(1696,25636487227),(1697,170427658059801),(1698,563006584780038169),(1699,114857398533200998793429084),(1700,269902968788186869195566759980),(1701,122105418783587037975224354),(1702,995413179688255574),(1703,981902380337037398),(1704,1333122117772058660),(1705,2398292924906894262280),(1706,208919893876828),(1707,238048629981216),(1708,12544240884268098854917),(1709,14020088513050138124341),(1710,14610298741271156064322),(1711,7859218307238809895077),(1712,154485746270240),(1713,1445673074249859080),(1714,139104865722574),(1715,5132068670473719440599338080862341),(1716,1612345298226110505),(1717,29058449433),(1718,56629345460249),(1719,1153060608666992827),(1720,1153060609605869629),(1721,1040453574143418569),(1722,70730204155725630730969234),(1723,5192923330552278053928259091398818),(1724,138555311235258),(1725,463893303755218952),(1726,16711688376),(1727,1040449725382860936),(1728,12986944728737324933137),(1729,968389929234120836),(1730,136905708019896),(1731,579424855201015800836289790100),(1732,74356870952116172952322182),(1733,8117490733720645304465),(1734,2941239),(1735,106389051217826614702506001),(1736,14942340134597927993410),(1737,9445746397715132653728),(1738,17181909203),(1739,7416419879479216906373),(1740,1139548160517742812),(1741,1153060609606852828),(1742,1026929028479910053),(1743,564556275180358766082282168468),(1744,1035941177416278153),(1745,125907840303268),(1746,1153047412648550576),(1747,29319919527919614859411478),(1748,1540298698834763798),(1749,1603411766250586180),(1750,37782510954696409440813088),(1751,6789122479188067098757),(1752,9076870067985174880457),(1753,10330613566177009647636),(1754,63778253305456582278062212),(1755,75264118741668453634171014),(1756,828750302635262087),(1757,990912328840544404),(1758,125909249466541),(1759,9187586565073077551201),(1760,129757876101284),(1761,129757876101316),(1762,1108003720128938134),(1763,66498779297098099254927508),(1764,1121527164602982497),(1765,120960709206212),(1766,814621372152519134644015898692),(1767,1031445275242807497),(1768,9445872506202488479932),(1769,1153051262080065712),(1770,1031425481885761669),(1771,12544240884268099248148),(1772,1603340847884836900),(1773,1153045214564786336),(1774,1531276106215890964),(1775,1540278906820018201),(1776,84633109132976888205221910),(1777,262470491299471449759749988370),(1778,175926222913561),(1779,9224480049372071608498),(1780,9445746397716005126337),(1781,169328817643540),(1782,1400676115538296870),(1783,1071983720075550921),(1784,1108007568553951367),(1785,1914069978505052168),(1786,1121520017173348512),(1787,120960574963845),(1788,1121520017173348505),(1789,563000535453016117),(1790,9445854418677864783939),(1791,886464209491034807127773880387),(1792,1121523316177100897),(1793,188022327369753),(1794,8634058124478225891395),(1795,1153045214564819104),(1796,210015110307927),(1797,16980582615),(1798,1040449725517054102),(1799,1121518367436087431),(1800,1067452079008948356),(1801,1153060608667254977),(1802,869295893421129864),(1803,7416419872881677353108),(1804,20804984882),(1805,196819494133801),(1806,11363757346092111798297),(1807,8449478083853298245780),(1808,1031441426750709908),(1809,1040455223410761861),(1810,1040449724913057928),(1811,633901773084934050133088714928),(1812,16712122593),(1813,1121518367436062870),(1814,16711950551),(1815,140754199167043),(1816,436900847075991577),(1817,1873523836016951304),(1818,864759854106435637),(1819,990895282047778849),(1820,1139541011276013700),(1821,1753155),(1822,9187347846801680384148),(1823,20804182041),(1824,1153058408234492057),(1825,139103590695076),(1826,3468379744109651730454),(1827,10330505461644010897425),(1828,1387190602873348146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670142,get4 s2670142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae2725c49d0839 0x19b46f84e4d8cda 0x5cc35c4e4f8cc6 0x63c53a82fa9ca3) (w 0x30f661e86bc9ca7 0x105272ac4a70b59 0x248272bc4a7076a 0x4746f0402d805a)) (q (w 0x39660cc83729bc3 0x16d20bbc01702ed 0x134406d4e5b835e 0x397609880f5059a) (w 0x2a8e2858aa3002d 0x289272fc4cd09dd 0x5c7024e618992 0x35be3098d6e9c0b))) (q (q (w 0x5de250891d02ed 0xfc2702c91d1c09 0x398e2c183f18266 0x2a8a41ec08f1079) (w 0x21409983eb1cae 0x395e2668e209547 0x1752732c32f0311 0x16045564e678b76)) (q (w 0x39a6032815a955b 0x38162c085831c09 0x1ad2722c12d1c89 0x113c22984ed0cda) (w 0x19f41f485f29cd7 0x155c36b8e5a9cdb 0x33c09288689cdf 0x38b448548698582)))) (q (q (q (w 0x248443388691ce3 0x39bc2aa85ab0ac6 0x2492434c9210dae 0x39bc43388691066) (w 0x153c3b548339242 0x1d445c476b8a5a 0x264c0d98845147e 0x16d40ca81250722)) (q (w 0x33c3df8a0f0ed6 0x158c7178e6f10ce 0xcec13f8de28ed7 0x34a45ec8ac9031e) (w 0x1c9408e81991cb2 0x262441b877b0eca 0x1b3436d892511d6 0x246c44585630ed6))) (q (q (w 0x39bc4338427000e 0x109e36b892084ff 0x9fc21385570b55 0x9fe490883311a6) (w 0x109e0d781b50629 0x39123b5c1251395 0x20ce2b183930722 0x33a422ce051216)) (q (w 0x219c0ff81250dc6 0x234c184830b1172 0x158c702890b108a 0x22e46b68866819f) (w 0x2492371c3090616 0x211629685511bf6 0x241c07489b51ce1 0x109c18788eb108a))))) (q (q (q (q (w 0x654490839110ce 0x16cc37181af11a6 0x2d7c48b80cf0b56 0x2484344892104fe) (w 0x9fe2a3852a819f 0x33e49086d7019d 0x1c5c4908de11be9 0x33c24384070f32)) (q (w 0x151c03d8391071e 0x109e2678df0880f 0x219c2a38df91241 0x33c2588903080e) (w 0x38ea203c0cf02ee 0x234a203c4071c0a 0x1b8e34483091066 0x5da419ce291241))) (q (q (w 0x198c067802d04fe 0x1b8a016c8330cce 0x19ec485802d0b42 0x248420388b91066) (w 0x2c4c3ba402d819e 0x33c255802c82ef 0x33e1888688805b 0x27d213fc33905ad)) (q (w 0x2ac2dd8c01169a 0x243c48e83091172 0x242c1f4867b005a 0x101e3b28b788157) (w 0x17c22d0c4d11449 0xfa433d89f5169a 0x20ce50086c68dc7 0x2492422c5bb0dc5)))) (q (q (q (w 0x1b2c45c89171a8a 0x1a0443383090156 0xb44878bf90d0e 0x2d92055c67b09ee) (w 0x23ac492868d0a6e 0x243c34086d90d96 0x1b6471a4869805a 0x234c33d88689327)) (q (w 0x392453548698156 0x264c3ce852d0dfe 0x23ac492868d0672 0x241c63386d90d96) (w 0x2ac46982c110d2 0x2baa055c3950726 0x243c1ca83930ada 0x2ac48582c1005a))) (q (q (w 0x388404c882090d3 0x4240af86670cd2 0x219c0898bf90616 0x20c45878e030a02) (w 0x15b45e08989120e 0xe4c1c8886911a6 0x2ac485802d121e 0x37f433c89169043)) (q (w 0x242c016890f0d02 0x208449286cb0156 0x20860818a6a8157 0x264c2968537120e) (w 0x243c33d8bf911a6 0x21a63658925005a 0x243c4348b1b1215 0x241e3408869805a)))))) (q (q (q (q (q (w 0x241c33c8c51122d 0x22e4016890f0722 0x38bc43486890626 0x37fc48b486990d2) (w 0x272a483ca970cf2 0x241c46987c70eca 0x380c3e187970fe2 0x243c05589031636)) (q (w 0x21a44338125005a 0x12bc05180c2920f 0x241c67e88b89327 0x219c70187c30f2e) (w 0x241e055890310d2 0x38ba575c35f14b1 0xc545344b1b920e 0x1b64483890b10d2))) (q (q (w 0x352c38580f0969b 0x1c5c69483750296 0xc48d888b0ef6 0x380448b4003800e) (w 0x1fcc41b8e1b0d82 0xac36589250d1a 0x243c10c8b1b169a 0x21a44338907005a)) (q (w 0x1ff470d8cfe800f 0x1ec41258aa513a6 0xdd455d833b0532 0x1dec0018d2906e6) (w 0x1a345a682d3000e 0x1b2c4758925034e 0x222c2118b1b0db2 0x864016890f1236)))) (q (q (q (w 0x219c055890300f6 0xce457a400390d2 0x234c0d3868d0582 0x1b2c18488eb124a) (w 0xe4c6338a690db2 0x219c016890f072a 0x22e4483890b10d2 0x11e432540038006)) (q (w 0xc49040078ca6 0xb62af84ec8007 0x192a055c3b90825 0x11dc20a40f18c66) (w 0xe560998505010a 0x29aa20ac3f90a05 0x10bc64244238212 0x1ff626785068e17))) (q (q (w 0x219e2ea8e110ba1 0x12c420e48698ce2 0x23ae07b8e569117 0x1612481c08502c1) (w 0x154427649078a32 0x246e08482f0922f 0x36a138c27103e1 0xce41b94abb82d6)) (q (w 0x259c22c83cc95eb 0x270c17e4b1b8826 0x4400d87d0969b 0x360a5b2c945002e) (w 0x19f4282850707ea 0x2ba42c68b2096f3 0xbb25e0c68d1596 0xaba642c1e90596))))) (q (q (q (q (w 0x1641fd42a7854e 0xabe209841d08fa 0x13ae01d84eb0799 0x33f622685110851) (w 0x9bc67fc03d03e1 0x360e2e98d6d8ba2 0x184c52c86b50cd6 0x43c1784de18d96)) (q (w 0x14dc34689fe9bc7 0xd6436986bc9beb 0x9741b084729bf3 0x38c07586f09bf7) (w 0x37fe29b87949bfb 0x4400b801b1019 0x133c5564e0390f2 0x270c17d4aad8a8a))) (q (q (w 0x266c4d081251c0b 0x34417182d09c23 0x943788cfc85a3 0xb5c35582d90d52) (w 0xb1616282d885c7 0x28e270dc33d0d55 0x15b455f4a398a9e 0x1d945a88e29906e)) (q (w 0x49417e8e2f8ec6 0x6fc36b889d0056 0xc2c42e85bf0382 0x20ea71ac30910fe) (w 0xa8403283cf194a 0x1fc463f82230bca 0x229417c87610e6e 0x6fc71a86810cf2)))) (q (q (q (w 0x221c0e181bd0382 0x31fe184887f060a 0x9fa71ac56d1315 0x262a13fc1bd0382) (w 0x4b471dc76316a2 0x7040df8b5a9c8b 0x392436588b09c93 0x392436b889c9c93)) (q (w 0x395e3b883709c93 0x2c926b0cd610289 0x2f2592c0750542 0x1792060c0c102f6) (w 0x5ee0e181bf07aa 0x2d3e0de81bf169d 0x1722484c1111211 0x47c0a34e6f874a))) (q (q (w 0x39ce30485c69ce3 0x2282517ca2f09f5 0x1d40a54e758b92 0x39e63668a5c9cef) (w 0x22b273dc6cd0d11 0x7bc1e34e7d8d9a 0x22b473e8ba09cff 0x2e8471a889c9743)) (q (w 0x199c7104e35824a 0x37471a88950d02 0x1d8c38a8b51028a 0x7040df812505fa) (w 0x21741828887034e 0x1a2463f88a10616 0x22625d0cba1113a 0x2e865d08c7f98ce))))))) (q (q (q (q (q (q (w 0x2e84448807b1651 0x21740de81c1037e 0x28fc43f86890616 0x2e860f68bd69653) (w 0x22b271ac4c91c41 0x1b2c4564b299652 0x16ec68c4b299652 0x131e39f84c69a33)) (q (w 0x224273ec30b14b9 0x19403d83cf194a 0x1fc441d82230bca 0x29243b082a10e6e) (w 0x6f40e081bf05f2 0x38b444e81a70386 0xc14443830b10ba 0x1b0241dc30910fe))) (q (q (w 0x1a3417c8ca5963e 0x2ca445881c1037e 0x20ec4528dc90c4a 0x2174716889d043e) (w 0xc24182830b10fe 0xf1a10fc4f71652 0x87c534483b88b2 0x3a0606e8b92843f)) (q (w 0x22c2741c5371609 0x1d9441b8b29182e 0xc2c42e812505fa 0x6fc634821f1132) (w 0x19a448d4e858382 0x38044524e878d0e 0x1fc441b817b0d7e 0x38062b687610eca)))) (q (q (q (w 0x3a26346856d0d7d 0x3a2e346856d1641 0x87c44c81c1037e 0x2ca44588e85113a) (w 0x14dc4e7421f915a 0x273e24a859a9133 0x3212594c4cd18ad 0xeba1a1c3010686)) (q (w 0x42e485c70c16 0x1c243c181c3037a 0x40e082db01de 0x87c44181bd000a) (w 0x2284542813d1322 0x225408188911c42 0x17b423e83f68003 0x227470083c8800b))) (q (q (w 0x44c2a9803305fa 0xca4277816313ae 0xff40e081bf09e2 0x3be44388ad035a) (w 0x221c07783111159 0x2254081800104fe 0x220c3b384bb150a 0x60e081c3043e)) (q (w 0x3be10f827f1105 0x13c4710839f1ce9 0x361213fc1c3037a 0x19e45a7887f061e) (w 0x9fc448817b114a 0x1d843f88737115a 0x7040df812505fa 0x3bc44382db01ba))))) (q (q (q (q (w 0x1d9c25d800110ba 0x220c0e181bd0382 0x26445428895043e 0x3be0cd8a628003) (w 0x32da000c68d0001 0x2c440df80010eba 0x5ee1978aa08003 0x14b45c68c2f1141)) (q (w 0x283c16b832f0d72 0x70465c875d150a 0x9fe10f8883037a 0x1a2c3b3875d1675) (w 0x220c0e181c1037e 0x12f413f81c3843e 0x104a13fc0011162 0x31ec1cf83cf090e))) (q (q (w 0x227426e8a6d0ada 0xcbc35c85590a5a 0x283c50d883705ae 0x1d743b18765150a) (w 0x6fc13f88911676 0x220c0e181bd0382 0x445884bd043e 0x9fe5b6874e8387)) (q (w 0x70e4568e490385 0xcbc194c55f0d71 0xbe43ae8a8505ae 0x6f40e081bf0cc6) (w 0x70c44a821f1106 0x634080011162 0x20dec66d09e5 0x39343f740019c92)))) (q (q (q (w 0x445641bf8aa2 0x70623b85b48003 0x15020e1c6930ecd 0x121c2cc421f8886) (w 0x374c57385b48e13 0x1e0e3b28b3a8ecf 0x6724800118fd 0x27ea42ec3391781)) (q (w 0x4c42d0487f8db2 0x194c23c86368b43 0x445648838c96 0x221e01e83c68003) (w 0x224630c84ab0ca5 0x16ca44ac5551879 0x1fba44ec1b9096e 0xd6454448a18992))) (q (q (w 0x22b6197838a914b 0x22c60d984b30115 0x38aa275c45709d5 0x1b4c4524a638992) (w 0x2b9e33c8dbe914b 0x379a5a7c4511cd5 0x1b2c4f64b6d8cf2 0x2f062fc8cfc93db)) (q (w 0x205261ec30b1d0d 0x6459448158a92 0x315e29d8d069653 0x36da564c1991591) (w 0x6742e04c7b8026 0x245608489148b83 0x1b12220c4430881 0x6645bd46c58342)))))) (q (q (q (q (q (w 0x2c960d18b2496f7 0x389a597c25f165d 0x19942f94c7f8da2 0x133461445ef8bde) (w 0x30a62218d3c8be7 0x321620c803b1231 0x32de46680871245 0x32e629785350851)) (q (w 0x2baa67ec5b9167d 0x6c6ba4aeb8ab2 0x43c4e38a709a0f 0x7fc3c14d3d8abe) (w 0x342c52882209aeb 0x3143774a5183fe 0x172417e80271a12 0x2a144c889a105b6))) (q (q (w 0xc16087330e62 0x40ff81d50b72 0x1a3c260879c9a13 0x112c67a86ef075e) (w 0x171c482802307fe 0x11c6ba87e90b92 0x1fd468482230442 0xc3a186ed0f0a)) (q (w 0x16e40ff85e51ad2 0x17ec0ea82c114a2 0x1e723c2c00118f2 0x1e72262c697098a) (w 0x1e0434883af18e2 0x4225879f19ca 0x1b8425f8c0c875f 0xebc34b84c50f3a)))) (q (q (q (w 0xffc22582630f0a 0x35d43f485c90b8e 0x31e42fd8d690006 0x179411180470442) (w 0xebe00085b903fe 0x1372262c1db05b5 0x41d846979662 0x186c15a86528763)) (q (w 0x219409289f28f03 0x24163178ae68f3b 0x7fc2a688f91962 0x19bc33982fd14e2) (w 0x2cc663e86cb057e 0x303634c854d14e1 0x29c463ec663178d 0x15b43ce4d0b8d96))) (q (q (w 0x35a636586888f3b 0x14b46b4830b0f39 0x156447a855f11e2 0x19ac2e9479d9a16) (w 0x36de3098d85985e 0x374175879d0056 0x219418488b706be 0x156447a8d690616)) (q (w 0x23ca3cec6cb1a16 0x1a026dfc6cb18ce 0x1b2c6178de78cc6 0xc46b34e0186be) (w 0x31f435b861b03e6 0x2e3426e88ef073e 0x2cc41798e0111ee 0x1f1c3df8765141e))))) (q (q (q (q (w 0x15b425e81251316 0xd7c47e879d1b7e 0xc2c4328309116e 0x157c478852d1ad2) (w 0x3034685855911ea 0x116435e479d8d96 0x26844cd8b4c8f7f 0x2d363128b989663)) (q (w 0x17225ccc457110d 0x262a409c2db1026 0xbe24dec145137a 0x2ce42f14d0b863a) (w 0x16e41ea85e09673 0x34c64b48d308bc3 0xd7630d835d0d79 0x12c42a981b50b69))) (q (q (w 0x44410e4d678dba 0x10a429984dc843b 0xec600086f10762 0x283c29d84d909b9) (w 0x97c0f044d99356 0x36be0828dae83c3 0x380609880f502b9 0x1dfe084877f1235)) (q (w 0xc0c08481e719f1 0x33e624a8b049237 0x2b02713c57d157d 0x275c27883c90132) (w 0x42470f82ef0cea 0x246e48d83510606 0x17242e282670c21 0xb0442e4e2b8cb6)))) (q (q (q (w 0x7060e085ae90bb 0xdc2688c1a31a21 0x17ca235c2c108d6 0x1412476c0fd11da) (w 0x3022724c05500b2 0x296a735c67d07d2 0x39d600085770af6 0x47c742c1990291)) (q (w 0x166422185949d0f 0x30460008c109d1b 0x1b820fdc00103f5 0x437246e18002) (w 0x31c60008c708dcb 0x1ee2378c0010de1 0x437747b98002 0x1d0e00087428ddf))) (q (q (w 0x2ea23a2c0010e89 0x43764ba98002 0x92e000824a8ddb 0x296a687c0011a1d) (w 0x46a54a5b8002 0x33b60008cec9a97 0x346a3b4c0010ed1 0x40044d1b8002)) (q (w 0x2c8e0008b228013 0x32025cbc001172d 0x41624c818002 0xb8e00082e2858b) (w 0x194a000c0011bf9 0x1b2c4a44dfd890e 0x3cc07f89229d1f 0x3a4e1dd84189d23)))))))) (q (q (q (q (q (q (q (w 0x15d455581a115a5 0x1bbc39782089d2b 0x87c39f87ca8e5f 0x63c02481909d2f) (w 0x87c071800102ce 0x10a437c871d0f92 0x16542cc8e8d08d2 0x286c3b8871f0bf6)) (q (w 0x1bbc3a140498ef2 0xdcc0018048843f 0x2a9c36186951d2a 0x15d436381a11312) (w 0x11a60748ad28093 0x3a564a681d51181 0x6840248d57106d 0xd40b7818a8093))) (q (q (w 0x19320b7c00d0072 0x1c0a6abc27304d6 0x1caa03ec07d0dc2 0x345a381c1df0dde) (w 0x1bbc3dc87430e32 0x26f609289bc8e33 0x6c0088017101d 0x1bc42144d1792be)) (q (w 0x15842a68e029d33 0x8a61148c0e9d37 0x2cea607c1b10711 0x32961028629194a) (w 0xb6a3dfc4570f7d 0x6ec2da4e9d83aa 0x2cde0e38b369d3f 0x3a860998e4902b5)))) (q (q (q (w 0x14f637c87c90a79 0x1f265bc83f90a09 0xb5c16c80250e05 0x83c1fa85f08e07) (w 0x9f43164ea38cfa 0x3a9e1d08e989d4b 0x13d2754c5371611 0x13ea755c3bb020e)) (q (w 0x2cfa756c57d023e 0x156435e4eaf8cba 0x174444385d29d63 0x3ace30286010862) (w 0x1ada75ac2bb10ad 0x89a75bc6010c0e 0x18c2f54eb983aa 0x18143018ebb8bda))) (q (q (w 0x58406681629d7b 0x4a40978e989d7f 0x3b0e0ff8bd89d83 0x1b044c485791821) (w 0x33fc18286889d8b 0x94c36c85d10ba6 0x522763c6050c02 0x3b1c4bb4ec9832e)) (q (w 0x3b2e07481469d8f 0x25a2766c717028d 0x132420a4ec79d8e 0x28d220ac67b1c1e) (w 0xbc2767c7311342 0x7fc17f4ed18202 0x9a419a87429da7 0xb5c2e38d0914a2))))) (q (q (q (q (w 0x1cc45428991154a 0x25ec0ea82210e66 0x3adc47281ff0582 0xa5c1c1837d060a) (w 0x232c76385b90bee 0x354476788ca8707 0x232c763829703aa 0x1b9e37385c694a3)) (q (w 0x10dc21d89331a9d 0xe0e4bb83830862 0x1d41128cbd0e61 0x25da499c1ff024a) (w 0x277c3bf4cbd9afa 0x7fc76782208eff 0x24cc75a4d0983aa 0x294447283031c06))) (q (q (w 0xa5c4658383197a 0xe0e21d84370862 0xb72218c9d30d81 0xadc1c140298052) (w 0x1b6c4c386888707 0x17b475e8ae712be 0x25bc33c86050c06 0x1d943b543838706)) (q (w 0x10ee4c0897a886f 0x17421c1c38312ed 0x94c499c5d319fe 0x2d22528c6050c02) (w 0x12dc3244cbd80be 0x180c573895f0dae 0xaf44bb86050c02 0x33fe1c1825904a6)))) (q (q (q (w 0x15b40d38125137d 0x15b45b984fe937f 0x3fc07983989aa3 0x323275ac1ab02b6) (w 0x2b9c4bb4c8d8252 0x3ade4af86050c06 0x19e42f6822d17fd 0x33fc302860312ee)) (q (w 0x132448b422d9d6e 0x15442648df697ff 0xcbc19c843a99ff 0x171a21dc6010c0e) (w 0x1d12132c26504d2 0x25fa75bc331066e 0x25fe4cd89d3131e 0x257a510ca2106e1))) (q (q (w 0x254c4df8ebd8dae 0x3b1e34486870cf6 0x3b561c188fd052e 0x2a14640c4c51901) (w 0xcdc08b82051342 0x29243b887730662 0x17dc1ba8469134e 0x8b44b78297123a)) (q (w 0x3a4160838311fa 0x68c15c88569493 0x174c47289691492 0x180476a82310612) (w 0x215e1c188fd0c0a 0x239421d811d08d5 0x29261c188fd052e 0x251452483091d8d)))))) (q (q (q (q (q (w 0x25dc47e829710ae 0x60417748578706 0x4244f7823302c6 0x1a1c3348667187a) (w 0x15ec17142338626 0x24742fb868d1312 0x1b2c4bd42e38582 0x274c54289ab05c6)) (q (w 0x1dc43b98129025e 0x239421d837108d6 0xa5c53489530466 0xc4c344838311fa) (w 0x4be0008bc08253 0x254c3658b1112f5 0x4a44a286870cf6 0x215c43c83130d12))) (q (q (w 0x26fc015412992ee 0xc5434086d712be 0xe0c47e829710f2 0x25420d42339196) (w 0xf5443c893505c7 0x254c53689bf079e 0x1b5c323867b12be 0x23f414b86890d0e)) (q (w 0x10ee116896f0706 0x121c25b8baf12bd 0x19ec33f89530c92 0xc2c43c823308d7) (w 0x25a468488e50876 0xaf414b86010c06 0x25bc0ff825904a6 0x232c1c188fd045a)))) (q (q (q (w 0x1804301846a8467 0x3acc1f58ce888d7 0x254c26884c90736 0x19dc36b895f137e) (w 0xc2c43c846b0d02 0x294421d803d05c2 0x7fc11985d10ba6 0x181430088ab0c0e)) (q (w 0x8b44b788fd052e 0xe0c12982bd1196 0x354a094c12904b2 0x1e3a116c1a700f6) (w 0x4a44bb42338de2 0xccc19d8a5a8253 0x9661d28cfc84a7 0xaf634785330d4d))) (q (q (w 0xbb21c1c1ff05f1 0x36840ad443b8cd2 0x18c0ba446b8a12 0x181430085d282eb) (w 0x180c094864a8bef 0x1a3e36c86078c02 0x181a28fc6670a3d 0x223c36348578d96)) (q (w 0x15b40928b731386 0x20d42968aee9157 0x424333898909de 0x1934243897b0d0e) (w 0x1804301812910ae 0x247653489530ada 0x251429b8a770b21 0x1934243897b123a))))) (q (q (q (q (w 0x1804301812910ae 0x4a653489530ada 0x25ec300c3390091 0x239434788fd10ae) (w 0x7fc42e41298252 0xc2c46588e5123b 0x2b9c4b781290626 0x1a3c47e86050c06)) (q (w 0x181c75e885712f6 0x270c2ef8b208253 0x22ac2b68b731aa2 0x254c75e8935824a) (w 0x1a1c33c867b12de 0x215c4bd86070d1a 0xaa4a2c12910f2 0x21e418488cb126a))) (q (q (w 0x25ec34689450252 0x180c573896f10ae 0x180447249538c0a 0x23f44bd85bf12a6) (w 0x232a4a9c68f10ae 0x4a443c83091a8a 0x25bc42b897b128a 0x180e302860315ce)) (q (w 0x239419c82c115a1 0x25a42fb81cd0c06 0x1a3c47e81a712a6 0x4a443c885712f6) (w 0x2aba094c6071d7a 0x2ee420245f781d2 0x40c27846038b8a 0x181e081815c8c0b)))) (q (q (q (w 0x223a0b7c16f03e5 0x26244e0868f9386 0x2e445c64857824a 0x75416b48798d4e) (w 0x232e02e83f8911f 0x13d2472c3a509c1 0x34b42e248fd8aa6 0xb0c16b49458b92)) (q (w 0x15c431386be92a7 0x3a41d28aae92bf 0xe942998cee92d3 0x1fd637687f492df) (w 0x89a4bdc6ef1a95 0x12624dfc1d1053a 0xeb42e447a78f4e 0x1b943a541d783ae))) (q (q (w 0x1b96151807100d6 0x1ee23a5c4b30b59 0x1bc24e1cba903fa 0x1aa208cc1190246) (w 0xfda091c691066a 0x69c57a469180c2 0x1cfc3e5853e9493 0x1cfe29a859a8a7f)) (q (w 0x826104824b0e59 0x25da125c10d103d 0x19542f141298252 0x15bc0968e048bc7) (w 0x1f2e29c8b468e5b 0xdc459d821b05ad 0x207e3bd87650dfe 0x25de2e0848d14b5))))))) (q (q (q (q (q (q (w 0x2832303c1ad0c0d 0x29465c68a0d874a 0x1ee2536c1a90cc1 0x1b445584aef81d6) (w 0x2d1e30686a89563 0x2baa5c8c069028d 0x7841124aeb8da2 0xffc5964baf8446)) (q (w 0x13f40a3846d0046 0x1384224898b1bba 0x2d1a1ffc4bd09be 0x12c4209446d8676) (w 0x2cb6163874289fb 0x31ba5a3c0851001 0x2ee6181810106a2 0x17ba637c6130ca5))) (q (q (w 0xbdc4044abd957a 0x20260d68bb885ef 0x34ba1c2c1ad0709 0x1a4c3cf4bb98042) (w 0x34b60d78a5299d3 0x34be29d85330f3d 0x254a6d0c6130bb1 0xc0c17a4953866a)) (q (w 0x34b62ac8d2c9bbb 0xdc201ac03504e1 0x1941124271866e 0x3ace33585d09c0b) (w 0x97275ec61f03e1 0x4a455c425d8252 0xd8609483609573 0x2dba5dac1291769)))) (q (q (q (w 0x4a45414b6f8252 0xd1e09483469507 0x9b2008c1290021 0x4a400b426d8252) (w 0x6e094801a802f 0x361a6bbc1291aed 0x4a41594d878252 0x340e0948d028567)) (q (w 0x1b8a551c1291545 0x4a415346e38252 0x21160948844854f 0x341a6fdc1291bf5) (w 0x4a41144d078252 0x4a60948b368453 0x200259bc0111021 0x5c4054ec78036))) (q (q (w 0x2cda76ac0110036 0x3b5e00d8b37802e 0x185e0f286170ba5 0x3b66008801b0f55) (w 0x3b1a357c3390d5d 0xdc2763c011002e 0x1c0e16b870304be 0x3b6e19883370e85)) (q (w 0x3b7643880e911b9 0x3b7e0e481c505e1 0x972770c5b90b91 0x8ec771c2a90562) (w 0xcdc0ec82d69dcb 0x3b6600b8ed89dcf 0x3a3408c84650851 0x4fc07385990ad2))))) (q (q (q (q (w 0x90208cc3910ada 0xa9e0f48343054e 0x1bc21a1c3a71d4d 0xdc2753c0e101ce) (w 0x184c7594ee999b2 0x210a775cd9b1d67 0x127431b4eed833e 0x1600285f09ddf)) (q (w 0x286c4c5811909f1 0x30aa08cc4bd16a2 0x7945eb4c2b8d9a 0x3bc631885ec97af) (w 0x273a779c5471059 0x28246ef49cf8352 0x15bc0d08da69413 0xaa4105823e9deb))) (q (q (w 0x3bd60968ef4847f 0x1b4477bc4b70b69 0x15b45b9898a9df3 0xffa77ec1251df7) (w 0x1d8c507871516a2 0x1b446cd43ff8eba 0x309e1af8c269dff 0x2002780c63115cd)) (q (w 0xbd2781c08d0106 0x17b2782c101176a 0x2e32783c6c10c4a 0xd7c5254a119422) (w 0x3a9c2144f098202 0x3c363ae82fa9e17 0x20ea766cecd0f8d 0xee2ea85d30076)))) (q (q (q (w 0x20ee332866905e2 0x972787cd8d1895 0xbbc17a82cb03c6 0x14dc5e94f11976a) (w 0x151c2ab801a9e27 0x2a2e54584dc9e2b 0x52278bc2810d81 0x20d44f04c419882)) (q (w 0x13e43e18b510fe2 0x1f0e1ed857b0c4e 0x27860f4883b152d 0x3bca78cca931719) (w 0xed42ec4ef38aae 0xc244f04f1b8c2a 0x2a2e1d28a8a93c3 0x2cde2a38f15166d))) (q (q (w 0x3bc278ec165031d 0x1f02094c25d0252 0x51a1e8c57b07a2 0x282c3b547c180d6) (w 0x11d41fd4f1f932e 0x17ba790c419083a 0x129c4164f238c4a 0x1dec37f87029e4b)) (q (w 0xb5c2e186ae9e4f 0xce454289ab1bfe 0x312a2e1c2c10a6e 0xa1410b46af9826) (w 0x14ec2998a5a9897 0x1fd63fa860e9e53 0x137c50787d501dd 0x3be07484bd0a6e)))))) (q (q (q (q (q (w 0x194a795c4ab0b69 0x358c1b94f2d8952 0x3cbe1898c689ac7 0x269a798c1990289) (w 0x18246fe4f338332 0x7140e382389bfb 0x3cde0ca838a9e6b 0x2162791c3cf1e45)) (q (w 0x38ec423408b8116 0x70e0e1882e908f 0x38ee2a285551059 0x63279cc5590b61) (w 0x3b8c0784f3b865e 0x1a79ec34d06c2 0x184c79e8d6f1dc6 0x390c44883cc800f))) (q (q (w 0x259c2098235046e 0x3cc279ec4b118b2 0x7147214f31823e 0x3d0655283ae9e7f) (w 0xb6c409874f075a 0xb040ea85b91d9e 0x3d1676782249e87 0x380a136c28704d9)) (q (w 0x28d2143c25d0c6a 0x28442c846358eba 0x311e24a8c469423 0x1fa43ef873b1e81) (w 0xb042dc81d50b8e 0x2e7e0d28b9e9e83 0x2a3273bc1a51ced 0x3b344c54f478cba)))) (q (q (q (w 0xd0e1c783429d9b 0x2b9a1c7c57d108d 0x5ec40b48478c4a 0x9cc0b7417b85ba) (w 0x5be58386bd0d36 0x105a40bc62f0bdd 0x31a446e4b07879a 0x3d2e3ce88d09e93)) (q (w 0xe3e160812d071d 0x3af62e88ebd0ba9 0x17527a6c0851245 0x17c27a7c3bd03de) (w 0x1274329405f80be 0x1a6415983b51a0e 0x35bc33585d30ba2 0x2a7a683c613185e))) (q (q (w 0x399a54fc8930132 0xeba7a8c3bd03d6 0x264439b87f103ae 0x7542dc875d0ec2) (w 0x47c5e94f538582 0x31be2588c6e823f 0x6c00880170f99 0x192c31883469eab)) (q (w 0x3d666b782b29eaf 0x194a40bc3e5102d 0x19ac4824f5b8572 0x972482c6b71d36) (w 0x23c7a64f5d8c36 0x3d7e19780489e9b 0x192a6d8c62f1b61 0x3d4c51a4f61850a))))) (q (q (q (q (w 0x282e5058a349ec7 0x2aaa7b0c2911ec1 0x2b2c1b98f659482 0x3bee0968efa9ecf) (w 0x39162be8e4518d5 0x198c3328d83185d 0x174a6c1c6cb0c26 0x1aea7b4c93304d6)) (q (w 0x3c8a7b5c6990a9a 0xf546284f2383ee 0x3dbe0fb85ee9edb 0x17442e987bf110d) (w 0x184c3658c2f0cd6 0x1d40d18d34910f 0x3dc63778eda9a6b 0x381227dcb5309f5))) (q (q (w 0xf1c75e4b538e76 0x3dce708870c9c0b 0x2f420e7c1cf05ad 0x3d945694bd181fe) (w 0x36429384d49ecb 0x2a1455582d881b3 0xdc43b8877313a6 0x149e03f892289ab)) (q (w 0x224268cc67d1a31 0x1b4469648918da2 0x3cfe0e58f3e9a5b 0x31ba7bac6d71bb5) (w 0xe4c6384c6f8da2 0x2c8e1318b2298e3 0x3c42153c301054d 0x4747994edf9dbe)))) (q (q (q (w 0x31fe6378c7e9e23 0x3cf21d7c1d5075d 0x31c41d84f338da2 0x3cf61af8a5e8763) (w 0x30ba738c07b1ce1 0x3dd27bbc6131602 0x316a7bcc1950ac6 0xc2c3444c5b832a)) (q (w 0x1af434d8f5c9ef7 0x3df61b08f5d8d72 0x3dfe0d180770295 0xeba7adc4b71eb5) (w 0x1aea7c0caa50e6e 0x11f43484f838cd6 0x3e160cc887a8d23 0x427c3c0850835))) (q (q (w 0x1c327c4c4a70936 0x3a440ae47018e02 0x3d967b283729f17 0x28ca7c6c63304b9) (w 0x28260928a090cba 0x56a7c7cce30ed1 0x30340b74f918112 0x4b427d8c6a82df)) (q (w 0x5bc53844fb8afa 0x5be368835f0ab2 0x101e314840717a9 0x32ee2b68cbb0231) (w 0x3e4e207844f078d 0x35b62dd8d6d1b81 0x9727b8c0eb1ee1 0x1ae264bc35f192e))))))))) (q (q (q (q (q (q (q (q (w 0x2f1c4574f958cd6 0x2c8e1988b229f2f 0x754542899102f5 0x3e66366868082f7) (w 0x9cc35980391b8d 0x2bec34085d11d7a 0xa6452d46b38772 0x384e2af8e129b8f)) (q (w 0x3c00a855f0fa1 0x9b41c54ebd8032 0x1f1427c426d870e 0x15242ad882c89f3) (w 0x1a64656882c8f8b 0x7ac5ee4cad8cda 0x113c1e441eb8b76 0x2cc47918a2e9f37))) (q (q (w 0x3ec4084995932a 0x266c4e98994945f 0x321a4cac56d024a 0x30647014b318eca) (w 0x3e7618a8c249e47 0x3c1a7cfc2bb0ca1 0x3e86331866b0d16 0x89a5d9c1b31765)) (q (w 0x6c1cb4fa38542 0xefc7d2c43d002e 0x6d41364fa7878a 0x1d8c5a88e2684db) (w 0x4944e58765106e 0x1d947144e2791ce 0x15b4092876b1382 0xd6436a826c9c53)))) (q (q (q (w 0x157c4e386b884db 0x10f41cc4fa986b2 0xeec1d984cd0996 0x107427783e507da) (w 0x71c1cd4fab8836 0x19c426685f11866 0x13bc27a80330822 0x9b27d5c6791f56)) (q (w 0x38bc4e5426d8ab2 0x3eb658f8abe9c5f 0x389a7d7c1a31c8d 0x3ec643d8e27977a) (w 0x3ec27d9c65f05ad 0x7e459d4fb1977a 0x113c23c80169f6b 0xe6c1cb89169f6f))) (q (q (w 0x5c008801b087a 0x16d40e088150956 0x2056368855114a6 0x3744db4fb9835e) (w 0x20124dbc17b1032 0xf2448b48058e8a 0x3ef61898c249f77 0x22542ac81c116c9)) (q (w 0x28844474fbf865e 0x3efe0d78fbe9443 0x1e127e0c2c1111d 0x19a43bf4fc3954a) (w 0xc2c468477f8cce 0x11dc3274fc58622 0xc3404c8ac29f8f 0x4b45b889cc9587))))) (q (q (q (q (w 0x2e7e0928b9e96e3 0x1cb64d0899b0e59 0x3f2642c8077126d 0x946126825106d1) (w 0x31e16480c716f5 0x13b27e5c74f1d39 0x3f3635a8df70f0e 0x1cec37f8bb91d39)) (q (w 0x7547a08dd90fd2 0xca26ecc1ff0582 0x3d06331832986b2 0x223a7e7c27919d9) (w 0x35c61608dd91ae2 0x35a27e8cd830d01 0x10dc3e34fd38626 0x10de1ea812509fe))) (q (q (w 0x3f3633186671f99 0x366c77586991f4d 0xbf432d8dec9dd7 0x2826504865f1466) (w 0x2d8a519c1bb1029 0x19b430484f3073e 0x19747398d9889e7 0x15444db888f0cda)) (q (w 0x1ae24dbc1d51322 0x26dc1978dd109e6 0x26442a8817b01ba 0x17845a68b8889e7) (w 0x2d3633684ec936f 0x2162279ca8509e5 0x20540dc819517ee 0x24dc03d8e869713)))) (q (q (q (w 0x31560ff8c5497ef 0x4b417f81f7151d 0x18cc4d085ab08f6 0x2e2441687710942) (w 0x19c4265832f0c32 0x27bc0df89c90cce 0x22bc64b88cd0212 0x3d720dfc55106ba)) (q (w 0x127420d4633868e 0x3b8c078825c9393 0x184c335869b17ae 0x2a3e2be8b7081e3) (w 0x2dc62a88df71f75 0x87a5c4c0f11dd5 0x4945044bd7858e 0x37b60ff83d51413))) (q (q (w 0x24da24dc49b0b55 0x8ac3b54e739bda 0x37843358b008457 0x184c6cd89ed14b2) (w 0x18643368b7093db 0x15441ac8dd10d72 0x39ec7dc83149603 0x3f343404b7186d6)) (q (w 0xe6a775c5511d0f 0x3dcc7984f5d887a 0x3dce06e81469e63 0x35c21aec35d192d) (w 0xa641ba4c979416 0x3e8e03c8fa29ae3 0x2afa100c3530401 0x1a3e09689c10d1e)))))) (q (q (q (q (q (w 0x19ac1ab83531265 0xd5e3098d9b14b2 0x972499c079162d 0x34f47d849c1855a) (w 0x2c5e2b6868e957f 0x22125a6cb4d0d71 0x15f43474bbb9776 0x3eee0378ada8d1f)) (q (w 0x224a7eac10309e9 0x1ee2561c1c71586 0x3b6c1b94fd7808a 0x105e1dc84169fb3) (w 0x17427d8cfb110e9 0x16b27edc453089e 0x1642094fdd8372 0x11146724fdf883a))) (q (q (w 0x427f0cd15080a 0x1d2a7f1c49d0952 0x2e2477f474b8366 0x2e263688f3f0aa2) (w 0xd7277fcc3302b5 0xbca7f2c25b04ae 0x1b4c47f4fe78b9e 0x147c3404fe98d96)) (q (w 0x23347b689708a3f 0x235a7f5c961126e 0x24c449788bd192e 0x147e28f8fea925f) (w 0x147c64bc6cb1fd5 0x130c0e18aa68a3f 0x31546c68b3a8387 0x37b445a44c383fe)))) (q (q (q (w 0x3156470886311ae 0x231c4308ad9086d 0x38a443a443789ee 0x21c221bc4371eda) (w 0x10dc4ad88c31bda 0x24bc3458934886f 0x10dc498892d10d6 0x147c62a8c970a3e)) (q (w 0xa8c3768748886f 0xa8403c8e328547 0x25ac42c81d509e6 0x3bac43d451f8da2) (w 0x1bb621b86d11f72 0x1d263688eeb1199 0x1e4c3f682ab136d 0x25ac47f84f30c66))) (q (q (w 0x1b441ea8551115e 0x1fb63688eea8c67 0x18cc279870f17ed 0x1b443a487ed12d6) (w 0x23e2279c6ed086e 0x25c43668b0116e2 0x24da279c43709e6 0x13ce21b84f30fda)) (q (w 0x1b345808b7111a1 0x10de21b84f311ce 0x10da279c1251aa1 0x314446644379a7a) (w 0x10dc1ea86cb12c2 0x1bb636584368c67 0x36a2319c63312e2 0x15b4092893516e6))))) (q (q (q (q (w 0x18cc37689368e93 0x18cc36884368c67 0x18ce58b8960886f 0x1bb63658b5f086d) (w 0x147c47346338c66 0x205447f81b9037e 0x24dc55f88cd1466 0x1b4431986ed086e)) (q (w 0xe8c7f041bf8c66 0x263c36387c31822 0x1f7c3c883d519c6 0xea4760443792fe) (w 0x17843138fe10746 0x3b9c21b88310272 0x25fc3a787910fbe 0xb042b68e2f0386))) (q (q (w 0x16c20e1c5b907aa 0x197c54643a38366 0xea60ea83a51026 0x317221bc4c90a05) (w 0x1b746f4451f8c5e 0x20a43bd8e588b63 0x18ce6ad83390bc3 0x137a376c9d51ab5)) (q (w 0x3a40a247c39606 0x24d60fc89c2925f 0x2b924dbc6d712c5 0x274c41489890b1a) (w 0x24e24e1c74f0dfe 0x258c4a4896d1036 0x112e225860e951b 0x23ca357c2050d5d)))) (q (q (q (w 0x2d2c2f54abf9622 0x39445564ad98bda 0x2ab62a286990b5e 0x16bc0b98d950a55) (w 0x1a6455689550d72 0x14aa0b9c9db0a8a 0x1a6426587ef02e2 0x263c28041718a8a)) (q (w 0x1c843918b0f106a 0x15f409683d5031e 0x19e4295894102ca 0x24a44a386810cce) (w 0x1a6455681711276 0x5cc2a285af032a 0x5c62a285ab0962 0x5ce0e481cb0ced))) (q (q (w 0x63e0cc81971085 0x14ae46c89db11b5 0x140a390c9db0fa1 0x160c24d4aad87c6) (w 0x2c061d28d148937 0x2c02327c47d0c9d 0x160c5564b039322 0x2c5e2c18d92955b)) (q (w 0x13f25a5c0751d91 0x6c00883971a06 0x6d460c4b71802e 0x126a5fbc6d516e7) (w 0x276c5b24c198ab2 0x19c42fa4c519a9e 0x140a2fac67d0a06 0x5c1fc4c558ce2))))))) (q (q (q (q (q (q (w 0xd6444a4c9788ea 0x16040e08e41105a 0x156436a81bb0b5e 0x364e09587b89aa3) (w 0x36226d4c58102e1 0x3544219882d0cf6 0x362636a8da91a06 0x362460ccc19002d)) (q (w 0x142a6c4c6d51b52 0x37a600a843d026a 0x37a46c48c190735 0x306636a8da91aa2) (w 0x30625e4c6631791 0x6c00886d516e6 0x4d25b9c6d51b52 0x14842c24c198016))) (q (q (w 0x5126c4c5050a12 0x31aa6f4c1490042 0x1040228ac914ea 0x37a40a48ea90012) (w 0x3cc438687d3018e 0x29d6092856f0e5a 0x1f4c0a480b50b31 0x38be0928e110e1a)) (q (w 0xbfc6f48fd70291 0x1f743b28717191e 0x38bc2b584290f96 0xccc14d8ba90e8a) (w 0x15941b983750676 0x11474c429b824a 0x15ac6f481490f96 0x92450d8c8f05fe)))) (q (q (q (w 0x1dd43bc89a11c22 0x4942b2829b0ee2 0x34146698ba8808b 0x52c0218d0e8537) (w 0x31722b2cd59028a 0x3f14473456b8cf2 0x73e19e81ce8f97 0x31760f78c3b17b9)) (q (w 0x140a682c5310851 0x2d7a717c6690cea 0x34e43e84e338dae 0x289a69cc52d0a6e) (w 0x8aa513c6250ac6 0xac460422b8582 0xea432d88e49ca3 0x71c0e585f09d33))) (q (q (w 0x226c33e83e91d53 0x223c4e18ad09d83 0x223e16081d50672 0x3dd24e1c2b71e69) (w 0x7247684ec9832a 0x38b444f4ed1838a 0x2fe440883390092 0x3c00c87db0cf6)) (q (w 0x943974ee7802a 0x86c13c804d018a 0xdc44e58b2b05b2 0x20dc3bd87650dfe) (w 0x2234160885d14de 0x29be44f83390d1a 0x754505ca0b1655 0x3b461858ed09657))))) (q (q (q (q (w 0x3b9c775ce0b1165 0x25fc19c8e569dcf 0x227c14b856d0386 0x22041898f2f1e6a) (w 0x70e454888d0986 0x227c3d5888f1165 0x1a246348a9f0d96 0x223e00a800f0032)) (q (w 0xa7419887f10f09 0x28d46848a0b0ec2 0x223c18987ab03aa 0x5400780190386) (w 0x2044773889b0fb6 0x6400780151da2 0x22cc7198a6e8387 0x22bc33c85ed1f2e))) (q (q (w 0x70c45381c70396 0x22bc76888110fb6 0x70e00c800f002a 0x19e42f6863916bd) (w 0x72c0e285d3038e 0x28d410387028f0b 0x1d9437f8b3b191a 0xb0435488290ef6)) (q (w 0xce43c2880b0d1a 0x174c30486131166 0x72c0e281c31146 0x3b9c44d87db111a) (w 0x544578ed11022 0x70e42f8019001e 0x12381c6131b81 0x160e581c7002a)))) (q (q (q (w 0x174a3c2c55309d9 0x175a446c1cb038a 0x175e0e581c50c26 0x2bba447c5571ca9) (w 0x71457d48a381c6 0xc446be48a98396 0x33c36c81c292ff 0x33e49181c310be)) (q (w 0x282e00a8019001e 0x1052537c47507f1 0x2a7e34f84350a46 0x2bbe44283531775) (w 0xd560e581c506a9 0x2eee0e281c91bc5 0x3a622fec5fd1109 0xc0c5774c8d81d2))) (q (q (w 0x1d244054de3910a 0x1d3c7c087549cab 0x1a345ba4e578582 0x27ee36d89fa9d33) (w 0x32324e8c9d11bbd 0x16d23acc1d50eb2 0x2212646c7bf02fa 0xce42fe4bbb9776)) (q (w 0x17f60e281c9065e 0x16ba768cf110fb5 0x2862773c5810a86 0x154c6684f318cfa) (w 0x2a8655085c49e6b 0x35a7c0c67b0a05 0x2f5a7cbc2c10672 0x37a464782fb00d6)))))) (q (q (q (q (q (w 0x2c761248b1d0292 0x2f5e07080e70ddd 0x27d2765c07b1d95 0x2f844724fb98cf2) (w 0x37c25f0c4bd1ce2 0x16046f84e718b06 0x31860ce8c609faf 0x2a2e32b86551515)) (q (w 0x274625e89d1132d 0x1ac633786b105dd 0x283c4c88a0d09b9 0x123c29c859a941b) (w 0x3fae1f7851e9fc3 0x93413582731105 0x3fb652586869107 0x1b9e0ff85b90dcd))) (q (q (w 0x17427f7c3b910d1 0x3fbc7104ff18c2a 0x81c38081489fdf 0xe42784ff380d6) (w 0x3e9a7fac4c9007a 0x2de4284851908f6 0x140a7fbc67d0992 0x3fe633e85eb0902)) (q (w 0x27d2690c07b1a41 0x152c008405f80be 0xfbc6034ffb8aba 0x16e44094c078cfa) (w 0x3ffe2a78f2a9ffb 0x24d2654c4cd1951 0xc940c65001866a 0x7547fe4325830e)))) (q (q (q (w 0xcbc32d8aa09ffb 0x283c4c885f709c2 0x1ff62c087fc89c3 0x2a8625086d70b55) (w 0x400e18082b70471 0x107227ec3e909f9 0x152c27750058c86 0x1a8e32a86a2a00f)) (q (w 0xee471086710ba9 0x3f463658fd0a013 0x13ba47ec10311f9 0x233a805c4cd01fa) (w 0xf54096857d0df6 0x13bc01989108df7 0x154c47e8db902c6 0x39ec4598103035e))) (q (q (w 0x19860ce86608067 0x4247ec2991715 0x3b5a488cd0307c6 0x2e2e28c847708a2) (w 0x135c2968a7b09dd 0x12ac2508b369a07 0x305c58f8c6aa01b 0x7fc71688db201f)) (q (w 0x2d7c470875f116a 0x2974019852aa023 0x405623a8504a027 0x160c0e085ab02a2) (w 0x40447e888e8a02f 0x2927e8c6d70ebe 0x31e2052c42f0aae 0x1f8c5804c139826))))) (q (q (q (q (w 0x12ac72d50119046 0x16247a450199dae 0x2c3c4c588d89e93 0x26244188553025a) (w 0x15442954b0f8ac6 0x2c3e27b8b0f11d2 0x160c80dc5571dad 0x2c3e28c8b0f11b6)) (q (w 0x31820dcc1b91ded 0x1f2c7a4501d8542 0x3b5c2c088db203a 0x22d42da81c10956) (w 0x1b5c0dc88411e5e 0x290433047cb961e 0x16243e58a991312 0x210479788b50ac6))) (q (q (w 0x6e658786d70372 0x14ac6d485832031 0x2c3c0dc88e90d9a 0x2a666ca84ee8f97) (w 0x2c3c3e5881502aa 0x6e447486cd2026 0x6e6098881082ab 0x14ac2a887bd037d)) (q (w 0x3f4427b8c6111d2 0x21047a48fc50542 0x3cbc45a8155113a 0x1f2e70588e88a57) (w 0x1e40c18e3311c1 0x2dba40ac8b50542 0x12c42d5864908ba 0x1b04312881511ae)))) (q (q (q (w 0x1a341ba877113a6 0x1f2c35088b50542 0x3f140ce852b11b6 0x3cbc44e88411e92) (w 0x6e20aac1551fa2 0x1b5c0aa41b98266 0x17c030881082ab 0x2722030c671099a)) (q (w 0x13bc2a58ed707ca 0x54c03089d716aa 0x14ae7de86790d0e 0x18402f8e210d21) (w 0x6e42958dc90b76 0x3ef433c815511ba 0x6a424a893280c3 0x11fc23a87511082))) (q (q (w 0x29b4420452b879e 0x120c41287510ee2 0x4ec28185631716 0xeec76b88d70a56) (w 0x275c296854b006e 0x55446e8df709e2 0x347de88b50226 0x2fb446880610016)) (q (w 0x4ee33c868702a2 0xf0475584510839 0x2b9c23e8ed707ee 0x19c426484cb00be) (w 0x237434381530276 0x2c7de867902aa 0x330c384406180c2 0x7fc6598c128277)))))))) (q (q (q (q (q (q (q (w 0xf0663c87f30eca 0x1f2c295c68f11b5 0x37dc3c38e128d23 0x1b3c264855f09da) (w 0x1d9409c8b388e13 0x1f2e0d88ce08f0f 0x283c4c88e2b11c9 0x12842558ed6902b)) (q (w 0x381c59b85ae913b 0x160444e493393e2 0x406a44ec5af0b6a 0x27c4499889d0b02) (w 0x13ea44ec6db036a 0xaac31b44fb83fe 0x2e045ec49338c92 0x36606c832a9393))) (q (q (w 0x2382587c2c71269 0x1a4436c8b5f1a8a 0xc44431830f116a 0x1b645af48b591ce) (w 0x24ce4998652966f 0x1b0441b87871061 0x22d46be88e68f0f 0x2ce62b68856916b)) (q (w 0x239c45a889d11b9 0x19dc294869e913b 0x2274295432b8656 0xaac1a38f588a53) (w 0x141c2918676868f 0x19da068c0cd01a2 0x13c428e8ff701aa 0x19f426480d109de)))) (q (q (q (w 0x19f47f540d18b76 0x1a7e30a8dc28a47 0x34068489d9f4e 0x29e62ba8a78916b) (w 0x1125c0d00d11b9 0x121c51b4045834e 0x1a3429488d11702 0x10da5c0c8e70d22)) (q (w 0x18e435c44378cf6 0x37bc3368b8b8d76 0x1b4c1a34bed8ce2 0x304e6928418868f) (w 0x239a630c08f1b69 0x303a659c6a10d22 0xe845f24c0f8576 0x103402383e097cb))) (q (q (w 0x12242c84ce1880a 0x16ec7514db58ae2 0x145406484c69c0f 0x131e1fa8e0c8193) (w 0x105e04383e7082d 0x142428ac67b11cd 0x384e26483eb1c1b 0x33ec3a18de90ddd)) (q (w 0xdd46948c8f0676 0x1c343b2872506e6 0x262441288370ee2 0x234c29488d10332) (w 0xfc65988e911c6 0x158c709811310c6 0x132446b85151be2 0x14540998e0c8a2b))))) (q (q (q (q (w 0x145646b84c907d6 0x29e262fc10718bd 0x2fd44208cb3892a 0x4cc1fc847f1083) (w 0x37dc5c0852d00c2 0x23440d086910992 0x235c0aa88dd0a52 0x41c47386f70776)) (q (w 0x120c42040618372 0x18428185190b0a 0x14b45c081a111ae 0x37dc46888dd0776) (w 0x1a4433d81550dee 0x41c26488e70a52 0x241c27740618372 0x5544dc84d714f6))) (q (q (w 0x184473867b14c6 0x1c2c1e440618992 0x6e66fb84ed02ab 0x69c26485950a5a) (w 0x23742b1852911a2 0x1a345a0806110c6 0x158c63386d70d22 0x21060868a2e8907)) (q (w 0x161430484810c99 0xe7c5c085191a2a 0xa5c42084f109de 0x20bc3bd89911bca) (w 0xff428a8989106e 0x218c26485630906 0x1b5c29488d100c2 0x1a4446f88e118ce)))) (q (q (q (w 0x17245d381dc8907 0x2ea44c88b130e52 0x18a43ea87d70666 0x27fc2ca89ad04d2) (w 0x16e40d3868d135e 0x235c5aa801f0aea 0x1a4444288e31222 0x218c63386d711ba)) (q (w 0x237c29488d100c2 0x13c41cf89d7079e 0x77626484ef0a5a 0x19dc1dd80d51021) (w 0x77421a851d082a 0x19ec26484f109de 0x383c21b85bd11c2 0x383c420848314c6))) (q (q (w 0x145442040d58906 0xe620eec3fd1c6a 0x10dc7078a63019a 0x69c66686908907) (w 0x210228ec52911a2 0x330c58445bd9c1e 0x234453181130aea 0x158c22345c98a52)) (q (w 0x1a44346852d0b92 0x237429488d1034e 0x1844318c670dae 0x45403887188b93) (w 0x39640a2814b04c2 0x1c5c3928d291bca 0x210441b803f0ef6 0x158c28e85310d86)))))) (q (q (q (q (q (w 0x37dc535848301ba 0x3540ee88d70b92 0x132444288e311a6 0x23740d386910d1a) (w 0x1844318c670dae 0x55201fc52911a2 0xfd40ba83fd1802 0x13b46fb867b0a2a)) (q (w 0x319c36b88410992 0x14b428e40d5807e 0x184431856301aa 0x16f463386d711ba) (w 0xfbc2a58ed681ab 0x7dc2c941dd886e 0x3b5c23d862f0bde 0x275c27781dd0a32))) (q (q (w 0x1b5c46e803f01aa 0x218c264869118ce 0x1b747ff403f80c2 0xfe01f88e680c3) (w 0x29aa06ac1a51c8d 0x7762648df70906 0x2eb228ac4891a55 0x29228ec9911356)) (q (w 0x2960d7800d01fe 0x16f601b845b078d 0x1726467831310f9 0x8d42f884111ccd) (w 0x104633c85bb045e 0x19de2d083e91825 0x38823ebc4d10269 0x2ac33383e7043a)))) (q (q (q (w 0x196c409421d8d02 0x21062698ad69023 0x37d2431c4d315f9 0x6640a54885834e) (w 0x37940cc85e691a7 0x21b44ed886e8bcf 0x22fc4ed88c091af 0x238e7d385d091bf)) (q (w 0x241e4a389db12a9 0x3e9c47186211ccd 0x116c6e146218b76 0xe5c20c49ad88be) (w 0x12a420e49af8732 0x370c5cc870293ff 0x12dc1d14a2f8c26 0x2b5e7f08a5a8747))) (q (q (w 0xcec1b882630d51 0x2bf62c085b286e3 0x2c262a1854f1059 0x2fe237ec4bd0df9) (w 0xc146014b418cf6 0x2e660d58bd09703 0x31725d6c5591765 0x19e42f54bb38222)) (q (w 0x2fd62678fd697a3 0x341a003cf3f000d 0x3cfc0784c038da6 0x304e1f78ff881e3) (w 0xeba402c5fb1009 0x19fc7e643af8582 0xd5e36983568cff 0x28325b8c43d16e1))))) (q (q (q (q (w 0xa8469a4a0d874a 0x33ee2218e9698bb 0x11aa683cea91aed 0x4847f9446b9372) (w 0xa6e667829a9a2b 0x2c2270c0e909c1 0xa2606180bb0512 0x34ae43e80e911d1)) (q (w 0xd4192826f0319 0xb041ff82fc806b 0x34d61da869e84df 0x19342f6828515b1) (w 0x344619d8d10850b 0x35de311824d0c6d 0x121255bcab716dd 0xed45b844858942))) (q (q (w 0x2dc627e85231cd6 0x37c64a689db127d 0x305e60b8a411cb1 0x34ca706c6d71ded) (w 0x1dec29b868d06e2 0x34ce41789ab106e 0x52c0a481211d4d 0x1cfe247873e9c1f)) (q (w 0x1ac3788ea71915 0xbea645ce0f00e2 0x16ec50c431d863a 0x4146ee4a198cfa) (w 0x184c6318c2e9c1f 0x37b44964c638da6 0x399c804894b12b6 0x7bc1e281110dee)))) (q (q (q (w 0x5c1f9851e9c27 0x38ae33c85bb1fe2 0x374271ac9db1251 0x3ec72f4dd18da2) (w 0x7a47c982849c8f 0x16ec33e85eb03de 0xe1a72fcdc31b82 0x3a5e18283510db6)) (q (w 0x3a8e03780e7028d 0xb1c32c83711269 0x156477c4ed78592 0x6cc77c4ef78366) (w 0x67406e8f649df3 0x1ae43f788f9065e 0x158c34c85210652 0x15640e085af1daa))) (q (q (w 0x34f44708ef710a6 0x276c4a089710d9a 0x128476a4521929e 0x2d3c29085a302e2) (w 0x276c4a089710d9a 0x379c6154521929e 0x1b3429085b502fa 0x1b3454c89710ab2)) (q (w 0x253c4ed894112e2 0x2d3c64645218ab2 0x77453585831daa 0x36a42ac88a717fe) (w 0x3e0254cc5210d9a 0x160c24d85ab192e 0x1af433686191daa 0x15640be849b9856))))))) (q (q (q (q (q (q (w 0x323636685211b52 0x16d40e084ab1da9 0x1b346d48559191a 0x34c63d4c8d8a42) (w 0x61e2d189bb030e 0x61c72783f91f01 0x115425386b50cda 0x1b346d4855908a6)) (q (w 0x3a47b241878856 0x16ac43a81950ac6 0x1b342ac8e5b0b6a 0x23841ac88f9065e) (w 0x114e54c894106be 0x3b5422ac5831541 0x36a42ac8453030e 0x126c64685210d9a))) (q (q (w 0x14842ac86cd1b52 0x140c25383f8830f 0x198c21585ab1c9e 0x61c4b844538cda) (w 0x126e2c1890c830f 0x129e1d284e10e1d 0xc17d8ed705fd 0x1486185868489c3)) (q (w 0x1d8c5a885631f59 0x374c2408d768b47 0x3164055823716de 0x199c51c84b116be) (w 0x4942d146858d02 0x168e43e88e91c7e 0x1dc42d81b30175 0x37449c814300ca)))) (q (q (q (w 0x13bc51c845b089e 0x2ee264854f09da 0x2ec470cf111291 0x1c543918ac9014e) (w 0x3b1c3b18199023a 0x158c2c085831c7e 0x2ee2ab8ec6814f 0x24364a489db12ad)) (q (w 0x29c459855303b9 0x24042e4830911d2 0x23844678c69061e 0x24042e4830911d2) (w 0x23864678c69061e 0x24e454cc5530f79 0x1dac3b18b5117fa 0x25245af89730b46))) (q (q (w 0x255c18488e90626 0x26dc63485c911c2 0x172478888cf0b12 0xc3c480830911d2) (w 0x25ca2d1c8cf18d2 0x86437d876b9c66 0x264473746fb8b46 0x24d44df81d10e66)) (q (w 0xbec17f865d058e 0x2974019890c91c3 0x36c0b2882a8067 0x254042843310b6) (w 0x106c2c3815702a6 0x12c433386690a32 0x1a046ed8a53107a 0x2d7c4b98f5312da))))) (q (q (q (q (w 0x12f428081af079e 0x308418889011166 0x1c8c37d8939025a 0x255c4e6876316a2) (w 0xcc2d1830b11d2 0x2a340ab8e20825b 0x14064a4893912da 0x140474e8bb9075d)) (q (w 0x25cc0ff86810cce 0x1cdc3f8812d16be 0x27343ae8761150a 0x168c2c489570df6) (w 0xcc18588e90582 0x2bf42c180ba825b 0x396c09681af0b66 0x16042558ec68177))) (q (q (w 0xcc80b81af0b5e 0x3b1a019c0bb025a 0x11442d38c1f0942 0x26dc09680bb0066) (w 0x12045b740338b12 0x3dd42a18ec7043a 0x1bec49c84b114a6 0x26dc7ff8e2d12ae)) (q (w 0xdac18a85891166 0x2ee2d182190066 0x31a2096ce2d12ad 0x16a40ee40bb8176) (w 0x1bec4ab8c670b4a 0x2dba05dc0bb1166 0x16fc63c85018c4a 0x373c2a18ec68b0f)))) (q (q (q (w 0x1fc42c3896d043a 0x7fc51c82ff0ec2 0x1a0425889730cce 0x22cc09289b716be) (w 0x31a418a887d0b12 0xcc1b580bb1272 0x2ee09685a30432 0x87620984571a75)) (q (w 0x1942b18ec90291 0x1c545a8841b1316 0xbfc37e8763079e 0x25cc4ab81ff024a) (w 0x26dc5af8e2d0962 0xcc43e85a30b12 0x31b205dc0bb1292 0x2d7c4b9854383fe))) (q (q (w 0xcc43e85a300f6 0x16244db80bb1272 0x21f46f6812c8177 0xeba096c5a30066) (w 0x88c3b0806f0fe2 0x1be0ea8ecf05fa 0x162405d89eb18cd 0x3a7407283ae8b0f)) (q (w 0x1fc439b875d150a 0x27ac34045a98ec2 0x31aa37dc5890176 0x255c2d1882b83fe) (w 0x38844a4498b8b0e 0x219a4dbc0dd1a56 0x2a3471083b9005e 0xffc4b689391292)))))) (q (q (q (q (q (w 0xb042d4896d136e 0x262c634830511d2 0x255c37d86650cce 0x162449289790b0e) (w 0xcc43e85a30432 0x4b449c80bb1202 0x1dac019887d023a 0x2ee4d08e3e8067)) (q (w 0x161e74e812d8e9e 0xe2c5398a8305e9 0x3d1c51645a39d2e 0x1dae44789108df7) (w 0x9be09281ff04dd 0x1b9a1fbc3f713e9 0x23c5a341d183a2 0x223e1508d528dcf))) (q (q (w 0x3052474cbd71a95 0x20024c5cc5f0cea 0x26de5948d971b72 0x26fe044807f1001) (w 0x20024e6c3e905c5 0x255a4f5c1330262 0x154c2118a8d8d1e 0x23b47814aa192c6)) (q (w 0x424183836302c6 0x25cc612897c86c7 0x32a42b7839f133e 0x24e44f5880112ae) (w 0x26dc08980651316 0x4240ae8db902c6 0x25f21b1c3631542 0xd8e1b1898b8616)))) (q (q (q (w 0x57c70b8b290dcd 0x26fa373c98b0212 0xdcc42d832f14c2 0x255a4cfcaa114da) (w 0x267c3b8872d14d2 0xd8c0ca8aa112fa 0x4244c5815f119e 0x262e0d683628e5b)) (q (w 0x1cb64c5872d1201 0xc1c4768f0302bd 0xc1e373872d0212 0x30dc099818119b5) (w 0xc1c0a881090846 0xa841a246e786c6 0x6ac0ff885b0e5b 0x24044be8c2512e6))) (q (q (w 0xc1c0a88113032a 0x53c56088cf06c6 0x2452476c363060e 0x3b7c7f6823f0302) (w 0x25f43738c4f0212 0xc1c0a8814f11da 0xe0a0a7c3631166 0x274c7c7423f8cbe)) (q (w 0xd8e3208dee860f 0x137c25f84c10685 0x4cc481438389ca 0x255c5a0897c8c83) (w 0x53e0a7894913b6 0x29cc373c2b30715 0x16fc44d81b506a2 0x240e0eb8c7091db))))) (q (q (q (w 0x2456299853b0f4d 0xd4418286db0b45 0xac4a58955036a 0x236c06e85bf0432) (w 0x23822d1c8f301d2 0x39c070807b027e 0x1ec38b876515ba 0x1ec469890b12a2)) (q (w 0x22546a748d38e2e 0x5bc4a548958382 0x37407488db0056 0x14fa0b7c5bf0432) (w 0x2e9c25f84650922 0x283c3cb88e5196a 0x52c639870f0e26 0x12462c4807b074a))) (q (w 0x30c436a86991129 0x12440ca81a311e6 0x15640b789511216 0x255c3ac88db06be) (w 0x2df 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,67),(2,1108012516289085603),(3,1153060608197386409),(4,25389877416323669033009156),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(20,11363505130768278126597),(21,8412530502476195242009),(22,139102516822212),(25,138555177050236),(26,623988277804270927761212965012),(29,8449626715836416032917),(31,118211795648564),(34,309517049934625056153391013905),(36,53330676514869),(37,15053002578593220976646),(47,9076838540037124849815),(48,1013427027905618080),(55,255046175425313680353000628246),(62,178283314408939000453610389508),(69,74961075566961964868476944),(82,123708816695429),(83,623989790105401180408663941145),(85,1031441426616492230),(93,27716395033),(96,7674638250120938897544),(99,423374100778622995),(100,2150170652589545835751205056823317),(103,734167012603887640),(104,571997517233660919837176782980),(106,10330613570575056158737),(107,292766964483620886),(108,9076816015442857910427),(119,4612122915425703338009),(120,9445872514449094074537),(140,1062184593820167800035664404501),(143,27808503967456346931142676),(145,1711436585125765173),(148,74357461319977529968500898),(150,20737073177),(151,2211017883516157902312198535028742),(155,14362542231),(156,3449191),(157,941305654742876182),(167,138550613057660),(170,8412724226537056411780),(183,37388878124145598675832702625099489297),(184,1153060607929073883),(185,137455463973027),(186,1108003719927357575),(187,2695489),(189,1032519373351505834276999733268),(193,3800322039550977507336),(194,1589797059492626440),(195,139103657795686),(199,105562780213273),(220,68917036863802562315960520),(222,1130524467044843668),(223,9335079439123485098071),(224,1153045214430617760),(225,12886237208),(231,11363757328498919055401),(232,3984960646211441106985),(235,13134536697925339521029),(238,9187478468785342161058),(239,10773348923201055662084),(240,10773348927599706152964),(245,1040457422299537541),(248,810742502202318980),(249,1026915284316102788),(250,1026919682631049348),(253,2150190453584585897409895756611588),(256,633901773084911521688450408616),(260,262474118076930293647676858374),(265,1121523314164293729),(266,126455112851590),(267,126455515504774),(270,8412710709691397251270),(271,262463237744553761983627837444),(276,77379554359465331444269218),(277,391846156487041044),(278,29319144643049885891084313),(281,1472713363241877508),(287,170431215198249),(292,3449113),(293,125908847075461),(296,1564845),(297,2535563670948496279326200072478766),(300,107598198429891477224464425),(302,102266259734690),(306,1603336999258267693),(310,1139534413736378530),(311,17614360279953616567925542525811761172),(312,1441187618443624493),(319,20737073190),(321,15680227885003563122702),(322,74357719619455300811751592),(323,4848067889464883355353859535077400),(324,62871743399174749788635270),(326,9445602263833211363488),(333,980563370873363775201135149088),(337,32038674262801896899411984),(338,11216408561937858002960),(339,8449478080004202184840),(343,8818579612809165349060),(345,106115355779234),(350,1711436585126027349),(354,51177427936563469212387987540404125700),(360,102266997989525),(367,1855536378965319712),(369,936859236700463249),(370,1540278906014556182),(379,15237560097920201842711),(387,1022575953061265276101084954668),(398,170428396429334),(399,12101501001654058819601),(401,15237560077027937501210),(402,623988277804270929959900577932),(403,29058572313),(404,1153060609606721729),(405,9298267022916855414939),(417,262470492295739760873408970758),(418,292760366608547862),(419,1139536612759576738),(423,9445602261634590810272),(426,15369609379),(427,1139536614571647144),(430,9445872497403442348194),(432,139100905914530),(433,8523413693781125963953),(434,1573055),(435,1035950524204638342),(440,14020966716627682336813),(443,563000535318700064),(449,841831266642862133021270769670),(450,7121298999747529801881),(454,80273342496835),(455,5839167541),(458,64987400661665223802036359),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,1153045214564941969),(468,30528992889953937791459348),(471,108209781791927237704228868),(472,3791296842547965798876687812898302277837701124),(480,60480052568105),(483,954875284611965060),(484,1026932878649892996),(485,1026937276696404100),(486,1026937276964839556),(488,562997787882020937),(495,106397573627092320303743008),(496,12027736550504854511622),(504,999917328669024391),(507,609136323133382044985303826566),(508,1035941177416278150),(509,1035945575865442438),(511,6308091860250353609142682482032660),(515,56631157473327),(520,75264155698207547941265545),(522,75264118773201901591314632),(523,69218862422775455957721223),(528,20871880801),(529,990910129817165977),(531,1108007568822427783),(532,15053020595190753755202),(534,923326993851793540),(536,27716960366),(537,932334193106534532),(539,1121518367436087494),(540,986377388634980484),(541,1112492474403037348),(542,119860593524899),(544,4612235513113841639501),(547,549492487162134560),(549,1639370194458026028),(553,633901168695811224612172914893),(554,1121520017039089871),(564,25692072013785570260287513),(565,4990042279903893536822650238845076),(566,14020088513049668362285),(569,1139540462862303419),(577,75263823593770421912248452),(578,8781663611061588770958),(589,1153045214430683343),(595,5699991000398908616757949973831705),(609,3800484190580187242537),(610,11363649242107861958661),(611,1040449725516660871),(618,3468280652822080782356),(620,15385147574503101579341),(624,7708108024709140588045376736641028),(625,115464959982556156892053524),(629,125359158239381),(633,53332152991769),(636,4501501001627026997318),(637,56630687973417),(638,1040455223410761924),(640,9445867998203673673839),(642,122060220711062),(645,1013428127551529110),(650,1585320400450560032),(654,15385147566807593812028),(655,1108012517295775942),(656,1153058410314768537),(657,127008962699471),(659,9150274191577006022788),(660,12953485364),(661,14362771508),(670,262472305979671137239970709570),(673,463906498498732040),(690,56497869158021764166160151371535556628),(692,1585320401255964704),(693,1121527164602982598),(707,3726481021160122425364),(713,68725986607129),(720,1040449724912705683),(721,529868865364310848876979626005),(724,93997782959209305279373337),(728,1013431976714698945),(734,116561655931021),(736,175926222905361),(737,126035128835760413234176053),(740,9298280511169976664088),(747,139103590449315),(752,209461327659033),(753,1612356293946564646),(755,292760365736050696),(756,10330505466592283009046),(759,130857387475110),(761,1026937826452086931),(762,8781690632659889864870),(763,15384967400829514850329),(766,959356339216719933),(768,68725986828341),(769,32644723813294625893433412),(770,117112082825369),(771,959372835851280534),(775,1639370194458083372),(776,1639378441399271468),(779,125909249401001),(784,4685803660875844981924644397580420),(785,1135037413527748780),(790,1648378493358686254),(793,4612235516959917514777),(794,228705331224617),(795,131407076245678),(800,7933005276386017091719),(807,9445795929614452318384),(816,175926222856209),(827,69823399088010775026008198),(831,626472924624391943853216170169),(833,140754200355000),(834,42540407648899578023548594536433787049),(839,87),(840,136901278269492),(843,27808430166968156451012616),(847,127008962617540),(849,13134644798061365723197),(855,549499634591768623),(856,9482766002593493065876),(857,5132066198220824269651634822742184),(866,60479649620016),(880,1751936540138848260),(881,9187519004480523280552),(882,12130544221903226470881691335905116169),(883,77378373745327715944513696),(884,13134644785966536564809),(885,2629913),(886,14130768977492395434037),(887,1823994134176776196),(888,1842008532686258180),(889,19647258394216945212899348),(890,15385147558008749203476),(891,118211795779732),(892,14352044320389790793794),(893,30528513261094473681895444),(894,391859901523345433),(895,3547445),(896,154484739457046),(897,139103724937380),(898,1860096054423994406),(900,76473745596112929493156033),(901,15034212557),(904,2398292919958219440148),(906,3514649),(907,3547417),(908,3189150858733708117910822758813858586238697476),(909,3318043),(910,3350811),(911,3383583),(912,954843394345042007),(913,3514655),(914,3547423),(916,3252517),(918,2398261398059832492049),(919,252559716987521837668862312452),(922,3800322039550977507350),(923,3481897),(925,3547433),(926,14499618272979467206722),(927,12986944723789791436832),(928,3137893),(929,1819512527466643500),(930,1842030525603495980),(931,14942340130748496445506),(932,56631359103001),(933,1013431976714641553),(936,62870046267194771252543621),(937,4612100396326377136148),(940,3726625148993387438105),(941,2924855),(943,140754199847065),(946,3547447),(947,6491004969803574033366440089231420),(948,37480611392548597437677612),(949,557140121105158536195325837472),(951,80273342496875),(957,3547457),(958,1040455222470844551),(959,611611296037914189755713912985),(960,1153060606787821713),(961,29058572326),(962,123709354033348),(963,67077592113190),(964,6653437517734143567478510691319814),(965,3252551),(966,108211847827261846859669536),(970,15385147558010427047996),(971,3481929),(973,1896082519909613618),(974,1139547607808778304),(975,14610298737421724516418),(976,16712122561),(977,1715907196182986784),(978,3318109),(979,262472305868950137102397882384),(981,756685010740740136),(983,1026900988382969956),(985,15384967400829044949012),(986,136905708019893),(988,1787965337157812228),(990,1153045214564942025),(991,1153060606586691772),(992,10330505457795518857223),(993,102770058275970783923052564),(994,1139547059999383758),(996,549710364806472495737670254724),(997,1153027620096901265),(998,900800198816596040),(1000,954843394345042004),(1003,968389928563171462),(1004,936859236700397703),(1005,864771401797632064),(1008,15385071001765033975876),(1009,3449189),(1010,3481957),(1011,2924825),(1013,14508622639543973983731720),(1014,9335174022963675177160),(1015,1139534415078768788),(1016,3481959),(1018,32947139744644019507281964),(1022,1108009218089869462),(1024,1134987379439861884),(1026,4095636594410358423596),(1027,963850593599782998),(1028,8412706195644597207193),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1032,30528439411059537521967124),(1033,30528992813381748808515604),(1034,8458666062551773356830278761873428),(1035,127007486189734),(1036,15385039458423552778281),(1037,1031448024021803144),(1039,15975173134797156794409),(1040,120960709206169),(1042,27716730902),(1045,170431215231017),(1046,136354073264332),(1049,495449291633590304),(1053,74659618924862195027583140),(1054,1031448023216103557),(1056,9076816019291618295955),(1058,9187519006129790722216),(1059,1121523315975774305),(1066,968388282584014983),(1067,68725785681945),(1070,563003284097769510),(1073,9076816018189959184531),(1075,8449626707038980866180),(1076,8449559153044570308740),(1084,309521886043794948981476966473),(1087,16711688361),(1089,140752924811429),(1090,37782990583554224417153049),(1091,9335174023512558469308),(1093,123708548612232),(1094,15839568035),(1095,2398261398059832451080),(1096,139103322087600),(1100,12544348973408069525524),(1102,8523427206229543993549),(1104,1139534415213011092),(1105,14647097636781151133702),(1106,16980222145),(1108,125908377215139),(1109,60479649800217),(1110,9445602261634255159357),(1112,1013420428889301125),(1114,69823915677937124003561619),(1117,8389320757),(1125,1035941177416278159),(1129,8782813227246537604422986199539737),(1130,828761848245551251),(1131,117661972496408),(1135,117661972627496),(1137,8707894651365021622478),(1138,12544240880419607224340),(1140,17613995112394178078243424549562654726),(1141,1031441426146336915),(1142,5192853996237158671011162182426710),(1150,11806353092075250327577),(1153,59152795997940253175832060721264664582),(1154,42540427931312506516406885540373995544),(1155,16644751572),(1156,7859141737249454235781),(1158,138552828133500),(1160,8043748802220925706402),(1161,139102651064473),(1162,2535563672762438451610998977085456),(1163,1139534415078768836),(1164,8412670171246765342852),(1165,959372835650085017),(1166,4612149942519683522601),(1167,20804157465),(1169,136349240836228),(1171,1585388571379613728),(1175,10330559516384881221654),(1177,9445795941709147390145),(1178,262463237744544753136515039236),(1186,881501563282706316697627066372),(1193,1387177408666705956),(1199,1720442134777831503),(1203,114362699792517),(1204,126034243319974085320417305),(1207,12544348975607361216585),(1211,435579043897361968613270922097335309008913),(1213,2150098845719447346883892655210500),(1215,16711688345),(1216,1139548160517644476),(1217,29058547750),(1218,2892057),(1219,101716705206406),(1220,25636610142),(1222,114860497212369227316109380),(1223,25636356179),(1224,3416421),(1225,923334691372802184),(1226,1860113646207295513),(1227,1387155418501259289),(1228,106115020243097),(1229,3383639),(1230,26297162171447533185081369),(1232,3383607),(1233,2547993),(1234,238708374114582548),(1235,382835107532316694),(1236,25636610145),(1237,3416445),(1238,127008962617485),(1239,7416320781044350500996),(1240,923346238124015764),(1241,20805115926),(1242,3210116313278843133972),(1244,1108003719927685270),(1245,8117549265121833009292),(1246,3468379745756368805908),(1248,837766849014022289),(1249,106115221495971),(1250,89464237222577360865640473),(1251,138003474981012),(1252,19931643929),(1253,20804182038),(1254,8523364150336396927121),(1255,12986944727637813633041),(1256,3210116313280722411545),(1257,3383679),(1258,3137917),(1259,117112082899092),(1260,120960574890117),(1261,712789),(1262,959382182840926341),(1263,959382182841196677),(1264,77380439965325850861543593),(1265,101709120864280),(1266,23690330206),(1267,1067469668241670228),(1268,16711868609),(1269,9298127371192272715900),(1270,9445872513349582553256),(1271,990909030104211609),(1272,1153045214095073440),(1273,3468402264857574031380),(1274,9076838540037124849798),(1275,1544788004811014176),(1276,1153058404072685608),(1277,136904298733737),(1278,274854729019115366590001463342),(1279,112713432334472),(1280,1724931989905735712),(1281,101715093651496),(1282,549490835948273696),(1283,3121461),(1284,463918595072901145),(1285,1335320),(1286,15385039471619370197028),(1287,3416405),(1288,250093207855174734044971270217),(1289,139103590695108),(1290,29319919527919614859722784),(1291,3137845),(1292,1040457422434017446),(1293,3514721),(1294,194068164870176),(1295,436893148682518560),(1296,30527775292244086959243305),(1297,1878030185027371028),(1298,1040449725517078678),(1299,210022761750653),(1300,1927609368179343420),(1301,3449173),(1302,25692699239112873404039188),(1303,9335092958719869878472),(1304,29319919442340773223342088),(1305,1139534415078629529),(1306,170431214952489),(1307,67076719509569),(1308,1013427028241260745),(1309,25636610158),(1310,999917328266346631),(1311,140754199945385),(1312,3137857),(1313,210560839188512),(1314,549499632041197600),(1315,2629943),(1316,11806479210458210803737),(1317,1112492474403037332),(1318,170427658133519),(1319,117111747322004),(1320,107606942186586264648097828),(1321,1153045214430568608),(1322,1387155418031357977),(1323,1139548157295566941),(1324,1153060608197492924),(1325,262470492037476332793191841836),(1326,140754200223928),(1327,103366442524819),(1329,1121518367436087446),(1330,7933005284632488460420),(1331,9445872513898734166197),(1332,16711868600),(1333,120960709206164),(1334,1441205211434917905),(1335,1035942826683719814),(1336,1153060609606779061),(1337,8412562077158187901096),(1338,309514329482501465620753940505),(1339,23690453086),(1340,563003285909930016),(1341,84122639433780),(1342,139102516822164),(1343,3121509),(1344,112713432350856),(1345,105015844151461),(1346,3416373),(1347,1153060607593390268),(1348,140754468577468),(1349,4538385486423817625673),(1350,16913186940),(1351,5839044661),(1352,495447640419729440),(1353,3514709),(1354,9297843613625530097688),(1355,1153058410314768553),(1356,1153045214564884681),(1357,7895931627206777421888),(1358,869295894495002760),(1359,623997649082526971363319152826),(1361,8449622213886123122823),(1362,3383655),(1363,25636380763),(1364,1153060608801546448),(1365,25636356147),(1366,9076811512392852299977),(1367,15384967400829514850324),(1368,139104999973045),(1369,131407076188334),(1370,1071980420332527792),(1371,9445868003702574022853),(1372,9445746390018014355616),(1373,8080619758073133826195),(1374,1720502064537452638),(1375,963875881762857024),(1377,869287647755051080),(1378,9445872482560236716192),(1379,9445872482560236716185),(1380,1288081174836748302),(1381,292766964483670048),(1382,1391681012522254396),(1383,846777897163571333),(1384,2398346974700297814048),(1385,2398346974700297781268),(1386,292766964684947476),(1387,3925101313739088702876491449669232917922283552),(1388,9076870067985174610088),(1389,10330415389651463372805),(1391,7416311777694326096017),(1392,169882935853116),(1393,1040449725181534344),(1394,208915598639164),(1395,1121527164602957921),(1396,563000534983131174),(1397,139103590686901),(1398,21542969441),(1399,1139516820946182196),(1400,9187433413538822389784),(1401,1531305793096949828),(1402,1441220604597805088),(1403,828750302635163781),(1404,12987070831177568526368),(1405,1031448573777617060),(1407,37783433282875301464260644),(1408,13134568225872584286281),(1409,15385071002865149583433),(1410,68725987049552),(1411,564564738657337360201624387716),(1412,1117016417478811854),(1413,67076517961766),(1414,175928370536496),(1415,262463237486290336104581316612),(1416,8389320789),(1417,3449161),(1418,29319919473868721810046984),(1419,9445746393866841956512),(1420,29319919473868721944264712),(1421,8744783628215560773830),(1422,8539156908491013134474557767491606),(1423,3137847),(1424,67076517937190),(1425,307042075775556673538286297134),(1426,292756517445337105),(1427,95668719894569),(1429,463926290983329833),(1430,1819512526996881452),(1431,14021128846212858257453),(1432,20871856222),(1433,175932665503792),(1434,1139536614974398628),(1435,16711999681),(1436,68725987008537),(1437,20804182054),(1438,193520556703769),(1439,13134536697924198768681),(1440,136903627546777),(1441,15386444594703109750822),(1442,25569501281),(1444,95668787273862),(1445,1261030437330010129),(1446,9445872497405590012092),(1447,1153060607123661005),(1448,3514711),(1449,1950133958419488806),(1450,8412674679794329354372),(1451,10920927384338698674214),(1452,27717787773),(1453,68725986705446),(1454,25636380731),(1455,17181909223),(1456,1387199398496583700),(1457,13134568224770857803817),(1458,981901280825409620),(1459,3579091739246523285536),(1460,8412616123095850721344),(1461,4612122914324849532953),(1462,9224493560170953719986),(1463,9445868003702574022860),(1464,1040457423105220809),(1465,76472860093845647872565441),(1466,4612235516959917572128),(1467,37783433354935644281241632),(1468,8523395679379461947524),(1469,423374102456385561),(1470,905324690909896837),(1471,990895282450432021),(1472,1121520016703365301),(1473,68725986730022),(1474,963858841211682832),(1475,117112081981461),(1476,1139536614907355305),(1477,1139548160719028412),(1478,12544240884268099321929),(1479,1711498158918287452),(1480,10330361342607443001351),(1481,567044848352607465658708041748),(1482,114860497212360430753120276),(1483,1787965337627713540),(1484,990895282383364229),(1485,193520556802073),(1486,1261030437799796743),(1487,10330613578272711319569),(1488,1139536614974202029),(1489,4612100396326712680473),(1490,9076816018191838306482),(1491,12101392913613734617113),(1492,1783483730447679532),(1493,15200680126069894455316),(1494,139103322226833),(1495,732948758531360015135107252228),(1496,2531609),(1497,1031441425005715589),(1498,103915996954786),(1499,136904701386933),(1500,1333088032240345093),(1501,117110337724468),(1502,16980582631),(1503,68915560935102388437680260),(1504,15053034108739421585474),(1505,23689838630),(1506,46732801212441),(1507,16980582646),(1508,138003139313814),(1509,27716730918),(1510,9076798001593969721415),(1511,53332018634777),(1512,1121527164602958022),(1513,27808430166941764950343700),(1514,170431214927919),(1515,14942245541958624911366),(1516,20804059161),(1517,10920927384338228887560),(1518,1031448573777313925),(1519,171154379704025096),(1520,30528587061584315375886356),(1521,136904701288617),(1522,12544222866021097775177),(1523,1139547610896007344),(1524,563000535318757408),(1525,117661972824128),(1526,76473081477297478796124348),(1527,91817610321970),(1528,20892868616200),(1529,136905707823257),(1530,1108009218089869447),(1531,1139534414541824193),(1532,136905707921561),(1533,10920801280799883444249),(1534,1540287703248609305),(1535,1139534415213011140),(1536,1121523316177813670),(1537,9335083936125573103778),(1538,1607853794636169276),(1539,1040455223410835663),(1540,1108009218089869510),(1541,900799093062967305),(1542,140754468692149),(1543,1153027620231151761),(1544,33551491928950896100589612),(1545,1040455773166649551),(1547,562997786539687961),(1548,83573018345605),(1549,1153060609606516845),(1550,1153045213625295008),(1551,1153045214363574432),(1553,309521885785499986357414895657),(1554,16711999672),(1555,1139511872942538905),(1556,1878056575655616589),(1557,1139548161390158012),(1558,846777897163235461),(1559,1153060609606852796),(1561,1108012517093875847),(1562,626465669077027716290032435348),(1563,968391031027835033),(1564,1022420481855627428),(1565,1022418282630906004),(1566,1121513417351659673),(1567,1153052361591693488),(1568,24181209923189713613799432),(1569,1013430327111630998),(1570,1040457422433992870),(1571,12101501001654058950673),(1572,8449437547608159715461),(1573,126455716831366),(1574,1040445876621869191),(1576,981902380739707084),(1577,8301827554674377588872),(1578,1108010317802823878),(1579,1878069770868924493),(1580,123708548628616),(1581,1153045214429700129),(1582,2398261396959851085841),(1584,7785431311701242953865),(1585,9335083933376794034340),(1586,680096876355780640),(1587,17181909207),(1588,16711950520),(1590,35736678244360),(1591,1139536614907257008),(1592,32039670540121858879045636),(1593,27808430103891370167140360),(1594,1032498819066746063026261762116),(1595,93702081417513962265845782),(1597,9187514494832574906515),(1598,16980599033),(1599,9335065927774914527408),(1600,231997674965759239698600960165566782870690562478080018),(1601,1261054627055607827),(1602,8412670171246765449352),(1603,28992028766),(1604,53332421550112),(1605,123622995615123215392964633),(1607,20803952659),(1608,1531277205727518788),(1609,3579091739247865233428),(1610,414377897109954580),(1611,8486484173537817460935),(1612,6308716582),(1613,120960574963893),(1614,139102516822197),(1615,3800484180132679155720),(1616,307041169708493863709275947074),(1617,1612345298024710185),(1618,67077121941551),(1619,25636487265),(1620,117111143178387),(1621,118211795656797),(1622,9335183041157240832201),(1623,990909030104211589),(1624,981897982156210240),(1625,4612122918173676929041),(1626,99135643833552435346219033),(1627,9150490364358582894632),(1628,123314344747336099095494722),(1629,129671387903038291399876629),(1630,95668787273879),(1631,237502900961340),(1632,1724930336477102102),(1633,23690199062),(1634,3579091739247529689110),(1635,12987070831176964505632),(1636,208924121587772),(1637,120960574963733),(1638,563003286044246048),(1639,208915598762076),(1640,120960709206197),(1641,1711436584052072507),(1642,235851754471456),(1643,136354073288905),(1644,210014908588079),(1645,7268863942938726662278),(1646,210013029539887),(1647,18857902102),(1648,812187196989031197201966637124),(1649,25636356155),(1650,37480722203628425615786028),(1651,37480722203630075017445425),(1652,14610375307411482837058),(1653,210027525054511),(1654,32038895664264827462058000),(1655,1531274456948449348),(1656,262470492148165809933201719312),(1657,1040453574143393993),(1658,1639378441399271473),(1659,20804231206),(1660,563003285909872657),(1661,307041169708493863709477290050),(1662,13134545706772720951337),(1663,1139534415213011077),(1664,170427591024662),(1665,959382179619250228),(1666,1010196854899879905402200621122),(1667,77380587615850080906035388),(1668,463926290513526825),(1669,170428396429350),(1670,10330559509787811454981),(1671,6896281739058667973788143892611076),(1672,11806479192864682352657),(1673,69520318740568766043987993),(1674,3800358069446904061959),(1675,1008926177124515936),(1676,1071983720276877513),(1677,168797668150216573936684183442075429158916),(1678,990910129817288852),(1679,14094897806459651350560),(1680,10920936402532599889945),(1681,74357203029547646484857030),(1682,108312969494662),(1683,10330505466592283009044),(1684,1441220604597854240),(1685,9297969744653746610197),(1686,139103322054809),(1687,119688268305299409180672066),(1688,1026940575633997924),(1689,948372086954322653549771194433),(1690,127008962617545),(1691,14094897793815267631136),(1692,4361203391989789400602839052197981),(1693,8412670175095459225798),(1694,140754468642997),(1695,210014908981327),(1696,25636487227),(1697,170427658059801),(1698,563006584780038169),(1699,114857398533200998793429084),(1700,269902968788186869195566759980),(1701,14905446628855839596585),(1702,995413179688255574),(1703,981902380337037398),(1704,1139534415212847257),(1705,2398292924906894262280),(1706,208919893876828),(1707,130855843766437),(1708,12544240884268098854917),(1709,14020088513050138124341),(1710,14610298741271156064322),(1711,7859218307238809895077),(1712,2398346963153747886100),(1713,2398346963153747869704),(1714,139104865722574),(1715,123709353959617),(1716,16980582584),(1717,29058449433),(1718,8707903660211597377704),(1719,1153060608197230779),(1720,1441187618040913952),(1721,1040453574143418569),(1722,238051180060713),(1724,138555311235258),(1725,463893303755218952),(1726,16711688376),(1727,1040449725382860936),(1728,12986944728737324933137),(1729,9335174033409303806120),(1730,9445872506202756710564),(1731,68916815457832183499653268),(1732,9076807008792956420246),(1733,8117490733720645304465),(1734,2941239),(1735,106389051217826614702506001),(1736,14942340134597927993410),(1737,1787965337493454852),(1738,17181909203),(1740,1139548160517742812),(1741,1153060609606852828),(1742,1026929028479910053),(1743,564556275180358766082282168468),(1744,139103590449316),(1745,125907840303268),(1746,1153047412648550576),(1747,29319919527919614859411478),(1748,1153060607929049303),(1749,1603411766250586180),(1750,37782510954696409440813088),(1751,6789217058628868120709),(1752,1108012517094449353),(1753,10330613566177009647636),(1754,1585320401323024457),(1755,1153060608197230756),(1756,828750302635262087),(1757,990912328840544404),(1758,125909249466541),(1759,1139547607808000064),(1760,129757876101284),(1761,129757876101316),(1762,1108003720128938134),(1763,17614096554156082120668583234478899241),(1764,1121527164602982497),(1765,120960709206212),(1766,814621372152519134644015898692),(1768,1139540463198052540),(1769,1153051262080065712),(1770,1031425481885761669),(1771,12544240884268099248148),(1772,486445391383273513),(1774,7121289988698641997972),(1775,1540278906820018201),(1776,9335174023513095176360),(1777,1139516819536814132),(1778,175926222913561),(1779,17181925625),(1780,1261025489527685125),(1781,169328817643540),(1782,463918595274252313),(1783,1071983720075550921),(1784,125358688600164),(1785,1914069978505052168),(1786,4612181467719021535264),(1787,120960574963845),(1788,139104060408001),(1789,9335115471767049961634),(1790,140749300408401),(1791,15385147560759206117436),(1792,7932928713543084351635),(1793,981897982155882520),(1794,5132016674573996467982646822371460),(1795,1040457422433755271),(1796,210015110307927),(1797,16980582615),(1798,1121520017038639249),(1799,7121289988698641997957),(1800,227055460081689),(1801,567044245697730785194371522585),(1802,869295893421129864),(1803,7416419872881677353108),(1804,20804984882),(1805,14020088513049064284205),(1806,11363757346092111798297),(1807,8449478083853298245780),(1808,1031441426750709908),(1809,1040455223410761861),(1810,1040449724913057928),(1811,1139537711398051865),(1812,53332152852505),(1813,9187519006129992007815),(1814,16711950551),(1815,122060220711091),(1816,436900847075991577),(1817,16711999713),(1818,116561655029832),(1819,990895282047778849),(1820,1139541011276013700),(1821,1139547060267884750),(1822,9187347846801680384148),(1823,20804182041),(1824,1153058408234492057),(1825,139103590695076),(1826,5839167526),(1827,14765695123),(1828,122060220211335),(1829,113812943962248),(1830,1153060607593439420),(1831,138003609215111),(1832,68916667739741308687400985),(1833,423365854911217686),(1834,69518621680665625080029209),(1835,11400551763843016368132),(1836,175926223011865),(1837,1153045214430625945),(1838,968373436022988947),(1839,71939794170730649237487797),(1840,1040449725718405270),(1841,1013428127551135879),(1842,990879889287708733),(1843,127008962543780),(1844,720660063086346249),(1845,1040455223679312073),(1846,1071983719337238694),(1847,13134536697925339783204),(1848,9076811512392852299911),(1849,9150485837116099338265),(1850,262472003526792244406432153644),(1851,10330613552982870097937),(1852,1139547610023649464),(1853,139104932864184),(1854,1153058408234393753),(1855,69218825511269061470101669),(1856,567044848352715553701045698645),(1857,68725986992208),(1858,1261043631469543432),(1859,77380587629359230520828104),(1860,1720443784515035223),(1861,563003285574139942),(1862,1585320401457225760),(1863,1157562007659970644),(1864,136349710721158),(1865,959377234837176453),(1866,8412679160296561352741),(1867,9187491964739139313824),(1868,563009331411779616),(1869,1139532215585275928),(1870,11363649242107862130708),(1871,9445746396615688069273),(1872,8191322730618124664967),(1873,10330559509787341668357),(1874,1648378493358686257),(1875,15089819494548301324294),(1876,135255433986211),(1877,990909029500002437),(1878,188022327492633),(1879,13134536681430517702697),(1880,1153060608667295932),(1881,139105067114692),(1882,60150036960040899428024454),(1883,15089914069593136472110),(1884,10920927384338698674184),(1885,1108016365720846471),(1886,139103053307988),(1887,828750302635253896),(1888,127007083225174),(1889,170431214854169),(1890,945823973447362953717261746220),(1891,1135026966690889852),(1893,84627943648308485461057558),(1894,28412966877232324765974536),(1895,163284389371945),(1896,58033826394326647114735641),(1897,170431214854166),(1898,1035947774888738918),(1900,981897982156013608),(1901,14905446628856040955950),(1902,8264952076524132671509),(1904,1603338098971279396),(1905,102266461036706),(1906,6862949995027451101320),(1907,9445746396066402181280),(1908,14094753691269427855407),(1909,136903627399292),(1910,864770299802419233),(1911,1076486768806142126),(1912,1108012517094187174),(1913,136354543149262),(1914,436899747228958785),(1916,139103322210449),(1917,6510272597),(1918,53332153114649),(1919,609136323133138821465012076679),(1920,1121523315976298593),(1922,6789217066326187851929),(1923,14094420484831191548026),(1924,1139546507760279705),(1925,2150158272886700134584116373004294),(1926,27917697046),(1927,1400679964164792358),(1928,46733606690841),(1929,309514329408786528776199782420),(1930,123709890871443),(1931,210014908571687),(1932,15827761329388399509577),(1933,125907840344228),(1934,1288114711887609878),(1935,391859900852379673),(1936,8486466154740724072582),(1937,5192923324204827092540658623381528),(1938,9150598490336890831049),(1939,71946493676246669232047892989447651334),(1940,2535563671855448907461402672087084),(1941,1153045214430601376),(1942,1153051260737888432),(1943,136904298537113),(1944,1040455773166575782),(1945,626465972489200352451836190889),(1946,123709488275637),(1947,9445602263833815416865),(1948,9445872500154973159584),(1949,990879888884990013),(1950,139100570427539),(1951,16980418723),(1952,1153060609405395137),(1953,3800484189479333339156),(1954,3800267996355449110536),(1957,1139547607807819828),(1958,1117003218775326857),(1959,1031448572972146821),(1960,1040457421494231173),(1961,11474338740140002156585),(1962,981897982156275784),(1963,633901773380108966464039813282),(1965,1153051262079803537),(1966,65894242622850078675615876),(1967,103910358917173),(1968,140753327480999),(1969,463926292661051433),(1970,3468280652822080651284),(1971,423374103127572512),(1972,8707894651362471190696),(1973,139104060399804),(1974,463924093772177449),(1975,130857387474983),(1976,17613995112394178188941906138840055814),(1977,1261089810957910024),(1978,1121520017173192864),(1979,77380587633863380306436277),(1980,1121520015763038241),(1981,140754199945369),(1982,1153060607593136290),(1983,10330505479785952739345),(1985,1139540463332327612),(1986,136349642924065),(1987,936859236700463239),(1988,1013429776953188485),(1989,9150413810862572880006),(1990,1076474122878681250),(1992,5903647236803349586053),(1994,1153060608063275196),(1995,562985691106246678),(1996,139104933036257),(1997,1026935627428962436),(1998,9187518985786476527768),(1999,1153052360450777233),(2000,210023567122598),(2001,10920801290145732263953),(2002,981897982156251268),(2003,1031444175731146949),(2004,1153060607123529876),(2005,75264155657681749908463764),(2007,10330505479785952755729),(2008,9334863232799689334808),(2009,1387154318989631524),(2010,170427859460137),(2011,1076480171736342663),(2012,9187519004479382159494),(2013,10330415394599735599109),(2015,633901772974222060490217652285),(2016,1387164214594281513),(2017,124825391359385098214801449),(2018,1121498022309003316),(2019,9445804952207943655600),(2020,1117002668414541833),(2021,15200572009439448866836),(2023,32038895664264827327799312),(2025,139104932405401),(2026,120960574849177),(2028,122113314174702018944679968),(2029,125909249695949),(2030,8302034753246813429905),(2031,114362699776135),(2032,12987070831176427577376),(2033,119860794826885),(2034,1153060607593242805),(2035,71637304308265030409142420),(2036,17249050688),(2039,69218862391235412944388228),(2040,125909249663172),(2042,118211795525765),(2045,121510330744965),(2046,31133566403653505653219348),(2047,1153045213960839328),(2048,20771337532983820851159295846537904132),(2049,869294245227577508),(2050,1157555409852596360),(2051,120410819149972),(2053,120960574726291),(2055,8389320742),(2056,14056905429558061867081),(2058,999917328803684502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15640b78ef91099 0x16fc015894b12ae 0x1bca0b7c75911b6 0x68c15086a5009e) (w 0x24540eb85c50de2 0x110c32d84c10852 0x2394272896f08ca 0x1eec3f48cb5174e)) (q (w 0x254448588d30f32 0x16fc015816f074a 0x23b2221c75911b6 0x86436e8955060a) (w 0x236c2df802b1296 0x110e22188f30eb2 0x124632d86e91205 0x12443dc8d2f1719))) (q (q (w 0x32d45d38465009e 0x234c3cc87bb0fd2 0x242c07080e70b46 0x12460b783a512a2) (w 0x16e41ec86e91e15 0x12e753804a87b3 0x1ba429d865b1719 0x68c15087ea8a7f)) (q (w 0x14fc39e87a90932 0x11941ec804b00a2 0x1fa465a8ba712de 0x234c01587990f76) (w 0x5bc22185a30922 0x242c03d875911b6 0x5be1d285bf12a2 0x188a01fc03f11b1)))) (q (q (q (w 0x1f6213ac27508be 0x69c66343d987da 0xfe29b803e8887 0x117e305853b10f1) (w 0x124619982c701ad 0x26844cd82e505f5 0x14fe11b8dd285cb 0x236a2d1c2b51381)) (q (w 0x222a379c68f1c5a 0x14fe22b845d0a7e 0x111a39ecbd70e85 0x1a423d4c1a10aea) (w 0xfe37988dd007e 0x23743ecc68d0f51 0xfc29488d10de6 0x120c5aa403f8d22))) (q (q (w 0x25475a44838992 0xfc295452987d6 0x21a40188afa807f 0x1e8c23640318ce2) (w 0x10a2295c33b053a 0x1fe469946919916 0x1cfc28a86908de7 0x3fc7c847a38ad2)) (q (w 0x21e629687a88fd7 0x14e42c884450d4d 0x1e8e0cd87a28b23 0x239a44ac625194d) (w 0x9dc56c403f807e 0x15c10b48d1900a 0x1f0609087c0842f 0x2442465c47f1195))))) (q (q (q (q (w 0x29cc15948d3887a 0x236615b8353068e 0x1d1a46dc6d11551 0x12476d85151d1a) (w 0x7e44c145158342 0x15142aa8d4e91bb 0x5be0b7893a8a8b 0x23865fa8e71002d)) (q (w 0x3522473c5bb1b79 0x26243608d5b08e2 0x1d3c37f89d31052 0x240e44e8cb091db) (w 0x2c3a48ac133098d 0x22b459549838592 0xfa456cd09052e 0xc146be435186a2))) (q (q (w 0xd4c46c838a9317 0x262e4c5803e86a7 0x33b24cdc6db16bd 0x3564687407580ea) (w 0x26de29b84de933f 0x1392086c10d13b9 0x26845078bab0896 0x2e5c3fd82fd0eba)) (q (w 0x7fc6528ba90e8a 0x1a345c985bb129e 0xcd40e68e9503a6 0x37ac52a8e9d039e) (w 0x23044a8853701d2 0x351a0e9c2c110fe 0x213432b82bb096a 0x2a4c4148e7709be)))) (q (q (q (w 0x74c3ab86ff0e2a 0x1b6429b80ef1182 0x3be074800310fe 0x300c74a812d14a9) (w 0xd640e9c9db1136 0x3be43f80ef121a 0x24ea037c1ff00dd 0x3be077844b8d1e)) (q (w 0x388457d803910cd 0x16a459d47fb8772 0x253c433c2c103fe 0x1fec347894d1182) (w 0x2d7c34086650cce 0x21fc36c82d301de 0x342c03a40ef9316 0x88c2fc82631f6a))) (q (q (w 0x342476785a91656 0x7fc16081d51bb2 0x194c1498eee80eb 0x3ba131c3790c96) (w 0x189451d40ef93d2 0x319c59c892a8527 0x2706633892a937f 0x26fa31ec63d1ed1)) (q (w 0x2b124dfc0ef0db2 0x277636c830f056e 0x192c32984791ea9 0xd1c30985490ab6) (w 0x276c49481bf06ae 0x24aa1abc8930db2 0x27741ab854993d2 0x3be07789bf1272)))))) (q (q (q (q (q (w 0x2d7c340867b129d 0xcbc131838886af 0x34245958609052e 0x1b645af88751bb2) (w 0x98e6be887f10c2 0xe260e78a071c35 0x21bc48681ff1d15 0x2d7c33d8d8310ea)) (q (w 0x218436c82d30f42 0x262c43984d70582 0x156e4bf80ef10fe 0x1e8433286670ff5) (w 0xb4c439855b10da 0x3bc435887f1316 0x98c435455b92fe 0x26fe33d88d69127))) (q (q (w 0x25fc07788930ab5 0x1fec43940ef9316 0x1a0413186650cce 0x24ca131c6d905a6) (w 0x2c5c4cd8e0308ba 0x12c42da851911ae 0x27ec1318f750db2 0x222a131c87110d6)) (q (w 0x12c455c836700b2 0x9be074826e8ab7 0x3b6469880751da9 0x104c0558ab70902) (w 0x14645af85510ab6 0x2ae7ba84b10b6a 0xcb2449c0e913e5 0x19a439181971e3a)))) (q (q (q (w 0x1a043b1884b0cc6 0xde415d837d0566 0x2d9424086511c7e 0x158c6348893112e) (w 0x12c42da85190a5a 0x2ac0928f750db2 0x155c43f86d906d6 0xde636c84b10b6a)) (q (w 0xdf636c84b11839 0x213438a81970285 0x38fc15d80650ec6 0x194420d80e9023a) (w 0x2ac240847b1276 0xdac1bc837d1a9e 0x12c42da851910fe 0x1b646338f750db2))) (q (q (w 0x1fec137893c8157 0x25643d086650cce 0xb4c0ff82fd0b52 0x494461895d0582) (w 0x9bc5af895a84df 0xc36c89e91296 0x3bc131887f0156 0x1522055c97f1316)) (q (w 0x324a055c0ab0d1e 0x108471f40ef8aea 0x9be5cf89c084c7 0x212413780bb0e19) (w 0x6d449686d90362 0x2ee055887f117a 0x74a137c65f17a5 0x3d0c4a78c2506fe))))) (q (q (q (q (w 0x3a44ed88df129a 0x25020e9ce0b09ae 0xb04713812500de 0xb4c45f893b127e) (w 0xde47a0868086f3 0x74e70586d903a6 0x360c601837f0d0d 0x74e16981d31e7e)) (q (w 0x252a08fc4bd023d 0x253c0ff8b83036a 0xde634786790cf6 0x24341bc8bc5117d) (w 0x1994333867b0ff6 0x74c16981950f42 0x288a05dc0ab0176 0x24bc789870f0cbe))) (q (q (w 0x304440241d381d2 0x253403a835686f3 0x319c1b5868f1182 0x24ea03ac0bb0db2) (w 0x192a05dc195178a 0x1d21abc6531dde 0x39d4585407590fe 0x2cac1ab833504ee)) (q (w 0x3764304860d0c16 0x199c0ff87fb10e6 0x2d7c34088750cca 0x1b64346838f10da) (w 0x218443b800305a6 0x21ac43f8d7d0702 0xd5e4bf80ab00ea 0x21cc3318c1b1bb1)))) (q (q (q (w 0x21f47d88c030d02 0x217c16986d906ae 0x21fc6be837f10c2 0x25fc03a80ab10d6) (w 0x2ac633886e8157 0x1d636c897f00ea 0x15b46d38657088d 0x1d603a898a8157)) (q (w 0xa0a037c2c100dd 0x2934314820519d6 0x38fc58f89888507 0xdf61018b3a86af) (w 0x1bda1bfc3e70825 0x4c470b438199b6 0x1174311438f81ea 0x10861f4896687cf))) (q (q (w 0x11762d985190b69 0x1ef22a4c24d0c45 0x53c43e45a98b02 0x1fee4e98e888e47) (w 0x131a319c68d0c65 0x1ec2424c3f500be 0x3f623fdc8990ff6 0x180401f485f9ae2)) (q (w 0x218e431801a90ff 0x42449c68d16ed 0x19646ad48998786 0x24ce0198962925f) (w 0x24ea4e0c9db1295 0x2db24eec86d182e 0x165228dc69d0a36 0x276c479469d93ca))))))) (q (q (q (q (q (q (w 0x13fe4fb84fe93cb 0x13d20dcc1b903b9 0x12b42da49f7821e 0x1d1619d8744895b) (w 0x288e0d781011b3d 0x1d5a497c92f05b1 0x14dc5284a4d9e32 0x1d5c54987550fca)) (q (w 0x298607d8b5494a3 0x287a539c55f14d5 0xac01f4a1f8342 0x2aa639b8bda9543) (w 0xea61d4865b0df5 0x21c232dc6711449 0x18243b346fb8332 0x20a45728d5b0a5a))) (q (q (w 0x12c454286ff0ee6 0x3d923b3c3390d1a 0x15b45084ab98332 0x1e2c3c44ac1897a) (w 0x15c46ae806d0f2e 0x137450886970f6e 0x2b0434683a508be 0xc2443f46978a6e)) (q (w 0x15262a4864c8f13 0x23ca3c5c9871692 0x1fee5b580e90ff6 0xea2508cf5f0d71) (w 0x37da1d4c3a503aa 0xfbc2f74ac19ff6 0x29843ed4ac58c5e 0x29044c44a619582)))) (q (q (q (w 0x2bf6300895695bb 0x39fa585c60110f9 0x17442e980d91362 0x18c431c825d176a) (w 0x3662dd86791b7a 0x15c587c63f0835 0x2ca62dd8c011f72 0x2d1e16680fd05e5)) (q (w 0x204e16081d51025 0x3aac27a81110629 0x1fac03f839a96cb 0xc3c6124b7782b6) (w 0x2eae5608b54973f 0x278a5e9cfb70835 0x17223c4c2190f12 0x1e2610c8789177a))) (q (q (w 0x20740fb89d31e0d 0x30063468ae515d2 0x1e2460ace3310e1 0x35a3c4cc250626) (w 0x1f644794c1b832a 0x308629b87d8983b 0xb5c16d812b1ee1 0xc3b286ff1396)) (q (w 0x3460c4c318582 0x1e7c6c982fa9833 0x25bc6da80e301d6 0x283c62b8a1b09ca) (w 0x20dc41788350eca 0x14dc16080030d82 0x24f2627c3a50d1a 0x260c17f49c19382))))) (q (q (q (q (w 0xfa4c1c00305f6 0x2c4449e45218a42 0x207e160881e9623 0x90c14c8a210c1d) (w 0x11c43a389fd0ff2 0x26243608511089a 0x20dc57285118d52 0xfc160881f1052)) (q (w 0xc33c85db17f2 0x1e24461895d182a 0x288659b88f50d1a 0x23462ed862511a1) (w 0x288419c8bf9007d 0x2cdc47a8c150cf2 0x28845de89329443 0x2b9466485109443))) (q (q (w 0x1a3440f8829106e 0x144619c82c10006 0x20144fe85170645 0x176c288432388e2) (w 0x27f67198a208a2f 0x37dc07b8915072d 0x28862648a6b1b96 0x23ca1c0c381007d)) (q (w 0xcf48004c158d1e 0x2afc3914c5f8006 0x1a1a3cec79d1682 0x6ac061803502ae) (w 0x115c3ce863d1bc2 0x1a7c4d688f10ba6 0x16ec6e489030c2a 0x10ac4fe87890cf2)))) (q (q (q (w 0x33b201ac4af085e 0x1d743998b571f6a 0x28341c48953126a 0x1a3452880e301d6) (w 0x23bc48083a90a6e 0x23ec00189cd177a 0x27940ea82c10166 0xe263c488b713fa)) (q (w 0x28c0818e471375 0xe2447881ab0aba 0xd447b84af085e 0xd47e28c24806b) (w 0x15745108c14806b 0x19c40a985088713 0x19e437183e915c6 0x311c50687928c7b))) (q (q (w 0x18f44778b691207 0x2ef434389010a6e 0x210c33c89db11e6 0x70c1c488f1006a) (w 0x22dc0ea85bf13fa 0x3a0c48049ad8f12 0x23bc6b68495110e 0x26b447b8d350c2a)) (q (w 0x23c401a884305a6 0x27f40e187890712 0xd43ce803e806b 0xd60e1838911e2) (w 0xf9440b8f870f15 0x3dba1c4c62f093a 0x54c6bf8b5b0c7e 0x30943388b5f0a12)))))) (q (q (q (q (q (w 0x27f433c86e307d2 0xfc1608bbd1202 0x1e2e3c48c151682 0x26a23cecbef0bdd) (w 0x29844788e6f0e82 0x23dc47783ef07ea 0x298462788f08e83 0x1e7409986250c5e)) (q (w 0x23dc0ea87410a12 0x19e433885b70b76 0xfc16088fb116e 0x2ef448087891682) (w 0x1e2c4778c1513fa 0x1a9c6da8d488e83 0x23c429b8c4f0b22 0x44c28385191442))) (q (q (w 0x26ac50d82fb039e 0x20bc41a87650dfe 0x133c4d48575106e 0x18943178cb10a1e) (w 0x1e2c477874115ce 0xfc48082c10d1a 0xd460a8b41177a 0x19e40e188b711f6)) (q (w 0x25fc4fe87890006 0x1646655886e806b 0x80636783050401 0x21923a0c0111c09) (w 0xd4347886f13d2 0x38c0758c5e806b 0x1e7626590068f17 0x313247bc68f10dd)))) (q (q (q (w 0x19e45fc49ad9866 0x145a47bc8f71377 0x230447b803f0d42 0x145e01a87890d1e) (w 0xfa47bc103117d 0x1a8428849cd8202 0x17bc08989b293cb 0x164443649b38a12)) (q (w 0x196c37145918a6e 0x31d41978dfe8cb7 0x35c44024a218a6e 0x13041194a619a52) (w 0x1a5c036807307c2 0x29842c7840d080a 0x26243608d3f1846 0x1e4c1d280030d1a))) (q (q (w 0x21dc01a85db105e 0x2d042c8878910c2 0x1ce4fe851709ee 0x1d8c37c8a1b1b69) (w 0x24d407682f90e0e 0x11b4012865f0982 0x2e344b786a319a6 0x28346ff8c571bae)) (q (w 0x1cc50789911356 0xb4c01a8003074a 0x16443c4886110ee 0x27f428b84f71682) (w 0x19c43858502804b 0x12d437183e91a76 0x29b441c802510d6 0xd44fe85890cf2))))) (q (q (q (q (w 0x145c5a088610b7e 0x27f2012c4d70f12 0x96012807395da 0x5d44c385491979) (w 0x18bc56284a51372 0x43c4eb879d1c06 0x13240398a6d1072 0x2184012886d0d0e)) (q (w 0x1a843c486791682 0x16fc28b803513fa 0x9601a89fd10fe 0xd44fe8b4110fd) (w 0x33bc3a340738a2e 0xe7c43686f31b6a 0x286c21f869f113a 0x20bc41a8e03141e))) (q (q (w 0x97436082cb174a 0x1894318886b0b22 0x148c422803f1b7a 0x21cc28885bb1b92) (w 0x1a34039887710c2 0x70c00186790bb6 0x27f4350878906d6 0x9428b84f7006a)) (q (w 0xc542dd8f76804b 0x9443e868306d6 0xa1a039c789006a 0x70c03986990d36) (w 0xc545d089fd1b92 0xd41b587890d06 0x1ce2dd802510fa 0x2cd46e182e70f7d)))) (q (q (q (w 0x1a0c18a80730c3a 0x21f401a836b0f12 0x21f436585bb004a 0x25b2039c02510e6) (w 0x18bc6e480ed977a 0x3b2119c9fd004a 0x13243024287804a 0x2ef44a4443f9f4e)) (q (w 0x8cc0398025087e 0x2fe4310443f850e 0xfdc00580170896 0x1cc3c48679087e) (w 0xfde14385bb0466 0x370c22b89bb1bc1 0x1e244868c510c3a 0xa1c1198073004a))) (q (q (w 0x2de221fc3f709ae 0x1a7c1e189eb0e16 0xdac0e18589177a 0x1cc4fe8035004a) (w 0xf0c3a08ec68787 0xfdc26b843f1682 0x1e2411982870b76 0x3142119c073004a)) (q (w 0x11f469a8ec70d66 0x37244228b5f1652 0x27f43c486790b76 0x8cc5fc80ed004a) (w 0x1ce03980250cf2 0x3b60128bbd1519 0xf469280d1078d 0x212431c85d31b86)))))))) (q (q (q (q (q (q (q (w 0x3b442284cf16be 0x10bc14385bb1b92 0x27f43c4867900e6 0x1ce01a836b0386) (w 0xa6441a8a1b0a29 0x143c2ba86c5194e 0xc312862f1d8e 0xfc01a893912f2)) (q (w 0x27f43c488cf029e 0x3cc55d40ed804a 0x131c4dc88011d8e 0x2374618423393d6) (w 0xea43f480e3050f 0x24e44bc89491cde 0x26ca14cc1d50582 0xe7c1f78b3f0eb6))) (q (q (w 0x3fc14c86f71756 0x19cc33885b70466 0x16fc33c80ed15ce 0x1cc0a7803f006a) (w 0x944fe8789119e 0x16dc6c3829881db 0x20da119c5bf0ce2 0x195407186c1050e)) (q (w 0x25e44a482990752 0xa1e0ea82c11272 0x189414384c91755 0xd42df823315ce) (w 0x27f43c488cf00e6 0xea44a44233804a 0xa1e49c80dd0206 0x3b4215842f0465)))) (q (q (q (w 0x233c0a7803f050e 0x2a343c4802500e6 0x15cc65c40ed804a 0x22f41d288be8467) (w 0x3b65de80ec850f 0x341c2968a8b0f51 0x235c01a867907de 0x21ac039886d13fa)) (q (w 0x94076887d0d96 0x2b9c74d8f948533 0x21ac54586c10c4a 0x21f4365886d00e6) (w 0x20bc14c802501da 0x84c7d0429993fa 0xa642968d070d72 0x21f43658679105e))) (q (q (w 0xa664fe802501da 0x14b42db8f0106b9 0x70c4c887e10b8a 0xe944fe803506d6) (w 0xfc435807310da 0x94076887d0d96 0xf0c1af82988787 0x94076887d007e)) (q (w 0x1ad422884b88533 0x192c562866b055a 0x18c47b08ae70c92 0xd721e1c6cb0b12) (w 0x18241e1835f120a 0x70c01f86cb0532 0x27f446b803506d6 0xa6601280ed10fa))))) (q (q (q (q (w 0xdac14c82d31f39 0xa663c480ed006a 0x70c4fe85890371 0x21bc264803506d6) (w 0x1cc2df8299037e 0x3b4012887d0f12 0x9443e82990abe 0xe2476340ed81da)) (q (w 0x16fc081879d149e 0x21f407686790d0e 0x943c48bbd00e6 0x2b4428c8f3a8373) (w 0x11dc0d080371d8e 0x18f428189671c4a 0x27ac0a8814d02a6 0x309416081d50ce2))) (q (q (w 0xfc37183e90cb6 0x21f4467814f121a 0x1e2401a89fd0cf2 0x6e40768073004a) (w 0xd659c8025977a 0x34d4318886304b9 0x3ee4166847d11ce 0x3d3c44d8679100e)) (q (w 0xfb459440738b76 0x23040158dc900e6 0x2d7c5f18025006a 0xd601f8bbd121a) (w 0x252a039cb290ad5 0x3e244b340ed9c66 0x5460398d3a829b 0x1c343b28ea309c1)))) (q (q (q (w 0xb943e38771103a 0x54e25e81251bbe 0x24345af86d71621 0xd601a80ed177a) (w 0x20dc31f87651365 0x158c385898902a2 0x1b8c33885031266 0x2be2076c67907d2)) (q (w 0x233c45f81a71986 0xc14012802b116e 0x211427b8bbd0d0e 0x140c2b1865b0226) (w 0xfa45f186e30ce2 0x38cc07641518cf2 0x2f8c5de803502a2 0x106201ac03f16be))) (q (q (w 0x3d72076c3ed1866 0xf942ae81518022 0x133427380ed1f72 0x19e45f186710996) (w 0x203c27988068373 0xb961e78ca90533 0x6a14cc3cf0531 0xb941d982990a96)) (q (w 0x941f283e907da 0x357a172c1b913be 0x12743178b471aae 0xc1447a8be9065e) (w 0x24cc5f186790d0e 0x942af81991952 0x23d42a5801b0a5a 0xecc33c8687060a)))))) (q (q (q (q (q (w 0x98440243899952 0x3d9c13b8ca719c6 0x7dc5a48837068a 0x12044d985ef0eca) (w 0x158c28c801b08c6 0x69c32d8d730226 0x176c01588b71182 0x1a1c1828be3004a)) (q (w 0xee41d980130cf2 0x69c05543c39952 0xb7e4ca82de8157 0x941c483c30336) (w 0xe2617281b90a5a 0xf0e29682df0049 0x14642f78bd31c49 0x196c6b9817500aa))) (q (q (w 0x1cc01588c10f56 0x277c5af8be3004a 0x127c1ec40738cf2 0x1e742ae88431962) (w 0x69c0d287db021e 0xc1401280730786 0x6e44ef86790d0e 0xd4719838905ca)) (q (w 0x127400b4073807e 0x205c00b41a588a2 0x104c20d83b300ae 0x1cc407854b034a) (w 0x6e44ef82e50712 0x1ce7198035007e 0x17aa0d2c3bb16c9 0x13d433884cb1f6e)))) (q (q (q (w 0x19e408781b989de 0xb940878faa85cb 0xb941ce8fb885cb 0x1a1c18281a52016) (w 0xa62172cbe30cf2 0x69417283e907da 0xd471980732016 0x9433c8687060a)) (q (w 0xaa01ac03f17c6 0x17b427b8639111a 0xe641098b5f000a 0x19e440787ab073a) (w 0x252a039cbe3004a 0x696461892d133a 0xf140d284f31ca1 0x12ec26484f5073e))) (q (q (w 0xf3c0398caf0222 0x1ce8058be3004a 0x19e4657867113e9 0x27d2088c07317c6) (w 0x19e40398111073a 0x372a039d00b17c6 0x252a088c43702aa 0x2ce449c41558d1e)) (q (w 0x4944ca870d0bd2 0x233c022883e8427 0x11600188c9116e 0x7cc13580bd0426) (w 0x2ed40c682f3032a 0x17c4619821100b6 0x19d433883c908b6 0x43c5aa84f50372))))) (q (q (q (q (w 0x940aa8e51037e 0x1cc005801517c6 0x44433c8687060a 0x174a02dc0730016) (w 0x2d7c27782eb0c72 0x4462dd86790d0e 0x6e63178fa71c55 0x84e33a84e91fcd)) (q (w 0xb9627a82eb1ccd 0x15ac08884cb0371 0xb9202dc07300b6 0x112088cc251f4e) (w 0x65405e81491816 0xbcc0c681f304d6 0x3bc45da4045824a 0x17400a8679008a))) (q (q (w 0x113c338806300b2 0x2efc182801708b6 0x6fc005867509d2 0x39446ef87c70e2e) (w 0x132c088839f034a 0xf3c03983f507e6 0x945f184bb00b6 0xd47198c9b13ee)) (q (w 0x39444a54045807e 0x974170851a80b7 0x18e44468dc111c6 0x17647385bb0c62) (w 0xfbc2238563086d 0xac4678ed90d1a 0x940d382df00b6 0x22dc347802a80e7)))) (q (q (q (w 0x1ce5f1802500e6 0xa1205ec19911e9 0x2b6423a824d07ce 0x13c2088c62f0bd6) (w 0x19c41798b55007a 0x2fa419781110ce6 0x23d44998d17017a 0x2edc2a9852d00e6)) (q (w 0x1ce33c8be3004a 0xb342668d7916d9 0x3aec56c880f04ae 0x230c7098d170c5e) (w 0x2f62dd80250cf2 0x2f46e4862f00b9 0x19e45af868700e6 0x2aa02ec55317c6))) (q (q (w 0x157402e4073824a 0x1142af810f0a96 0x2312022c035007e 0x253202ec9590056) (w 0x6cc25640ab82de 0x17e02f8504817b 0x117c1eb85771e15 0x12f40a9885707a2)) (q (w 0x257446188f517c2 0x2ce44968959127a 0xc486805b0d1a 0x315402f405b807e) (w 0x11c40cc8a6080bf 0x26ac4e983710d82 0x1e643c987910ef6 0x158c02f83cf174e))))))) (q (q (q (q (q (q (w 0x17e1d2868d0bb6 0x1e9c21481a31915 0x25bc5d38cb508ca 0x1c5c5078c571626) (w 0x262441b882f1062 0x230c47a83a500be 0x24b4499893d12ba 0x17e01280030cf2)) (q (w 0x22dc45f8c21119d 0x13dc02e805f0056 0x38cc022803500b6 0x9433c87b5177a) (w 0x10c2015c03f17c6 0x124414e870d11a2 0x6642bf85e70292 0x23d403d868d023a))) (q (q (w 0x15d449689331186 0x19e43da8bbd1c66 0x16e2dd8be3004a 0x1c5c02ec11d1d09) (w 0x23d403d8989106e 0x38cc49689331186 0x9433c87b5177a 0x31da02fc05b17c6)) (q (w 0x1c5c2c28b790226 0x1b1c54888370eca 0x38dc6fa4111834e 0x16f408888f11202) (w 0x233a088c3c708ae 0x44445b88bf110a 0xb84173825d174a 0x37040e281ef05d6)))) (q (q (q (w 0x189431886391b86 0x148c02d805f1b92 0x1ed43438bbd1c66 0x2d7c5f180250cf2) (w 0x36202dc8e70b76 0x372431c8dc105d6 0x19e40028b5f0d0e 0xfc01a802b00b6)) (q (w 0xbac01d405f808a 0x54c1e7856b01b2 0x24f44ae88c311ea 0x14486805f1296) (w 0x1a1c01585bb00b6 0x1ed47198bbd16be 0x19e45f18035008a 0x87a002c03f004a))) (q (q (w 0x35c46478b9d1a1a 0x1dec3b287171a52 0x2ed401f402b8006 0x1c3c5a1870c806b) (w 0x11600b81508077 0xec202dcb391275 0xcfa02fc0e101ce 0x3663b6874311fa)) (q (w 0x1312088c12d132d 0x4b60388adb1762 0x5460ed88111459 0x2b4a096c0e50259) (w 0x754397416f8662 0x2b4c568811701ca 0x696160800301ae 0x4742ba8cc31679))))) (q (q (q (q (w 0x87e19388368373 0x2cea12bc56314c5 0x268c76542098412 0x2c3a135c11d1c7e) (w 0xfa44228d190822 0x370a142cb5f184a 0xc542088b5f200a 0x4f400282d3166e)) (q (w 0x15aa16fcc25004a 0x218a170c40f0c7e 0x6409482cf859e 0xb844d6841b0532) (w 0x10447a8861705be 0x2cdc69a8db1062a 0x16ec6128b5f050a 0x14169813d0cf2))) (q (q (w 0x3ec3ce4129804a 0x6c0068129079a 0x13c41688840850b 0x134c33c868709da) (w 0x1fec455893a85a3 0x145de890d004a 0xb865b5893a85bf 0xb96798822f1c49)) (q (w 0xb7e4e0884705bd 0x9409e831505ca 0x92172c00505a6 0xb92193c00504c6) (w 0xb3c14282d1166e 0xa1633c86870036 0x34ea086c4cb0219 0xb7a167cbd10c7e)))) (q (q (q (w 0x2d7c09482cf07d2 0x43400842cf966e 0xa141f483ed0532 0x26ba086c2cf004a) (w 0x17c4107822f1d26 0xc54167810d1d52 0x9409e8285166e 0x19e4343800505a6)) (q (w 0x23ca086c6791b62 0x252c49d8b6b00ea 0x2ef44868025000a 0x9459c89c0850b) (w 0xff41428bbd121a 0x941ab8932850b 0xb3e2b18bbd000a 0x1401283571291))) (q (q (w 0xb3c5e78563177a 0x19e414283e90a06 0x4343388025000a 0x5d441b8abc859f) (w 0x38fc06683970eca 0x14645358dcb1bee 0x140c2b18005004a 0x2aa446740cd8cf2)) (q (w 0x7dc032822f0ec2 0x11dc2f7841b1c7e 0x25b40668ec70902 0x1a1c5de8025000a) (w 0x19e41f48503144a 0xfa4281856306ae 0x72c01280050cf2 0x15f41ab40cd8ce2)))))) (q (q (q (q (q (w 0x1401282631296 0x4a408682cf019a 0x24cc71489568397 0x43416780cd0396) (w 0x4a45de8005004a 0xecc2ae84ec819b 0xff403a410d819a 0x3cc41178ae28253)) (q (w 0x133407d89d68397 0x8bc04885f10532 0xb7c1d980ed004a 0x3340948c250396) (w 0xb7c1d989ff0cf2 0x309409480cd0396 0xa141f48d2281db 0x10ac33c8671021a))) (q (q (w 0x33607680cd085e 0xb4c012813d1f39 0xff403a80cd000a 0x3b636b8766819b) (w 0xd5a066ce330199 0x344471410d8ac6 0x148c70388010c72 0x22cc2dd81eb1b92)) (q (w 0x2cdc18a8b5f177a 0x19e4343800505a6 0x26e2094c025027a 0x340058ac1026a) (w 0x1324012813d0cf2 0x44c0cd89a4801b 0x37407d8801098e 0x2ef4066800516aa)))) (q (q (q (w 0x4a400684c9004a 0x2ef45e789488253 0x4a60948005004a 0x344723855d0035) (w 0x4a6193812881a3 0x120e5c32f1e6d 0x65c5e241eb84c6 0x1d413588c2845f)) (q (w 0x266c5cf8005004a 0x304c068880e84d7 0x13240068b9f1092 0x16ec4cd889f127a) (w 0x161a068c26b0cf2 0x2e7c5aa88c301ba 0x24f44ac84c9001a 0x33401280050582))) (q (q (w 0x34671980d104d6 0x3ba423683230d81 0x37aa135c9890a76 0x158c06e86c3142e) (w 0x1324006848316aa 0x1a340028339019a 0x20bc414826a850b 0x1d3c37f87530ee6)) (q (w 0x24f4074899712d2 0xc2ed868d050a 0x33449680250582 0xce44ac895d113e) (w 0x2ef4499800511ea 0xdc2066c0d11c66 0x1bfc47687731052 0x265c29d8533150a))))) (q (q (q (q (w 0x9ae34683390006 0x391c18a8e07072d 0x24f40068a691b96 0xce4600852d04d6) (w 0x19e444f895d11ea 0x9416082d3027a 0x3440028bbd1266 0x38cc06685bb0b7e)) (q (w 0x290452440058252 0x255a006c68d0d82 0x38cc4a58bbd03d6 0x692002c005004a) (w 0x217406b82810242 0xb040d38339001a 0x1aa45038dea801b 0x163478004804b))) (q (q (w 0x294a066c309007d 0x154427786b902fa 0x222c30c83cc81a3 0x2c0438d991b36) (w 0x11ec2ad83fb0b3e 0x199433380d11e66 0x1470586810cc6 0x23c2068c6d718d2)) (q (w 0x2744479412993ba 0xcbc094889310ca 0x3b9411d832d052e 0xcc79786090b9e) (w 0x38b451f803f01a2 0x5434086690cc6 0x316403183cf1116 0x1d436b8365010e)))) (q (q (q (w 0x194c11885d280c7 0xf3400b852500c6 0x1a0433284b118d2 0x21c445800b0dae) (w 0x194c1458ab280c7 0x18c1da8459156e 0x14043888b18b2 0x18e06884b10dae)) (q (w 0x158c34686ed0d7d 0x3440198a3f007e 0x26f447841298dae 0x374094886511e6) (w 0x6c292813701b6 0x182422c8255072e 0x30fc6e986250c6e 0x31642098967046e))) (q (q (w 0x158c002806306ce 0x31a425880751e5e 0x1a0433486671c5a 0x8dc61f40638dae) (w 0x4a623d848118b2 0x104c4b3853f1f49 0x6542ad85b508ba 0x12c40028e2d00c6)) (q (w 0x18e36b8c690252 0xa2c12686231ba5 0x34ec5b78ab30253 0x8dc44541378962) (w 0x6962588651156e 0x206c0d281290c6d 0xd9c23d8a39010e 0x1a0463386850cce))))))))) (q (q (q (q (q (q (q (q (w 0x1463480d100c6 0x2e2433f40638dae 0x20dc4c489330aa2 0x49401f89cb0eca) (w 0x319c634892b0612 0x1b5c2b185890d02 0x3460318f2f10d6 0x24ac7058357014d)) (q (w 0x31a4184803f13b6 0x23bc797886b0ac6 0x18c068892900ea 0x38d4716892a80c7) (w 0x346797886a814f 0x154c3338ccb0455 0x1b5c71686811256 0xc2401f80a70672))) (q (q (w 0x3d52094c30f11de 0x5c42d58b4f0942 0x4a449986cd0aa2 0x31a405380630b12) (w 0x26fc34040a781a2 0x2192068c6cd0ebe 0xddc01941299e5e 0xfc296855301a2)) (q (w 0x12c451f81950b56 0x18c09486d71eea 0x2352068c0a713f6 0x16aa094c30901fa) (w 0x31a425881370a7e 0x2e4a0b8c0050dae 0xb74332852d039a 0x1d9c0b886810b56)))) (q (q (q (w 0x1a3419c86d70962 0x3a405380630066 0xcbc60d403381a2 0x156461585af023a) (w 0x1b3434086630582 0xce06880630066 0x38b4296811f11e5 0x3dd425881950b56)) (q (w 0x18c07480330dae 0xce06880a713f6 0xfc08fc30918d1 0x156449940338066) (w 0x6542d581251f2e 0xfc36b8f750962 0x27ec4788589023e 0x47c716893a823f))) (q (q (w 0x34405380630066 0xcc36b8a988067 0x2cea019c063014e 0x2c7f740639e1e) (w 0x199c6308bf91e42 0x23ac1dc800509e2 0x13dc45f88810206 0x34633d8c08814f)) (q (w 0x383208fc3d5151d 0x155c05e41718366 0x6962af89d8817b 0xfa0f5c31d0ed1) (w 0x1c24460422b860a 0x16fc46783fd037e 0x2f3c01f423780ea 0x390443088bf060a))))) (q (q (q (q (w 0x3732135c6d911be 0x20fc100831f0a5a 0x9ac5e787cb007e 0xa1c720886106b2) (w 0x16fc11b88bf11be 0x230c03a83fd0db2 0x153476c4201919e 0x194c325845108f2)) (q (w 0x23144f68613068e 0x1b6444088cf0402 0xc14131803e8403 0x804461836b13c6) (w 0x8de34788c08403 0x80636c820114ba 0x80426b8e2d11bd 0x27c40308ed884d7))) (q (q (w 0x2ff446081b5183e 0x22fc71f876316a2 0x278c182803f04d6 0x1b6400288c706d6) (w 0x804634820100ea 0x8067bd803e80c3 0x2d3210fc21f194d 0x2b3c01f426b86b2)) (q (w 0x814103873c850b 0xa2e1f18394850f 0xfa14cccd1007d 0x3cd401f410f821e) (w 0x22dc19c810e859f 0x12842ac85b085a3 0x1f6445b42df8b06 0xb96467853700c2)))) (q (q (q (w 0x3bd445b4305917e 0xce43a9430980c2 0x233c29b8101007e 0x23dc06e8061116e) (w 0x22dc5768e588203 0xb9445f806105a2 0x4060808861119e 0x18445b87d9119d)) (q (w 0x4041828a6b0a5a 0xb36166803e85a3 0x2fe2172cdad1429 0x21841978a031496) (w 0xf5427f812505ca 0xfc00288c7117a 0xc16333868685cb 0xc7e01f8a0313de))) (q (q (w 0xc22182c30509dd 0x1a1a184c4bd0a6e 0x14b417280a70efe 0x22dc0d08a03063e) (w 0x22fc01f856f00c2 0x29d443040a78612 0x22dc0d088b9014e 0x18445b860100c2)) (q (w 0x233c08082d11182 0x29e5078be480c3 0x3982080c303007d 0x20a45ca42d18266) (w 0xd6c01f42e58f76 0x78e0f1803e8607 0xfa184c30b007d 0xbb401f430b9332)))))) (q (q (q (q (q (w 0xbc6178803e85db 0xfa177c2ef007d 0xbcc01f41098212 0xbd617a803e85e7) (w 0xfa085c10b007d 0x3d401f40f981f2 0x3f607e803e81eb 0xfa082c105007d)) (q (w 0xbac01f42e985d2 0xc06180803e85d7 0xfa0f3c1e7007d 0xd2401f42cb8596) (w 0xc8e1a5803e863f 0xfa0f4c1e9007d 0x7bc01f41ed83da 0xc56169831483df))) (q (q (w 0x7c218bc2d3062d 0xb4c0fa41f185a6 0xb9e173803e83eb 0xfa193c35f007d) (w 0x2a5c01f432d94e2 0xd261a7803e867f 0xfa1a5cc2d007d 0x312401f434f986e)) (q (w 0xd7e61c803e86b7 0xfa1c4cc3b007d 0x31d401f4395993a 0xece2f9803e8763) (w 0xfa1ddce1f007d 0x336c01f43c39c7a 0xf5e533803e87a3 0xfa1ecce5d007d)))) (q (q (q (w 0x39f401f43e59baa 0xfce484803e87db 0xfa1fac2d310d1 0x2bac01f43f78846) (w 0x103e606803e87f7 0xfa208cc3d007d 0x380401f44239236 0x10c66d7803e885f)) (q (w 0xfa21fcd3d007d 0x2ac401f443b8876 0x1176404803e888f 0xfa22fc2d31db9) (w 0x30d401f42a7854e 0x11e6525803e88e3 0xfa23dcf05007d 0x309c01f44839076))) (q (q (w 0x129652f803e893f 0xfa256c9e1007d 0x3cf401f44b99e12 0x13061698d828977) (w 0xfa263cf4f007d 0xd7401f44d39fca 0x13865d9803e86bb 0xfa273cd39007d)) (q (w 0x2d0401f44e99bba 0xc96169832489e3 0xfa279cb81007d 0x400c01f44ff8d62) (w 0x1456654803e8a23 0xfa28bc2d31a55 0x3a5c01f451b8f6a 0x152672f803e8a7f))))) (q (q (q (q (w 0xc20a7c14f007d 0x383c01f403185a6 0x156e391803e85a7 0xfa1a9c353007d) (w 0xe3c01f456b91b2 0x15be473803e871f 0xfa2b9ca23007d 0x84c01f45779442)) (q (w 0x161e64d803e8427 0x30a01fc129007d 0x144a04129895e 0x4845c844af928e) (w 0x16467598c2e8b1f 0x29540e68c631d29 0xc3c115855f1276 0x16444a6459f86b2))) (q (q (w 0x8ac35e86091bb2 0x253c367830f1182 0x350a2c8c359000a 0x167c2c845bd8582) (w 0x3a47d4893a8b23 0x167e367822b01ba 0x24ea2e2cde70d71 0x1714296855f09ca)) (q (w 0x167c1cf86cf06b2 0x8ac2de875d141e 0x253c18788c103fe 0x2a142c8459f800a) (w 0x8ac59d859f0eba 0x253c18788c103fe 0x9fc1154591800a 0x253c18788c103fe)))) (q (q (q (w 0x3f0c398427f800a 0x253474a89c512a6 0x230416081cf03fe 0xb645c386ac8b3f) (w 0x16f416a81468b7b 0x199c2e9868d0c12 0x7343ae89ab0cca 0x1ec3b087371a42)) (q (w 0x1d8c38a8ecb1276 0x4740ff82c105fa 0x16444ab827f0b3e 0x1d41158005129e) (w 0x9fe3d0830f1182 0x35f217ec1ff0f0d 0x9fc136459184fe 0x276c4a7459f9136))) (q (q (w 0xbca2f4c4af0b7b 0x16d22f5c2cb063e 0x2c5c7798c1f1e4a 0x17ce69389368bdf) (w 0x20b230bc3330e89 0x24ba30ec51908a2 0x28e2310ca851356 0x234c28446398992)) (q (w 0x2ab447081350ffa 0x142c62180168c7b 0xe5c099863f87d6 0x3aac07b8a0b09da) (w 0x3de31c84c9027a 0xfac31f805518b1 0x276433d89230c72 0x3dc07d863d01f6))))))) (q (q (q (q (q (q (w 0x3de53586390992 0x3da1f5c68d1d89 0x34b449440f78aa6 0x251c79788bf0986) (w 0x18e62608f988987 0x24ec6d48fbf1655 0x1b4431c893f0986 0x130e4a38f2f117e)) (q (w 0x130c29083090971 0x18f225cc6d1128e 0x130e3348675059a 0x2ffa069c0d31361) (w 0x3dc6e88cff1c72 0x18fe36b83ec8c7b 0x3b0a325c66905e1 0x14b422e465b8eca))) (q (q (w 0x19d60ea8a0c88bb 0x19e65428a0f0f85 0x19fe4f88e3b0b69 0xdd41ef85691b8d) (w 0x6843b987930faa 0x1a0e1da8ff087bf 0x216042813302b5 0x1d941b989cb03d5)) (q (w 0x26dc3b441eb8ef6 0xbec680831d0cbe 0x1c3c3868a0f1342 0x35846d9871104c2) (w 0x254406e810f1276 0xce46a6431d834e 0x9fc188886e8d0b 0x356c226860e8623)))) (q (q (q (w 0x252a307c3390d56 0x1b2c36b8957123a 0x23cc3408005129e 0x1a5e46086870622) (w 0x255a34dcfe30839 0x1a7e19783391d62 0x1f94111802319f9 0x3f043aa8e570e6e)) (q (w 0x7fc6ec86090d3e 0x253c4608e950dae 0x2554797894d000a 0x19a436b85208047) (w 0x8c1848f2f0ae6 0x19a4185402392aa 0x2302290c6db0a42 0x253c2908f2f115a))) (q (q (w 0xc4454d894d000a 0x162401188f30db6 0xc44634402392aa 0x1fc42f1452192aa) (w 0x2c842968c5a8ae7 0xce43468ae91596 0xc24160863912ae 0x144a781ff18d2)) (q (w 0x148436b88f31182 0x255479789550046 0x178e5f989548047 0x18e60118c1d1295) (w 0x18e468185371275 0x8c2f186671296 0x23cc011894b0c02 0x255c7e989548bc7))))) (q (q (q (q (w 0x1f9477045e38bc6 0x255436c85e28c73 0xdac4aa821913f2 0x2f2c3b845e38bc6) (w 0x252c0d688f314da 0x178c46081ff0046 0x2e144aa8005129e 0x1a8e011894b0aea)) (q (w 0x3a7467e8027075d 0x3d7c44340278582 0x253426086968d5b 0x264439b87f1004e) (w 0x2cec3ae8761150a 0x2554002894f03fe 0x252c57e85e31182 0x35a44ab44c18046))) (q (q (w 0x1a5e4aa84c10612 0x14dc53d83051275 0xc24011894b0a5a 0x252c26087d912aa) (w 0xbba182c6970046 0x1d82260c327139a 0xb2c37345738ae6 0x1a5e36c830b06a2)) (q (w 0xaec42680791e89 0x255a358c1ff052e 0x1a5c3588ac71706 0x226c03a86d903fe) (w 0x8c4a58005129e 0xc4435185e31182 0xc164aa830511e6 0x58a2f1c2cd05dd)))) (q (q (q (w 0x40c7104163939a 0x1a1634288f28d2f 0x23ac4548c610839 0x127402246a38772) (w 0x23ac26586a308a2 0x1a5e34b83b91faa 0x2e62d980b90ca1 0x24401780311c41)) (q (w 0x392c00b40318772 0xfd41cd8683010e 0x92c72386710996 0x92e1dc88a909da) (w 0xfd41cd849d082d 0xee445484cd008a 0x5c24e837e87eb 0x8d4344892286ff))) (q (q (w 0x174425a86430136 0xe7420c841315f6 0xfd471080fb0732 0x152c1bf86971152) (w 0x8d61dc824b0aba 0x152c11a80310d35 0x10ca018c3b90496 0x19c4022837f098e)) (q (w 0x43c5278e210f3a 0xee401885151152 0x1161088ef08063 0x14f2108c68f12a9) (w 0x201211ac5790afe 0x11c378424b8502 0xa060f682f2808f 0x3dfa1bfc6cb13d9)))))) (q (q (q (q (q (w 0x4cc0ac43b981d2 0x2fd41fc415980fe 0x1012068c67b01a2 0x325a1fac3a1091e) (w 0x19b428185ab08a6 0x15e42bf842887f3 0x1421a80d0882f 0x10d671688cc81a3)) (q (w 0x182229c327110d 0x2bcc17940619c16 0x18603088cc8997 0x18603084351185) (w 0x1a2c32a8dab0d75 0x1b4419386bc886b 0x145635284e4899b 0x2a1a030c061046d))) (q (q (w 0x276c01142378aaa 0x28cc2aac44b0a7b 0x15e403a887a8af3 0x2c5c791457987fa) (w 0x15e46a881b51b52 0x6d458b45798daa 0x16ce36a8bf716e6 0x241c2bc868f0b3d)) (q (w 0x6d40e045798b66 0x15e20e0c5510daa 0xc3403045799ace 0x7046a885548b3f) (w 0x155416f88d68aab 0x1a3c2c842df8382 0x37b4494455585be 0x7042aa89068b67)))) (q (q (q (w 0x21642518f388aab 0x251c5e28195032e 0x38b40e082df0daa 0x3b520e0c5550b06) (w 0x235a16fc82d000a 0x24a425784b91bda 0x1a3c29044a393b6 0x14862c0882c8973)) (q (w 0x65c42c88a5175a 0x21ec4a381c1178a 0x18f20e0c4b91aa2 0x38b425c81c106b2) (w 0x42422541c18972 0x14f46f1810108e2 0x11c60e08d510376 0x70422584f3128d))) (q (q (w 0x70436a843e8897 0x301c1fc444b8896 0xfe633686630b06 0x10f41cc81351791) (w 0x186447080110036 0x1af4331866d07f2 0x11c41ac857907ae 0x156436a8da90382)) (q (w 0x241c115826c826b 0x135c4ed81351136 0x1a1a09ac1c10896 0x3342ac832d0cc6) (w 0x70421f89068383 0x1b3474341c18da2 0x2fac3f688fe84db 0x9b44aa432d87fa))))) (q (q (q (q (w 0x9b61fe85510d1e 0x235c08f8f111275 0x241c00285e91e5e 0x70409a832d04da) (w 0x39ec18a843e823f 0x7060df89550d9a 0x2ac0028ded0bd1 0x4d40e0890711ae)) (q (w 0x2ae08f806107fa 0x2ac01181bf0945 0x8e08f806107fa 0x1eda055c0dd15a9) (w 0x6fe6eb83a50c72 0x7060998a3d126d 0x9b60cd811d1349 0x26844e98f171675))) (q (q (w 0x3eec377885e865b 0xfe65c386aa87af 0x11a21ec079111d 0x8620684050042) (w 0x11e08b81210dc1 0x12ba186c30d1539 0x176c002897d0a6e 0x283c4d5898c8897)) (q (w 0x4444c8da288e3 0x14b434587a88947 0x864365837f185e 0x184c3658d848973) (w 0x1a222aac3270a7b 0x8641b58579862a 0xf347ef46398d9a 0x186458d83670016)))) (q (q (q (w 0x12c400286b50b56 0x1a6e36686810cc6 0x1fcc14b8b530839 0xbcc2f28be709d6) (w 0x87419383cf08fa 0x1a04334869b0a8a 0x8c2dc892b0962 0x253c31c85551be2)) (q (w 0x11f63668305000a 0x12c43c08d9d1115 0x194495884d18de 0x88c69082970542) (w 0x21bc002894f0442 0x7343658219060a 0x87438287308443 0x23cc23e869b0442))) (q (q (w 0x25342dc81ff026a 0x24ac2588005129e 0xba435c40238046 0x199c01187ef0aa2) (w 0x219c63486810cc6 0x1b2c002894f129a 0x3e32011c30510de 0xc9c44188db1ade)) (q (w 0x151431c847d0942 0x226c011837f0aa2 0x4d447986cb060a 0x144a781ff0432) (w 0xee47ad884c8047 0x1a7c4cb87570e2a 0x184c5c4893b095a 0x18401983fd023e)))))))) (q (q (q (q (q (q (w 0x21bc09a88f30046 0x15e2011c6cb060a 0xc1410c836b0d96 0x2a8419384b8823f) (w 0x8c4a5830510de 0x1b2c21f411f823e 0xe401e81bc8443 0x296435c888303ea)) (q (w 0x1b2c002832f0d0a 0x2b4201cc22106d6 0x21bc011894b034e 0x88401c82c1060a) (w 0x82c4034039839a 0x19a477183f30472 0xcfc01f84d306ba 0xfe365889b019a))) (q (q (w 0x252c36586631421 0xe42af803f0046 0x1b2c340811f00c2 0xfe36585c48073) (w 0x1bfc4e982831901 0x1eec3d887b70eca 0x48408b899f0582 0x15346a78463134e)) (q (w 0x3a419883370ac2 0x253c0d3890b12a2 0x21bc01c893b000a 0x14b4011894b060a) (w 0x172a0dec32f007e 0x1edc6ae87e50756 0x4842b88d0f172e 0x1edc3f285ca83eb)))) (q (q (q (w 0xc72110cd59075a 0x734304822103ea 0x10ec06e8c930d6e 0x33419f84790cc6) (w 0x242c4a885b9037a 0x47c03081a70d96 0xe449d8005129e 0x8c4a5830510de)) (q (w 0x6f6197803f0a5a 0x1a6407886831a9d 0x253461788870cd6 0x184365832f037a) (w 0x1a1a078c039023e 0x17446d286650462 0x1b2c22b84511b42 0x15346a741bd8c26))) (q (q (w 0x31f46cd81bd000e 0x1e08f80610d96 0x15920dec2c108d1 0x19e43ab870f1526) (w 0x1a220fac0e9132e 0x353c23181f5019a 0x1b2c4a885610a9a 0x24ec08f8061034e)) (q (w 0x252c182886f0072 0x1c4a680f10046 0x6f419340078a5a 0x24ec0788007007e) (w 0xc1443781a70072 0x35a2003c0231296 0x23cc182886f04fe 0x1442044007800e))))) (q (q (q (q (w 0x64201cc06d0047 0x20da01fc57f0152 0x330436140518e4a 0x47e003895481e3) (w 0x4041a7835107a1 0x4cc30341bd8212 0x6f60de81f58202 0x3852110c24100c1)) (q (w 0xd2a118c1050202 0x8c6080823106a2 0x248a120ca570b99 0x13cc0dd827f885e) (w 0xd4417a42838202 0xa0c217880e863b 0x6b408083050462 0xcfe36c83ec8507))) (q (q (w 0x1821aec67305dd 0xcfc4b041e983d2 0xaac1c5437f860a 0x27346dc42ab8dba) (w 0x404141837f0376 0x27341a884e88507 0x3d416682f086ff 0xf4676089ae8757)) (q (w 0xb4a1a9c6d306a5 0x7d41c042d383de 0x24620fac1010212 0xc3415381e714ca) (w 0xff41c780991586 0x19ec28d42a78202 0xe942bb882e861b 0x25ac0a783819352)))) (q (q (q (w 0xd440d683bb06a6 0x251c4578101139a 0x108c153830d126e 0x328a153c283060a) (w 0x15ac563438f9b1a 0x22bc080836b1fd2 0xe1c1658a828777 0x6b41bf830b0716)) (q (w 0x190413f430b8202 0xe1e07a85e284ff 0x4040ac8cf910b1 0xdec13f8937139a) (w 0x7d44a385370616 0xb4c08083871246 0xb2c159838483eb 0x53c0fa89cd05de))) (q (q (w 0xa0c18281010776 0x7d61a8896b115e 0xace09881331245 0x9fa169c3a51205) (w 0x7341698937035a 0x1174030810106fe 0xc1411881bd128e 0xa0c15381f50b7e)) (q (w 0xd4c0a742a790b2 0x6dc13f89370702 0x8c40de8947054e 0xc1408088af03ea) (w 0x406182833f0506 0xbba0dbc60908c1 0x1a3c08041bd8cde 0x20e04180608203)))))) (q (q (q (q (q (w 0x1f7c0758aa5075d 0x7d612c8f431d9e 0x8c62ab84ab1d3d 0x9fe002813118f5) (w 0x2a144d583f91bd5 0x8f611e80608507 0xa9e27b85a107a1 0xdca169c6311cd9)) (q (w 0x1ae2177cd711d6e 0x272a185c7c5195a 0x144a7433f9662 0xdfe0d086fa86f7) (w 0xe0641c81a7109d 0xe160d181a910e1 0xe1e2ac861b0999 0x27d211bc6d1046d))) (q (q (w 0x248a1d7c67d07d2 0x2f5c06c43bb9c16 0xcec1998b930ee6 0x1a3401d8471173a) (w 0x222418a81a717d2 0x14dc457807514d2 0x116431180310fa2 0xff41c6876f0c12)) (q (w 0xebc40581ff101a 0xeec4008061073a 0xe5c1278d25073e 0x3ff40a08c9e8077) (w 0x2a840ea82c100de 0xec2e9806f8f5e 0x202c40684f700c2 0x34941cf839d075e)))) (q (q (q (w 0x229c00289228077 0xe5c03087cd1bda 0x194414b8b3281b3 0x1b042b186251eea) (w 0x1d943b888371312 0x93e34682ff1342 0x1d4405888903fe 0x12c445780050dae)) (q (w 0x201c09280d907fa 0x248a06cc39700c2 0x18dc324438d9c5a 0x95400286d7075f) (w 0x113c2158923072e 0x36440043d188b2 0x14421f9c38d026a 0x71c69283f31176))) (q (q (w 0x201c09a8801072e 0x71e1cb8a0b071a 0xe3440385fd182d 0xe5c0e388890386) (w 0x1ae417487ee87e7 0xcc33186670af2 0x15444578bc718d2 0xff41f988b30da2)) (q (w 0x70c09e83d10792 0x332019c397038e 0x1a3406e80d9004a 0x200430484ef0bfa) (w 0x1a04721888d0cce 0x34941ce86d718d2 0x71c44481c3071a 0x22bc2a98033072e))))) (q (q (w 0xe344038721072e 0x1412a83ae804b 0x30844004033872e 0x1d444480330d96) (w 0x1f44012880f072e 0x10ac1e584a907fa 0xce49183cd08b2 0xce427781a70155)) (w 0x1b640668d791112 0x203c12d8c6714d2 0x19ec2648173004a 0x55c6a1072e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,67),(2,2040039),(3,139104932773974),(4,25389877416323669033009156),(6,37782695453665091498975257),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,1012734087004457316413960527890),(17,12101392912512276561927),(18,1013418227852689540),(19,886472673890805450350734516265),(20,11363505130768278126597),(21,8782592875430665097676256128008217),(22,139102516822212),(24,15369674953),(25,8412670169044252409988),(26,103915527094324),(28,12101392912512411033607),(29,4361215776226697270675838440865889),(31,1288072926284955665),(34,1108012517094187143),(35,1751936540608749572),(36,53330676514869),(37,2069018730951779147328130038013958),(40,3137823),(45,7896161295394677620761),(46,153935990169608),(47,3791296842547965798876687812898302278307586054),(48,1376296),(49,495452590638014502),(55,37885959443480064402635769583994478617),(57,436899747228819481),(58,16711688264),(62,178283314408939000453610389508),(65,84121834545192),(66,7933005263191407755399),(69,74961075566961964868476944),(82,123708816695429),(83,15385021453372368724041),(85,41376582614292294221117257139696410649),(92,77380034118947328836640905),(93,7896161315185148469273),(94,140752589529233),(96,7674638250120938897544),(99,423374100778622995),(100,2150170652589545835751205056823317),(102,136901614182452),(103,734167012603887640),(104,1121520016971981000),(105,7564052382711735812243),(106,10330613570575056158737),(107,292766964483620886),(118,93398707057199236568850485),(119,436899747094331412),(120,549490833733402646),(122,84122639949876),(123,123709488275657),(124,10000425012),(126,117107988783156),(128,12953264180),(130,84122639835188),(132,117108257234996),(133,10000310324),(134,122603935539225),(135,14295408692),(136,46733271146521),(140,1062184593820167800035664404501),(143,16980295766),(145,1711436585125765173),(148,7563957791725995524232),(150,30528070408622418444886021),(151,2211017883516157902312198535028742),(154,16980385985),(155,633901470927279640717079183561),(156,3449191),(157,941305654742876182),(166,1013429776416292997),(167,138548733771828),(168,30528513198035832360042501),(169,309517049565681169678968627225),(170,15034138720),(172,64986551926765506207555719),(177,828750302635163700),(183,2398342471100670410772),(184,136904298954897),(185,137455463973027),(186,1108003719927357575),(187,2695489),(189,1032519373351505834276999733268),(193,3800322039550977507336),(194,1589797059492626440),(195,139103657795686),(199,105562780213273),(210,139102516748421),(219,8117504253867792105581),(220,6510215193),(222,1130506872912248884),(223,31133566511757490439618580),(224,9150584977884982599752),(225,12886237208),(229,9445602261634254348321),(231,11363757328498919055401),(232,3984960646211441106985),(233,309514329408655926586499080214),(235,13134536697925339521029),(238,9187478468785342161058),(239,10773348923201055662084),(240,10773348927599706152964),(241,95119098552372),(243,92919806599220),(244,125905154768936),(245,1072093554632549874460981985302),(246,125905692565556),(247,125905155432500),(248,774711505958502453),(249,1026915284316102788),(250,3800484189480675614761),(253,2150190453584585897409895756611588),(256,140754199715892),(260,6287809451250094793243592747188230),(264,2031830),(265,71637304380335269904613428),(266,126455112851590),(267,126455515504777),(270,8412710709691397251270),(271,60479649521689),(272,828759099466383400),(276,77379554359465331444269218),(277,136902151184436),(278,29319144643049885891084313),(279,46732801155089),(280,1153045213423870105),(281,123314344747337199144050754),(282,32040076422542922892279874),(283,139103322087612),(286,828753601908244520),(287,170431215198249),(288,881489781753500150139776958500),(292,3449113),(293,4095636594410358407207),(295,5192913420684143852057199284371478),(296,1564845),(297,2535563670948496279326200072478766),(299,1121514519010656351),(300,107598198429891477224464425),(302,102266259734690),(305,68725986730009),(306,1603336999258267693),(309,9445872497405590012097),(310,53329870921748),(311,27808430027330176501858324),(312,1441187618443624493),(314,138554371768461),(319,1121514518138265747),(320,8449455560357066211380),(321,126038375953625141144420405),(322,846777896961876020),(323,2150190459327278751536607739977749),(324,62871743399174749788635270),(325,7933032307332046069895),(326,9445602263833211363488),(329,25637544061),(332,120960709206068),(333,980563370873363775201135149088),(337,32038674262801896899411984),(338,11216408561937858002960),(339,69823399088004176815374468),(341,8301904131263823208608),(343,8818579612809165349060),(345,1117010915356762244),(350,1711436585126027349),(354,51177427936563469212387987540404125700),(357,12550823988),(358,12013690932),(359,123709488275508),(360,8523364153085175996551),(361,1040449724912885926),(367,119860593524838),(368,529902414494705247877689942041),(369,936859236700463249),(370,15938549880221713530900),(371,103916265316404),(373,101715899752500),(374,846777896962129972),(375,123624471449220305413021728),(376,828760198978109492),(377,846774597487591476),(378,846777896022474804),(379,15237560097920201842711),(382,67077592113193),(384,106115288604724),(385,12684992564),(386,14362550358),(387,1022575953061265276101084954668),(388,136901614051380),(389,77380587624847383616626876),(390,136903627644980),(392,1121513967912951894),(394,864792844556238901),(395,1116998273120665653),(398,869295894159327284),(399,12685107252),(401,139100906020916),(402,623988277804234894565006475317),(403,16980090932),(404,1153060609606721729),(405,9298267022916855414939),(406,227057338851375),(415,67076517961750),(417,262470492295739760873408970758),(418,292760366608547862),(419,1139536612759576738),(420,9445602261634053832756),(421,846777894210412596),(423,968391031027605556),(424,12953559092),(425,9334921797191058325556),(426,15369609379),(427,68725785403417),(429,8449437545956878884916),(430,1022420481855356980),(431,1022420481855488052),(432,139100905914530),(433,8523413693781125963953),(434,1573055),(435,1035950524204638342),(440,14020966716627682336813),(443,563000535318700064),(444,274849892430330135542183084076),(445,136903559790678),(446,170427859460103),(447,123155503390753),(448,8264825971334438985744),(449,841831266642862133021270769670),(450,1008889883777048593),(451,139103321825332),(452,1022418281489924148),(454,1013428123457339524),(455,1400676115538296873),(458,139102516822068),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,1153045214564941969),(468,3726625148993387438100),(469,828752501658509364),(472,1032498819066385770107799896116),(473,1026937826451808308),(476,84627943648315083336130577),(477,1139528913023713412),(480,60480052568105),(481,9187347846801478811700),(483,954875284611965060),(485,1026937276696404100),(486,1026937276964839556),(491,435607954788752551007933974169184330989574),(492,968358592548855860),(495,4638699297136557733245304599129342490255392809),(496,12027736550504854511622),(498,1031425481684066356),(499,1135037413527888044),(501,115457027923128061063020588),(502,1153058408234164276),(504,999917328669024391),(506,12101501008251732959302),(507,990910129816936500),(509,139103590686772),(511,6308091860250353609142682482032660),(515,56631157473327),(519,140754468692020),(520,1121513416210718772),(522,75264118773201901591314632),(523,1837526928459399234),(528,1040449725382860933),(531,1108007568822427783),(532,15053020595190753755202),(534,923326993851793540),(536,6789122479187865673780),(537,932334193106534532),(538,107603732989098573951705156),(539,1121518367436087494),(540,986377388634980484),(542,2693517391279912386577),(544,4612235513113841639501),(545,106390084249001693230407705),(547,139104999972916),(549,1135034113918247005),(553,9335174023512558469172),(554,1121520017039089871),(559,8264825944947502260245),(565,4990042279903893536822650238845076),(566,14020088513049668362285),(568,15385147566806989971524),(569,1139540462862303419),(572,1112492474402766900),(573,6789185535631103828020),(577,74659618924862195027443764),(578,8781663611061588770958),(584,562985691508899862),(589,1153045214430683343),(591,1139511871801598004),(593,1031444175261040773),(594,103366442246196),(595,5699991000398908616757949973831705),(599,14227914836),(605,139100570148916),(608,1139511872741122100),(609,68010010372119423100321844),(610,11363649242107861958661),(611,1031448572971753524),(613,841856052795360005665344487476),(614,1139540463198109748),(618,3468280652822080782356),(620,15385147574503101579341),(624,1031441425005322292),(625,115464959982556156892053524),(627,4361203381411245748106015319760948),(632,136903627317300),(633,1121520016703365172),(636,4501501001627026997318),(637,56630687973417),(638,1040455223410761924),(639,9482766002593492795444),(640,9445867998203673673839),(642,122060220711062),(645,1013428127551529110),(650,102763306844201000429395988),(651,9297843628468399939605),(653,136905708019764),(654,15385147566807593812028),(655,1108012517295775942),(656,9150598493086072553676),(657,127008962699471),(659,9150274191577006022788),(660,64987179291709345937670289),(661,37783433323410446352719904),(670,1139547610291863716),(671,9187491964739139141684),(673,463906498498732040),(676,71939794170730649237487668),(685,138546787024920),(692,1585320401255964704),(695,127008962355252),(697,1400687111460151334),(707,120960574963764),(711,1261030437329993735),(712,1121513967912140825),(713,68725986607129),(719,106115288473640),(720,1040449724912705683),(721,102266460979345),(724,9445746396616426447049),(728,1013431976714698945),(729,64080447601123426092523545),(734,126458199326805),(736,175926222905361),(737,126035128835760413234176053),(740,9298280511169976664088),(747,139103590449315),(752,209461327659033),(755,292760365736050696),(756,126458200227942),(757,102815344263220),(759,9445849982156366487712),(761,84633957858827069777190932),(762,8781690632659889864870),(763,15384967400829514850329),(766,959356339216719933),(768,68725986828341),(769,32644723813294625893433412),(770,117112082825369),(775,940944446718709452740103675948),(776,1639378441399271468),(779,15089999660526313381934),(782,1117015317967151310),(784,126035128867268016761905172),(790,1648378493358686254),(793,563009331411722265),(794,228705331224617),(795,131407076245678),(798,1139534415213011132),(799,1121520016703037492),(805,1112490274037334068),(807,9445795929614452318384),(813,238051179962393),(816,175926222856209),(826,126034243351505880654192681),(827,69823399088010775026008198),(828,15384998935372755279892),(831,77380587624853981290430624),(839,87),(840,46525130010744942251767835077227315225),(843,125908377215129),(846,495449291633688608),(854,626472923960237088602732372021),(855,549499634591768623),(866,60479649620016),(882,12130544221903226470881691335905116169),(884,13134644785966536564809),(885,2629913),(887,1823994134176776196),(888,1842008532686258180),(890,15385147558008749203476),(891,118211795779732),(894,391859901523345433),(895,3547445),(896,154484739457046),(897,139103724937380),(901,15034212557),(904,2398292919958219440148),(906,3514649),(907,3547417),(908,3189150858733708117910822758813858586238697476),(909,3318043),(910,3350811),(911,3383583),(914,3547423),(916,3252517),(918,2398261398059832492049),(922,3800322039550977507350),(923,3481897),(925,3547433),(927,12986944723789791436832),(929,1819512527466643500),(931,14942340130748496445506),(932,56631359103001),(933,1013431976714641553),(936,62870046267194771252543621),(937,4612100396326377136148),(940,3726625148993387438105),(946,3547447),(947,93398965311616268502573109),(948,37480611392548597437677612),(949,557140121105158536195325837472),(957,3547457),(958,1040455222470844551),(961,29058572326),(962,123709354033348),(963,67077592113190),(965,309517049491786097645614063637),(966,108211847827261846859669536),(970,15385147558010427047996),(971,3481929),(973,1896082519909613618),(974,14698586260),(975,14610298737421724516418),(976,16712122561),(977,871594416375427377095636434969),(978,3318109),(980,67076719607873),(983,1026900988382969956),(985,15384967400829044949012),(988,1787965337157812228),(990,1153045214564942025),(992,1261048029516038151),(996,549710364806472495737670254724),(997,1153027620096901265),(998,900800198816596040),(1000,954843394345042004),(1003,968389928563171462),(1004,68725987049537),(1005,864771401797632064),(1009,3449189),(1010,3481957),(1011,2924825),(1013,720660063086321797),(1016,3481959),(1018,32947139744644019507281964),(1024,1134987379439861884),(1026,4095636594410358423596),(1027,963850593599782998),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1033,3726683693039764185108),(1034,8458666062551773356830278761873428),(1035,127007486189734),(1036,15385039458423552778281),(1039,1950094376806293545),(1040,120960709206169),(1042,27716730902),(1045,170431215231017),(1046,136354073264332),(1049,495449291633590304),(1054,1031448023216103557),(1066,968388282584014983),(1070,563003284097769510),(1075,463926290513469465),(1084,121504222945345),(1091,9335174023512558469308),(1093,123708548612232),(1096,139103322087600),(1098,25637544033),(1102,8523427206229543993549),(1104,1139534415213011092),(1105,14647097636781151133702),(1106,16980222145),(1108,125908377215139),(1112,1013420428889301125),(1114,69823915677937124003561619),(1125,126457260597391),(1138,12544240880419607224340),(1140,17613995112394178078243424549562654726),(1155,16644751572),(1158,138552828133500),(1160,8043748802220925706402),(1161,139102651064473),(1162,1040449725516685447),(1163,1139534415078768836),(1164,8412670171246765342852),(1166,4612149942519683522601),(1167,20804157465),(1169,136349240836228),(1171,1585388571379613728),(1177,138555176222816),(1186,881501563282706316697627066372),(1193,1387177408666705956),(1199,1720442134777831503),(1203,114362699792517),(1204,126034243319974085320417305),(1211,435579043897361968613270922097335309008913),(1213,2150098845719447346883892655210500),(1215,16711688345),(1216,1139548160517644476),(1217,11437458731452430729220),(1218,2892057),(1220,25636610142),(1221,16711688244),(1223,25636356179),(1224,3416421),(1225,923334691372802184),(1227,1387155418501259289),(1232,3383607),(1233,2547993),(1234,238708374114582548),(1236,25636610145),(1237,3416445),(1240,923346238124015764),(1242,3210116313278843133972),(1244,1108003719927685270),(1248,123159665344608),(1249,106115221495971),(1251,138003474981012),(1252,19931643929),(1253,20804182038),(1254,10268876852),(1255,12986944727637813633041),(1256,3210116313280722411545),(1257,3383679),(1258,3137917),(1259,117112082899092),(1261,712789),(1265,101709120864280),(1266,563006032876838953),(1267,1067469668241670228),(1268,16711868609),(1269,9298127371192272715900),(1272,1153045214095073440),(1273,3468402264857574031380),(1279,112713432334472),(1280,1724931989905735712),(1281,101715093651496),(1282,549490835948273696),(1284,463918595072901145),(1285,1335320),(1286,15385039471619370197028),(1287,3416405),(1289,139103590695108),(1292,1040457422434017446),(1293,3514721),(1294,194068164870176),(1295,53331683188784),(1298,1040449725517078678),(1299,210022761750653),(1300,1927609368179343420),(1301,3449173),(1303,9335092958719869878472),(1304,29319919442340773223342088),(1306,170431214952489),(1307,67076719509569),(1309,25636610158),(1313,210560839188512),(1314,549499632041197600),(1315,2629943),(1318,11400542751698107121737),(1320,93394131706165425517174820),(1324,1153060608197492924),(1325,262470492037476332793191841836),(1326,140754200223928),(1329,1121518367436087446),(1330,7933005284632488460420),(1332,16711868600),(1333,120960709206164),(1334,1441205211434917905),(1335,1035942826683719814),(1337,139102651064468),(1339,23690453086),(1340,563003285909930016),(1342,139102516822164),(1343,3121509),(1344,112713432350856),(1346,3416373),(1348,140754468577468),(1352,495447640419729440),(1353,3514709),(1354,9297843613625530097688),(1359,623997649082526971363319152826),(1360,8412152194057900466201),(1361,8449622213886123122823),(1363,25636380763),(1365,25636356147),(1367,15384967400829514850324),(1370,1071980420332527792),(1372,3468280652822080593940),(1379,9445872482560236716185),(1380,1288081174836748302),(1381,292766964483670048),(1382,1391681012522254396),(1386,292766964684947476),(1387,3925101313739088702876491449669232917922283552),(1390,21542969438),(1391,7416311777694326096017),(1392,169882935853116),(1394,208915598639164),(1399,1139516820946182196),(1400,9187433413538822389784),(1402,1441220604597805088),(1403,828750302635163781),(1407,37783433282875301464260644),(1408,13134568225872584286281),(1409,15385071002865149583433),(1410,68725987049552),(1411,564564738657337360201624387716),(1412,1117016417478811854),(1413,9297843613623650787352),(1414,175928370536496),(1417,3449161),(1418,29319919473868721810046984),(1420,29319919473868721944264712),(1422,8539156908491013134474557767491606),(1423,3137847),(1424,67076517937190),(1425,307042075775556673538286297134),(1426,292756517445337105),(1427,95668719894569),(1429,463926290983329833),(1430,1819512526996881452),(1431,14021128846212858257453),(1436,68725987008537),(1437,20804182054),(1439,13134536697924198768681),(1442,25569501281),(1445,1261030437330010129),(1448,3514711),(1450,8412674679794329354372),(1451,10920927384338698674214),(1452,27717787773),(1453,68725986705446),(1454,25636380731),(1456,1387199398496583700),(1457,13134568224770857803817),(1459,3579091739246523285536),(1461,4612122914324849532953),(1464,1040457423105220809),(1466,4612235516959917572128),(1467,522459663977772105292355616913),(1468,8523395679379461947524),(1469,423374102456385561),(1470,905324690909896837),(1471,990895282450432021),(1477,1139548160719028412),(1478,12544240884268099321929),(1479,1711498158918287452),(1481,567044848352607465658708041748),(1483,1787965337627713540),(1484,990895282383364229),(1485,193520556802073),(1489,4612100396326712680473),(1490,9076816018191838306482),(1492,1783483730447679532),(1493,8412674679794732433556),(1494,139103322226833),(1495,732948758531360015135107252228),(1500,1333088032240345093),(1501,117110337724468),(1504,15053034108739421585474),(1505,23689838630),(1506,46732801212441),(1507,16980582646),(1509,27716730918),(1510,9076798001593969721415),(1511,53332018634777),(1514,170431214927919),(1515,14942245541958624911366),(1516,20804059161),(1517,10920927384338228887560),(1518,1031448573777313925),(1519,171154379704025096),(1524,563000535318757408),(1526,76473081477297478796124348),(1527,91817610321970),(1528,20892868616200),(1533,10920801280799883444249),(1537,9335083936125573103778),(1538,1607853794636169276),(1539,1040455223410835663),(1543,1153027620231151761),(1544,33551491928950896100589612),(1548,10201784453),(1551,1153045214363574432),(1552,68725986992193),(1553,309521885785499986357414895657),(1556,1878056575655616589),(1559,1153060609606852796),(1560,1072088113691598361382319587346),(1568,24181209923189713613799432),(1570,1040457422433992870),(1571,12101501001654058950673),(1573,126455716831366),(1576,981902380739707084),(1577,8301827554674377588872),(1579,1878069770868924493),(1581,1153045214429700129),(1582,2398261396959851085841),(1586,680096876355780640),(1587,17181909207),(1588,16711950520),(1590,35736678244360),(1592,32039670540121858879045636),(1593,27808430103891370167140360),(1599,9335065927774914527408),(1601,1261054627055607827),(1602,8412670171246765449352),(1603,28992028766),(1604,53332421550112),(1605,123622995615123215392964633),(1607,20803952659),(1608,1531277205727518788),(1609,3579091739247865233428),(1610,414377897109954580),(1612,6308716582),(1616,307041169708493863709275947074),(1617,1612345298024710185),(1618,67077121941551),(1619,25636487265),(1625,4612122918173676929041),(1627,9150490364358582894632),(1628,123314344747336099095494722),(1629,129671387903038291399876629),(1631,237502900961340),(1633,23690199062),(1634,3579091739247529689110),(1638,563003286044246048),(1639,208915598762076),(1641,1711436584052072507),(1642,235851754471456),(1643,136354073288905),(1644,210014908588079),(1646,210013029539887),(1647,18857902102),(1648,812187196989031197201966637124),(1649,25636356155),(1650,37480722203628425615786028),(1651,37480722203630075017445425),(1652,14610375307411482837058),(1653,210027525054511),(1655,1531274456948449348),(1656,262470492148165809933201719312),(1657,1040453574143393993),(1658,1639378441399271473),(1659,20804231206),(1661,307041169708493863709477290050),(1662,13134545706772720951337),(1665,959382179619250228),(1666,1010196854899879905402200621122),(1668,463926290513526825),(1672,11806479192864682352657),(1673,69520318740568766043987993),(1674,3800358069446904061959),(1675,1008926177124515936),(1676,1071983720276877513),(1677,168797668150216573936684183442075429158916),(1678,990910129817288852),(1679,14094897806459651350560),(1680,10920936402532599889945),(1682,108312969494662),(1684,1441220604597854240),(1691,14094897793815267631136),(1693,8412670175095459225798),(1695,210014908981327),(1696,25636487227),(1698,563006584780038169),(1700,269902968788186869195566759980),(1701,14905446628855839596585),(1705,2398292924906894262280),(1706,208919893876828),(1707,130855843766437),(1710,14610298741271156064322),(1712,2398346963153747886100),(1713,2398346963153747869704),(1714,139104865722574),(1717,29058449433),(1719,1153060608197230779),(1720,1441187618040913952),(1721,1040453574143418569),(1722,238051180060713),(1725,463893303755218952),(1727,1040449725382860936),(1728,12986944728737324933137),(1732,9076807008792956420246),(1733,8117490733720645304465),(1735,106389051217826614702506001),(1736,14942340134597927993410),(1738,17181909203),(1741,1153060609606852828),(1744,139103590449316),(1746,1153047412648550576),(1748,1153060607929049303),(1753,10330613566177009647636),(1754,1585320401323024457),(1755,1153060608197230756),(1756,828750302635262087),(1757,990912328840544404),(1759,1139547607808000064),(1760,129757876101284),(1761,129757876101316),(1762,1108003720128938134),(1765,120960709206212),(1771,12544240884268099248148),(1772,486445391383273513),(1778,175926222913561),(1780,1261025489527685125),(1781,169328817643540),(1782,463918595274252313),(1783,1071983720075550921),(1785,1914069978505052168),(1787,120960574963845),(1788,139104060408001),(1789,9335115471767049961634),(1790,140749300408401),(1796,210015110307927),(1797,16980582615),(1800,227055460081689),(1804,20804984882),(1806,11363757346092111798297),(1809,1040455223410761861),(1814,16711950551),(1815,122060220711091),(1816,436900847075991577),(1823,20804182041),(1825,139103590695076),(1826,5839167526),(1827,14765695123),(1828,122060220211335),(1830,1153060607593439420),(1831,138003609215111),(1833,423365854911217686),(1834,69518621680665625080029209),(1836,175926223011865),(1837,1153045214430625945),(1840,1040449725718405270),(1841,1013428127551135879),(1842,990879889287708733),(1844,720660063086346249),(1845,1040455223679312073),(1849,9150485837116099338265),(1852,1139547610023649464),(1856,567044848352715553701045698645),(1863,1157562007659970644),(1864,136349710721158),(1868,563009331411779616),(1872,8191322730618124664967),(1873,10330559509787341668357),(1874,1648378493358686257),(1878,188022327492633),(1879,13134536681430517702697),(1883,15089914069593136472110),(1884,10920927384338698674184),(1885,1108016365720846471),(1886,139103053307988),(1887,828750302635253896),(1889,170431214854169),(1894,28412966877232324765974536),(1896,58033826394326647114735641),(1897,170431214854166),(1901,14905446628856040955950),(1907,9445746396066402181280),(1908,14094753691269427855407),(1909,136903627399292),(1910,864770299802419233),(1912,1108012517094187174),(1913,136354543149262),(1917,6510272597),(1918,53332153114649),(1919,609136323133138821465012076679),(1926,27917697046),(1930,123709890871443),(1933,125907840344228),(1935,391859900852379673),(1939,71946493676246669232047892989447651334),(1940,2535563671855448907461402672087084),(1941,1153045214430601376),(1942,1153051260737888432),(1951,16980418723),(1957,1139547607807819828),(1958,1117003218775326857),(1961,11474338740140002156585),(1963,633901773380108966464039813282),(1968,140753327480999),(1969,463926292661051433),(1971,423374103127572512),(1973,139104060399804),(1974,463924093772177449),(1977,1261089810957910024),(1978,1121520017173192864),(1980,1121520015763038241),(1982,1153060607593136290),(1985,1139540463332327612),(1986,136349642924065),(1989,9150413810862572880006),(1994,1153060608063275196),(1995,562985691106246678),(1997,1026935627428962436),(1999,1153052360450777233),(2001,10920801290145732263953),(2003,1031444175731146949),(2007,10330505479785952755729),(2009,1387154318989631524),(2010,170427859460137),(2016,1387164214594281513),(2019,9445804952207943655600),(2020,1117002668414541833),(2021,15200572009439448866836),(2023,32038895664264827327799312),(2029,125909249695949),(2030,8302034753246813429905),(2032,12987070831176427577376),(2036,17249050688),(2042,118211795525765),(2047,1153045213960839328),(2055,8389320742),(2056,14056905429558061867081),(2058,999917328803684502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2670142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c055806f00c1 0x144058025101e 0xe5c40388af0066 0x201c1cb88af1dd6) (w 0x1be4bf89228067 0xce1cb8033019d 0x3952055c0cf072d 0xe5c45780cf800a)) (q (w 0xcc012880f0156 0x2ae18789c28067 0x201a06cc1a71d31 0xbc465d80cd0076) (w 0x374074882f104e 0x18245c984710d4e 0xd542e9813d078e 0xe5c0e4839f1416))) (q (q (w 0x203c3e885370d1a 0xcc7218801004a 0x36201dc39d1a4a 0x9440785d30c12) (w 0x282c05588890bfa 0xcc7218801072e 0xc52012c39d1a4a 0x201c6338a690db2)) (q (w 0x202c01280611bda 0x1f340028a0b027a 0x9601983971152 0x132433d8a9f02e5) (w 0x18206cc00504b6 0x2eec0668a0903fe 0x36440383d51416 0x202c1ce8d251c86)))) (q (q (q (w 0xe5c45487cd000a 0x248c01d80250066 0x135c75e8dca804b 0x1cc4074033804a) (w 0x199c27689170a5a 0x9440388af178e 0xce01981c31112 0x1f444ed83bb100d)) (q (w 0x9aa019c8010066 0x225c36980251d7a 0x2bba01dc0331002 0x22bc03a87590456) (w 0x184055892280e7 0xec037880d00e6 0xcc01285d70f5e 0x37413640339002))) (q (q (w 0xe6c012802c8077 0x3142016c8010066 0x10b421c802d0776 0xb640080330866) (w 0x1872019c4071db5 0xe141c0406f88ee 0x2ae002841480e7 0x14fa06ccf3f1805)) (q (w 0x6ac3f54173836a 0x71e215889c8387 0x1fd20e4c5590999 0x3dc63f42558bf2) (w 0x9ae01284e684b7 0x322174c6290d5d 0xe4402540c98726 0xd562fc8d488097))))) (q (q (q (q (w 0x4621c0c3390c41 0x1a3477441198ada 0xe460d58b76870b 0x18205cc4b70171) (w 0xac403043138626 0x78e0f180608563 0x18215bc2b700c1 0xc04030430f861e)) (q (w 0xae615c80608603 0x182154c2a900c1 0x25c03040938126 0x26604c8060812f) (w 0x182046c08d00c1 0x79c0304087810e 0x82e105806083cf 0x182106c20d00c1))) (q (q (w 0x794030420f841e 0x246048806083cb 0x182066c0cd00c1 0x8ec03042398472) (w 0x85610c821480c3 0x7c20f9c21903e5 0x86418c41f18432 0x26e10c809a8477)) (q (w 0xc5a18ac2190629 0x7a42ea42198432 0x1a043218412862f 0x9ac3ec43198cf6) (w 0x203a1c9c02d04d7 0x202a1c6c393071a 0x88c0fb8c451a42 0xe742ea81cd0732)))) (q (q (q (w 0x404406807b004a 0x202a1c9c38d0fb6 0x2f6476181f7188a 0x1cc44d08101101a) (w 0xe641c687db0726 0x175413981f0871b 0xe741c682738ba2 0x74c3e8438d804a)) (q (w 0xb428680ab0226 0x19ec219839b0732 0x248c2ea81cd0b0a 0x10cc21c880d0336) (w 0x9418b858907fa 0xc4c34340ab873a 0xe3405541d38cf6 0x10cc21c8e2d1a2e))) (q (q (w 0x174418c87cd085a 0x941cc8923073a 0x13c413981d28157 0x941ce89230156) (w 0xc6604c84188157 0x31a21c6c06d12f5 0x1f643ed43138626 0x18143e8853712fe)) (q (w 0x4f450580250736 0xb44918313101e 0xce459587ae8627 0x94016830904e6) (w 0x1f6c002880b073a 0xe4e189892312fe 0xc4c4bf891d0fb5 0x1b5c40780051016)))))) (q (q (q (q (q (w 0xb449183930d12 0x13c477d88068627 0x203c30287d10626 0x941c986890dae) (w 0x4f44918a0b0736 0x2dac076880e8627 0x203401680750fb6 0x3b649187cd0626)) (q (w 0xce43ed80751245 0x7543ac80ed05ba 0xc4c40680e9005a 0x3b413987ae81db) (w 0x1752076c39d004a 0xe7401280ab038a 0x2c0428a89688157 0x264450780e9074a))) (q (q (w 0x2c046fe840c838b 0x1edc11087e500ca 0x6fc6eb8793039a 0xc3c36c83a5038a) (w 0x14dc3ed82b700ea 0x2034074802d16d6 0x6fe002880b0626 0x1b5c344830f1da1)) (q (w 0xc4c40681bf101e 0x248c07680ab0f5e 0xce45f4802c8157 0x319c36c87db034e) (w 0x203c6e5852d005a 0x1f4426480250f0a 0x2ae189880d0156 0x89c1118b2f1f9d)))) (q (q (q (w 0x6fe055892281db 0x9436b8d950f09 0x2ce440641c59246 0xb40e2880f0626) (w 0x27420e2c1bf100e 0x1b641ea89b50396 0x201c15b830f00ea 0x7143e880e9037e)) (q (w 0x144058313101a 0x6fc78f88068397 0x20340e287d10672 0x72c3ed802d0626) (w 0x2e61b380b88397 0x12c420e82af0826 0x3174407801d0dae 0x1f3403a87db16d6))) (q (q (w 0x9cc3d7875903aa 0x3a449180050396 0xb40df81c50fa2 0xc4c406839d004a) (w 0x104c05c809a803b 0x12c4066841d055e 0x74189802518d2 0x2032012c6d7000a)) (q (w 0x1a2204dc313019e 0x943e68ded019a 0x203404d880f0dae 0x14405801d0626) (w 0x1f6a012c92309ee 0x38b428d880f04d6 0x201c33d801d005a 0xa8a012c923004a))))) (q (q (q (q (w 0x26e236802d99b2 0x2e615c81b318a5 0x12c46bf40cf813e 0x4a615c8128837f) (w 0x71603a8dbf1201 0x16620e5c5751c61 0x972113c59b0466 0x28da119c2b10552)) (q (w 0xcdc32a8ce50912 0x324459f8b630a6a 0x264450688190b86 0xe944b08003141e) (w 0xe941ef426b83aa 0xe345ab427392ea 0xcdc13942af97b6 0x123c67042738662))) (q (q (w 0x43c78273083e 0xabc0fd8793074a 0x38c19883370e66 0xe41d480eb12ea) (w 0xe944ba8331055e 0x1ccc1d480eb01c6 0x8c11140398f26 0x8e3c9873300da)) (q (w 0x31c465c8a4d05ad 0x352c24784650586 0xe9475c840d0812 0x3ac377800103aa) (w 0x1842036c3a901c6 0x9645b183e1083e 0xb5c3aa8a510fca 0x7541d282450586)))) (q (q (q (w 0x2cfc2db85f083f7 0x3f041d287550fca 0xc141e989710cfa 0x7ec15781f7079e) (w 0x228c3fb80010f1e 0xe41d281d50046 0xea407180eb0e66 0x2e320fdc00312ea)) (q (w 0x1f943db87551f66 0x7ec65c8ce119fa 0xea4000878f0802 0xe940ea802300da) (w 0x25d439987930072 0x3abc16b406d8006 0x1eec3db86ff0fca 0x12246388cb909ba))) (q (q (w 0x4036840507ea 0xc3c980390046 0x3ac0ea83a512ea 0x296201cc26b0752) (w 0xce46f5406d9fd2 0x88e04c841a83f7 0x1762135c5830a41 0x194a139c615077e)) (q (w 0x12ac30a82b70dba 0x30c02980be855f 0xac6087831c80a7 0x21e04880870049) (w 0x2462848a8109a2 0x3f1a16bc3c50ded 0xed44ff43138902 0xd9e1e2834e863b))))))) (q (q (q (q (q (q (w 0xe3611086450ba5 0x15602a80591b89 0xecc16681e905e1 0x312c11e40599406) (w 0x73429e423d8442 0xb6416d8963065e 0x352a16cc2c103f6 0x18a451d42db99ee)) (q (w 0x18340ec85c68727 0x76619e860d180a 0x193a1cbc5bb1425 0x167c563439988ea) (w 0x78c110439b856e 0x82e105805704ba 0x3d5c52c80d9145d 0x3bc206cc3470c26))) (q (q (w 0x18246fc439d841a 0x19241548636875f 0xc9c6db43b39e5a 0xf40f843b583d2) (w 0xefe30985488777 0x921e2c1e90bb1 0x8e21e4c83d1546 0x44012420b8416)) (q (w 0x3ffc008c01b002e 0x6e4f88010802f 0x5e4f88ee7002d 0x27c460f82310021) (w 0x7942e941bb8376 0x23400e41e58c3e 0x3adc214401d8106 0x38c26d80208107)))) (q (q (q (w 0x77c39487f68043 0x884046802483bf 0x11ec2f582a90416 0x7a450183ab139a) (w 0x61e0c389728417 0x920efc1df0c1d 0x3e00c800f002a 0x1daa00ac1ad15ed)) (q (w 0x1d2c0d9841b0a8e 0x6600784b3012e 0x174c1cf86730995 0x6bc0b142318bb2) (w 0xc641de82a682c7 0x286410783e90132 0xf462558010841f 0x362a1efc2cb05d9))) (q (q (w 0xc0c14043e18356 0xc0e76988748503 0x2eba1f9c2cb1749 0x2ee402381410e4e) (w 0x1aa429d8254808f 0x37419241418d56 0x73e16081ce87eb 0x2bfa1fcc2550d4d)) (q (w 0xce440f44018672 0x1de03b86e4881b 0x4a2209c1e900c1 0xd5409141298146) (w 0x3e9c68e4123848a 0x32e0658166848b 0xe6a0b3c1930322 0x17ec36041918da6))))) (q (q (q (q (w 0x7946fd439b8bfe 0x10567c18e4283cb 0x15c42c682ef1971 0x106660886c685df) (w 0x64a0b7c2c302dd 0x123415140cb8196 0x15c441984071522 0x5461d681508327)) (q (w 0x2a4441b82790f05 0xa8e2b8862b0d8e 0x2c643b280430411 0x304423787dd1986) (w 0x36442448833044e 0x5bc75b8edb14b6 0x3292104cad5066e 0x30445ea82050ae6))) (q (q (w 0x16ec0f242c38582 0x1ee20f2c00f0c26 0x107e4908127824e 0x10c0278df30ec1) (w 0xe9420f804386fa 0x1d72027c2c102a2 0xe9402782fb102a 0x25aa027c2c10d42)) (q (w 0xb0c4b8804f03ca 0xa8c3a3879f0ff2 0x5bc19b820904ee 0x382c490897515aa) (w 0x13e296852f0a6a 0x30c424487dd044d 0xcc419b8eb714b6 0x842c58cdc82a3)))) (q (q (q (w 0x1d941a28797106e 0xdf410180430ec2 0x5441518cb90002 0x38c26d804905aa) (w 0x382c4908975009e 0x64a010c52f0a6a 0x19f46c440439822 0x121c632404f87d2)) (q (w 0x10c4b88d7f009e 0x3b6c52d8d9108c6 0xb0449089750b12 0x140a021c3370132) (w 0xdc267818b0a4a 0xc6448c8c8519ae 0x19f41f4820f1afe 0xb0c4b840378132))) (q (q (w 0xcdc19880370086 0x8449b8049065e 0x135c5e7887b0342 0x14bc29a8e0b1242) (w 0x1c940b340218a5a 0x1064548883704f6 0x15d401bc2430c52 0x189c41940438e3a)) (q (w 0x1aea027c5710912 0x34dc3c641518cde 0x59e3ee87f3106e 0x2dea0b7ccdf1b65) (w 0x64e16085670a26 0x2c5419b80c700ed 0x15d4024826d143e 0x3adc50e40c7834e)))))) (q (q (q (q (q (w 0x122415187cf0b32 0x79665085410ae2 0x87c50f827d018d 0x64c0f28449091e) (w 0x69c49089750d42 0x251c489887b126e 0x9f440240c78042 0x3dac321830a8327)) (q (w 0x106c1978cd7093a 0x37465b8a6515aa 0x3c53581a51c8e 0x21ec0d3852d018e) (w 0x382c01089471226 0x31e300897c8043 0xa0c41741a58042 0xec53541e58d86))) (q (q (w 0x10c52d403b8a5a 0xcdc198804f1972 0x252429a852f0092 0x25e449281a70076) (w 0xee49c800512e6 0xee01d85c914d1 0x191c3a78b6100c1 0x5d4089841b104a)) (q (w 0x29940558dc500aa 0x158c06e82c101f6 0x7745358df718ce 0x10e007867b0992) (w 0x10c4a481a71789 0x1a1a01dc03b0a5a 0x19ec300803b0b92 0x20b2010c021034a)))) (q (q (q (w 0x287a01dc523038e 0x150424487a51a96 0x123c58a40559942 0x92c11640618892) (w 0x64c10f40ab8d8a 0xcdc49b80ab8156 0x15421280490662 0x25d4024833100c2)) (q (w 0x158c26b81a71242 0x8449b807b0c02 0xb044128fca81f7 0x25ac06e81758226) (w 0x3ec0188a6b1cc2 0x25c4010852d0ac6 0x15421280aa81f7 0x12419b833100c2))) (q (q (w 0x24844ba86010aea 0x24dc03d84d7034e 0x844b880fb1ae6 0x33ec2248b1480c3) (w 0x1c5c1eb405580aa 0x20dc08d81150ef6 0x1a4c2898aa701e2 0x124198804f00aa)) (q (w 0x1562ba807b034e 0x24844ba8021126e 0x2ae03084d70c02 0x13b42dc839f1025) (w 0xc4535896b01ba 0x8429680610156 0x2f3c4a340618992 0x244c4be406180c2))))) (q (q (q (q (w 0x18443d8601128e 0x162427b80388157 0xa843624039926e 0x3f6c6ab88590c4a) (w 0xf1c0f8832f07c2 0x184c6e1803d0092 0xe44b585bb0e06 0xe606e84d712fa)) (q (w 0x94089813b12cd 0x168433e89150a12 0x15d41978bed07d2 0x14b401c81a10092) (w 0x21ec300897d0042 0x355a01cc0ab00c2 0x7c44178fdb112a 0xe7c01e87b3078e))) (q (q (w 0x1c0c3098dc3039a 0x24dc1d4896b0b76 0x135c300897d0042 0x289201ec0390156) (w 0xef41cb40fb82ea 0x289407d82b312d6 0x1242ba832f17da 0x842968039007a)) (q (w 0x18443d860112fa 0x6ac56f403992e2 0x329c6ba8836807b 0x12419b83311822) (w 0x14d429780211242 0x25ca01cc0390156 0xe400286011c16 0x304414e827080c3)))) (q (q (q (w 0x20dc1778ce30d8e 0x2cec4d087650ee2 0x113459140ab83fe 0x9dc6ec8d091656) (w 0x29ac4a48e8f1efa 0x3ee007852d01ba 0x19ac72183bb0ba1 0x3ec49f89e71b36)) (q (w 0x25247478f7d049a 0x3c29680dd14d6 0x382c433887c81f7 0x18401086010072) (w 0x3a3c0bd86348277 0x14b409d88211292 0x180401c806101f6 0x15449c40fb8042))) (q (q (w 0x25244b6887d0062 0x184705892512f2 0x3ec01086010072 0x2084705894880ab) (w 0xe4300852d00aa 0x14d429780aa80ab 0x15470589790006 0x84300803900c2)) (q (w 0xe618a8a5c8043 0x15636b85a901a1 0x115436b8e5b07a2 0x2ae410893d00c3) (w 0x7742b1868d03c9 0x3ee00783390992 0x2f40c7811d1f2d 0x115436b80550022)))))))) (q (q (q (q (q (q (q (w 0x2ac07d893d10da 0xce426a40ab86d6 0x2ae055893281f7 0x4ee010852d1c16) (w 0x77a0bac4a70771 0xa4378417b874e 0x4545e08a85155e 0x35842bf87730236)) (q (w 0xdfc3198ab91cb2 0x117c48789330672 0x8409d8e0b10e2 0x15fc09181408053) (w 0x73c4c483850d1a 0x2a144d58771106e 0x1d744d087651ea6 0x243c19c81ff1676))) (q (q (w 0xa40e9800512b6 0x382c499853b0a66 0x2812014c13b0042 0x6542b183390d1a) (w 0x4425585ab0b6a 0x14b422a86d700aa 0xa40108e0b1266 0x1b440be80168053)) (q (w 0x8d202ac8a10c7a 0x3e143198a05089a 0xce443d892112ea 0x1544a341158d1a) (w 0x46e014802112c2 0x46c4be80210229 0x17dc3b941158052 0xa84230836f073e)))) (q (q (q (w 0xcbc33f885902fe 0x2a2430c84ab017a 0x36a424d8f85105a 0x24da08dc6d110f6) (w 0x3694796896b02ea 0x2f41a688590466 0x20b454486190956 0x3c3688da90936)) (q (w 0x17ca08dc87b0236 0x2f12091c3750dd6 0xa443d81151f0a 0x21640ce8a04822b) (w 0x16bc255826a8277 0xc920bac6d10cfe 0x2fc0ab80b1049a 0x2c6051899300a6))) (q (q (w 0xa5c15a83f501f5 0x2c47c540bf86d6 0xdac05180bf00a6 0x1a34159813b12fa) (w 0x160c13580a50956 0x5d44be83390ac6 0x28d44f24053835e 0x216433087711342)) (q (w 0x25f402985ad096e 0x4a2029c1af02ea 0x9ac346813b0126 0x2c619c81af0ac6) (w 0x2814026857f025d 0x2b545658f9716ea 0x2164346819d0582 0x14c05885ad096e))))) (q (q (q (q (w 0x251c0ba897d0672 0x4540d789211042 0xa4296802112c2 0xa613188648043) (w 0x19ec3d088f51202 0x2402026ce0b0042 0x1a22058c8f50a6e 0x23c205fc6d9061e)) (q (w 0x2a5443640b18162 0x15d408e833e81f7 0x8447f83290d16 0x21ec01089611fd2) (w 0x2f3c43d4115809a 0x1344b08115128e 0x4a6131897c822b 0x4a2097c26310f5))) (q (q (w 0x1344b0887b022a 0x1224500895e809b 0x21641178946822b 0x14b40da83a3002e) (w 0x23fc02686dd10f6 0x25f443d810d0042 0x13401088ff026a 0xaca026c04d1c5a)) (q (w 0xd64036410d811a 0x2f32094c8ff0a5a 0x1494416413b8a4a 0x21620abc9b90a0e) (w 0xacc7298b99033e 0x6240b281570226 0x19f472689151d22 0x15d41608dd912e2)))) (q (q (q (w 0x22946fc81ad0c12 0x644094896b06b2 0x134296897d1fd2 0x4a64b0802111fe) (w 0x4a429b8821128d 0x4a6026852d12c2 0x4a40bec6dd0375 0x4a6026802111fe)) (q (w 0x14b44108e0b0161 0x84026812912fe 0x14b4026812900c2 0x3a453989468043) (w 0x21ec4b0826d01ba 0x1865668dea809b 0x4a62ae854b0021 0x5fe19a833d1751))) (q (q (w 0x1344be812f12c1 0x9e42478082809b 0xdcc1ba859b1b6a 0x1de43ee8b3b154e) (w 0x1c5438b89a113a6 0x166a041c1a70e1a 0x1de46ae8a1b091e 0x35c1b98b67172e)) (q (w 0x1de457a40d7834e 0x29dc5cd412f8e2a 0xe841aa418f8aea 0x137c27286a7097e) (w 0x140a0c8ca0f1356 0x198c33683990626 0xd1c52c8c2f1aca 0x64e00783590c26)))))) (q (q (q (q (q (w 0xd820cfc00f04b9 0x3c01a41a5801e 0x6ee0078432806b 0x2de20e3c00f1221) (w 0x3c6fd41cf801e 0x77e007822883bb 0x3df20f2c00f0f91 0x3c45a41f1801e)) (q (w 0x82600785a28407 0xd4a107c00f0a51 0x3c1c8421f801e 0x8a60078a64844f) (w 0x8ca105c00f0415 0x3c06c422f801e 0x13143dc817e801f 0x1bfc1968c8f0f82))) (q (q (w 0x1eec3d887650e2e 0x1d4c16083a509ca 0x64206cc68d01d2 0x38fc1ab875d0afe) (w 0x24844ba868d01b2 0x3a449b8753067a 0x840da8017128e 0x13436e813512fa)) (q (w 0x17ba06cc87b11fe 0x1b7406c817f836a 0x2b9206cc04d11fe 0xce443d80210bc2) (w 0x251a0c8c97d01b2 0x1342ac80550236 0x96a026c19101b2 0x1b446d48891038e)))) (q (q (q (w 0x46e101802481b3 0x1d8a083c10705ad 0x46a0c8ca3519aa 0x132448a803b020e) (w 0x574079801c820f 0x7400a411b82c2 0x6b408d81310566 0x13409e89e3009a)) (q (w 0x2d6c4be401591fe 0x764b881ff1226 0x25f408dc6d30325 0x251c0fa896b16b6) (w 0x1340ff82c1003a 0x5447f893712e2 0x11ac2688226803b 0x18a40538a5a82c3))) (q (q (w 0xcc402786570faa 0x32242ca869d066e 0x6842ba80490f52 0x31a0fac947014f) (w 0x7d4063c04d1226 0x24dc4ba89210042 0x764b0801d12e2 0x251c0c98f6312d5)) (q (w 0x23fc4be89130da6 0x25845ad8015009a 0x25c400a81ff0582 0x7d63098f6a8327) (w 0x8a4111891919ae 0x244c04c80f301fe 0x12741f1822281e7 0x49e095812681ff))))) (q (q (q (q (w 0x165c3b8849312ed 0x15d40d08cc3104a 0x7d60fa896a8407 0x1d5c4e98a9309c5) (w 0x7d426283ad0e9e 0x80c09581271146 0xb044ba89210a1e 0xcc419b832f0aea)) (q (w 0x7d6300897d0092 0x141c32686631715 0x248c0b484d1045e 0x18640e083b71362) (w 0x335c4168585083a 0x8401e885903ea 0x3cc489894707fa 0x3fc6b28049065e))) (q (q (w 0x13404c860112fa 0x2a9c4bb40f392c2 0x1dc441b88590926 0x20940f58b990b2e) (w 0x3cc08982b31986 0xcc44be8ba91aca 0x1804203832f066e 0x248401085750092)) (q (w 0x25840d082c112ea 0x8a2079c04d01fe 0x6ac75f841b16fa 0x29b442c8095096a) (w 0x86417c89a10ee2 0xdac02682c103fe 0x2a9c6c7841881ff 0x1dc43bc89d31436)))) (q (q (q (w 0x7062ba81a10cc2 0x7407980ff12c1 0x7ea00ec19312e2 0x5d44be833915c2) (w 0x3747488e631de6 0x1340d7802102b6 0x3fe2ac817481e7 0x24c06782b301e5)) (q (w 0x841bb819d10b2 0x6bc07f897d002a 0x33e00e8093809a 0x3ce026817d0039) (w 0xce45728d751051 0x3cc47f80ff12fa 0x6bc4b88021019e 0x331200ec04d003a))) (q (q (w 0x1c6458640cf8aea 0x38c095877b0e4a 0xcdc19887dd01d6 0x32242ca8c931986) (w 0x25d449085750092 0x31c071c9470342 0x564b080150042 0x18b42478ce90d91)) (q (w 0x4ea075c7ff19c2 0x20b420281891c9a 0x3ac23184891aca 0x3ed417d878f0226) (w 0x20bc06e88a30002 0xea4011875d0f26 0x15d40ea83a50cea 0x251c007896b0582))))))) (q (q (q (q (q (q (w 0x244c3698359114a 0x25d4490802109ee 0x6b400e867d0bb6 0x39a40764001809a) (w 0x26ac17d89530226 0x1d9439d86ff1322 0x26a424a8837105e 0x25ac16081d5160a)) (q (w 0x25d40108103020e 0x25f402681ad003a 0x258400a88ff0002 0x1e2c3554023926e) (w 0x20bc50789ab0706 0x26a434681fd0912 0x841608b5b160a 0x251c000897d12ea))) (q (q (w 0x258400a88ff0046 0x31c4b04001926e 0x258401080e30002 0x5604980018002) (w 0x12142fa828f164d 0xfbc2c183f10047 0x540298ef30c5e 0x134000817d11fe)) (q (w 0x18ec6f74001803a 0x335c2a68df91f2a 0xd64452800f1a76 0x3e1f489130da6) (w 0x205c3b28e191b11 0x2d6c4d481f7106e 0x34ea00ac3e90cfa 0x14e215851f093a)))) (q (q (q (w 0xacc06784870841 0x6840298d890226 0x25f4489800f11fe 0x19f401082c1002a) (w 0x134000801d07d2 0x534491400f92c2 0xfa40078e6b0efa 0x13400e80010b42)) (q (w 0x44c12b85948003 0x3e37a81450faa 0x184141813f1e19 0xce4160868d06ee) (w 0x6ec09989b8802b 0xce42068cbe803b 0x14e00180a6809b 0x21d44b9800d12c9))) (q (q (w 0x24041878a68801b 0x2fc01440619c16 0x23d2014c00100c2 0xa405f80619c5a) (w 0x85c11040298002 0x1eec1c140938472 0x33e4f48000818f 0x84705818f1201)) (q (w 0x38e00080cf10ca 0x38c47a86d70071 0xa60148001019e 0xca01cc01512e5) (w 0x298c06b86ef0ac6 0x52c089811700e2 0x34544bc8083134a 0x3a019c2c1034e))))) (q (q (q (q (w 0x69c0198339025e 0xce00a8932801f 0x20e2648e0b0396 0x1244b9832f110d) (w 0x358a067c00506ee 0x69c4a180d700e2 0x100c2cd40718006 0x1f54549814b09ca)) (q (w 0x265c33c87570e1e 0x1c616081a700e2 0x3a4072894301ad 0x1c600182c100e2) (w 0x38e4a48979014d 0x221c19c80e58006 0x69c0678071065e 0x1ab449c40718106))) (q (q (w 0x20c038892916d6 0x195c31386c080e3 0x2a4c3e084df0706 0x1d3c3ab89d30e2a) (w 0x38b44ad895d05b2 0x24b449e845f000a 0x1c6716808300e2 0x3c9c4e580c503f5)) (q (w 0xa0c414875d0dfe 0x1a341608ae5040e 0x382c2e4833910ba 0xc2df84c914d2) (w 0x38b4438800510ea 0x29e053886c8107 0x21d443588710106 0x14038800310ee)))) (q (q (q (w 0xc5453440719c5a 0x1c61b580710107 0x3b6c314820500c5 0x4b406f80d70dde) (w 0x25e41608d15001e 0xe400181a712da 0x69c1bb80050992 0xddc072800c801f)) (q (w 0x2dac49c400d834e 0x382c01940399252 0x38b449e40338992 0x382c49980639746) (w 0x33e0e580c58066 0xb144af86e90191 0x1bfc3f181db131e 0x10043cd8207105e))) (q (q (w 0x329414188291046 0x2b940ec82c110ba 0x382c2e483390d1a 0x13dc26b84c914d2) (w 0x21d42dc88770006 0x21dc00180a7000a 0x29e435800510ea 0x21cc0538e2d10e1)) (q (w 0x2053c071019e 0x8400740c99c16 0xddc49c400f8002 0x403880c9001e) (w 0x3e01481a70042 0x14064800d0071 0x84000802900e2 0x84062400d801e)))))) (q (q (q (q (q (w 0x3600680290002 0x135c00085530155 0x340648b0a801f 0x15400740398052) (w 0xa4006803910e2 0x21d443b8052801f 0x6a01cc86b10da 0x34436b80bd0366)) (q (w 0x3e8c41c803910e2 0x21b412c87e90e76 0x21ac43981d5001e 0x1c4053800d10ea) (w 0xa400080050042 0xff403a8082801b 0xe60948042801f 0x1a4c04b820310b5))) (q (q (w 0xcdc198833f0836 0x12408e849d07c6 0x382c4bc85750072 0x3ba01cc6010006) (w 0x18040d389490a2e 0x18a01cce0b0072 0x382c01c89330066 0x340108029001e)) (q (w 0x382c585400f8002 0xa61fe807510ca 0x21c45f48f791311 0x1aac40e89d30052) (w 0x219443e868d0672 0x1d47058021001e 0x36000800d07fa 0x7fc5ad8e0b1201)))) (q (q (q (w 0x74c00288f90582 0x38c49c400f92fe 0x25ca014c60112e6 0x6840c8403393ca) (w 0x3c00289130066 0x14014403383a6 0x382c019800f0006 0xce4bf80608053)) (q (w 0xcc705804d1265 0xa60e980290067 0x107410783bd13d5 0x216c04a84b505c6) (w 0x1dc40138a6d12da 0x2a144c887370fe2 0x2cec3ae87611342 0x14026897303fe))) (q (q (w 0x74c00780291c16 0x400681d30066 0x3610880018042 0x3e06a89851b01) (w 0x25a416e826702f5 0x2a144d58381155e 0x22429340218672 0x12541508a1e804f)) (q (w 0xa2423f87508053 0xe6182886e8067 0x23ca003c00712ad 0x10e00680010b22) (w 0x23ca024c2e11295 0x1360068001017e 0x132029c5710229 0x400680070c02))))) (q (q (q (q (w 0xdcc62d898880ab 0xa0c2968773105e 0x1b5c3408667002a 0xce434680551296) (w 0x24ec026800d000e 0x180400340158002 0x1360218001001a 0x3402ac31518d1)) (q (w 0x4f400a804306d6 0x56000804d1296 0x2ec1c5404d8222 0x1b6426b804d065e) (w 0x447982b70622 0x1942026c015001a 0x12dc15c83a3144e 0x1c3c41783b9109a))) (q (q (w 0x1a345d180210a5a 0x13402486d701d2 0x34000800709ae 0x1d9c70e4021802a) (w 0x12436b80211256 0x40068007009a 0x122010c01509ae 0x84021836b00aa)) (q (w 0x4003801509ae 0x36347813d001a 0x15ec31383db09f1 0x343478038802b) (w 0x3db44a040018002 0x276c01c400d800a 0x10e2c080108043 0x29aa024c18712b5)))) (q (q (q (w 0x5142ca80dd0a5a 0x15629c8d04809b 0x10a030c2b71569 0x25c00c831d0b06) (w 0x126c11b80108087 0x1b446d48559034a 0x92031c0d90552 0xa9a038c08f0b42)) (q (w 0xf32038c0711c46 0x1c2c240828b1a32 0x4cc16881cf1b12 0x2e1f4867d0016) (w 0x92038c77d00e1 0x157c1fb407f80fe 0x72041c001029e 0x7a450180590c96))) (q (q (w 0xd9c26486970212 0x1b2c1f6401d8002 0xc9c4c040598002 0x1a3c18240898002) (w 0xfca041c083011f 0x3e9c0cf80a78002 0x15bc291839d062e 0x2ae000867d0b76)) (q (w 0x1a1a05dc3010561 0x31b205ec001019a 0x7fc49c80c580f6 0x144b9867b017a) (w 0xc44be808310fa 0xc344be40c99202 0x2f2064c0c90002 0xb3c4b040cf8cf6))))))))) (q (q (q (q (q (q (q (q (w 0x356104864c81a3 0x406484c90729 0x13d206bc2110193 0xc9c53e80890426) (w 0x271c000855f021e 0x226000855f021e 0x24cc002874912e5 0x20c43e80c9000e)) (q (w 0x1d24003408381ae 0x41918d6e8193 0x20e044808281af 0x440128519084d) (w 0xfdc1b3864b0756 0x21ec0848a03003a 0xe400081e904e6 0x226000820a803b))) (q (q (w 0x216200ec68f0039 0x56c06d81a9004e 0xcbc0c0817917d2 0x4a44dc866905e6) (w 0x132468183f70212 0x1bc80a40d98002 0x4a406c85cf0c92 0x25c40ff87870c4a)) (q (w 0xfdc34682b3020e 0x40418367069e 0x162436f801d060a 0x7647f80830d42) (w 0x74182800101a1 0x21ea00ec87b0d1e 0x76000801d0202 0x1be00081ef17b9)))) (q (q (q (w 0xbfc17d81f91659 0xb3407e82f081a3 0x2ee00080ba81b3 0x2fba06dc11d0039) (w 0x1ac00484130592 0x5240a28de900ca 0xc04184d701b6 0x740d38031126e)) (q (w 0x7a408785eb045e 0xdc456b40098002 0x1f741c98aa71a52 0x1c5c4d589d30ef2) (w 0x24387870d0e2a 0x69c02989750006 0x24dc05589710d1a 0x26018801d0106))) (q (q (w 0x2a9c1b98fe104a5 0x274c3bc87dd0726 0x14c38687150e2e 0x244b0406b8d1a) (w 0x2405d88fe8013 0x104a004c00103d2 0x40328fc90572 0x255416780088157)) (q (w 0x406c40098002 0x2634780088177 0x9206cc44506a9 0x29c0b5819f008a) (w 0xd4409482450312 0x16ec037856f021e 0x116000867d0a46 0x286c16d8fe11b21))))) (q (q (q (q (w 0x1cc439c89a11796 0x1ac5ef814b008e 0x1ec00181ff0306 0x2ea035c001034e) (w 0x3aec7b089230b9e 0x36ec0cf86311de2 0xec09484e1014e 0x16ec291867d0ade)) (q (w 0x16fc36f806b12e2 0x24dc4ba80830d42 0xc41678961021e 0x4f4004836b0476) (w 0x258201dc001003a 0x40ff82cf0b26 0x4742ba800e80df 0x25c402281b110b2))) (q (q (w 0x20c01d88ff00de 0xb3c4b089370012 0x25540008031003a 0x15c01240098d1e) (w 0x3e110823909c2 0x3a00ec44504a9 0x40f480bb056e 0xee2ba8a04801f)) (q (w 0xccc38e80370c2d 0xec29c853100aa 0xde34685750f52 0x19746e283cf1945) (w 0x4e417f82f90226 0x26a441b88310eca 0x14278887503fe 0x13c443880010cf6)))) (q (q (q (w 0x2406780831c5a 0x24b201dc0390002 0xbf2022c9311a8a 0x156346806b0bf6) (w 0x426488790b0d 0x150c4ad406b8d1a 0x14022807b00d6 0x20c00480cf0062)) (q (w 0x192a022c001059e 0x7a406680bd021e 0x161a035c0010012 0x1b5c2a986810cce) (w 0xc449580551296 0x144a780830b7e 0x11403580010012 0x3c47940318076))) (q (q (w 0x400480cf019a 0x1e8468988f4801f 0x14041867b1c5a 0xc400780090076) (w 0x3c4c588f2801f 0x1a3c00080310012 0x94046823c8013 0xc6044887a801f)) (q (w 0x1684263800b0049 0x251a01dc0010b76 0x242ad80459842 0x11cc0cf40558002) (w 0x1c0c2b7863105ce 0x184c0048a2f077e 0xf64114406b8002 0xef415981570a12)))))) (q (q (q (q (q (w 0x3c6c6d086650ce2 0x2aaa037c0011c86 0x26844e982f90aea 0xf442c8a6d0ee2) (w 0x403781ef0566 0x7fc03782eb0107 0x42c4803b12e2 0xbcc3398e4280df)) (q (w 0x23600089cd064e 0x58205dc6591785 0x2f60d586bb0cc6 0x14b43d480bb0b29) (w 0x15d40148859017a 0x25c40ff89370342 0x2ee0d4843c8053 0xb9c17586130051))) (q (q (w 0x1ac04681ef0566 0xc402a806f0002 0xa840c289ce8053 0x8a420d406b80f2) (w 0x236000849e80df 0x20a022c0090089 0xec4b881ff139a 0x1142ad80010b12)) (q (w 0x6ac0ac403b8002 0x25c40ff806b10b2 0x544012852d145e 0xc9c26084bb03de) (w 0x2449b89cd093e 0xec02a80010c26 0x21ec4aa80310052 0x21bc08088f28053)))) (q (q (q (w 0x40447f40318002 0xa6000802910f6 0xa40048efb128d 0xee04080c08053) (w 0x35040ff8d1f1d49 0xdcc6a582db0642 0x200c0d3839b06ea 0x166c2b380d8808b)) (q (w 0x9202acd1f0b2a 0x41a884a50696 0xadc11c822100ae 0x1ae00081e90602) (w 0x1052040c5690d21 0x14dc4be8613064e 0x7a400489470a5a 0x2e3c11840838002))) (q (q (w 0x2f60008a0f1356 0x33ac016849306f1 0x20bc1ba84430d82 0x2f43b9875d0faa) (w 0xcec6668c890ae2 0x69c5f4832f0666 0x306000868d03d2 0x36617a835f1d01)) (q (w 0x20c03581cb11fd 0xee66b803a8107 0xa746b18563060d 0x48c03d8e4f0e1a) (w 0x2b401d89370be6 0x77442c8277055a 0x3740f68025164a 0x54427f82ed07ca))))) (q (q (q (q (w 0x12ec7b586bd0d76 0x25f44aa8613064e 0x251c296853713b6 0x40d389750012) (w 0x20dc02a86a68077 0xcec01587dd1052 0x1560d3868d17d2 0x112056c00101b1)) (q (w 0x1c544d089d30ef2 0x1cfc0408d910e1a 0x1160d385951b6a 0xdac11d803b0395) (w 0xee014813d0106 0x14b429b806d12f9 0x2e6c036c009128e 0x36600088ff06a2))) (q (q (w 0x152426c823f12e1 0x28ec69f862506aa 0x25543048269154e 0x1a3459c86a70d56) (w 0x23fc1a8806d0b7e 0x1d94004894712fa 0x274c3ea89ab0fba 0x20c01d80d90fa6)) (q (w 0xa600080030052 0xa4004811b120d 0x1c02014c03b11fe 0x80201dc14504de) (w 0x1b6000886d1d1e 0x1b44ed8e0b0071 0xa4000855b0012 0x7a404c838c80db)))) (q (q (q (w 0x20dc3b2882b0002 0x1a1c18286651c12 0x21b4578820109e2 0x20e0008009095e) (w 0x3345348efb0071 0x23a06cc0010052 0x23e000802909e2 0x26ac6b8801d0d4d)) (q (w 0x29e441b882f0ef6 0x1a3429b81a11352 0x762df833b0666 0x7406dc37f17d1) (w 0x219404185370b12 0x36404783fd00ea 0x7603680290106 0x24494800d0415))) (q (q (w 0x276c00084f1060a 0xa42788305003a 0x1f64432400d8002 0x276c01c867b0a36) (w 0x21b435080fb0052 0x40368009001a 0x36e42188024801b 0x7600089cd0356)) (q (w 0x12bc7478c670191 0x59c68d406d8012 0x3a8c29a80690eca 0x2fc4761870d02de) (w 0x15d45e5811d0396 0x69c64481ff12f2 0x29a470580cd12e6 0x1b44ed8007038a))))))) (q (q (q (q (q (q (w 0xc00083fd000a 0x2522036c00d0052 0x20e000800908a6 0x330c412870d0f45) (w 0xc7c1ef408f823a 0x33c00340c98002 0x24e206cc08313b6 0x37e000800908a6)) (q (w 0x1d1c64589a305b5 0x38e0d385351972 0x31cc3ee873b008d 0x4841a180e3008a) (w 0x13c5ef822d022e 0x1ec4b9897903fe 0x114c00081a71912 0x37c00480050b7e))) (q (q (w 0x11606c80830002 0x146c0228f4b1201 0x20c4ed80070cf6 0x34001806d0002) (w 0x29a402d40458052 0x35140008009019a 0x302023c009095e 0x29a429b8efd12a2)) (q (w 0x16e0008047019a 0x15466789d50735 0x11c02d80558a6e 0x464514405b8b7e) (w 0x49405689f3065e 0x29a4479868d0ada 0x23ec29b81e9019a 0x23e40238d450002)))) (q (q (q (w 0xff403a800500b6 0x16e19780ac808f 0xa400180470089 0x250c01b4047801a) (w 0x69c34680530012 0x14e0048929095e 0x16e346805b17d1 0x14dc0d381e9019a)) (q (w 0x14c02a800100a6 0x44c540538b7e 0xcbc5a286aa80ab 0x7a4066868d015a) (w 0x15447886a10162 0x400485890052 0x28ac2c7838280db 0x1aac17288230e2e))) (q (q (w 0x23e46a2806c8107 0x114002800300a6 0xa4006804700aa 0x286c39f8080801b) (w 0x69c3ba87790492 0x9fc00e8eec8053 0x11600083090202 0xd42023c9db000d)) (q (w 0x2bc463440538002 0x47a036c0010012 0x67c31883bf0d1e 0x242ad86d101ae) (w 0x251a040c0010ade 0x34004893d00da 0x2b600082ec80db 0xbca060c0010455))))) (q (q (q (q (w 0x408740d78002 0x37e00080f481b3 0xb32071c0010209 0x41a040e58002) (w 0x3ae00082ca81d3 0xc9a076c00103dd 0x401a40ef8002 0x3ce0008348806b)) (q (w 0xe2207ac00106b5 0x41ca40fd8002 0x40e00083b081ff 0x2a82082c0010ed1) (w 0x414241078002 0x43e00082988213 0xf62088c0010785 0x41f641158002))) (q (q (w 0x46600083fa822f 0x104208dc001081d 0x40f041238002 0x4b60008f4a8257) (w 0x11e2097c001088d 0x424141398002 0x52e00084a48277 0xb3a0a6c0010975)) (q (w 0x4278414f8002 0x55e00084f282a3 0x5ca0acc0011289 0x42ad41618002) (w 0x5ae000821e82cf 0x161a0b7c0010add 0x407c41738002 0x5d6000830881f3)))) (q (q (q (w 0x42a0bcc0011399 0x4261410b8002 0x5f600085ea82f7 0x18fa0c0c0010981) (w 0x406641858002 0x61e00081e8819b 0x280a080c0010201 0x4180418f8002)) (q (w 0x64e00081c88323 0xd720d2c001070d 0x40de41a98002 0x6b600081e68357) (w 0x58a0d8c00103c5 0x41e241638002 0x6f600083b48377 0x2582000c0010501))) (q (q (w 0x4644e0887100b2 0x1660b3800d0012 0x1c6c05480cb007d 0x185c3a18f29082e) (w 0xcec19985c1033a 0x1a22054c5330a76 0x21ec065c6d7019a 0x226006808910e2)) (q (w 0x340aa815112c1 0x19842b18adc82ab 0xf478a88590b5a 0x4c428580df035e) (w 0xf240e2c10111fe 0x1fa0e4c1850962 0x1fe0bc815b0386 0x30a0e1c19d0879)))))) (q (q (q (q (q (w 0x3b404f817d0412 0x5e4013807f0566 0x26ac1b88140804f 0x20dc41782c70ef6) (w 0x6344c48b21065e 0x2bc2828f150ac6 0x82414a88cb016e 0x40b4815b033e)) (q (w 0x39408a8131042a 0x216425b80270026 0x24dc2df83650386 0x4040c288ff0d1a) (w 0x18943148179035e 0x7fc2ed868d05fa 0x7fc80740018392 0x334a013c0390027))) (q (q (w 0xb6c6a5875d1356 0x554000802680ff 0x603680590112 0x21c4013ce2d10f5) (w 0x21ba057c00d0002 0x22400080af0026 0x144b0400180b2 0x4e000800d12b6)) (q (w 0x12600680810091 0x19f401282b31dfd 0x307c32185ac80b3 0x2946e084a304d6) (w 0x148c77981af01da 0x134419540819c5a 0x20402c80e5022a 0x16ec33e81af02f2)))) (q (q (q (w 0x843508e2d12e2 0x4c000806d0092 0x3aec1468b268027 0x1443d40218bda) (w 0x6000801310ea 0x3b0a009c1271305 0x185c024ce59148e 0x16631486270852)) (q (w 0x1b651d8d6b106d 0x16629d853300b1 0x1cd4248806911d1 0x4740cc8c6d0076) (w 0xee036805903fe 0x2574004893d0006 0x144ad80cf03fe 0x1e8447a8e0b12c6))) (q (q (w 0x2f2034c00d0cf6 0x1aac690832f039a 0x1d743b089ab0e6e 0x1ddc1b883f880db) (w 0x1ccc39b89ab09b2 0x3403489608103 0x25c49640698002 0x2f7c37e807307aa)) (q (w 0x88411c806503ee 0x61c06680c9045e 0x256c004893d027a 0x17a039c125000a) (w 0x1d741ff8a0f09b2 0x54c17f801507ba 0x7fc25e81250d1a 0xc2df80731bda))))) (q (q (q (q (w 0x24f4002895b12ba 0x23d200ac009001a 0x11c4a5801500aa 0x2449e896100d2) (w 0x6f200ac001001a 0x54716897d0da2 0xfac02880a8808f 0x14ec0d18d1106e6)) (q (w 0x3e465b806e80ab 0xa4c326405f8216 0x2dd43b8860913a6 0x35c117832f06e6) (w 0x21640d1805f02fa 0x12c478d804302f6 0x38b43468187027a 0x10a430b8e588087))) (q (q (w 0x2c72034c6290c4e 0x4740cc8bd9040a 0x1d944d5837100df 0x28ec41b882f1062) (w 0xc29d853300d2 0x244a389750d1a 0x40238043126e 0x31b2034c0151c5a)) (q (w 0xcec0708077050e 0x2fa464a8de51a52 0x355405e40738332 0x3eba03bc68d1356) (w 0xaf424c881d05ee 0x1bc463886090f5a 0xe9c1d083430376 0x2ac204840b073e)))) (q (q (q (w 0x7dc10385df0bba 0x44ba800d0006 0x3649b8009128e 0x25d4001839300e5) (w 0x38b40048947126e 0x20bc0008047002a 0x251c021806900ee 0x240008187008e)) (q (w 0x2f62034c0151c5a 0x323c51d8627001a 0x26844e98b130492 0x10c03487710eea) (w 0x38b400080470d1a 0x29c16f400d802a 0xe746e0819f0c2a 0x16ec0b785230cfa))) (q (q (w 0x34021c18712e2 0x25f2006c0151c5a 0x92023ce2d0232 0x52c42c88551162) (w 0x1cd419782970542 0x8ec08e81990092 0x12c409e836b1c5a 0xac5eb80c68093)) (q (w 0x2f7c14e807f0242 0x2fea034c07b1aa6 0xb1c041808106da 0xbfc17c813f0cbe) (w 0x31449b40778d1a 0x38b400681ff0092 0x2092024c001002a 0xa743868f290afe)))))))) (q (q (q (q (q (q (w 0x179c02e849103f2 0x66403fc11d18da 0x244a389750006 0x2dc449b807b008e) (w 0xa4c75d40819c5a 0x52c0158025106e 0x16c197833b01da 0x2047c285bb17d2)) (q (w 0x25d402489710cfa 0x38b411d8009128e 0x34023813d06d6 0x2fc2006c001002a) (w 0x2432015c13d1f0a 0x241a023c0090232 0x5400680090196 0x7fc092824e8093))) (q (q (w 0x251c257893b0dae 0x24483405b8962 0x196c41b4081801a 0x1cb442640839312) (w 0x158c7ba81b3023a 0x276c0cc81ff0106 0x16c04080050b7a 0x5400680470012)) (q (w 0x24ea02dc0490002 0x1dc03440818b66 0x18a4313805900da 0x16fc4a8892b05fa) (w 0x2040ff868d0006 0x2044ed80090002 0x142f480010012 0x24024805b120e)))) (q (q (q (w 0x3600a800d008e 0x18404982910471 0x3d2023c191056e 0x29bc04e8e2f005e) (w 0x11c02b84b1096e 0x176c11c822104d6 0x10c0c882b7055e 0x409e818711fe)) (q (w 0xbe00a8e2d001a 0x10e36e8e2d02fd 0x1ca41b4874d0549 0x4ac12f8c0f02fa) (w 0x3a8c0298f73039a 0x1c5442c8d21044a 0x1d843b181970e6e 0x16fc08e8bd917e2))) (q (q (w 0x1ec00489470dba 0x23fc021893703fe 0x547168001001a 0x3cac16f4043805e) (w 0x84318819f014e 0x1b7402981b51de6 0x19f4291816f0b76 0xbc0218e2d12e2)) (q (w 0x54716800d11fe 0x12f427d80ca8043 0x2447888ff11e6 0x25547228946805f) (w 0x10e00483fd00ea 0x3482023ce7312a9 0x1d409d81cd1392 0x10c02380c10f42))))) (q (q (q (q (w 0x24017806b03fe 0x400a800d0042 0x23e400288fe805f 0x189425b8f9e8087) (w 0x20d45a586c910b2 0x3ab47088b510e1a 0x12f409286dd0afa 0x4d4486868d12aa)) (q (w 0x442023c009095e 0x15f40298ecd01ba 0x253c334807b024a 0x11c00287a100ea) (w 0xbc257804300d6 0x5400680210012 0x33473c40018002 0x36499897c8013))) (q (q (w 0x5643d815710c9 0x572010c37b12a9 0x5e40d78163021a 0x1f6447f402f831e) (w 0x2084296855f02ce 0x251c4b0803910f6 0x2094386804c8087 0x69c08e85751986)) (q (w 0x10c47f8955128e 0x4240f9404392c2 0x1260838864808f 0x37c07182291909) (w 0x136000809902be 0x40c0d581cd0481 0x26440bc80ef011a 0x3ac02380c880af)))) (q (q (q (w 0xd8c6bf40478002 0x6b4007822101fa 0x4cc09882b301c6 0x3e0c78099009a) (w 0x4143ae899104c9 0x7fc3148f6705f2 0x19dc33980d6809b 0x16840058def1e9a)) (q (w 0x189432a804d12e2 0x329c5ae86c31556 0x25842ba896b12ea 0xf2005c00102f2) (w 0xa7442c81eb0226 0x1dec5868a6d1ae2 0x59c077800b106e 0x21ec0bc896112ea))) (q (q (w 0xf400f82b28017 0x35c414d88590026 0x1dec3b289ab14da 0x26a42958837105e) (w 0x5e4005868d0a6e 0x25ac4b089750006 0x426b887b001e 0x412005c9610342)) (q (w 0x2c341b98b5d04c2 0x1dcc3ae882f17aa 0x59c0c08057057e 0x6841d2804f006e) (w 0x59c2258ccc801f 0x3ac1ce819e809b 0x2340c081a90362 0x25c433e804d01de)))))) (q (q (q (w 0xc26b8179001e 0x21ec0c7896b12ea 0x15e00085750342 0x74202dc32f0205) (w 0x3264082829d04d2 0x13c3148f67006e 0xde2ba83c103fe 0x122467389910b99)) (q (w 0x326451b882f0436 0xa74082869516ba 0x15d458683731ae2 0x1b0c4938434809f) (w 0x1de44e989911436 0x3bc02787710ee6 0xdc4b8804d0d42 0x15d44b589750006))) (q (q (w 0x25ac1d284d70002 0x311a026c0011912 0x15a027ca6d02ee 0x2c49b81a1009a) (w 0x2b22005c9610086 0x10421a8d3f00a2 0x2d403e84db19e2 0x1746418db31bd2)) (q (w 0x1dc438687df161a 0x322408e81b9104a 0xc29a852d034e 0x25f4077896b12ea) (w 0x72c2ba80010a6e 0x4192c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,67),(2,2040039),(3,136903559970902),(4,1139547610023649320),(5,74961665925831509483724824),(6,16912449632),(7,250473245689420559789238846120638366097432),(8,14631420108),(9,119997325055495492849704964),(10,1013428123859419160),(11,1153045214095122592),(12,8302034750497564532776),(13,9445746395516646293664),(14,101165338607761),(16,14362132566),(17,4827785481977516082665799946387497),(18,9798992004),(19,123709487775768),(20,6510915955380102130173541926576153),(21,1116928444266127368),(22,945823066162499755558559875088),(23,1117016417075666984),(24,117653516058648),(25,4219233946057861170901081140543621),(26,1548462),(27,2150190464164125795693785214427168),(28,14362001432),(29,2535563674877763402454229183676441),(30,905307647808536721),(31,1288072926284955665),(32,74961665340297585818402841),(33,1117015865775800404),(34,75263565271766405856362529),(35,846779546632290345),(36,68915855952358642872221737),(37,252565763055637102942576877574),(39,3578997150460208816145),(41,1581245),(42,435582200996425834289465022578990409523217),(44,20771439044079737449371978408185372697),(45,126037305551558362182221885),(46,153935990169608),(47,9150553448842521649192),(49,1139534415212912680),(55,8539661998002044762118148589977625),(56,1040455223410761881),(57,3568289390562720432023417644655253366277210137),(58,16711688264),(63,20771337599839837007197439974292267016),(66,7933005263191407755399),(67,110510717607976),(69,74961075566961964868476944),(71,32040113311523071899222041),(72,74356870929599827169951784),(77,520014597520597045542304521628014304624656),(82,123708816695429),(86,103366442500260),(88,9298167936027263213632),(92,1013389640147730472),(93,3578997148809330737169),(95,16711688232),(96,16711688377),(101,16711950376),(102,16711622696),(103,16711868456),(104,14906365385718871957526),(105,7564052382711735812243),(106,1071986467646423185),(108,1745045),(109,8264825960890890723388),(116,1423205656064114732),(119,2072765),(120,549490833733402646),(121,1153027619828375712),(123,123709488275657),(125,9298113859840010592280),(127,16980287698),(128,1581209),(129,126037453499314669202612292),(131,1026874047126118425),(132,103366442500229),(135,14765711573),(139,140754200223897),(141,17181941979),(143,16980295766),(145,136903493189785),(148,14832804046),(150,139104932593728),(151,16980590817),(154,16980385985),(155,633901470927279640717079183561),(156,135802304004244),(166,16980050067),(167,15101255893),(168,16711868569),(172,107605171299158485924904964),(176,136904298733758),(179,16912449560),(181,139101174431904),(184,136904298954897),(185,14765695186),(186,16711622809),(188,1253525),(191,9445849982156366487745),(193,3800322039550977507336),(194,136904298913945),(200,12953526312),(201,16980476129),(207,12483674284),(210,16980385965),(214,11074052136),(219,8117504253867792105581),(223,1040455223410761864),(224,2089328377351472531559962561028113),(225,328798509677723665),(226,5030594719710730241391251845783593),(227,981902929958609095),(229,53332488495129),(231,1040453574142902404),(235,13134536697925339521029),(239,9445746381770670342318),(242,67103316016415098771914884),(248,140754468700334),(249,1026915284114505769),(262,127005338427432),(270,8412710709691397251270),(272,828759099466383400),(285,1116998273120534569),(296,1564845),(309,1117016417613045964),(314,138554371768461),(319,1121514518138265747),(323,2150190459327278751536607739977749),(341,8301904131263823208608),(345,1117010915356762244),(347,12953460776),(348,11879456808),(361,1040449724912885926),(369,936859236700463249),(372,67077122334767),(382,67077592113193),(385,11438017237179852587030),(386,14362550358),(447,123155503390753),(455,1400676115538296873),(462,1108012517094187048),(471,139102986444909),(473,633896635223911099762002698280),(480,60480052568105),(485,1026937276696404100),(486,1026937276964839556),(496,8117490733720175542417),(499,1135037413527888044),(501,115457027923128061063020588),(539,1121518367436087494),(544,4612235513113841639501),(545,106390084249001693230407705),(566,14020088513049668362285),(584,562985691508899862),(638,1040455223410761924),(640,9445867998203673673839),(654,15385147566807593812028),(661,37783433323410446352719904),(728,1013431976714698945),(755,292760365736050696),(769,32644723813294625893433412),(779,15089999660526313381934),(790,1648378493358686254),(816,175926222856209),(839,87),(885,2629913),(904,2398292919958219440148),(911,3383583),(922,3800322039550977507350),(929,1819512527466643500),(931,14942340130748496445506),(946,3547447),(970,15385147558010427047996),(971,3481929),(974,14698586260),(975,14610298737421724516418),(990,1153045214564942025),(997,1153027620096901265),(1003,968389928563171462),(1011,2924825),(1026,4095636594410358423596),(1042,27716730902),(1093,123708548612232),(1106,16980222145),(1138,12544240880419607224340),(1167,20804157465),(1177,138555176222816),(1220,25636610142),(1224,3416421),(1225,923334691372802184),(1232,3383607),(1237,3416445),(1244,1108003719927685270),(1257,3383679),(1259,117112082899092),(1282,549490835948273696),(1287,3416405),(1304,29319919442340773223342088),(1313,210560839188512),(1314,549499632041197600),(1325,262470492037476332793191841836),(1332,16711868600),(1340,563003285909930016),(1343,3121509),(1348,140754468577468),(1408,13134568225872584286281),(1409,15385071002865149583433),(1411,564564738657337360201624387716),(1412,1117016417478811854),(1422,8539156908491013134474557767491606),(1423,3137847),(1450,8412674679794329354372),(1452,27717787773),(1466,4612235516959917572128),(1471,990895282450432021),(1492,1783483730447679532),(1493,8412674679794732433556),(1494,139103322226833),(1515,14942245541958624911366),(1524,563000535318757408),(1528,20892868616200),(1539,1040455223410835663),(1543,1153027620231151761),(1548,10201784453),(1553,309521885785499986357414895657),(1556,1878056575655616589),(1568,24181209923189713613799432),(1571,12101501001654058950673),(1579,1878069770868924493),(1590,35736678244360),(1603,28992028766),(1604,53332421550112),(1605,123622995615123215392964633),(1610,414377897109954580),(1625,4612122918173676929041),(1627,9150490364358582894632),(1628,123314344747336099095494722),(1638,563003286044246048),(1655,1531274456948449348),(1657,1040453574143393993),(1658,1639378441399271473),(1693,8412670175095459225798),(1696,25636487227),(1712,2398346963153747886100),(1725,463893303755218952),(1736,14942340134597927993410),(1748,1153060607929049303),(1765,120960709206212),(1787,120960574963845),(1797,16980582615),(1809,1040455223410761861),(1814,16711950551),(1828,122060220211335),(1841,1013428127551135879),(1842,990879889287708733),(1872,8191322730618124664967),(1889,170431214854169),(1913,136354543149262),(1940,2535563671855448907461402672087084),(1958,1117003218775326857),(1986,136349642924065),(1994,1153060608063275196),(1997,1026935627428962436),(2007,10330505479785952755729),(2020,1117002668414541833),(2030,8302034753246813429905),(2042,118211795525765),(2056,14056905429558061867081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2670142 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18b2026c975011d 0x274c1238d411602 0x1c3c38680e91322 0xdcc6458cf504c2) (w 0x1db43fc880306ea 0x15c46c880291972 0x25d429b8535009a 0x72c00081a712d6)) (q (w 0x41c4b080410006 0x402189610016 0x3fa005c95511fe 0x83416940298992) (w 0x10e02588e48083 0x440d6849d160d 0x229408d8221038e 0x53404382b70da6))) (q (q (w 0x251a025c0010322 0x33342968537021e 0x40443d819b0aea 0x2c4aa897d12c2) (w 0x15d41d28a30809b 0x24dc0ca88591f92 0x1b4c025816b0f96 0x40443d896112d6)) (q (w 0xa44a3819106b2 0x2c02689550002 0x4044b0887b020e 0x33c005c0010016) (w 0x11043ea84428053 0x1a341748a5b18ae 0x12e199833b0b72 0x281419781390d0d)))) (q (q (q (w 0x1c34681a7019a 0x3642ba830510de 0x2fa42b8804a809b 0x24ec29b8c89199a) (w 0x69c4a8890b009a 0x2534003830510de 0x23cc000800b0042 0x1a9458140078052)) (q (w 0x1a344c48a05105e 0xf4c23386028053 0xccc19d86a51e52 0x1ba025c3a50b72) (w 0x1dc43ba860d1342 0xa4025837316ea 0xa60cc868d05d2 0x252a025c05b0f29))) (q (q (w 0x1e003800b019e 0x426480d916a9 0x2c05f8006809b 0x262458f8302800f) (w 0x140ba810702ce 0x10dc2b18a690002 0x1e7407f8007038e 0x26e408980d913ae)) (q (w 0x19ec26481730252 0x48c43540518016 0x14402681071fea 0x146000800b000e) (w 0x29a400581751831 0x3640268bab1372 0xff400584c90cf6 0x125a026c00100a2))))) (q (q (q (q (w 0xdfc53c81c10882 0xccc1e086270b72 0xba430b87ad0676 0x443b88730d1a) (w 0xf3c1c782fe80a3 0x7fc28385030226 0x41c028887480af 0x40058005000e)) (q (w 0x3ec0b3886501b6 0x1c0ba81070006 0x1a1c000800b009a 0x2c705800b0cf6) (w 0x21cc1bf803680a3 0x1443a800110ee 0x40058007020e 0x41c0018865006f))) (q (q (w 0x144003800b02ea 0x3c425405b8002 0xbf405d85fb10a2 0x9fc00e800303fe) (w 0x45c36581670d1a 0x3e000813d07fa 0x250442983a5009d 0x74002800f12ca)) (q (w 0x3e00083fd04fe 0x1140588cb31085 0x1b2c00e8167001e 0x1c09e811704fe) (w 0xda007c3fd0016 0x14402d800f0006 0x1c0078049009a 0x402d8051009a)))) (q (q (q (w 0x14b41d780fa801f 0x1e4c4c881031602 0x1f2c1d28839188e 0x21b443988750db2) (w 0x40403a80c1000a 0x4083800100a6 0x2c003804d001e 0x1d942b18c86801f)) (q (w 0x44c0ff82ff00ae 0x4a449989b90d1a 0x19ec264817301fe 0x3c4ad89590b72) (w 0x4003800b000a 0xde0a8800a803b 0x24f44ae890f0075 0x23d401b8871003a))) (q (q (w 0x14007895b03fe 0x258a00ec0070016 0x3c005801d1c16 0x213c0cb8d7a803b) (w 0x144ad80530f96 0x21c4003807500f6 0x7436c80c10202 0x21ba002c00f0016)) (q (w 0x252c0038305020e 0x163478001000a 0x38b44b54007829e 0x1a3c000894d000a) (w 0x1b446d4801a8017 0x1b4407781af1512 0x12007c167000a 0x22a00dc151005e)))))) (q (q (q (q (q (w 0x44c39a82970542 0x25c47a6802502b6 0x12c40388085038a 0x140d78179030a) (w 0xf841358fdc803b 0x960bc8185096e 0x7e4402871f007d 0x70c52287710306)) (q (w 0x2164150866100f2 0x6140c48165004a 0xbe00281af02f2 0x290a01bd0110d4d) (w 0x182c32683eb052e 0xf0431280370c12 0x8a01dc68d0a56 0x25c4011c62f07de))) (q (q (w 0x9ac2508e630076 0xbc29685571de6 0x1a34295832f0666 0x251c00e89370016) (w 0xbe0028185000e 0x1284089801f03c9 0x3a842d680d10026 0x15fc3a3879f1342)) (q (w 0x14cc29d87710ac6 0x2fa41b98a050a5a 0x1a34295801d005e 0x6bc0bc89750016) (w 0x140c28007128e 0x27c01982e2803b 0x21401e80950566 0x12dc0d78179030a)))) (q (q (q (w 0xf2c0db851c803f 0x262405280a3105e 0x3f74197856304d6 0x24dc1d284b7004a) (w 0x140c28947003e 0x75c00940258002 0x20dc41787651322 0xdc5d4860b07d6)) (q (w 0x4e34685b905d2 0x1894304831b01a9 0x25c41e080370026 0x308c1358e630046) (w 0x9429685571de6 0x12dc00f8937074a 0x2c00e819d10b2 0x1c4a389750d1a))) (q (q (w 0x3c0018005030a 0x1401c80270036 0x4040c288fe800f 0x140038031002a) (w 0x14c15581de800f 0xadc0c886dd036a 0x3eba009c005001f 0x25c442c8b010fce)) (q (w 0x1824135839d175a 0x2a240f88f950cc6 0x1564077812f0326 0x2403189370da2) (w 0x53c4a38589001a 0x16240068009023a 0x4240f980ac8013 0x4bc716866f0476))))) (q (q (q (q (w 0x409a80ef034a 0x1c09e800b0012 0x260028589001a 0x4d4004812d11fd) (w 0x47c0028589001a 0x260028589001a 0x3c419781650315 0x182413a856316ea)) (q (w 0x10ac2ab83b30f7a 0x3dc34686a1026e 0x3600080050962 0x34ec048803501a5) (w 0x6fc27e8041196e 0x3dc33e8e2307d2 0x5600084b100be 0x6e353860b07d5))) (q (q (w 0x281407881651cc9 0x142b1859d0b4a 0x5143758054803b 0x4742488003192a) (w 0x179c14f8286803f 0x4744ba80030056 0x56453f846c8047 0x2f5c1cf872b0e86)) (q (w 0x8c03280671116 0x6442c801f01ce 0x474248800d003a 0x17c4ba80031f0a) (w 0x25c417485b90962 0x4f407b8947002a 0x6a006c68d000a 0x1d9402c89ab106e)))) (q (q (q (w 0x1a3476182fd0eba 0x39243eb40158006 0x50a00cccf3039e 0xcbc386816516fe) (w 0x158c502882501e2 0x874032801908b6 0xfa40df84fd079a 0x124400a89711c46)) (q (w 0x1a347c2811d0a56 0x3dc4a384b112ea 0x4006813d000a 0x23fc36e817e801b) (w 0x1dd2006c005001a 0xdc039860d163a 0x1a34005802905d2 0x66003811d0006))) (q (q (w 0x283c52d8f2919dd 0x30a42458279053e 0x310463685e70e1e 0xc42c8fc91f5e) (w 0x4f47c2849112ea 0x24dc4a383a5023a 0xcec4e9802c8037 0x1c440a28d610e1a)) (q (w 0x5b40c4401d8d1a 0x18bc01a819f0022 0x9d4050864d0c62 0xae425b80b91326) (w 0x26a008c0010366 0x1c3c38689ab13a6 0x1a34005805d0bce 0x18bc326401f823a))))))) (q (q (q (q (w 0x2e400882751de6 0x7406e801f00ca 0x6c05984b70572 0x53c4a3801912e2) (w 0x24dc4ba86a1000a 0x3e14248800b001a 0x24003811d027a 0x12c38740118002)) (q (w 0x251c1d2807f00ba 0x8ec03d89750006 0x53c09e8f8506d6 0x44003800b000a) (w 0x1c004800d126e 0x2d6438640038016 0x3747cd81430b56 0x4746e584ef1bee))) (q (q (w 0x4600080050992 0x301c4b885010781 0x442a78b090b4e 0x132449b807b0d42) (w 0x40028017032a 0x2c00980050dba 0x197c23280428023 0x26843cb891f0812)) (q (w 0x1c3c3868713141e 0x5246bd8c4103fa 0xe9408e807b17e2 0x239432f891e802f) (w 0x1c3c3868a0f1342 0x9aa00cc11d028e 0x12dc2d8818d0146 0x194a00dc053036a)))) (q (q (q (w 0x303c128801b07ce 0x1425b86dd00a6 0x6406e80010576 0x251c00b819710b2) (w 0x4c03d86a10022 0x3449b800311fe 0x38b400580070012 0x32c4aa4001800a)) (q (w 0x5c2001c0050002 0xa8449d884d0aa6 0xc2958735002a 0x2c00281990922) (w 0x2544004868d000e 0xe000802112aa 0xaac079804706d1 0x6d4029800f02c2))) (q (w 0x47400188f30182 0x144aa86d7000e 0x68f0002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h108 h116 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2670142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,Z946,Z1825,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z174,Z3982,Z174,Z174⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z497 78),Z4077,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1431,(R Z2196 u59 59),Z3341⟩,⟨(R u78 Z713 78),Z1649,Z2409,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1875 37),Z2798⟩,⟨⟨(R u78 Z287 78),Z4001,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1199,(R u120 Z2045 120),Z3158⟩,⟨⟨(R u27 Z520 27),(R Z4097 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1456 21),(R u101 Z2313 101),Z3463⟩,⟨(R u15 Z787 15),Z1723,Z2469,Z3666⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3901,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1041 u116 116),(R u37 Z1906 37),(R u120 Z2895 120)⟩,⟨⟨Z404,Z4024,Z404,Z404⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2074 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z567,Z4117,Z567,Z567⟩,(R Z1525 u14 14),(R Z2354 u14 14),Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),Z1756,Z2551,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,Z1316,(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨⟨(R Z616 u108 108),(R Z4138 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u78 Z1546 78),(R u78 Z2375 78),Z3577⟩,⟨Z908,Z1791,(R (R Z2615 u52 52) u59 59),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R (R Z1842 u44 44) u52 52),Z2753⟩,⟨⟨Z178,Z3988,Z178,Z178⟩,(R u85 Z1158 85),Z2016,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z501,Z4082,Z501,Z501⟩,Z1435,(R Z2220 u108 108),Z3417⟩,⟨(R u78 Z720 78),Z1656,Z2435,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63)⟩,⟨⟨(R u15 Z309 15),Z4007,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1215 120),(R u120 Z2049 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4103,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1490 85),(R u101 Z2322 101),Z3491⟩,⟨Z797,Z1728,Z2477,Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1052 21),(R u37 Z1910 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2093 121),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4122,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u78 Z1532 78),Z2361,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),Z1761,(R (R Z2565 u52 52) u58 58),Z3742⟩⟩,⟨⟨⟨Z149,Z3927,Z149,Z149⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨Z475,Z4048,Z475,Z475⟩,Z1326,Z2152,Z3321⟩,⟨⟨(R u78 Z650 78),Z4143,(R u78 Z650 78),(R u78 Z650 78)⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),(R u15 Z2386 15),Z3598⟩,⟨Z924,Z1799,Z2639,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1848,(R Z2777 u56 56)⟩,⟨⟨Z183,Z3993,Z183,Z183⟩,(R u85 Z1168 85),Z2024,(R u57 Z3112 57)⟩,⟨⟨Z505,Z4086,Z505,Z505⟩,Z1439,(R u37 Z2278 37),Z3434⟩,⟨(R (R u15 Z748 15) u31 31),(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4013,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1221 120),(R u120 Z2054 120),Z3188⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,Z1501,Z2332,Z3508⟩,⟨(R u78 Z817 78),Z1735,Z2485,Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u91 91),(R u121 Z2106 121),(R u120 Z3304 120)⟩,⟨⟨Z597,Z4127,Z597,Z597⟩,(R u78 Z1538 78),Z2367,Z3564⟩,⟨Z896,Z1770,(R (R Z2588 u116 116) u122 122),Z3756⟩⟩,⟨⟨⟨Z156,Z3931,Z156,Z156⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨(R Z484 u14 14),Z4068,(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1338 u122 122),(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨⟨(R u78 Z698 78),(R Z4151 u60 60),(R u78 Z698 78),(R u78 Z698 78)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u63 Z2390 63),Z3614⟩,⟨Z930,Z1809,(R Z2644 u116 116),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R (R Z1868 u108 108) u116 116),(R u120 Z2793 120)⟩,⟨⟨Z187,Z3997,Z187,Z187⟩,Z1187,(R Z2035 u56 56),(R u121 Z3137 121)⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,(R Z1445 u91 91),(R u101 Z2304 101),Z3445⟩,⟨(R u15 Z783 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2460 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u116 116),(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨Z396,Z4020,Z396,Z396⟩,(R u120 Z1227 120),Z2059,(R Z3207 u122 122)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4112,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1513,Z2343,Z3514⟩,⟨Z821,Z1752,(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3915 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u58 58),Z2126,(R u120 Z3308 120)⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,(R u78 Z1542 78),(R u78 Z2371 78),Z3570⟩,⟨Z901,Z1775,(R (R Z2593 u116 116) u122 122),Z3762⟩⟩,⟨⟨⟨Z160,Z3935,Z160,Z160⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z491 78),Z4072,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R Z2191 u44 44) u59 59),Z3334⟩,⟨⟨(R u78 Z707 78),Z4158,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1637,(R u63 (R u15 Z2398 15) 63),Z3618⟩,⟨(R u27 Z941 27),Z1814,(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z953 27),Z1831,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z175,Z3983,Z175,Z175⟩,(R Z1154 u31 31),(R u101 Z1999 101),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u78 Z498 78),Z4079,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1432,(R Z2217 u108 108),Z3351⟩,⟨(R u78 Z717 78),Z1650,Z2413,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1878 37),Z2804⟩,⟨⟨(R u78 Z288 78),Z4002,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1205 u56 56),Z2046,Z3167⟩,⟨⟨Z521,(R Z4098 u60 60),Z521,Z521⟩,(R Z1470 u31 31),(R u101 Z2316 101),Z3465⟩,⟨Z794,Z1724,Z2470,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u120 Z2899 120)⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4118,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1527,Z2356,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,Z2560,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z1958,(R u121 Z2935 121)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1317,(R Z2142 u58 58),Z3318⟩,⟨⟨(R Z617 u108 108),Z4139,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1548,Z2382,Z3578⟩,⟨Z920,Z1796,(R (R Z2616 u52 52) u59 59),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R (R Z1843 u44 44) u52 52),Z2770⟩,⟨⟨Z180,Z3989,Z180,Z180⟩,(R u85 Z1159 85),Z2018,Z3105⟩,⟨⟨(R u78 Z502 78),Z4083,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1436,(R Z2221 u108 108),Z3418⟩,⟨(R u78 Z722 78),Z1658,Z2437,Z3645⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,Z1017,(R u101 Z1889 101),(R u63 Z2826 63)⟩,⟨⟨(R Z323 u5 5),Z4008,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1217 120),(R u120 Z2051 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4104,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R u85 Z1493 85),Z2325,Z3495⟩,⟨(R u78 Z814 78),Z1729,(R Z2482 u108 108),Z3694⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u120 Z3301 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4124,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1533,(R u78 Z2362 78),Z3546⟩,⟨(R u85 (R u65 Z875 65) 85),Z1762,(R Z2566 u58 58),Z3746⟩⟩,⟨⟨⟨Z150,Z3928,Z150,Z150⟩,(R u85 Z1103 85),(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,Z1328,Z2161,Z3322⟩,⟨⟨(R u78 Z651 78),(R Z4145 u60 60),(R u78 Z651 78),(R u78 Z651 78)⟩,Z1606,Z2387,Z3601⟩,⟨Z925,Z1800,(R Z2641 u116 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u91 91),(R (R Z1865 u108 108) u116 116),(R u120 Z2790 120)⟩,⟨⟨Z184,Z3994,Z184,Z184⟩,(R u85 Z1170 85),Z2026,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1440,(R u37 Z2285 37),Z3436⟩,⟨(R (R u15 Z749 15) u31 31),(R u37 (R u1 Z1677 1) 37),(R Z2457 u44 44),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1894 101),(R u120 Z2842 120)⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,(R u120 Z1223 120),Z2055,Z3198⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,Z1504,Z2335,Z3509⟩,⟨(R u78 Z818 78),Z1749,(R Z2486 u108 108),Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u121 Z2109 121),(R u120 Z3305 120)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1539,(R u78 Z2368 78),Z3566⟩,⟨Z897,Z1771,(R (R Z2589 u116 116) u122 122),Z3758⟩⟩,⟨⟨⟨Z157,Z3932,Z157,Z157⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨(R u78 Z486 78),Z4069,(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1339 u122 122),(R Z2168 u122 122),Z3328⟩,⟨⟨(R u78 Z700 78),Z4152,(R u78 Z700 78),(R u78 Z700 78)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u15 Z2391 15),Z3615⟩,⟨Z932,Z1810,(R Z2645 u116 116),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R (R Z1869 u108 108) u116 116),(R u120 Z2794 120)⟩,⟨⟨Z188,Z3998,Z188,Z188⟩,Z1190,Z2042,(R u121 Z3138 121)⟩,⟨⟨(R u15 Z517 15),Z4091,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1447,(R u101 Z2307 101),Z3447⟩,⟨(R u15 Z784 15),(R u101 (R u65 Z1703 65) 101),(R (R Z2461 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1038 u116 116),(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨Z401,Z4021,Z401,Z401⟩,(R u120 Z1228 120),Z2064,(R Z3209 u122 122)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4114,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1515,Z2346,Z3515⟩,⟨Z822,Z1753,(R u121 Z2516 121),Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),Z2135,Z3309⟩,⟨⟨(R Z613 u108 108),Z4134,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u78 Z1543 78),Z2372,Z3572⟩,⟨Z903,Z1782,Z2594,Z3763⟩⟩,⟨⟨⟨Z161,(R Z3937 u60 60),Z161,Z161⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨⟨(R u78 Z492 78),Z4073,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨⟨(R u78 Z708 78),Z4159,(R u78 Z708 78),(R u78 Z708 78)⟩,Z1642,(R u63 Z2399 63),Z3619⟩,⟨Z943,Z1817,(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z954 27),(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z176,Z3984,Z176,Z176⟩,(R u85 Z1156 85),Z2009,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,Z1433,(R Z2218 u108 108),Z3388⟩,⟨(R u78 Z718 78),Z1653,(R (R Z2432 u79 79) u127 127),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1879 37),Z2806⟩,⟨⟨(R u78 Z291 78),Z4003,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3178⟩,⟨⟨(R u27 Z522 27),Z4099,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3467⟩,⟨Z795,Z1726,Z2471,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3904,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z408 1),Z4026,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R u57 Z2083 57),(R (R u63 (R Z3235 u31 31) 63) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4119,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u78 Z1529 78),Z2358,Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,(R (R Z2562 u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨Z473,Z4045,Z473,Z473⟩,Z1319,(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R (R (R Z1602 u79 79) u91 91) u127 127),Z2383,Z3579⟩,⟨Z922,Z1797,(R (R Z2618 u52 52) u59 59),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R (R Z1844 u44 44) u52 52),Z2771⟩,⟨⟨Z181,Z3991,Z181,Z181⟩,(R u85 Z1166 85),Z2020,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u78 Z503 78),Z4084,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1437,Z2222,Z3432⟩,⟨(R u78 Z723 78),Z1659,Z2439,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1020,(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨⟨Z332,(R Z4011 u60 60),Z332,Z332⟩,(R u120 Z1218 120),Z2052,(R Z3183 u58 58)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4105,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1496,Z2329,Z3500⟩,⟨(R u78 Z815 78),Z1732,(R Z2483 u108 108),Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z434 65),(R Z4031 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z3302⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,(R u78 Z1536 78),(R u78 Z2365 78),Z3547⟩,⟨Z883,Z1763,(R (R Z2567 u52 52) u58 58),Z3747⟩⟩,⟨⟨⟨Z151,Z3929,Z151,Z151⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨(R Z480 u14 14),Z4066,(R Z480 u14 14),(R Z480 u14 14)⟩,(R Z1336 u122 122),(R (R Z2164 u108 108) u122 122),Z3323⟩,⟨⟨(R u78 Z654 78),Z4146,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1620,(R u63 Z2388 63),Z3603⟩,⟨Z927,Z1801,(R Z2642 u116 116),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z986 u91 91),(R Z1866 u108 108),(R u120 Z2791 120)⟩,⟨⟨Z185,Z3995,Z185,Z185⟩,Z1180,Z2029,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u15 Z513 15),Z4088,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1441 u91 91),(R u37 Z2287 37),Z3437⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 Z1895 101),Z2851⟩,⟨⟨Z372,Z4017,Z372,Z372⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R Z3205 u122 122)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4109,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1507,Z2340,Z3510⟩,⟨(R u78 Z819 78),Z1750,(R Z2487 u108 108),Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3912,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u101 Z1935 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z446 65),Z4037,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1305,Z2112,Z3306⟩,⟨⟨Z603,(R Z4130 u60 60),Z603,Z603⟩,(R u78 Z1540 78),Z2369,Z3568⟩,⟨Z898,Z1773,(R (R Z2591 u116 116) u122 122),Z3759⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R Z1340 u122 122),(R (R Z2169 u108 108) u122 122),Z3331⟩,⟨⟨(R u78 Z701 78),(R Z4156 u60 60),(R u78 Z701 78),(R u78 Z701 78)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u63 (R u15 Z2392 15) 63),Z3616⟩,⟨Z934,Z1811,Z2646,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R (R Z1870 u108 108) u116 116),Z2796⟩,⟨⟨Z189,Z3999,Z189,Z189⟩,Z1193,(R u120 Z2043 120),(R u121 Z3150 121)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4092,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R u21 Z1452 21),(R u101 Z2310 101),Z3449⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1704 65) 101),Z2464,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u116 116),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120)⟩,⟨⟨Z402,Z4022,Z402,Z402⟩,Z1229,(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1518,(R Z2351 u14 14),Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),Z1754,Z2537,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3920,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),(R u120 Z3310 120)⟩,⟨⟨(R Z614 u108 108),Z4135,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1544,(R u78 Z2373 78),Z3574⟩,⟨Z904,Z1785,Z2607,Z3764⟩⟩,⟨⟨⟨Z164,Z3938,Z164,Z164⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨(R u78 Z709 78),(R Z4165 u60 60),(R u78 Z709 78),(R u78 Z709 78)⟩,Z1643,(R u63 (R u15 Z2401 15) 63),Z3620⟩,⟨(R u27 Z944 27),Z1818,(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z956 27),(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z177,Z3987,Z177,Z177⟩,(R u85 Z1157 85),Z2011,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z500,Z4081,Z500,Z500⟩,Z1434,(R Z2219 u108 108),Z3412⟩,⟨(R u78 Z719 78),Z1655,(R (R Z2434 u79 79) u127 127),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1882 37),(R u63 Z2823 63)⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,Z1213,Z2048,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4100,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3488⟩,⟨Z796,Z1727,Z2476,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3905,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R u37 Z1909 37),(R u120 Z2905 120)⟩,⟨⟨(R u1 Z411 1),Z4027,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2086,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4121 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1530,(R u78 Z2359 78),Z3540⟩,⟨(R u85 (R u65 Z868 65) 85),Z1760,(R (R Z2563 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨Z146,Z3926,Z146,Z146⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨Z474,(R Z4047 u60 60),Z474,Z474⟩,Z1325,Z2148,Z3320⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4142,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R (R (R Z1604 u79 79) u91 91) u127 127),(R u63 Z2385 63),Z3589⟩,⟨Z923,Z1798,Z2636,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,Z1845,(R Z2776 u56 56)⟩,⟨⟨Z182,Z3992,Z182,Z182⟩,(R u85 Z1167 85),Z2022,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z504 78),Z4085,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1438,Z2276,Z3433⟩,⟨(R (R u15 Z747 15) u31 31),(R u37 (R u1 Z1666 1) 37),Z2444,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨Z336,(R Z4012 u60 60),Z336,Z336⟩,Z1219,(R u120 Z2053 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4106,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1500,Z2330,Z3505⟩,⟨(R u78 Z816 78),Z1734,(R Z2484 u108 108),Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),(R u121 Z2102 121),Z3303⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,Z1537,Z2366,Z3563⟩,⟨Z894,Z1765,Z2586,Z3749⟩⟩,⟨⟨⟨Z155,Z3930,Z155,Z155⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨(R Z481 u14 14),Z4067,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1337 u122 122),(R (R Z2166 u108 108) u122 122),Z3325⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4149,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R (R Z1627 u28 28) u31 31),(R u15 Z2389 15),Z3613⟩,⟨Z929,Z1808,(R Z2643 u116 116),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z988 u91 91),(R Z1867 u116 116),(R u120 Z2792 120)⟩,⟨⟨Z186,Z3996,Z186,Z186⟩,Z1182,(R Z2034 u56 56),(R u57 Z3124 57)⟩,⟨⟨(R u27 Z515 27),Z4089,(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1442 u91 91),(R u37 Z2291 37),Z3439⟩,⟨(R u15 Z782 15),(R u101 (R u65 Z1692 65) 101),(R Z2459 u64 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨⟨Z380,Z4019,Z380,Z380⟩,(R u120 Z1226 120),(R u120 Z2057 120),(R Z3206 u122 122)⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z4111 u60 60),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1511,Z2341,Z3512⟩,⟨Z820,Z1751,Z2488,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z449 65),Z4038,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),Z2117,(R u120 Z3307 120)⟩,⟨⟨Z605,Z4131,Z605,Z605⟩,Z1541,(R u78 Z2370 78),Z3569⟩,⟨Z899,Z1774,(R Z2592 u122 122),Z3760⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,Z1129,(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z489,Z4071,Z489,Z489⟩,(R u27 Z1355 27),Z2170,Z3333⟩,⟨⟨(R u78 Z706 78),(R Z4157 u60 60),(R u78 Z706 78),(R u78 Z706 78)⟩,(R (R Z1632 u28 28) u64 64),(R u63 Z2394 63),Z3617⟩,⟨Z936,Z1813,Z2700,Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,Z1001,(R u37 Z1873 37),Z2797⟩,⟨⟨(R u78 Z284 78),Z4000,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1196,Z2044,(R Z3155 u127 127)⟩,⟨⟨(R u15 Z519 15),Z4093,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1455 21),(R u101 Z2311 101),Z3460⟩,⟨(R u15 Z786 15),Z1712,Z2465,Z3665⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R Z1040 u116 116),Z1905,(R u120 Z2893 120)⟩,⟨⟨Z403,Z4023,Z403,Z403⟩,Z1235,(R u57 Z2070 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,(R Z1521 u14 14),(R Z2353 u14 14),Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,Z2541,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z462,Z4042,Z462,Z462⟩,Z1315,(R (R Z2140 u44 44) u58 58),(R Z3313 u127 127)⟩,⟨⟨(R Z615 u108 108),Z4136,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u78 Z1545 78),(R u78 Z2374 78),Z3575⟩,⟨Z906,Z1787,Z2613,Z3775⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,(R u21 Z1141 21),(R u101 Z1997 101),Z3085⟩,⟨⟨(R u78 Z496 78),(R Z4076 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨(R u78 Z711 78),Z1644,(R u63 (R u15 Z2402 15) 63),Z3632⟩,⟨(R u27 Z945 27),Z1822,(R u37 (R u21 Z2720 21) 37),Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
