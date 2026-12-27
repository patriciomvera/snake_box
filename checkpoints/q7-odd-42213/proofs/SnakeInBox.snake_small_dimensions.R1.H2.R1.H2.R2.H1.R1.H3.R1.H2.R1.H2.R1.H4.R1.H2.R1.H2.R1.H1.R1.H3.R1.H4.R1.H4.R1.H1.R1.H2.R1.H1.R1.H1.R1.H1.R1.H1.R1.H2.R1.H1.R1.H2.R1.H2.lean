import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 16040730831) (lf 1126035161941164210)) (node (lf 84122371432581) (lf 106114751766673) (lf 119311441649815) (lf 3293461)) (node (lf 10256632912558071889926) (lf 106115557187765) (lf 141302345490649) (lf 3293521)) (node (lf 55528088969221) (lf 12027736550504854511622) (lf 62129722466349) (lf 1884262))) (node (node (lf 9463472261) (lf 11611185293) (lf 62128917192781) (lf 139654822838458)) (node (lf 13758734477) (lf 11289668611578937106450) (lf 123709622395033) (lf 3326241)) (node (lf 18143619768329) (lf 1144019871287689390) (lf 55531981545509) (lf 3178861)) (node (lf 810742502202318980) (lf 40136939708425) (lf 69826438291535) (lf 125356405981236))) (node (node (lf 11208302727) (lf 12819226791) (lf 132506252353737) (lf 140203773386943)) (node (lf 7674638247921714299016) (lf 1499191) (lf 794715) (lf 3309867)) (node (lf 12684894349) (lf 55530505183301) (lf 61029808136231) (lf 1179664)) (node (lf 96218610196615) (lf 647245) (lf 1974385) (lf 123158187999296))) (node (node (lf 40133852209157) (lf 62126769446957) (lf 14698569875) (lf 3195139)) (node (lf 5704687635) (lf 12819341499) (lf 12913288357932669026382) (lf 3195205)) (node (lf 10805780625) (lf 117111747289221) (lf 128108608659625) (lf 116558433779736)) (node (lf 26391030841380) (lf 13758931085) (lf 1007699) (lf 123159664394326)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 13893165199) (lf 16577781975)) (node (lf 110512261111941) (lf 132504104607913) (lf 9076770979996205891734) (lf 3277079)) (node (lf 118207768879251) (lf 12953559221) (lf 1013431976446263456) (lf 3178845)) (node (lf 10773348923201055662084) (lf 127008023060679) (lf 132507057823949) (lf 116559507521576))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 62128917192721) (lf 892989)) (node (lf 113261375783055) (lf 12550856883) (lf 1008925627771322520) (lf 3309861)) (node (lf 119307280507017) (lf 4362567712) (lf 55531914428452) (lf 3342701)) (node (lf 30239724216359) (lf 43985364631560) (lf 13503584176538181550126) (lf 105565330604086))) (node (node (lf 13355835527) (lf 16040583343) (lf 8855446076609906933904) (lf 9445881521099197104318)) (node (lf 1204243) (lf 30239925518358) (lf 794701) (lf 3244337)) (node (lf 103364831690892) (lf 55530236715013) (lf 60480052314150) (lf 109960827043856)) (node (lf 127004935774343) (lf 1794255) (lf 62129789829200) (lf 139650862661696))) (node (node (lf 40134926016521) (lf 62126769446929) (lf 118761551708356) (lf 3293443)) (node (lf 5704687621) (lf 16845889723) (lf 123710025162959) (lf 3342661)) (node (lf 15100813457) (lf 1026932878649892996) (lf 132506789388489) (lf 126454038577176)) (node (lf 92919941079177) (lf 5436465223) (lf 679987) (lf 139652339056726)))) (node (node (node (lf 1089541) (lf 3020201997) (lf 1712209) (lf 1040507)) (node (lf 7379454317793297612932) (lf 8855234388183685070992) (lf 119311441764553) (lf 3195163)) (node (lf 118209782145171) (lf 106115691405495) (lf 1153045214162190496) (lf 3244383)) (node (lf 125905692598437) (lf 118211393151111) (lf 131957301805228) (lf 126455112319016))) (node (node (lf 2617319431) (lf 7449485359) (lf 132506252353743) (lf 69827176546398)) (node (lf 44533509529617) (lf 3557187621) (lf 745499) (lf 3227943)) (node (lf 118757994471574) (lf 869299194305052832) (lf 1062977070778040484) (lf 3260783)) (node (lf 56628540153895) (lf 119311039013061) (lf 140203907735759) (lf 123157516910646))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 6107619411) (lf 141304358904001)) (node (lf 679955) (lf 855784546461073558) (lf 53332690034775) (lf 3227955)) (node (lf 35736342700049) (lf 11953868503918762827780) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 127005875298439) (lf 663629) (lf 141303419314385) (lf 125357748158536))) (node (node (lf 79791760605864921497911300) (lf 106114751783081) (lf 14497259716) (lf 3178761)) (node (lf 1237015) (lf 35738222026805) (lf 140202699579599) (lf 3342663)) (node (lf 123708011454617) (lf 56630687899719) (lf 1080992019110461640) (lf 1474612)) (node (lf 1044928033423917192) (lf 7449731143) (lf 2023635) (lf 139653010145376)))) (node (node (node (lf 106501) (lf 11879686309) (lf 53331750412305) (lf 8523833403)) (node (lf 9731940485) (lf 3557187603) (lf 119311441666201) (lf 3178785)) (node (lf 963870385950048390) (lf 140200686117039) (lf 15504023779) (lf 3195235)) (node (lf 99517413499013) (lf 1035941177416278150) (lf 62129856897103) (lf 109963242962996))) (node (node (lf 4764917767) (lf 11879702695) (lf 132505178579145) (lf 141304358887615)) (node (lf 114909770817679) (lf 12617949362) (lf 14967070875) (lf 3162411)) (node (lf 155037179535378) (lf 1153027620231053472) (lf 1892455) (lf 3252619)) (node (lf 10846928735012546469894) (lf 8560226109437932765320) (lf 131407143362735) (lf 139650191573046))) (node (node (lf 40133852209159) (lf 35737416605737) (lf 14698586323) (lf 141304291786944)) (node (lf 14161207443) (lf 1107989974220062870) (lf 69825498701903) (lf 3277117)) (node (lf 1297071879269580816) (lf 125908377215173) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 1384489) (lf 14027432133) (lf 9445818464107209818288) (lf 117661971955796))) (node (node (lf 110510650499207) (lf 132503030849681) (lf 51682885648454) (lf 3260685)) (node (lf 47830433718279) (lf 4362575925) (lf 6510338081) (lf 3260747)) (node (lf 29140078370853) (lf 56630687883271) (lf 7584194661) (lf 1736788)) (node (lf 483373) (lf 7449731087) (lf 2056371) (lf 131956831289446))))) (node (node (node (node (lf 155653) (lf 1532079) (lf 14027448463) (lf 17114783975)) (node (lf 92918464454789) (lf 132504104607917) (lf 9076798002144061571270) (lf 3326229)) (node (lf 10256777027746147745798) (lf 12953559227) (lf 141302345441489) (lf 3342673)) (node (lf 29140078338053) (lf 118211393167559) (lf 7315693645) (lf 1966192))) (node (node (lf 11074084997) (lf 15906218149) (lf 62128917192777) (lf 1007725)) (node (lf 918828891648401540) (lf 12282405043) (lf 1008925627905638600) (lf 3178789)) (node (lf 2214797321) (lf 1581121) (lf 59930162274341) (lf 3195245)) (node (lf 1026915284316102788) (lf 44535120453641) (lf 69826438291503) (lf 126455917625396))) (node (node (lf 13355786375) (lf 11745419407) (lf 123709085524113) (lf 9445881521099734106334)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 745557) (lf 3326251)) (node (lf 103364831690892) (lf 42336097181701) (lf 60480052543558) (lf 98965710602256)) (node (lf 127005338443943) (lf 181425459019852) (lf 62129856946257) (lf 125357211287616))) (node (node (lf 40134925950981) (lf 35737416572945) (lf 981902380739747986) (lf 3227907)) (node (lf 3556974597) (lf 12685107355) (lf 12913288357382577635406) (lf 3227973)) (node (lf 12953329817) (lf 125907840311429) (lf 132506789404873) (lf 117657945423896)) (node (lf 22542538801160) (lf 15906480269) (lf 1007667) (lf 125358687682646)))) (node (node (node (lf 1204357) (lf 4094042157) (lf 16040845519) (lf 16577781943)) (node (lf 92919001391241) (lf 132503030800529) (lf 9076798002144061472918) (lf 3293463)) (node (lf 100615582834823) (lf 12953559213) (lf 1153045214564909216) (lf 3244381)) (node (lf 10773348927599370608644) (lf 118210990497927) (lf 132507057823917) (lf 117659019165736))) (node (node (lf 13221798021) (lf 1433647) (lf 101553901350691461298487312) (lf 8188166204)) (node (lf 113261375774854) (lf 12282388627) (lf 1794139) (lf 3326245)) (node (lf 119307817394313) (lf 4362469408) (lf 59380406452260) (lf 3162479)) (node (lf 25841275035655) (lf 43985364615176) (lf 140203907735783) (lf 109963377180726))) (node (node (lf 11208417415) (lf 16040452239) (lf 8855446076609772716176) (lf 9445881518900173848766)) (node (lf 188435) (lf 3691298838) (lf 696397) (lf 3260721)) (node (lf 12617728140) (lf 55531042086981) (lf 131407277777095) (lf 117657408552976)) (node (lf 100617059360903) (lf 14631420108) (lf 62129789829168) (lf 116561655005256))) (node (node (lf 40134926082057) (lf 91880723694654925561987088) (lf 14497259730) (lf 3318163)) (node (lf 1243022086067339268) (lf 12550824091) (lf 140202833862871) (lf 3211591)) (node (lf 15101075617) (lf 1630279) (lf 132506789388457) (lf 131951596797976)) (node (lf 792726454291169416) (lf 6376005711) (lf 67076786634802) (lf 125359358771296)))) (node (node (node (lf 73733) (lf 7315234853) (lf 53331750412361) (lf 1007707)) (node (lf 7379454317793767399558) (lf 1466419) (lf 119311441764505) (lf 3244315)) (node (lf 118209782145159) (lf 140200686117051) (lf 1859683) (lf 3318163)) (node (lf 99517145063557) (lf 127007486173319) (lf 130307430383788) (lf 131952670539816))) (node (node (lf 4764803079) (lf 3154436111) (lf 123709085573265) (lf 8523825262)) (node (lf 2951623176328392572936) (lf 4094074917) (lf 6376087635) (lf 3260711)) (node (lf 118757524684936) (lf 1153027620231151792) (lf 1044961022799544484) (lf 3285391)) (node (lf 56627600613383) (lf 114912455598217) (lf 140203907735727) (lf 125356540198966))) (node (node (lf 1122313) (lf 62125695688745) (lf 5839151123) (lf 141304358772929)) (node (lf 1812127763) (lf 1107989974220161190) (lf 69825498701915) (lf 3309875)) (node (lf 53328528744465) (lf 11953940565911115702276) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 819750800968704134) (lf 630853) (lf 9445818464107210014928) (lf 126457259802696))) (node (node (lf 79791760605869319544422404) (lf 132503030849705) (lf 1761367) (lf 3211529)) (node (lf 30238247673875) (lf 4362575931) (lf 1008928926708973774) (lf 3162443)) (node (lf 123708011454609) (lf 47833655336967) (lf 1080992019110232232) (lf 1490998)) (node (lf 1044931881915957384) (lf 5302181903) (lf 2023603) (lf 126459138850916)))) (node (node (node (lf 303109) (lf 12685025453) (lf 53331750395977) (lf 17114816731)) (node (lf 11611021453) (lf 3959873587) (lf 123709622493385) (lf 3211553)) (node (lf 1253401) (lf 140200551866551) (lf 1876069) (lf 3228003)) (node (lf 125906229502117) (lf 1035945575462789254) (lf 62129856897071) (lf 116560312827956))) (node (node (lf 4765048839) (lf 12819243183) (lf 132506252353741) (lf 141304358756543)) (node (lf 114910844559501) (lf 12148162724) (lf 16846119067) (lf 3195179)) (node (lf 12550627475) (lf 1153027620096835744) (lf 61029808365639) (lf 3187075)) (node (lf 10847144907794660253702) (lf 8560262138234951729288) (lf 140203773255855) (lf 109964048269376))) (node (node (lf 40134925950983) (lf 26941055115281) (lf 14295916691) (lf 141303352131776)) (node (lf 945853788618670227) (lf 9076653868811560468630) (lf 69825364451415) (lf 3326269)) (node (lf 1297089471455625232) (lf 117111478853765) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 26940786663461) (lf 15906513101) (lf 9445818464106941382832) (lf 123159530176596))) (node (node (lf 92919001325703) (lf 106114751766697) (lf 51682885648406) (lf 3178773)) (node (lf 47832447000599) (lf 4362575917) (lf 53332689952801) (lf 3293515)) (node (lf 55528357437477) (lf 12027664488512367419398) (lf 62129722662989) (lf 1753174)) (node (lf 483375) (lf 4058707078566841466894) (lf 1859795) (lf 139653412798566))))) (node (node (node (node (lf 155655) (lf 12483674284) (lf 14966972615) (lf 17114783959)) (node (lf 92919001325701) (lf 132503030833297) (lf 8191327264458147414166) (lf 3211543)) (node (lf 10256777044238822162438) (lf 12685107381) (lf 123709622460577) (lf 3162451)) (node (lf 55528894341157) (lf 127007486189767) (lf 7315693613) (lf 2080894))) (node (node (lf 13221568645) (lf 15906349229) (lf 53331750363153) (lf 8255283261)) (node (lf 96216999387271) (lf 12550840499) (lf 977398781112287384) (lf 3227941)) (node (lf 17593863946248) (lf 35738221944865) (lf 59380406698052) (lf 3244397)) (node (lf 1026919682631049348) (lf 43985364631620) (lf 13503521126143398363182) (lf 131953475846196))) (node (node (lf 10134610055) (lf 16040452263) (lf 132506252353681) (lf 9445881521099734106302)) (node (lf 7674638256168252850312) (lf 3691397158) (lf 6510256205) (lf 3178801)) (node (lf 10738679948) (lf 55531042054213) (lf 60480052543526) (lf 100065222246416)) (node (lf 100616656707719) (lf 1695949) (lf 62129856946225) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 1744981) (lf 3252619)) (node (lf 5704458245) (lf 16845873339) (lf 123710025195735) (lf 3260741)) (node (lf 15100813465) (lf 125908377182341) (lf 132506789404841) (lf 123155503644696)) (node (lf 26391030841352) (lf 1062963875027648652) (lf 811091) (lf 126458199326806)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 16040714383) (lf 16577650871)) (node (lf 110511187435657) (lf 132504104607889) (lf 9076798001593970114710) (lf 3326231)) (node (lf 118207768879239) (lf 12685058221) (lf 1153045214564843680) (lf 3293533)) (node (lf 99517413531813) (lf 127007083520135) (lf 132507057627309) (lf 123156577386536))) (node (node (lf 882795696314450053) (lf 3288719399) (lf 123709085573321) (lf 2089087)) (node (lf 1187857) (lf 12550824083) (lf 778331) (lf 3162407)) (node (lf 87971199107208) (lf 35738154827808) (lf 130307497435301) (lf 3211631)) (node (lf 56628003282983) (lf 114912455614661) (lf 132507192058063) (lf 116560447045686))) (node (node (lf 13355901063) (lf 1450033) (lf 1728595) (lf 9408965512754617893054)) (node (lf 221203) (lf 100617327796375) (lf 1567305452923551820) (lf 3326257)) (node (lf 12617777292) (lf 46734412128261) (lf 128108608413863) (lf 123154966773776)) (node (lf 127005875364007) (lf 1679437) (lf 62129789599792) (lf 117661166649416))) (node (node (lf 79790579942186610048679940) (lf 91882494582086001678942224) (lf 118761551708356) (lf 3326211)) (node (lf 1243039678253383684) (lf 16845856923) (lf 140202833862863) (lf 3227975)) (node (lf 106113677861009) (lf 47834058006599) (lf 128108474212521) (lf 139648178307096)) (node (lf 1044931881915957412) (lf 7449747535) (lf 2056439) (lf 126458870415456)))) (node (node (node (lf 2483101701) (lf 4094009357) (lf 62127843434569) (lf 1007675)) (node (lf 7379454317793767399556) (lf 3691421747) (lf 123709622509769) (lf 3277083)) (node (lf 819738705199775878) (lf 106115691372719) (lf 6913040483) (lf 3342687)) (node (lf 125906229469349) (lf 127008023044231) (lf 1957999) (lf 139649252048936))) (node (node (lf 1543626759) (lf 7449468967) (lf 132505178595473) (lf 8523825246)) (node (lf 2951695233922430500872) (lf 32988906012708) (lf 8255168603) (lf 3309863)) (node (lf 972865490711134344) (lf 1153027620231151776) (lf 1062975421309026468) (lf 3309935)) (node (lf 56628540203047) (lf 119310502109321) (lf 140203773452495) (lf 126456051843126))) (node (node (lf 40133315338247) (lf 62126769446959) (lf 12470404365078758055954) (lf 141303419248833)) (node (lf 3422740499) (lf 1107989974220161174) (lf 53332690001999) (lf 3178813)) (node (lf 53330676293657) (lf 117111747322053) (lf 8781695141208057757862) (lf 1245208)) (node (lf 1035923583082487942) (lf 7315497029) (lf 9445818464107210014896) (lf 131954818023496))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 52232641470487) (lf 3326217)) (node (lf 47830433718291) (lf 4094124085) (lf 1843297) (lf 3195211)) (node (lf 1008911880453030032) (lf 56629748359175) (lf 1080992018976014504) (lf 1572928)) (node (lf 1044931881915941000) (lf 7449862223) (lf 2056419) (lf 131956697071716)))) (node (node (node (lf 565253) (lf 15906250925) (lf 62127843418185) (lf 17114816699)) (node (lf 13758505101) (lf 3691405331) (lf 123709622493337) (lf 3244321)) (node (lf 2214797335) (lf 140200551833775) (lf 59930162520133) (lf 3309923)) (node (lf 125905692565637) (lf 1035945575865442438) (lf 69826572574799) (lf 117659824472116))) (node (node (lf 9597689991) (lf 11879702671) (lf 123709085556881) (lf 140204578824415)) (node (lf 6493974569610265067656) (lf 103366241173668) (lf 1126021967331868826) (lf 3244331)) (node (lf 14698111123) (lf 1613893) (lf 61029808365607) (lf 3219847)) (node (lf 10847144912193109417990) (lf 8560262142083443769480) (lf 1080995317645164718) (lf 116561118134336))) (node (node (lf 40133315338245) (lf 62125695672361) (lf 14698602707) (lf 3162371)) (node (lf 3556974611) (lf 4094124083) (lf 69825364418639) (lf 3350935)) (node (lf 1297089473536073752) (lf 125907571875973) (lf 132506789404901) (lf 105563317338136)) (node (lf 26940786663433) (lf 14027432077) (lf 9445818463007429755056) (lf 131955623329876))) (node (node (lf 110511187370119) (lf 97318390276241) (lf 47834259308566) (lf 3227925)) (node (lf 47832446984211) (lf 4094074925) (lf 6510223393) (lf 3342667)) (node (lf 29139809902597) (lf 12027736546106405347334) (lf 7584194637) (lf 1835104)) (node (lf 163831125229612) (lf 14027448519) (lf 1859763) (lf 139654083887216))))) (node (node (node (node (lf 141838207991812) (lf 1417261) (lf 16040714439) (lf 17114783927)) (node (lf 110511187370117) (lf 106114751733905) (lf 9076798002144061571222) (lf 3227927)) (node (lf 100615582834835) (lf 106115557138605) (lf 1153045214564909264) (lf 3277139)) (node (lf 10773132750418941878276) (lf 113812943986823) (lf 13429734148748914294828) (lf 109962437656616))) (node (node (lf 11074117765) (lf 15906218125) (lf 62127843385361) (lf 1007677)) (node (lf 113811198713999) (lf 12148170899) (lf 1008925627905540248) (lf 3260709)) (node (lf 88520954929289) (lf 4362567728) (lf 59380406698020) (lf 3309933)) (node (lf 1368103) (lf 40136872591368) (lf 13503584177088541343790) (lf 139650057355316))) (node (node (lf 11208351879) (lf 12819226767) (lf 8855446076609906966728) (lf 9445881521099733975230)) (node (lf 7674638256168252833928) (lf 3691397142) (lf 794709) (lf 3211569)) (node (lf 12617777306) (lf 46734143692805) (lf 56631426072614) (lf 105562780467216)) (node (lf 127005875314855) (lf 1794253) (lf 62129722499121) (lf 131954281152576))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 696389) (lf 3260675)) (node (lf 5704687641) (lf 12819325083) (lf 140202833862875) (lf 3293509)) (node (lf 12953329809) (lf 954875284611965060) (lf 128108608430249) (lf 125354526933016)) (node (lf 26391030824968) (lf 1695823) (lf 811059) (lf 131955757547606)))) (node (node (node (lf 9798992004) (lf 4094009381) (lf 8781650092566125265038) (lf 2056315)) (node (lf 110512261243017) (lf 8855301943827497320616) (lf 123709622509781) (lf 3162395)) (node (lf 118209782161559) (lf 864795044787683500) (lf 9445746397715736690848) (lf 3211615)) (node (lf 95119098552453) (lf 127008023109831) (lf 130307497500845) (lf 125355600674856))) (node (node (lf 1543577607) (lf 3288719375) (lf 132505178595529) (lf 69827243663455)) (node (lf 26940249612297) (lf 1482805) (lf 745555) (lf 3211559)) (node (lf 972865490711134344) (lf 141300197744801) (lf 1062977070778040516) (lf 3244399)) (node (lf 30239321546759) (lf 119310502125765) (lf 132507192058031) (lf 117659958689846))) (node (node (lf 13356032135) (lf 35737416622121) (lf 5839167571) (lf 141304358904033)) (node (lf 417811) (lf 105015642742935) (lf 1826911) (lf 3162419)) (node (lf 1318945) (lf 55531042021381) (lf 131407143297191) (lf 125353990062096)) (node (lf 127005338427527) (lf 5436448837) (lf 62129655382064) (lf 123158724870216))) (node (node (lf 79791760533807327459983364) (lf 91882494649641645491191824) (lf 14295908548) (lf 3350935)) (node (lf 1243039680132431876) (lf 1548349) (lf 140202699612375) (lf 3293511)) (node (lf 123705863905425) (lf 56630151028807) (lf 132506789159081) (lf 1376296)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 2023651) (lf 131956428636256)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 62128917192783) (lf 8523833435)) (node (lf 1207006484530044932) (lf 3959857203) (lf 123709622509721) (lf 3326235)) (node (lf 963853893275631750) (lf 140200686117047) (lf 194620404039779) (lf 3162467)) (node (lf 125905424130181) (lf 963883583378350214) (lf 69826572574823) (lf 100067638165556))) (node (node (lf 2617434119) (lf 495422350444249102) (lf 123709085556937) (lf 8523726942)) (node (lf 2951695242168969052172) (lf 103366241173668) (lf 6376087579) (lf 3326247)) (node (lf 118757994471560) (lf 9445602264933595480224) (lf 1062977070777794724) (lf 3342703)) (node (lf 56628540137479) (lf 8560262142083443769540) (lf 140203773452463) (lf 131953610063926))) (node (node (lf 22541666164743) (lf 62125695688721) (lf 14430150867) (lf 141304291786976)) (node (lf 10403111059) (lf 1107986125593821334) (lf 69825498701911) (lf 3244349)) (node (lf 53330676293649) (lf 125907840344261) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 1035927981531652230) (lf 893005) (lf 8892402629997261095088) (lf 139651399532616))) (node (node (lf 92918464454791) (lf 132504104607919) (lf 52232641372183) (lf 3244301)) (node (lf 30238247673863) (lf 35738221977645) (lf 6510338129) (lf 3244363)) (node (lf 1351717) (lf 56630687948871) (lf 1941613) (lf 1638472)) (node (lf 385069) (lf 6375989263) (lf 2056403) (lf 139653278580836)))) (node (node (node (lf 4630814725) (lf 12684992677) (lf 44535388905489) (lf 16846119099)) (node (lf 13758472325) (lf 3959840787) (lf 119311307448473) (lf 3293473)) (node (lf 1677910025) (lf 864796144299327662) (lf 59930162520101) (lf 3342691)) (node (lf 125906229436549) (lf 1646665) (lf 69826572574767) (lf 123157382692916))) (node (node (lf 10134560903) (lf 16040468655) (lf 132505178579089) (lf 140204578824383)) (node (lf 7674566190327676371080) (lf 12617949348) (lf 6510305365) (lf 3260715)) (node (lf 119859250946194) (lf 46734412161093) (lf 56631493189671) (lf 83572547584016)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 1144046262788145326) (lf 117660629778496))) (node (node (lf 22541666164741) (lf 35737416605713) (lf 14430134419) (lf 3187075)) (node (lf 5704458259) (lf 549472143847866394) (lf 12913153249393756520526) (lf 3178821)) (node (lf 1297089473536073744) (lf 125908377247941) (lf 128108608659657) (lf 109961363914776)) (node (lf 26940786647049) (lf 15906480325) (lf 1007715) (lf 139652204838996))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 51682885550102) (lf 3277077)) (node (lf 47832446984199) (lf 11658630518499585720364) (lf 53332622835744) (lf 3211601)) (node (lf 55528894308389) (lf 12027736550504451858438) (lf 7584194605) (lf 1867876)) (node (lf 1433773) (lf 14966989007) (lf 1728691) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e23ffc37108f1 0xb62400c37709aa 0xafa168c2d10be6 0xb5216cc199061a) (w 0x184431a48038546 0x201e227847a900b 0x202610f82210285 0xc4e18983190409)) (q (w 0x28a405c5e10c69 0x13c4241480d87c2 0x179c164480f8c0a 0xdc423f48118a8e) (w 0x20560d482c49027 0x1a8c35e818903fa 0x1974331865f0cca 0x17f42a94817800e))) (q (q (w 0x17dc32148198be6 0xb8c09f481b8be2 0xb1a40ec145029a 0x17a423d481f8bc6) (w 0x208e14a82c69043 0x122a412c605090d 0x1aca242c4850be2 0x14542a1448b8e66)) (q (w 0x209e39e86f48d67 0x142a414c1710ef9 0x127c3ed482b8ca6 0x12743e547db8f9e) (w 0x1ef23edc7db0942 0x1222416c7bb093e 0x1844318482f8712 0x11e42f086309063)))) (q (q (q (w 0x1f5c25087f09067 0x1ddc250877c906b 0x20e63088632906f 0x1dd2348c73d0d21) (w 0x17cc15c483b82c6 0x20fe3428102907b 0xb12420c27b0409 0xd5423842338466)) (q (w 0x211622085109087 0x1bea335c66b0d15 0x7f41e186c10e26 0x211e2d982048d17) (w 0x20ca424c2a70571 0x3a1fcc3f307f2 0x63415f48338716 0x7f433786c29097))) (q (q (w 0x213622b846a8d87 0x14a2427c60705a9 0x1ce434348518bce 0x1a36337868c8d0f) (w 0x3a429c2190409 0xc6c10248558556 0x21662bc876690af 0xd6415e85ff08dd)) (q (w 0x1454294485b832a 0x5940b187c090bb 0x21860b2877c90bf 0x18d2431c165025d) (w 0x17fc16b48658c2e 0x181c16b48678be2 0x1b0636081fc90d3 0x12f2435c5970c6d))))) (q (q (q (q (w 0x11ea436c461027a 0x58c09b486f9016 0x21ce084800e90e3 0x183416b4875821a) (w 0x21e6083800e90ef 0xa240f9487b8216 0x234097487d8ade 0x2206134832c90ff)) (q (w 0x1802441c3590a65 0x209c396461f8c3e 0x221e2d288858786 0xb14444c5e30c69) (w 0x223639c86629117 0x1642447c0070d7a 0x224629785330446 0xf0c003888d0ded))) (q (q (w 0x224e14a82b4911b 0x149a44ac7390ded 0x135c23c48978bbe 0x226e14a82c49133) (w 0x14a244ec09d017d 0x19bc336489f82fe 0x19be15380da8cdb 0x782450c2a90c01)) (q (w 0xaa410248a382fe 0x229e2278478914b 0x1eea454c3110669 0x1eda455c7c3068a) (w 0xf2a456c7b30af2 0x176c2ea83fd0b1a 0x176c10e85d2915f 0x22ce2e985931163)))) (q (q (q (w 0xcb245ac61d0409 0x3ec23f48b785f2 0x22ee2bf862a9173 0x1a45ec0f10249) (w 0x1f52331c6650cc6 0x492332c7d10af2 0x117430f48bf80ca 0x230603583a68c3f)) (q (w 0x1eaa461c6c30e6d 0xb52462c7b3068a 0xada463c1cd114a 0x70c10248c98546) (w 0x233621183a89197 0x223c0fe48cf80d6 0x23460cd88c8911f 0x7f2469c4230749))) (q (q (w 0x179c16246bd8d7a 0x235e2ef852491ab 0x81237bc6f70785 0xc1410248d98602) (w 0x87c15c48db861a 0x237e04c814c91bb 0x1a470c2930579 0x11fa32ec65f0cba)) (q (w 0x3dc092465f81e2 0x239614a82c891c7 0x239e23e85e90591 0x11f2474c3650a65) (w 0x5fc0f148eb8bd2 0x23be04d80c291db 0x30a347c73b0d1d 0xd9423848f1850a)))))) (q (q (q (q (q (w 0x23d603588ec91e7 0x23de22d82ab0c01 0x2f4062809d088d 0x4ec19048f982c2) (w 0x23f622b848691f7 0xbae17682eb0c01 0x23fe2bf82fd0c55 0x209e1e188270e1d)) (q (w 0xb8c18744e389c6 0xc3e047813685c7 0x2362480c2630659 0xcf423848d9860e) (w 0x241622b846c9207 0x17562ed83db0ba9 0x792483c2430155 0x17942a1490980d6))) (q (q (w 0xc4a486c47d1217 0x243e19a833b0502 0xc5410249118612 0x2408b49138622) (w 0x16dc10249158016 0x8fc10d8290922f 0x120a48cc339066a 0xc0c102491b89d2)) (q (w 0x247619c83350436 0x247e22e84e50905 0x1834088845f0911 0xcec10c82be9243) (w 0xc5c27586469247 0xc2c10249258c1a 0x14542a249278606 0x1b8639e86e09253)))) (q (q (q (w 0xb5a495c16b0675 0xafa496c04d009e 0x101c2df492f82ee 0x16842d1868a9263) (w 0x24d62f285469267 0x4d249bc5190aa5 0x8c15d49398082 0x9dc19c493b826e)) (q (w 0xcec18a8926927b 0x249c454493f8672 0x24fc1418277040a 0x250621b85109153) (w 0x143a4a1c4310a1d 0x142a4a2c43109d2 0x42c0ea44e589ca 0x251e16982d50472))) (q (q (w 0x18aa4a4c087026d 0xdac2ad494b8af2 0x14aa4a7c595129b 0x109c1d549518af2) (w 0x255611c833892a7 0x151a4abc1cd05a5 0x11f24acc51506e2 0xc44102495b926a)) (q (w 0x181c18b82d28623 0x257e24788fc92bb 0x24924b0c023057d 0x24d423c49258ca6) (w 0x12c0e9493586e2 0x11f24b1c241059e 0x8ec429496586e2 0x259e021855690a7))))) (q (q (q (q (w 0xada4b4c4cf1009 0x180c2ab496b8bfa 0x25be19e83aa92db 0x19124b8c5fd0575) (w 0x25ce1898339047e 0x1212336c66d000d 0x1a41d5497589d6 0x25e621385ce92ef)) (q (w 0x255618a895505a5 0x23624bdc1d105ad 0x110c062497d862a 0xc86170832092ff) (w 0xaea42bc31d10ad 0x9141694981833e 0x200c12082d69307 0x182c4ab49858546))) (q (q (w 0x261e305880292af 0xc8640189850641 0x209246ec8dd0575 0x2408c498989d6) (w 0x165c2e5498b8016 0x263e177892e931b 0x264613282630ea5 0xb424c9c2e50c01)) (q (w 0x215c40149958472 0x2666013814c932f 0xae24cdc5150a8d 0x265a190c2a30642) (w 0x181c40149978c0e 0x22d4322499d862e 0x1fe41338750933f 0x10402380bc9343)))) (q (q (q (w 0x1f5413387489347 0x269e2cb8548934b 0x15424d4c5f90c89 0x265419c49ab8a32) (w 0x942364315862a 0x1d1c13387c6932b 0x191c2d988b4935b 0x225437149af8c96)) (q (w 0xa0c19d48958786 0x17b432549b1860e 0xa9c08c46498c92 0x8840d141198546) (w 0xa4406464b804e 0x241e0238906901b 0x231a4d9c4931209 0x13741fc48c78c16))) (q (q (w 0x19a6334800687f3 0x1a330c661000d 0x1ae40fe40078cce 0x1ae635d81fc8ccf) (w 0xa820fec6bf03f9 0x1b4c15046bb8da2 0xa8636782a08d7f 0xf0a367c6f30785)) (q (w 0x1be41e146d18dea 0x1bce37d83c28da7 0x11521e1c6fd0785 0x1c1422a46f58e0e) (w 0x1be638d851688ab 0x145a37dc71f0a2d 0x1c7428b46fd8e32 0x145e38b85168e0b))))))) (q (q (q (q (q (q (w 0x1caa356c73b0d59 0x1cec33347078e76 0xa8639d82a08ccf 0x1152367c73b0d9d) (w 0x1cec28b44558e76 0x1c5e39e87228a2f 0x1ae2330c73d0cc1 0x1cf436846b98e7a)) (q (w 0x1bf639e86fc8da3 0x1a9233ec7390cf9 0x1ce435846a58e72 0x1b8e39c86e28d63) (w 0x1aea376c7390dd9 0x1ce437c46bb8e72 0x1a9e39986a68df3 0x1b9238cc7330e61))) (q (q (w 0x1ccc33c46e58e66 0x1b2e39986ca8cf3 0x7f2003c733000d 0x1ccc36941fd8e66) (w 0x1a0638986808da7 0x1b9a34fc7130d3d 0x1c4c37746e78e26 0x1c0638987008ddf)) (q (w 0x19a2386c7130e19 0x1c4c37946698e26 0x1aae36e86aa8de7 0x1ada34bc6dd0d2d) (w 0x1b7433a46b78dba 0x1a0e36e86828ceb 0x1a8236dc6dd0db5 0x1b7436646a18dba)))) (q (q (q (w 0x1b7646382d08d9b 0xad2389c17f0a55 0xf2a38dc17f10a2 0x182c2ab471d89da) (w 0x174a391c1c70e3f 0x1c72395c5890876 0xa9c15d473189ce 0x215c4274733832a)) (q (w 0x9a42bc89788e73 0x1cf61ea868a8e77 0x21462938529041a 0x114c463c3730cc5) (w 0xcaa4dac47b08fe 0x42c00749b784d2 0xa8c0c982ba9373 0x13b421885069377))) (q (q (w 0x26fe22d800e937b 0x2706133806503cd 0xce24e1c17f0569 0xa0418849c58632) (w 0xc4619d833504ea 0x270a4e3c33d08dd 0x18ca4e4c94b0bc6 0x27362ad89cb8b2a)) (q (w 0x273e11d82470179 0x5324e8c6df06a1 0xeaa4e9c2bf0c96 0x6cc44749d58846) (w 0x9d410249d7835a 0x3cc33149d98502 0x2196269886493b7 0x277620b84210785))))) (q (q (q (q (w 0x24a2069c0d30271 0x1a2408249df8362 0x1c34449e1800e 0x279608e82c693c7) (w 0x39406f80f70cd9 0x15c33649e7824a 0x279e06f89e700be 0x3cc4f4c29d058d)) (q (w 0x27b628e85ea93d7 0x1af24f7c13905bd 0xc5c3c249f18352 0x17a416349f38ee6) (w 0x27de0aa877493eb 0x1494293818106a1 0x27ee15182b893f3 0x203a4fec1b10a8d))) (q (q (w 0x148c2e7480f8706 0x1ac21183ab03ce 0x28062f182c493ff 0x280e16581af0cd9) (w 0x281603583450755 0x1722503c1af0591 0x59c3a04a098aee 0x283613287749417)) (q (w 0xb244edc0f713b5 0x283c14e80ee941f 0x284633e81e30302 0xeaa509c06b0249) (w 0x28560358423138e 0x149250bc5970b91 0x18444a54a198af2 0x199c36a82fe9437)))) (q (q (q (w 0xcc418b86568dab 0x284435e4a1d8676 0x185429381df03b6 0x131c3bc4a118bbe) (w 0x6a414d86c0943f 0x17341fa84fe9443 0x27e2511c9dd0786 0x28962ef8613112a)) (q (w 0xcaa513c8050b51 0x23243d54a2982aa 0x77c4a583ab05de 0x149429585df02ee) (w 0x11ac2378491067a 0xda2515c57908ae 0x11bc516c3e10052 0x21342488a2f829a))) (q (q (w 0x252c177814f08ae 0x13f451584651422 0xabc129825d0af2 0x28bc0b389a49423) (w 0xbbc22b846b0922 0x1704515ca251296 0x11aa518c57908ca 0x115c3dd8a338922)) (q (w 0x17241fa8a2a946b 0x132423285c109fe 0x28ae1328579146a 0x105c1328a311469) (w 0x284450a84c91456 0x284650f877f08ae 0x79c295805f06a1 0x7ec19582fe942b)))))) (q (q (q (q (q (w 0x145450a817b144e 0x1b6c36f872d13f2 0x13dc51186cf0da2 0x28944a584c109fa) (w 0x173c2e584170842 0x17aa20bc57913fe 0x19a435446db8536 0x27fe20b877e93f3)) (q (w 0xc4c50ac6050c99 0x119450889fe9447 0x3124ffc2af143e 0x3c1d883b5014a) (w 0x28bc235846f040a 0xaf42ff82a5054e 0x53432580990136 0x131c3ec830902ce))) (q (q (w 0x99c132874b0f7e 0x105a1d8c1d9049a 0x27fc3f183b1098e 0x8c431943b1855e) (w 0x105e36886fe876b 0x15c092803703c5 0x1d2e08e82ca8c97 0xed24ffc17703c5)) (q (w 0x18c2500c22d1402 0x199c3624a118b4a 0x14aa513c26f144b 0xe242414a2b803a) (w 0xe0c1e54a318c12 0x28de14d82c4946b 0x741a8866d0dd1 0x197433d80ee9473)))) (q (q (q (w 0x4940ee82c89477 0x28ae0c08a2a947b 0x18ca470c17711c1 0xc1c4d74a3f8b4a) (w 0x290632883170666 0x3a521c5e70a8d 0xf0a522c1130222 0xc2419846cd8d9a)) (q (w 0x53c3ba8a4793e6 0x8b41654a4982aa 0x293616e85ea9497 0x293e082800101dd) (w 0x17aa528c5150bd5 0xe42a3451f8a3e 0x8c4116892894a7 0x295628a85269253))) (q (q (w 0xfbc52bc3f50a85 0x294e01b8a5294b3 0x176a52dc6630d91 0x14542924a5d8b56) (w 0xf4c1eb852a94bf 0x298e30c863494c3 0x1982519c4571465 0x28fa532c0f701e6)) (q (w 0x29542ef86d10e5a 0x28e2533ca610a4e 0x29941644a6988ce 0x289c137829b0d8e) (w 0x29ae1eb852494cb 0x14a2536c5ab0c91 0x179c14e806b14d2 0x29843258a3d024a))))) (q (q (q (q (w 0x29be28a8a52947b 0x2012538c45708dd 0x10645084a7389f2 0x25c13780b309ee) (w 0x19fc38386790d96 0x3bc01a8a6f0cf6 0x29cc09280cb1476 0x131c10481df0302)) (q (w 0x284630883b50992 0x41253ac06b0751 0x14540de86b50cd6 0x28ec00e81058a52) (w 0x78c0928a778196 0x29e63258611076a 0x136427f83ed0c61 0x1614105862a94f7))) (q (q (w 0x29e40d88a3e94fb 0x1cb4137806503c6 0x29ec36786d10d8a 0x131c1578a1114e6) (w 0x29f41da84c10992 0x1b3c33d46c58c22 0x60409280cb01de 0x18a41944a1183be)) (q (w 0x29ec5088a67147f 0x131c15786c502aa 0x18441da84c10992 0xdfc29183aa8d8b) (w 0xf0c17f83fb0c56 0x19b42f186d90de2 0x27ac16280f7000e 0x8c41178a4b1252)))) (q (q (q (w 0x13e45248a6503f6 0x934157815309fa 0x82436284c10992 0x8be0c081db03be) (w 0xdfe05984190d9d 0x18aa20cc6230a3d 0x1b6620c851f91ae 0x104c1d448d786a2)) (q (w 0xa8417f88d71423 0xdfc13781fb0d9e 0x19e436586d7012e 0xe401a84550dca) (w 0x19ec33f867d01ee 0x49406580ef1476 0x130426482af045e 0x6040ef8209098e))) (q (q (w 0x1ddc5198778806b 0x1b3a150c4c7045f 0xe415083a90826 0x32c0778a3b0cf6) (w 0x60401a8155024a 0x130426482af03be 0x32c51d4035898e 0xae015800e86ff)) (q (w 0x78a33cc6290a55 0xc02f801d020a 0x192c26382af06fe 0x1ac150410582aa) (w 0x4160aa8105024a 0xdfc00e8a3f0a55 0x93c3258105147a 0xd426382af02aa)))))))) (q (q (q (q (q (q (q (w 0x1ac11741058762 0x1b96157837e8543 0x6f413786b10d91 0x14ac1168515041a) (w 0x17c00e81e30a52 0x29dc0f146e58dca 0xabc372806504a2 0x1b9415081248dcb)) (q (w 0x1b961268a490c96 0x1b1c46bc6910271 0x18a4513826f05be 0x8b416185df041a) (w 0x740f185290a56 0x28fe079837f00be 0x7411784250755 0x28f451f806506fe))) (q (q (w 0x131c26082af0c96 0x161444b8a7c8c97 0x289c14d82c6947b 0x54c51e811d1496) (w 0xd408286e50c96 0xd61d884c70d8a 0x1dfa082c05711c5 0x6c0f14035806a)) (q (w 0x19342d5865a8763 0x17c0f3464b8c8e 0x1244417405f8302 0xdc1bf46c588ae) (w 0x17c15081e5024a 0x183440146e5855e 0x131c01a86e4947f 0xcf45388778806b)))) (q (q (q (w 0x13f4150822f0756 0x18d201ac4c7006a 0x1864319422f89b2 0x1b962d5855a8543) (w 0x1dfa13cc2790409 0x1c9c2c34035806a 0x1cdc2d24a498de6 0x158c2d5855294cb)) (q (w 0x29ce179832894cf 0x29de12782590d81 0x29e62d781cd0aa5 0x26ba01ac0350ef5) (w 0x181c18b8a410506 0x17d43264a418ca2 0x29fe22b848c94fb 0x26ba540c889058d))) (q (q (w 0x267a541c6510626 0x194414182770626 0x2a161a483a6933f 0x78a543c30913f5) (w 0xfc42a34a898362 0x2a2e0d8851513be 0x28c624884571461 0x452546c3890779)) (q (w 0x2a3e2438483009a 0x1bca548c33d074d 0x1bda549c4d909a6 0x18da54ac4d909a6) (w 0x15e42e74a978b2a 0x2a6e203864c9533 0xaea54ec42509fd 0xdac2464a9f8bf2))))) (q (q (q (q (w 0x155a551c0f11543 0xcb2552c48d0bf6 0x941db4aa785f6 0x9242de4aa9877a) (w 0x2ab607882ca9557 0x44c2424aaf890a 0x117c007438b8716 0x22ce2d888b29563)) (q (w 0xae2559c09d0299 0xfbc27f4ab591b6 0x49255bc413074a 0x292c1954ab980b2) (w 0x2aee494832a9497 0x13fa55ec34114d5 0x6dc1644a5994b2 0x1b0435e866913b6))) (q (q (w 0xfb41f48542957f 0x169a52cca591583 0x840614ac38e5a 0x16ac2eb4021818a) (w 0x97e12f832c958b 0x61a563c4ef0905 0xbe43154ac98426 0x2b3620383989597)) (q (w 0x161a567c0d7027d 0x402568c6670e42 0x2a72569c0070d12 0x10141ce4ad582a6) (w 0x2b5e03e800e873b 0x194c18983071245 0x2b6626784789247 0x147a4bdc60b12f5)))) (q (q (q (w 0x2b761a28adb8af2 0x194c18b83151239 0x180c2d5899e862b 0x2b7e1a283a6933f) (w 0x122427480430731 0x1044b34ae1890e 0x2b6e17c8ada92cf 0x13fa571c10f090d)) (q (w 0x20409b4ae58846 0x2ba621485ce95cf 0x25ce1858973124d 0x3a575c4050731) (w 0xc4c19a4aed8102 0xe92578c9b115df 0xfc09b4af386e2 0x11642374af58262))) (q (q (w 0x2be6140833095ef 0x2bee2c5819b0a61 0x11ea57ec5190a61 0x9244c14aff889a) (w 0x2c0622b84889307 0x18c2581c04b03a9 0x3e43364b058b3a 0xf0c4da8b0781ea)) (q (w 0xfe41fd4b098dee 0xfee2ce836d07f3 0x2c2e0b389d90675 0x192432389831169) (w 0xd142944b0d90ae 0x2c461ac8468961f 0x123c4264b138936 0x2c5e0338952962b)))))) (q (q (q (q (q (w 0x234258cc23903a9 0x11042874b1b861a 0x2c7e07d847c963b 0xcec19a82e710a5) (w 0x2c8e30885ea9643 0xafc15c82a70055 0x2c9e184846f164b 0x141a594c49d08d5)) (q (w 0x11c2595c441092a 0x11142864b2d86b6 0x2cc61c28550965f 0x190a599c6030b6a) (w 0x207259ac6030b56 0x13b4324409f813e 0x122259cc5b1166f 0x88c0d04b3b8c12))) (q (q (w 0x20be304882e967b 0x220a590cb21057d 0x10142444b3f8a32 0x98c1954b41890e) (w 0xbb417386469687 0x120c026848685db 0x2d1e0338124968b 0x2aae3218aab0c8d)) (q (w 0xb2a5a4c4d71009 0x10bc1df4b4b834e 0x2d3e04e881c969b 0x2d462f685f71689) (w 0x20e25a9c4370a11 0xd642384b558b2e 0x2d6622d846a96af 0x14ca5adc2270b21)))) (q (q (q (w 0x14c0974b5d8a32 0x139c30d84bc96bf 0x22ee17d88ba897b 0x2d125b0c2250b21) (w 0x9942e64b6388ba 0x2d9e17c82b496cb 0x31a5b4c45f105d 0xef25b5c43f013a)) (q (w 0x16c42ed4385870a 0x2dbe1cc848296db 0x2d5a5b8c163028d 0x124c4264b73893e) (w 0x2dde0ab89b696eb 0x17ec2998b3d0a5d 0x2de603e8134967b 0x169a5bdc60d05b5))) (q (q (w 0x69c2a34b7d846a 0x2e0618b82d096ff 0x23f25c1c1c705ad 0xa8c15d48fd8c1a) (w 0x2e1e35881bc970b 0x36a5c4c2210341 0x1ad2230c461027a 0x2e12380c42b0e02)) (q (w 0xbe41944b8b832a 0xf1421888b2971b 0x208416448b38c9e 0x121c1ca8ab0971f) (w 0x512558c609090a 0x8fc2df4b91813a 0x210613888409727 0x11f25cac60b05a5))))) (q (q (q (q (w 0x180c2a84b97889e 0xf5c25683c29733 0x1b1630486c49737 0x1562450c60b1141) (w 0x6e25cec5ab0c06 0x2e7e2a18547046a 0x13fa391c5190e45 0x1d025d0c3a90242)) (q (w 0x5543aa4ba382ae 0x384074866c974b 0x19be22d866e974f 0x10de21684370795) (w 0x3ec5d4c821058d 0x6c3368b9a9757 0x2b1a5d6c2b50c56 0x4da563c60508ba))) (q (q (w 0x2342514baf893e 0x12125d8c12d0262 0x14d25d9c10f092e 0x15843914bb58b1e) (w 0x3fc50381888e47 0x1b0435e86690d4a 0x92c20685bc976f 0x2eee2fc89549773)) (q (w 0x194c19a892712e6 0x11f24b9c607062e 0x2ef607f82c90076 0x265a5dfc3e906f9) (w 0x13ac5d94bc191ba 0x24de0e689369767 0x2f0e22b84911621 0xc4a369c6d30de9)))) (q (q (q (w 0x161c3154bc5860e 0x2364189893c978f 0x4b249ecaf11362 0x11ba4d8c10b00f6) (w 0xf6c2974af186b2 0x2f2615482d287b7 0xc3a422c4a11089 0x23c251430f8942)) (q (w 0x4ba5e5c131025a 0xffc2884bcd811e 0x24de305893687ff 0x2da25e7c1550659) (w 0x12644174b698212 0x5bc222850e905f 0x2d6e1f18b5a8a1f 0x26f25b4c49916d1))) (q (q (w 0xc245b849bd8c9e 0x2e460b48b9096e3 0x25ca49ec6511279 0x82451e497382c6) (w 0xc560b58314947b 0x2c321fdc4dd07f5 0x180c3254b0d8c0e 0x24c00480948c97)) (q (w 0x112c1e284488127 0x15542f78558812b 0xfee20a83fa8893 0x112e25f84c50785) (w 0x226a262c515113d 0x24a40f045558362 0x6cc02b81e28ab3 0x2cbe3278b2e913f))))))) (q (q (q (q (q (q (w 0x11f25e8c1b10591 0xdc45e9c45301ea 0x296e52d826c97ab 0x15125ebc2dd0589) (w 0x2f6611888d591aa 0x14545edc3710a85 0xe9422689c697bb 0x126c28349c788f2)) (q (w 0x125c2874bdf8882 0x3d423d450f89d6 0x126c0b5851097c3 0x7c25f1c6550882) (w 0x22325f2c07b038a 0x11e407a8be786ee 0x1c3c2704be9900e 0x15ec2924beb8da2))) (q (q (w 0x11aa2bdc5e50682 0x2fb623783af875e 0x2fbe302845d0919 0x19b45f8c4c30785) (w 0x3f414e82c897e7 0x2fde11a85a897eb 0x2fe632e867b01d5 0xdb445383eb0751)) (q (w 0x2fee104818a914f 0x2ff612e825b0855 0x2e3a5ffc1090261 0x5c409b4b8f81f6) (w 0x135c3c24c01893a 0x2b943c14c038ef6 0x301e44b894a980b 0x156a604c5ff08d5)))) (q (q (q (w 0x142a48bc603122e 0x3fc5fc43ff87fe 0x1232605c0fb01fa 0x1432606c60509d6) (w 0x8d42e64c0f8876 0x17845824c11845a 0x12ce25986f4960b 0x40a37ac15104bd)) (q (w 0x40e16382c5006e 0x304e025804f0909 0x305601f80430909 0x247e3048389123d) (w 0x305e30b84db0c61 0xdf240fc81f0c65 0x13743454c198de2 0x10cc1e54c1b89b6))) (q (q (w 0x17ec2374c1d887a 0x30861e884fe983f 0x308e33486b50375 0x1f343f18b3f0fc9) (w 0x30961ba8546967f 0x154a613c81905ad 0x30a628c81c70ac2 0x622338c65d0ce1)) (q (w 0x1ac40dc49f993f2 0x108c2e641b98d7a 0x104c1b683a49857 0x24ae493892a985b) (w 0x226a617c167066d 0x4442434c31836a 0x1442619c45f0c1a 0x53261ac171092e))))) (q (q (q (q (w 0x4ba61bc227044a 0x23f260ac10d182a 0x1c2426648fd821e 0x12c625887098d9e) (w 0x27e615a801b13f1 0x172261cc2351135 0x30ee2ce863107d6 0x1bda61ec0cb17f1)) (q (w 0x169261fc4d509a2 0x6fc4524c418462 0x1932452c2d10e72 0x182c5c14c4390ae) (w 0xd6c24f84709707 0x25360d3894c988b 0x311e14a80fb058d 0xe5a614c60b1851))) (q (q (w 0x15742a94c498086 0x31360bf81e69897 0x313e37b86ed06f9 0xb5a628c1b112b1) (w 0x14f41624c53821e 0x31560d881e48a7b 0x2e3a62bc57f0d15 0x2c0c16a4c598362)) (q (w 0x180c3224b0385a6 0x31761b5844898b7 0x197a60cc66d1831 0x182c2ad82db06d6) (w 0xb242f48b1e8cbf 0x17aa630c0fb18bf 0x1be42f54c6388a6 0x319e07e847a98cb)))) (q (q (q (w 0x4ca49cc04b1271 0x43c09a4c698212 0x135c07d8a80826b 0x31ae569847c9503) (w 0x31b607d89f5163d 0x266c637c4770595 0x83c10b852698e3 0xa5c14c89d698e7)) (q (w 0x6c452182c498eb 0xbcc17d868a9487 0x20fe330883e98ef 0x256a338c67100dd) (w 0xcb24adc37901fe 0x1a9435e4c79841e 0x316263ec18718f7 0xb4262cc1b118e2))) (q (q (w 0x6c41654c71821e 0x320603581e698ff 0x222a641c0e115a5 0x31be0d88a4318de) (w 0x1a2a642c04f0731 0xacc1964c878b36 0x15e40bf8a549913 0x3236308862a9917)) (q (w 0x108c1b88ba108fd 0x323e26b8ae49743 0x32465cf86690d69 0xe62649c4c11265) (w 0x37455f4c958092 0x135c45c4c9781c6 0x326606e888c9173 0x289a64dc2970569)))))) (q (q (q (q (q (w 0x16843184c9d946e 0x28f44474c9f89b2 0x223626d888c9943 0x14a220bc4170855) (w 0x266a651c181069e 0xeaa652c1b306f2 0xeaa20dc41b07a6 0x110c2844ca780d6)) (q (w 0x1af40d786628887 0x32ae13283269953 0x2772656c0fb100d 0x32be27f89dd8982) (w 0x32c630a82f50c55 0x1a2a659c59f0d79 0xd1450c4cb58416 0x9841934cb78a2a))) (q (q (w 0x172265dc2fb1973 0x2e3265ec5cd041a 0x1ae43574cbf82aa 0x15f41e885c89983) (w 0xfac1f783a49987 0x6ea663c33d198b 0x98c1934cc19982 0x332e2ef85449993)) (q (w 0x198a2e8c5d10189 0x76c44d4ccd81fe 0x33460db895a999f 0xad2612c1b31849) (w 0xa54193889b03b6 0x40e4f1810299a7 0x4c24f1c2170b9d 0x55c5a14cd582c6)))) (q (q (q (w 0x335e07486629687 0xcc66cc03b03c9 0x5444db4cdb86fa 0x11e401c8c3c936f) (w 0x79a66ec44f100e 0x2faa66fc0130302 0x313c23e4ce1895a 0x339600f81e699c7)) (q (w 0x339e40383ef08f9 0x62a674c11d0655 0xde423e4c7998f2 0x2e5a675cb070cda) (w 0x6cc1bc81e5005e 0x1afc16e832699db 0xd2c5cd85248d7f 0x11f41f784b50dee))) (q (q (w 0x17ac2278ce9100e 0x33ac33486630d7e 0x33b406f80e5089e 0xd2c53544b58a2a) (w 0xca408e8ce68697 0x1b0417984c30dee 0x39422786690cc6 0xddc52b46bf81be)) (q (w 0x113c67583c317d2 0x29ae1f8883094af 0x1b3a5cdc4dd08f2 0x93c35f4be987de) (w 0x32941a584b504b2 0x339e15784b58a2a 0x19b423e805719b1 0xfbc66d4cd9960e))))) (q (q (q (q (w 0x33a4227880708fa 0x3942278cd90de2 0xdb45f84cef81be 0x28141a283d11182) (w 0x3942278cd919de 0x31041504cef81be 0x1af2679c4dd19e3 0x18ca678c72f19e2)) (q (w 0xf0c620834b0bbe 0xd2c3684cf58e6e 0x169416f872d0bce 0x1b0c09c82a10c32) (w 0x1afa67accf50d2e 0x33de127825901f2 0x2faa67cc4c30ded 0xc942618cf599ea))) (q (q (w 0x306467dc057024a 0x33dc403847d07de 0x37c072844f0996 0x33bc12782590b82) (w 0x19b4381842a99fb 0xf44460837306da 0x39467e8a05068a 0x33bc13185c101be)) (q (w 0x33a413287828857 0x33dc6744703900e 0x33645f84ce98996 0x132c06f80e5089e) (w 0x33e467d866299df 0x33bc1328259049e 0x132c674847d07de 0x1c0c06f80e5089e)))) (q (q (q (w 0x1bda215cce70856 0x11e461083e9097e 0x112a25fc44f09fe 0x2c1c33184bf09aa) (w 0x306225fc15501f2 0x49426a805700d6 0x113c25f880708fa 0xabc21584b502aa)) (q (w 0x10ae3b780df01ca 0x2fca25ac5850c55 0xfbc60c8a0507a2 0xb2a25fc0df01ca) (w 0x316425f8703835e 0x3ec403844f163e 0x10ae215876f140b 0x328c1a584c314ad))) (q (q (w 0x201c07c80f50a2a 0x200c30587fa98b3 0x27cc673c773133a 0x6f2674c8310eea) (w 0x33be0f181e7045a 0x132c5f983f119d1 0x3d407c8c5901ca 0x113c403847901e2)) (q (w 0x1a840af4c598856 0x12b452b4ce98786 0x3294651834b01be 0x339a1a5cc590a2a) (w 0x295e23e89f301e2 0x11f4652c03b03c5 0x33ba673c0f900ae 0x198423e86af023e))))))))) (q (q (q (q (q (q (q (q (w 0x3942278ce7097e 0x169415044bf81be 0x57c1da82670d82 0x1dd20afc17b0c22) (w 0x57c0924cf78856 0x2c1c66c872d03be 0xf0c36886f30d42 0x39422784db09ba)) (q (w 0x57e26584bf01be 0x57c5f583ef14ad 0x131c22784ad0996 0x10ac62c834b19ee) (w 0x2f1a0afc76f140a 0x1a2c390834b8c2a 0x18aa215c4c30d9e 0x7dc0de44bf8c2a))) (q (q (w 0x2fec0c581e503ef 0x2fec63c4a0599de 0x96426586be94af 0x295c0f181e7035a) (w 0x1abc3548a050eea 0x47408f86610cd2 0x3ec0af82af01ca 0x33ba35fc0f901ea)) (q (w 0x194c3d84a578d6e 0x2fce2658bf2978f 0x1abc3548a0506ee 0x39408f86610cd2) (w 0x11e407d80f501f2 0x57c157844f100e 0x31e606982de98b3 0x1df21a5c2f30695)))) (q (q (q (w 0x24bc0f34cf782d6 0xc2467b8a47049a 0x30fc25683c309ba 0x198c35f84cb01f6) (w 0x37c0728c590cda 0x339a35fc11f01f2 0x1aac66c866d17f6 0x291e2a08632925f)) (q (w 0x2fec53b81e30c32 0x83c1934cd98d52 0x1aa466c81e70316 0x33661f786691832) (w 0x2fec13286a519e1 0x339c66d8209049e 0x11f41f78cd906f2 0x2932352c92f0de2))) (q (q (w 0x186415083290a76 0x19a460c832b14ee 0x1dd435280570246 0xf44653871509c2) (w 0x39406f892f0786 0x11f41f782af02be 0x3164256844f0d7e 0x11f41f7844b08ce)) (q (w 0x37c35f892f18b2 0x113c157815f01ca 0x1abc3548a048d4b 0x306238ac6610cd2) (w 0xb2c0d783c3067e 0x11f41f784db18de 0x27ec3b9433f889e 0x23846734a058612))))) (q (q (q (q (w 0x31fc60c48e1977a 0xfbc502830911c2 0xf0a470c44f08fa 0x12b44708ca707a2) (w 0x24bc23e83ef08ce 0x113c15780e501be 0x78c5fd81e491c3 0x1afc47086a4925f)) (q (w 0x57e3b7815f18b2 0x1fea352c5410595 0x1afe16b860b0c0e 0x57c470c0e70ee1) (w 0x137426583c282bf 0xbec25a4a4d89b6 0x2946528837c896b 0x1d5262cc8570c89))) (q (q (w 0xc344e94cd982be 0x339e27383ca99b7 0xc8c42f830913a5 0x2a5e54b844899e3) (w 0x10aa5e0c2a31781 0x33ee261868b05e6 0x1ae267ec2f3097d 0x1ee21a5c7170696)) (q (w 0xc2459089fb178e 0x1c5e191885f16e2 0x1e7c3d383150f2d 0x20d409843158e2e) (w 0xcec5e283388e2f 0x5c438b86530f2f 0x157c28c896c978b 0x2f143e787f10fda)))) (q (q (q (w 0x113c23c836b19e2 0x1a2a5e3c77112db 0x1af2678c377035a 0x5c6724b87970e) (w 0x33fe18b82d499cb 0x155a680c1630661 0x244c16a4d0383a2 0xec600983b09a0b)) (q (w 0x341e009801b03cd 0x1762684c2a310d1 0xb6c3208857186e 0x11140b48b2f0c9e) (w 0x1cfc3b582a30c0e 0x30de3b2876d0eb6 0xddc29f8ca319f5 0x132c0d382a30d7e))) (q (q (w 0xdb420b83aa8d7f 0x193c42287ab1a17 0x1ee43d887b702ca 0x30dc26584c30d7e) (w 0x98c1328259034e 0x341c0f1824d049e 0x119c66e80130036 0x113c23c880701e2)) (q (w 0x193c42287768d7f 0x2e7261bc1650f06 0x1fbc3e78d0d8ac6 0x130c6858c370fda) (w 0x6c43aa87850996 0x78c1318265034e 0x3374009801b1a0e 0x113c23c836b08ce)))))) (q (q (q (q (q (w 0x5bc3a04c378d7e 0x343e3578cee9a17 0x34461f483f10b91 0x320a689c2510d79) (w 0x8340f34c8381d2 0x741a287149a2b 0x345e0748ad28e2b 0x79c05bc0b70ce1)) (q (w 0x85610582151a33 0x5fc14a8179102d 0x16ac28c8b98902f 0x181c67f4d1b8aba) (w 0x3476379870499ff 0x17aa68fc36d06e2 0x181c16d4d218e0a 0x20d40b881309a47))) (q (q (w 0x20d63b687c90fe2 0x349612e82530d79 0x344a67cc4cb19f1 0x19c40f1425b84b6) (w 0x198c35e825b045a 0x326e17a8c9a9a27 0xe861b883a10e29 0x79238ac0b304dd)) (q (w 0x344c0f040b7816e 0x18a438d4d2793ae 0x345a694c4670e26 0x11e401c80cb02be) (w 0x1c0268bc807089e 0x33bc131826507a2 0x4c00d8d070756 0xdb41b883a119ba)))) (q (q (q (w 0x1c060658ad28743 0x201c22784790072 0x12840b7887e95a7 0x1e7c3ac87990e86) (w 0x2b4c68382630d7e 0x3c4402815f0742 0x113c23c80390196 0x6f21d0cd17100e)) (q (w 0xdb41b883c30d6e 0x1e9432988448d7f 0x1dd418a87548e87 0x201c078880502be) (w 0x78218ac3a11a2e 0x6a444d43a193e2 0x33e2422cbb70eb3 0x3fc074866306da))) (q (q (w 0x77438a487f81fa 0x33240ad41dd9a32 0x1c5634e82f90652 0x25c30a89f1016d) (w 0x1c141e083f30bd6 0x1bc43348c19177e 0x2de33186770cda 0x5e45f98377199e)) (q (w 0x2da382c44f052a 0xbd417e8d131a4e 0x1c540ae8705056a 0x198c34e844f052a) (w 0x57c074887f1a52 0x1af205bc0ff01fa 0x1c1614d82c3046e 0x11e405b815f19b9))))) (q (q (q (q (w 0x1c5618a8807089e 0x1bfc30a8bfd0d85 0x1be41e186d10bd6 0xeac1e88cf90986) (w 0x6a400e8d0706da 0x4c0f182c30362 0x201c23c87150036 0x1dc237fc44f062a)) (q (w 0x2f1c3aa487f986e 0x57c37f887f0eea 0x69c683824d01e2 0x6c00981e30362) (w 0x201c23c80b70e2a 0x1bfe2278315100a 0x18a4345869718f1 0x8341b684c317e2))) (q (q (w 0x1e7c3a1879893e3 0x1d54414896d0f4e 0x27c42bc887f0eea 0x328c5158a610bbe) (w 0x6a40d882c30dfe 0x341c0f1824d034e 0x2dc38a80130036 0xc5440380f108f2)) (q (w 0x131c402815f089e 0xc560b188a8816f 0x329237fc4a11639 0xbc0f147158066) (w 0x1c5638a847d006e 0x1d0e194826302b5 0x1eda3ccc8fb01b5 0x1ff43f787c712e6)))) (q (q (q (w 0x9c5c4487f8ed6 0x25b61f78c6a91f7 0x316a4b9c0fd08f9 0x6b42a449f18b56) (w 0x198c4b68cf895a7 0x384074844f0e2a 0x1bfa58ec2b112db 0x1d743e087bb10be)) (q (w 0x14642d58c4a8dff 0xc5c323485f8c06 0x180c3da4b898c0e 0x1bfc4f98b890c8e) (w 0xfbc080847c8dff 0x1c1e18689176f 0x384074844f174e 0xdcc02d83a6977f))) (q (q (w 0x93c132842a978f 0xca2215c3270996 0x2fc6360869f02b6 0x2fce2c386f90e49) (w 0x2fc430a84bf0bd6 0x152413184bf849e 0x2d94017803703ca 0xfbc1f583f508fa)) (q (w 0x132c263844f0856 0x6cc1bc89a68857 0x17ac31586f90b0e 0x1c9c38784e10c22) (w 0x113c67c86f30da2 0x269e26584ad098e 0x2fc62f58bf30c55 0x1ec43e086511711))))))) (q (q (q (q (q (q (w 0x2fcc32786fe97e7 0x1bfe43f8bf10c1e 0x1be434989ef0d79 0x172412986230bd6) (w 0x20d40f285490dfe 0x11f4078802f006e 0xfbc1f583f509ba 0x2efc5e3842b134e)) (q (w 0x132c4b681790566 0x2c7423384c7095a 0x2dc267815f01c2 0x5fc4b6442b889e) (w 0x10ae05b815f0856 0x211237fc1b10a91 0xad241ac29502f2 0x17ac30a88350c4e))) (q (q (w 0xfbc1fa86ff0df6 0x3843318ba719f2 0x3a42278295177a 0x20d63ac86c08dff) (w 0x1bfe21586ff016d 0xbd417e86691069 0x1bfc0bf82b501c2 0x10ac14a80e9177a)) (q (w 0x122c677442b889e 0x18bc2cb8d208917 0x1bfe37386a88c5f 0x27a241ac55d0a5d) (w 0x217c3d2484581fa 0x1e863d087a70f46 0xcd23d1c0130755 0x173a3d2c1711246)))) (q (q (q (w 0x6c41be47a784ca 0x2114501833e90ff 0x20d628c8834867f 0x3aa491c3b117f1) (w 0x1c0a4b6cbf50762 0x84c0c5470381fe 0xdc017892e934f 0x1b3c35383ef08fa)) (q (w 0x4075867b0cfe 0x2c8c5f549e9800a 0x33c1f78c4f1a3e 0x280e3808bf908fa) (w 0x1ad4368866b176d 0x4c00d8cef0d5e 0x19ae4f48a030006 0x17242d482530b9d))) (q (q (w 0x12b4265866a9407 0x2dc0af842b089e 0x1fba58ec4c703b2 0x2c8e3f587ed10be) (w 0x2ede25684cb17d5 0x306c319825d1881 0x17ac5fc829b1a0e 0x6bc0d48735108a)) (q (w 0x1a0c4b686f30df2 0x293430884cb19f2 0x12b40af842b089e 0x2edc4b6c1d9016e) (w 0x2c7426381d9016e 0x1c5c5e28b22977f 0x217c3b447179052 0x1c5c3b687670ed6))))) (q (q (q (q (w 0x1a5c63c86c28e2f 0x188c31485eb0df6 0x1e8234bc25d0b92 0xb0c3ba86970e2e) (w 0xec412681a70352 0x57c2158c0b1a0e 0x13741fa84ad098e 0x3c41f58467074a)) (q (w 0x2dc5df83ef08fa 0x1a5e2278b1d03b2 0x2fea36dc6150db5 0x19fc38a8ced0d4e) (w 0x10ac22780eb17f2 0x2c0a33fc1d902be 0xa8c303831712aa 0x1dc450287748d4f))) (q (q (w 0x248a38bc1d90856 0x256c0ec842b02be 0x1c5c34b81b117ea 0x11f41f78bea8d2f) (w 0x10ac2278c3d0f43 0x2dc25684c702be 0x1a12414c4cb03b2 0xfbc23e81010696)) (q (w 0x93c12c826519f6 0x27a441480031a0e 0x2dc22784ad0996 0x1a5c0ec815f0856) (w 0x113c60587a08007 0x12b400184c70856 0xd2e26581d9016e 0xbcc3138c650d79)))) (q (q (q (w 0xfbc23e82c3097e 0x98c13281b119f6 0x341c1d8824f04b2 0x2dc22784cb0696) (w 0x131c34b81d902be 0x14ec41c40038006 0x30f4067847d0bd6 0x132c33589e90cfe)) (q (w 0x10ac26d84c70c22 0x2dc0af8003089e 0x99467d434b83b2 0xd2c683824f04b2) (w 0xc26580b709ba 0x25b21a5c1d90d2e 0xc26e834b18de 0xcb2001c1d9016e))) (q (q (w 0x1a40ad434b82b6 0x794017847c897f 0x19ae63982fe8a77 0x1ae22acccf10ab1) (w 0x1e8233fc69113de 0x8d441c46858196 0x18441da81e10d2f 0x328c28a8cee9053)) (q (w 0x3ac00080130036 0xa7c2ac86c09247 0x149c31185850bd6 0x188c4f645598a2a) (w 0xfbc0d5853a92ab 0x1a04367866714ee 0x14ee0758bf90cf6 0x14542ac84190a49)))))) (q (q (q (q (q (w 0x1a1625686848d03 0x1ac633e86b11245 0x404009848b0d11 0x792245c71517f2) (w 0xdc01782f30e86 0x6c0bd8bf90a76 0xfd423e86b30916 0x1ac434e8cf907de)) (q (w 0x57c215844f0d0a 0x12b426380030996 0x122e0ec80b70e2e 0x143798559189d) (w 0x255463b862a8ab3 0x20a42ac847d01aa 0x24cc67145598c22 0x17ac319829f01aa))) (q (q (w 0xd142ac817b0a42 0x132c26e8611089e 0x76405b84ad0006 0x33cc19340d5800a) (w 0x16142bc86291836 0x1bcc39a852b1052 0xcaa14fc4ad09ba 0x29dc11a81e5097e)) (q (w 0x147c31982f30d16 0x313c14f817b0832 0x32c067847d0d02 0x131c227800501aa) (w 0x132c26e86f30c22 0x293435084ad0006 0x1c5c05b815f0916 0x137437b86b103b2)))) (q (q (q (w 0x10ac05b84ad0916 0x76400184cb02be 0x1c1214fc84501ab 0x16144aa86db1a26) (w 0x2f5a245c6630a3a 0xbfc04b81fb03ba 0x19dc2e4862b042a 0x177c33186d70d92)) (q (w 0x11f40ae848b0a4e 0xfbc1f583f707ea 0x1c54331869d19f2 0x35426580b7089e) (w 0x7640af842b098e 0xc1a2834f053e 0xb142f1862a812f 0x1b5c35e866b0352))) (q (q (w 0xa7c0ec842b0cc6 0x1b6c291817b069e 0x35400180970a42 0x25e06a8703089e) (w 0x132c0ec8cf5016d 0x57405941dd8006 0x1b04513869f0167 0x1a64059826e82bb)) (q (w 0x34c34a868f0d96 0xfdc23e815d05be 0x6a40ee83ef07d6 0x4c00c8cdf0762) (w 0x18a42f3851517f2 0x1c5431185850af2 0x57c215852b0a52 0x76405b84ad098e))))) (q (q (q (q (w 0x3542278097053e 0x2fa433d40198006 0x6c60580eb08fa 0x113c256829f0032) (w 0x7640af842b016e 0xe8200cc0d50996 0x161436d80979a26 0x25a059c6630a3a)) (q (w 0x1c5405940978cc6 0xbec04b40b38a46 0x149c2ef862b05e6 0x6a411b40978e2a) (w 0x1af453b83f707ea 0x34e331866919f2 0x34c07f833f0f41 0x25c0bd85210db6))) (q (q (w 0x113c1a783450166 0xc06a84cb02be 0x2dc25684c70032 0x1a6a04bc29f03b2) (w 0x98c194815b0cfe 0x179c5fc8cdf049e 0x57c21585290e2a 0x2dc25684c70032)) (q (w 0x113c04b829f03b2 0x18a400185850c46 0x106414d853a8167 0x57c2c280b30036) (w 0x12b400c84cb0856 0x113c14f81d9016e 0x14ea059c00301aa 0x147c51582f305f6)))) (q (q (q (w 0x12b414f80970166 0x10ac05b815f089e 0x6400184cb03b2 0x194c32887ee8007) (w 0x25e47087548033 0x1dba059c0e70eb9 0x236457740b78006 0x34e3cb827104f6)) (q (w 0xc4a06ac2570d81 0x57619a833b04f6 0x26ba02ac0550751 0xce20afc60710ae) (w 0x19320eec3131082 0x7ee2fc82a5108e 0x2d7210ac5e30569 0x12845e642578ac2))) (q (q (w 0xbc417b86c084df 0xbfe17782b8853f 0x208a19fc37308f9 0x3fc19f434f81e2) (w 0xe860b08740867f 0x1d543b9844f163d 0x132c2568beb07de 0x131c5db43f7898e)) (q (w 0x122e5e5878c8857 0x4b402988a70eed 0x119424580b7061e 0x3c4430800308e6) (w 0x131c21583ef172e 0x131c3be43f787ee 0x252443d81308857 0x336a25fc4a10917)))))))) (q (q (q (q (q (q (q (w 0x7343c8451d9636 0x1e3c4e988db196e 0xb4c32789810f26 0x265c42b8b0d10f6) (w 0x59425f87870a3a 0x181c151800319b2 0x69c2a48780897f 0x2e5c07882d71706)) (q (w 0x12b45f583ef07ea 0x133c25f86070996 0x236c42544bf8546 0x12fa28ec31d10ae) (w 0xfde1fb842b098e 0x4ca25fc1c510d1 0x1dc229dc08f0942 0xc2c0ee43f787ee))) (q (q (w 0x576329815d0606 0x776139827f0409 0xfdc04bc2af012d 0x15660b5877487ef) (w 0x119c1378cc50eed 0xfbc23e80f10ede 0x12b4001844f17d6 0x10ac1fb816509ea)) (q (w 0x654464426f8996 0x188e28a8b9e87ef 0x1dd2137c26f0f09 0x39c641466b933a) (w 0x201c22784790072 0x19fe65687548cef 0x2292311c6af0c45 0x16cc2ec468190ae)))) (q (q (q (w 0x1a2645888568d0b 0x1a3e3cf8b8b0fd5 0x19ae3b880f10cd5 0x1dcc303851d1005) (w 0x9bc40380f119b2 0x1a86137867f0ee2 0x11943c688611795 0xa8c25f46b188e6)) (q (w 0x2e740f48970897f 0x1e042b285ab1732 0xdac3c1877706e2 0x7a6078812d0a76) (w 0x2143a78733001d 0x1dda364c07b0116 0x7a44a886c912a6 0x46c2338c3d0036))) (q (q (w 0x4b4029853b0072 0x7a643080b701e2 0x1ac229dc24d0655 0x11e4078800303d2) (w 0x1a843b88807089e 0x320a0f4c26f098e 0x2d41a546a18236 0x27e403982110412)) (q (w 0x1b641f483f306da 0xa5415a846719f2 0x198c339869b0d42 0xbe406580e90cc2) (w 0xe408d8003089e 0x7a4137867680e7 0x1dd205ac26f0cfe 0xc3b7816502ba))))) (q (q (q (q (w 0x11e2108c0b50856 0x844403844f00e6 0x2d426381e904de 0xa8c5c140738f0a) (w 0x7a612a832a816b 0x1ca108cb071499 0x1adc526426f900a 0x150411a803b0376)) (q (w 0x113c23e881f0596 0xd1c00983a68697 0x169420e87a287e7 0x1bbc39b834d06fa) (w 0x1ad435b86d10cc2 0x150411a81bb0d5e 0x18dc445861707e2 0xe4001863501fa))) (q (q (w 0x1cc403844f08f2 0x37c072866c869b 0x149400d8ac88cff 0x1d9c3b485150a52) (w 0x159c4e584488a4b 0x19fc1bc8781038e 0x2934308836b0eee 0x1cc3b9844f08fa)) (q (w 0x1a841b9867e8d43 0x11f405b8a4d0eaa 0x2932350c44f00e6 0x1d6c07c80730cfe) (w 0x1aac29246b18d42 0x1cc0018a4d08ce 0x149407282108a4b 0x3c405a8b8b00e6)))) (q (q (q (w 0x84605b86b10d42 0xd2e03980030695 0x1d52292c8db0579 0x846108834b01f6) (w 0x1eaa350c59f0c65 0x1f42358c7b1061e 0x2942347c68f061e 0xdf235bc005019e)) (q (w 0x3ac000801b10ba 0x1ac45c5868f0d6e 0x71c4e6468f8236 0x17ac28987810c16) (w 0x21e405a46b1819e 0x1ac407580110f02 0x1a3c4b287731362 0x1bac308847d06d6))) (q (q (w 0x136c08d84dd0da2 0x3aa008c4d710c2 0x4406581010002 0x132c05b844f08ce) (w 0x46c526868d0d06 0x1dda008c0730422 0xbc1d340eb861e 0x2f2a080c37308fa)) (q (w 0x11cc232886101d6 0xfce1f98c0a861f 0x2dc26b80f1061d 0x441a5847707e6) (w 0x4613780730422 0x1dc205bc3d10755 0x2e9c52640118022 0x1cc008844f0202)))))) (q (q (q (q (q (w 0x84604b80108203 0x40426b886101d5 0x1cc26b877d00e6 0x3ae10982b480e7) (w 0x18ac31985c5064d 0x9be30882f90203 0xc3e3198c41064d 0x1432039c0730421)) (q (w 0x1cc3b742118862 0x195445440038006 0xd2e1da832680e7 0x172a001c4670005) (w 0x19dc00843f38b3e 0xf441d240118006 0x44001834c8cef 0x4649885528007))) (q (q (w 0xb4c0f5821b10ad 0x744ea434d8c0e 0x3414190468d8026 0x154a347c2a311ba) (w 0x59c19845af8b5e 0x1ade46d82be8d63 0xfca364c663187d 0x19fc1e143f3876a)) (q (w 0x166c0da85448cff 0x1b5e2be8c568d97 0x308a36cc5951411 0xfb42e547039822) (w 0x5445a347058b9e 0x1cce2ca84488e2f 0x3a3a1c5b5072d 0xc42a3474f925a)))) (q (q (q (w 0x1e1e5ad814c8ecf 0x1e3626584c30d15 0x220234fc69f0d81 0x10ec288478f82a2) (w 0x14c1b583b88f23 0x1e5e08382d68f27 0xcea0aec16b02b9 0x2f9a3cfc163124e)) (q (w 0xdac39947a186f2 0x1e8e177814c8e67 0x10c4403c43b0795 0x210621283a89053) (w 0x211e07c83791219 0x25da40bc17d102d 0x54c45f484b884a 0x21e612282d090d3))) (q (q (w 0x14ca440c21f0341 0xf2a445c35d033e 0x16dc2a948a58b5a 0x22fe11f8936914f) (w 0x1dca008c0110aad 0x232c45348c981f6 0x309a453c603040a 0x16b459848cb8c16)) (q (w 0x1be0ab806e91c3 0x2bf2399c1a70e65 0x15c09249238aba 0x254e0b480c480af) (w 0xa7a466c05b1199 0x16dc49b429f84aa 0x256e2cc8c8692ab 0x4fa4b6c1790569))))) (q (q (q (q (w 0x125448f499d8972 0x26c62778bee923f 0x260247ec49311f9 0xf4c53449cb8546) (w 0x143e327850e939b 0x29e24e9c49318d1 0x158c47049e98c16 0x27b63038c4291c3)) (q (w 0x1ca4f7c6091549 0x194c3d24a0582d6 0x7ee2f981fa8f4b 0x1afa504c1b517b1) (w 0x17e416d46bf86e6 0x165c60c45ed8bda 0x85c2e54a4d8b3a 0x29a60d78c4e94a3))) (q (q (w 0xee2461c8c30b51 0x4ba53cc12500a6 0x12e40a24aa58102 0x98412a86c28973) (w 0xeb41ec836684c3 0x17bc2fe82d4875b 0x77445788a69593 0x22641b58a9683bb)) (q (w 0x3e423d4afd89ae 0x2a461b58a909607 0x81258dc0030ef1 0x93c1954b1d839a) (w 0xca414f832a9647 0x14642af8882853f 0x84c10485ce9663 0x8ee11d820496bb)))) (q (q (q (w 0x2bf626b880b15f9 0xa7a5c1c155191d 0xaa416d4b8b8cd2 0x31746364b9790ae) (w 0x2d2c07d881f0b2a 0x126c5ab4b4b81f6 0x2e7e13181e696af 0xca25d3c35f0795)) (q (w 0x19846874bb782aa 0x2f160a78124977f 0xe9a5e3c6df06a5 0x3e402b4bcb879e) (w 0x2ae607c8ab880af 0x1bda5e6cc8903cd 0x26d4228857b06da 0xf2a2bdc47b08fe))) (q (q (w 0x99451449b590da 0x2f9e623877297b3 0x13ce1e283c709e5 0x11ea02ac42700a9) (w 0x2fbe26d8be988a2 0x19ee32e867b01d9 0x173c2e685811965 0x160637b8d25083a)) (q (w 0x2fc633d801b0569 0x11ea5f9c45318cd 0x2fe633d870108a6 0x20724a7c94f08f1) (w 0x10340284bfb8052 0x18da1c9c3930ab6 0xf2a405c80b129e 0x281a4a7c3d90802))))))) (q (q (q (q (q (q (w 0x11d43174a0781fe 0x186415082c70c6a 0xa5450388170cd2 0x205e481871a8c5f) (w 0x1b72532c6c314c9 0xa545f84bfd9226 0x302e14a89c297e3 0x2f4251cc2991471)) (q (w 0x10943bb4bd1852a 0x6c449a4c198e82 0x21a607d88689847 0x1ffa613c4590c01) (w 0x80418f4c378bd2 0x19c4204c3d83fe 0x310e19e87129883 0x14a2625c4e71669))) (q (q (w 0x1ffa62bc1810692 0xc6459b4c5d88a2 0x1ffc2f28bda98cb 0x6c41b88c6098cf) (w 0x31962dd8c6498d3 0x2e7a60ccc1909fd 0x2fcc33d4b9f80d2 0x270c51c871a98d7)) (q (w 0x16641bb86b29473 0x31de132832a98df 0x14d429b85190ae5 0x79c19e857702ee) (w 0x99c03489770b9e 0x17ec29a4573873e 0x31e603a800e92ef 0x29e2641cae50eed)))) (q (q (q (w 0xf2a53cc36b08ee 0x165c60b4c8788b2 0x322643d8132982f 0x2b0a647c0fd1999) (w 0x2f744ac86d1046a 0xe9400b83529587 0x1b8c61f4ca38752 0x114c4b94ca59946)) (q (w 0x5c03686730cc2 0xdc466883a50752 0x19ce1b88c6c80db 0x25ce07180dd0cd9) (w 0x32b62b683590771 0x14aa659c56d1105 0x1e02662c015002e 0xdc44604cc998d2))) (q (q (w 0x333e58386e8999b 0x26324fac9f512c9 0x184542498d8412 0x336600e83a6950b) (w 0x336e07c837908fd 0x32425f0c45317c1 0x110a648c37117aa 0x1841d3444382d2)) (q (w 0x2fac38786610686 0x11fc22883f509c2 0x3ec6688b1f121a 0x1dc21a1cbd506e2) (w 0x32c33d4195832a 0x2896512826c8e1f 0x16f254ec1571539 0x43c4174cdd880e))))) (q (q (q (q (w 0x13ac24a8482905f 0x1544457820499bf 0x17d430d861d13d2 0x19442d5899f18b6) (w 0x5a428648af862e 0x338e64282d098b7 0x33b622b848f0905 0x2b82480c1571201)) (q (w 0x16b44d54ae188be 0x33be554800e9357 0x32a2678c0e30cc5 0x33e433d4ca98352) (w 0x179423c4cf38cc6 0x172a560cac107d6 0x32a45074cf58af2 0x283e14a80dd01c6))) (q (q (w 0xea267cc0030ef5 0x1d02551c1251546 0x13c16d4cfb82a2 0x343e2738b889a0b) (w 0x1ac476822d03cd 0x30cc6774d1382fe 0x125421683830716 0x2c742ad438389d2)) (q (w 0x17ec2ad438b8a32 0x337a216c6090906 0x167431b44e98c0a 0x12041cd4b1d89b2) (w 0x16d41c78b9899bf 0x345e009812499df 0xde60db837918c1 0x318617d82f31835)))) (q (q (q (w 0x217a68cc08d0e81 0x25b268fcd1b009e 0x31ac5fc496d85fa 0x67c4b888e897f3) (w 0x348626083c298d7 0x49401880330a8d 0x44406d4a6f94de 0x223a692c45f0556)) (q (w 0x345c092829b0062 0x27ac52582c70596 0x1ebc00187ac911f 0x34a600187be9a4f) (w 0x24722b9c4270ae5 0x136c3ff491d82d6 0x1bb435e4d2b88a2 0x28dc35c4d2d86f6))) (q (q (w 0xc9a697c37b0dd6 0x12b423c4d3185f2 0xf4c33b4d3388a2 0x15e42e38ca28cef) (w 0x34de1eb87089a6b 0x33d226fc82709bd 0x2bac244482784ca 0x115c306810f11fa)) (q (w 0x3a408144898926 0x335a074c29501c2 0xdd42a4410381c2 0xe642464549836e) (w 0x335e1fe839895d7 0x25be091896f14e1 0x257a69cc1150919 0x454243495f89d6)))))) (q (q (q (q (q (w 0x40630881009a77 0x19a422884db1605 0x38c07380dd099a 0xc5c324470d8e1a) (w 0x18141cc8d3b080e 0x18aa581c65309d6 0x1e8e2bb8b5b0f46 0x34ee20e841509bd)) (q (w 0x37e06f80e50cd1 0x39619a88530675 0x23fc17e81850429 0x15440e385749a7b) (w 0x12742384d3f8ab6 0x20ae0b8882a9a83 0x186c30e81dd1731 0x2cd42d585650bea))) (q (q (w 0x178423e41dd8c9e 0x180425d83ca9733 0xbaa6a1c519071e 0x309a6a2c66f08b6) (w 0xf6c4484d478c36 0x1ad40fb818a87b7 0x3d432e86690d46 0x49401b801b01f6)) (q (w 0x994035890903ce 0x7de08584be8317 0x28ea25fc0dd0cc1 0x324235ac845188e) (w 0x1bca648c06100b2 0xe3c4d54d4986da 0x31c20180bc9a97 0x14ba6a6c1670807)))) (q (q (q (w 0x9d44934d4f8b12 0x354e13281e09aa3 0x11fa6aac2651a61 0x1b8c1a84d5789aa) (w 0x2d9e14a8b6686a3 0x33c2544c06b1511 0x1ac5514cf181ba 0x246a6adc4cf1ab3)) (q (w 0xf2a48dc609071e 0x35764a2879109ca 0x357e10b820d0659 0x1c7a471c05911c5) (w 0x116c2364d618a32 0x35961f78c4e9ac7 0x5326b3c49b0a11 0xd4a171c14505c6))) (q (q (w 0x944df4d69879e 0x350457a813708d6 0x193c52e4d6b82ca 0x35b61af847094bb) (w 0x2aa04fc3c7013d 0x2464322424b8496 0x35be13181e49233 0x32a26aec48f1ab9)) (q (w 0x27143cf4ca98536 0x9742e74d7182c6 0x24fc6a8831084bb 0x36e15680da8623) (w 0x20d2156c6091a95 0x2d8c1cc493f8b12 0x10341254b63958e 0x18402c86628497))))) (q (q (q (q (w 0x1e74001879a881b 0x352e24b849d0f37 0x354622b84930905 0x2b8a659c1971965) (w 0x347c1cb4ae38c1a 0x194459a4d739a36 0x17fc166848c9aeb 0x35de14d82de859b)) (q (w 0x30ba57ccaf90db9 0x15741564c2f851a 0x18c41f883a4855b 0xe026bcc4d90826) (w 0xe061d283ab0066 0x2cea6bdc6051505 0x44416b4b3b872a 0x32b26bec60d0556))) (q (q (w 0x11ba656c07f070e 0x31f26bfc35908b6 0x83c2954c7398e6 0x14ae105832a841f) (w 0x2aaa5a3c153168d 0xd945384aab8c36 0x29b63288a6c98fb 0x20726c0c09507c9)) (q (w 0x82c4474d838016 0x36160b48508911f 0x16fa6c3c40d0ded 0x29143624d898492) (w 0x2c04f435b86b6 0x12fa6c5c165013f 0x17e416944bf81c6 0x2b026c6c6070c9a)))) (q (q (q (w 0x86c11d4ac187d2 0x136c402423b85c2 0xe5c2028a9a9b1f 0x182c1c68d029537) (w 0x364e12482da9b23 0x365630581cd126e 0x261a6cbc2e113f5 0x27ea4c3cd9701b2)) (q (w 0x182c4c3860105ca 0xaf24c3c2a30a32 0x365e0cd8531044a 0xa8c28c81cd040a) (w 0x260c1024d99930e 0x261c6cc85531b2e 0x261e15185190c16 0xaf410284631325))) (q (q (w 0x14c41cb858b0792 0x264e004819f1116 0x1dec00188390fbd 0xd8c6cb85909b33) (w 0x67c4c985330a62 0x154449b81d1001e 0xa8c28c860b0aa6 0x36441b34937930e)) (q (w 0x2244298819f0056 0x180423183c70b22 0xa8c28c860b116a 0x224649b85ab130e) (w 0x264e15185191b2d 0x224449b85951b31 0x222c1cb48919326 0x365438f804d001e)))))))))) (q (q (q (q (q (q (w 0x146444881cd0b72 0x16e649b89870546 0x11645d38d4f0795 0x13416d82e90c02) (w 0x814151854f072e 0x16e428c89e915f6 0x3a174c5ad0c16 0x153e0e88397833e)) (q (w 0x153c448c8e9001d 0xba42ab854f83a2 0x182c2dc8519130e 0x3c0cf889085d3) (w 0x14642a785529123 0x153e30585b9130e 0xb6c4988d9710ad 0x74438f804d1b2a))) (q (q (w 0x261c15185191122 0x16e62a7860b0b72 0xba46c8888b001d 0x261c28c854f0b72) (w 0x182c1ca8d0285d3 0xf2c2d685908a9f 0x3c01583630a62 0xe5c29945ad8a32)) (q (w 0x264c102861f0b5a 0x182c2ab8551039a 0xba42a789870546 0x16bc2c843978a32) (w 0xf2c30f8205039a 0x67c299853106c6 0xa8c3058993001e 0xe3c28c854f130e)))) (q (q (q (w 0x1e0a174c2e9072e 0x254a1b1c2e90aba 0x26043a74397887a 0x153430582a31afa) (w 0x35f400745ad85d2 0x24b408b82d68b73 0x11f238fc2a30c16 0x1ba43678b0708a2)) (q (w 0x35a420e84150dbe 0x23046408a75003e 0x2374489492d84ca 0x1d8449687bd172a) (w 0x1d863ec836b0546 0x1d844e5887b05ad 0x182c28d87890f96 0x15342b0855f0546))) (q (q (w 0x1d3a3b0c5ad05d2 0x1e2615189cb0f2e 0x1e2c3b18c810f99 0x33e43b047978006) (w 0x23043e647618b5a 0x1f9a3e5c78b0ec6 0x16b43b087dd0006 0x2e522d6c2e90aba)) (q (w 0xa8c38f884912fa 0x1dbc49687768e3f 0x15842af851b0eaa 0x1e242d6846506d6) (w 0x182c174854d06c6 0x6f400280ee8ec3 0x1ab434185cb046a 0x14d436f86e90aee))))) (q (q (q (q (w 0x29d40bb801f1ad2 0x99419e89091902 0x1e2c3b187cd0f96 0x14e428d82c10ec2) (w 0x15842af82af0a32 0x1e242d6846506d6 0xd8c174854d0c16 0x15343c4871f0eea)) (q (w 0x11ba002c60b05d2 0x19bc6a181bd86be 0x115c63e800f0222 0x182c2d68005072a) (w 0x115c0de40058546 0xf2c2788620837b 0x351424684bb037a 0x180400281110cde))) (q (q (w 0x182c28c82a308ae 0x102c31e8d88837b 0x744246855b16f6 0x3a2a6c60b0226) (w 0x18042a68c7d037a 0xa8c28c860b08ae 0x6f600282e90aba 0x8141c581cd1b25)) (q (w 0x153600282a30c16 0x23641c5c9830715 0x182c4fd88dd0602 0x812180c0050546) (w 0x2374172838b8716 0x23dc00282a31092 0xe2a2d6c5190c16 0xe2e00282a30c16)))) (q (q (q (w 0x9940f381770a49 0x1e0c3aa877700d6 0x157c151876f0eea 0x80c17485610aba) (w 0x66c5da45258716 0x348c08585248c7b 0x7442ad85bf10ae 0xba42ae82a30c16)) (q (w 0xe2c10183c5000a 0xc0428c835f0c7a 0xf164e5800e8717 0x36221c5c5ad0716) (w 0x2364468452590ae 0x309c1e545bf9226 0x20e43e485b50c7e 0x351c6c4463d8b2a))) (q (q (w 0x14343f8466f8796 0x62c32c8423029e 0x1e543fe87d716ca 0x16d420088390fd2) (w 0x16fc31e866f0816 0xabc29c851b0492 0xe2c2ae85610546 0x182c0e8855b0b2a)) (q (w 0x157c0de80050a32 0x182c0e882d305d2 0x25ea0c5c7550546 0xa8c0c581bd8216) (w 0x25ea0c5c5ad078a 0x3034310438b8226 0x180425482eb0976 0xbae22f89211a4a)))))) (w 0x156c16d824911b5 0x24240bb81a7057a 0x182c17587630f2e 0x92613280030546)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,1040457421360128181),(3,220453289377796),(8,628947897750361596845895303334),(12,1157565304919687264),(16,7674638256168252850309),(21,108312969494662),(26,8412530502476195242009),(42,508946894765039623),(43,391835709717291015),(47,454889953395154949),(54,255041945181172799619350069264),(55,5354796317494725334120294602817540),(57,1085491218207924384),(73,900812294652559497),(74,1080987069898621072),(75,10201243701),(79,13758627973),(89,864774697043623989),(90,1040432131384615062),(91,42336097173512),(105,9445881489759290073248),(106,14905478150204336472081),(109,945858736420995219),(111,222656809082886),(114,9445602263833949544608),(116,3173222816886496100358),(117,490925348289396781),(128,69826572197948),(129,218258762801158),(130,247720521641435143),(140,963869838073323654),(154,7969961814378463568008),(174,140202833617065),(175,9445881516150320717996),(197,1040457422299652277),(202,125905424130100),(220,17531416839961858464342022),(222,1040432131183157383),(238,9408924972110761935017),(244,62126769430560),(251,9408663735840825090183),(253,77077913330979720920457388),(254,220455974060076),(263,486444289657118765),(264,9445818456959444705440),(266,67623992074276),(279,69827176439887),(281,30239925592079),(285,12819341489),(292,11601469541619033516031548864087667752762810952364277369413673),(293,16040190086),(299,1040457421158686884),(301,1783457341564592145),(302,508966136889843753),(303,292766964148076561),(304,1842034374364053553),(311,69826572197941),(316,1085469776657350801),(335,1819516376227160096),(336,8523726907),(342,1085494519158989007),(358,74357129229051205103542439),(360,104465886920854),(364,12148121733),(369,864790096045670540),(372,1044962122512392373),(374,9445881518899099820187),(383,12148162621),(384,1040457420957474997),(391,906210496653181138926179983420),(392,1153027619761160337),(393,140200686117036),(394,1153054008711504025),(400,9372053980518184034454),(415,391858252457369607),(417,38084963779533401053650969),(421,572024227247915055),(422,631406548532830796058300022920),(423,10133889077),(424,14647093138680357363716),(429,8523364153085176357047),(433,1040457420286369904),(444,463918594066161671),(447,378330957544996868),(448,98531217821736868141146180),(449,8560302678328783478967),(450,70126220906302428560302216),(453,1040449723704950919),(457,609136323133350497794323972231),(459,8301958167859664371848),(462,1035950524204638342),(464,10805780496),(470,954878033323925636),(471,959382182841344197),(472,2751774725),(474,69827176046639),(481,224306412503116),(493,8855482116403384426692),(505,572024230469533743),(507,1031427681043259561),(508,38387453479846891496267846),(509,572019280922140745),(511,1153045214162182304),(513,7637744768020833730696),(518,1787969185918369801),(523,33853465129440271045066768),(524,490947890223923237),(525,53331481927688),(533,1835093),(534,71939609662750368669941926),(539,123709689569481),(545,1013431976446206097),(548,1071984270166769830),(549,224306882322510),(554,14351972260597132320786),(560,120408469848211),(578,999917878962077846),(580,69521167687169556727668870),(581,972888032712851609),(600,432391748951048219),(601,14757823148216879308818),(602,67076987822125),(604,122610244649100),(606,1148541614736162970),(607,216057591832582),(610,463926291520200745),(623,3542202753600629358668),(625,4649007398023202455628),(626,9445746396066469306528),(628,9408852905719624179910),(633,123160269340877),(647,9408924968811555397777),(651,213861857525859),(654,1148522920622334121),(655,59380406452284),(658,8855513628954043277484),(661,35738221912096),(669,11878801440),(670,499956190131183666),(676,495452588758982663),(678,69823915529300741966889110),(679,8560329705974398378119),(682,56628540252201),(684,15100813376),(697,72543998542330374161506321),(701,34155881069802362142638084),(704,980486898678163469707078221865),(727,74357830281905344559308966),(732,968374536339767428),(744,636374026570292702559656329352),(746,9445818464106941358256),(758,1130507972356915350),(783,9076816018191838306482),(785,118478530806414892184436742),(791,21103786592985056144139077716493352964),(804,1153061708313116862),(805,77078245412924138787963070),(814,213856219611140),(815,4827785482278566801817606686490711),(816,216055242866692),(817,218254266122244),(818,1080989268317151304),(819,213858904293420),(820,222652312633348),(821,1148518514588811287),(822,224851335888900),(824,21761550277852453192908804),(825,463918595274367001),(826,3350793),(827,5167980614),(828,55529901105188),(829,378315564046663684),(830,3252501),(831,3320796782122099744774),(832,1148518521837527190),(833,3350805),(834,77380661380311125580972207),(835,3252503),(836,633902378027517761154866208951),(837,3320765255823988736044),(838,62128917127173),(839,1144049557564727446),(840,3219739),(843,8523210791),(847,158883322904620),(848,69827176570927),(850,499956188252135446),(851,633902377621486702610177392800),(853,3350821),(856,869299194305052817),(857,60480052568134),(858,3210111801432408637444),(859,12148129956),(860,216057927548972),(861,14646976032994075500562),(862,217707194990636),(863,222855504012178968679329153063),(864,222105241501740),(865,224854020571180),(866,1040449725718405270),(868,29319956398883712532529156),(869,508963389318815791),(870,167681563672652),(871,213861052039244),(872,216060075294796),(873,27204004159657838140555282),(874,2361457992901419450412),(875,4169455102501000265774),(876,131407545245776),(877,53881573171255),(878,1040435979809554582),(880,3219781),(881,3252549),(882,77078097884011393944436902),(883,3318085),(886,3252551),(887,3318087),(889,222657145061452),(890,292766964148019217),(891,217709342736460),(892,218259904036963),(893,224307217989731),(894,216060880781411),(895,2662693),(896,243207575561093124),(897,279805279438555332391464910852),(898,62129655373872),(899,3187055),(900,432395047888601164),(902,122408425141369324249194521),(903,378315564382208004),(905,486444289657053225),(906,391858250309730311),(907,328798508603850769),(908,3285359),(909,454900949786730537),(910,1148541615004664012),(913,1040457421293019305),(917,77380144857964065217847501),(920,140202833862860),(921,1044962114592628775),(924,1148518522240204950),(925,508962288129548305),(926,32946549349750620708782124),(929,77077839584549018143350918),(933,30239120171033),(935,9076694401208206639236),(940,30240126918697),(947,463924642386616327),(963,131957301674144),(966,382848853172666412),(967,508942496047505425),(968,9445818456959042035872),(969,8560226109437797523465),(971,64684910803700450654027812),(972,628937015646912957381935808659),(973,117661972725812),(975,1153027619291512985),(976,31133160660864922755940356),(977,131957301444730),(978,9408852893623519715481),(979,508966136890007593),(1005,977365238222061640),(1023,463922444504809545),(1024,463924093772251215),(1025,1107989974220185750),(1026,1040478),(1027,1085491219885859022),(1028,95118830076058),(1029,74357461319966531831709783),(1030,108313439240333),(1031,9408812373322977894601),(1032,463909248217432086),(1033,463922444504735766),(1034,30239925592105),(1035,7969952762092520382505),(1036,1071984270166614182),(1037,1153061708313116883),(1038,119857506041996),(1039,69826370789398),(1040,51682885394454),(1041,3691421718),(1042,9408839395470833500310),(1043,508967237810921513),(1044,132506252427473),(1045,9408852909568317464729),(1046,8006751703236677795904),(1047,8523364151435908800665),(1048,8523726942),(1049,968384434159108228),(1050,1085497268072390852),(1051,119307280056392),(1052,1040494),(1053,10805780544),(1054,16577429685),(1055,3172948079714691497988),(1056,436889300727111688),(1057,118761551667401),(1058,5838921747),(1059,495452589698260999),(1060,12617949331),(1061,436889300593090577),(1062,14497276117),(1063,1148522370866495638),(1064,250093509938992619872183500836),(1065,105015844151461),(1066,100617327526020),(1067,140200551833772),(1068,1026904285508378648),(1069,8449568162993141096617),(1070,56631627382820),(1071,1148550411634647206),(1072,10805780576),(1073,1013428673683046536),(1074,8523620443),(1075,116010759012502),(1076,3579060193706555678737),(1077,69826572509278),(1078,137453853434003),(1079,69825297309718),(1080,118760209064072),(1081,968358042658717828),(1082,118207768879236),(1083,968374537145335958),(1084,1076464776828543126),(1085,100615582834820),(1086,8892235973167320187016),(1087,807160482324201356930176049158),(1088,851279296895164548),(1089,8560320698775009566884),(1090,201766424133708),(1091,33854018585810625662386222),(1092,8523595827),(1093,8560320698774204096645),(1094,314465485176787228646323568644),(1095,19647295319239636342218774),(1096,70126147164364877029589126),(1097,32989040255012),(1098,178676679950412),(1099,67627213692964),(1100,572010484829143110),(1101,3691421734),(1102,7674768860557446594696),(1103,463893304023654407),(1104,9224412492627606724791),(1105,454892702644117542),(1106,1085498917339742412),(1107,77077581330138582339649705),(1108,1153054008711504032),(1109,8412616123095850721344),(1110,1080989267109191734),(1111,77078097884011944035754167),(1112,9445818464106941382829),(1113,9408924972660719100111),(1114,140204578291884),(1115,35737685065760),(1116,4685909891719534927897),(1117,67077793128493),(1118,83015275585544),(1119,8560329707621518287023),(1120,328801260268757017),(1121,38085258954455229361668140),(1122,8412616117598292582454),(1123,14647106647829904506884),(1124,100061396803607),(1125,8781695141205171814550),(1126,4169401049959085973511),(1127,4169401049959085973529),(1129,508960089106333764),(1130,60480052191270),(1131,216060074876946),(1132,106115557138606),(1133,12685058222),(1134,12148162733),(1135,103364831617157),(1136,9076883578784056991945),(1137,328793011515498503),(1138,30240126844950),(1139,391851654179504150),(1140,8560320698775009263749),(1141,47833453846550),(1142,454892702174330888),(1143,7674638263316085088398),(1144,72845455256526777146785932),(1145,125908578640005),(1146,3726571094801937383449),(1148,4868332964281059952611038222991496),(1149,98967322140813),(1150,999917329071923353),(1151,67077793030189),(1152,436884902009708561),(1153,14497259589),(1154,118761685950660),(1155,13825794191),(1156,328789163828887577),(1157,60480052420678),(1158,495452589698629654),(1159,9445881489759759761553),(1160,9445881489759289999505),(1161,106115691372716),(1162,117657945956485),(1163,77077544414117043620905126),(1164,42540468498610616544782824195403022480),(1165,8523409190731657134287),(1166,1153045212618539182),(1167,1040455223679312073),(1168,972895730301067411),(1169,1085497268072390820),(1170,9408965501208202059959),(1171,12953559214),(1172,56631627227183),(1173,1153045212618424494),(1175,88255274414892394825711620),(1177,38387490413869084560539692),(1178,463922444504735782),(1180,972869339471618183),(1181,7969808689242353901701),(1182,1148550409084117152),(1183,1085494519158907076),(1184,9445746394416463552672),(1185,77380144799411771631329440),(1186,77380144799408473029337248),(1187,609136019573621941037767655577),(1188,972888031169290373),(1189,67077793423420),(1190,9076870067985173766183),(1191,131406270963909),(1192,62129185521700),(1194,9408884439714383716527),(1195,1040435979809603759),(1196,463926292795432998),(1197,34156250045217882449068076),(1198,1148524020133937318),(1199,9408947486809692741782),(1200,103366240837765),(1201,105014636109975),(1202,463918595878494230),(1203,9076843046387410083975),(1204,1826943),(1205,124807187701924),(1206,29140413947945),(1207,7933059262401101439001),(1208,15235195044),(1209,224853684854790),(1210,9408852906269715513494),(1211,1062975420302393508),(1212,508966136420106257),(1215,68009493737162027396350088),(1216,125906229543045),(1217,1108016912255041711),(1218,1107986125795221654),(1220,9408852906269715611798),(1221,117659959222405),(1222,4685981960860659458085),(1223,12147204133),(1224,1080943079768596521),(1226,972894631594369157),(1227,1148518522441531542),(1228,103365167284357),(1229,56631627399206),(1230,122608030015634),(1231,1148550411634352305),(1232,8855473062466562695209),(1233,6494006103054195196039),(1234,8855337954475728314409),(1235,10773389486384832880644),(1236,9445881518900173586611),(1237,74357830281905344760897734),(1238,8855301925678172479529),(1239,77380661402831873436532908),(1240,1148538315932745878),(1241,118211795779737),(1242,1126021966459404435),(1243,62126769250321),(1244,824242854582960260),(1245,100617462030469),(1246,1148550411231887567),(1247,117112149426308),(1248,508929300297359377),(1249,454896551270432809),(1250,9445881489758954578080),(1251,7858736361599366930502),(1252,508962287257034793),(1253,125906363785349),(1254,39587049259014),(1255,7047444454062500708488),(1256,14315051745353585434628),(1257,968391028141875336),(1258,508960089106317320),(1259,31131979875570177766735876),(1260,106115355779217),(1261,1787959290313760772),(1262,224307956162641),(1263,495452590638030889),(1264,3173083187703512612868),(1265,508950742452011053),(1266,30239925477401),(1267,15089819488502061203481),(1269,3691192339),(1270,9408965508355497320620),(1271,70126220933327874010955926),(1272,9445881521099398504638),(1273,106115690905654),(1274,463918595274366998),(1275,105559626096665),(1276,247606143699950350403966746630),(1277,12617965749),(1278,463924642386993193),(1279,90712461066248),(1280,69822679752751),(1281,906210194089666827543739220009),(1282,132506252222647),(1283,391843407506776071),(1284,56628540219439),(1285,12953329680),(1286,105560699969577),(1287,119988027666791615414214681),(1288,436892599463755784),(1289,328785314934104086),(1290,9408965508355497582782),(1291,572019282331623504),(1292,62129185767492),(1293,69826572492860),(1294,72543814187520866819375264),(1295,1736801),(1296,14905216937577322717223),(1297,77078245444448236198174892),(1298,33852062992223840661471248),(1299,33852284393686771224117264),(1300,53330676416537),(1301,59380406231045),(1302,125357748953229),(1303,8412674679794329682080),(1304,1040453574143418569),(1305,14430150857),(1306,981902929958609095),(1307,3959873574),(1308,250089278182088114108220383238),(1309,378330957209452548),(1310,6778396717),(1311,968378385771700374),(1312,9408924967160811806901),(1313,56629546901545),(1314,118209782145156),(1315,572024229798141991),(1316,33853944789827131569438764),(1317,292764215503224854),(1318,314470926228392185669124931588),(1319,688378080897443154994013593618),(1320,508967235126427693),(1321,56631425687559),(1322,59380540940324),(1323,123616428434603792144596998),(1324,463924644199129120),(1325,2271751207637107473949635981131780),(1326,77077913376038260135559344),(1327,59380540940356),(1328,6778626084),(1329,8523595835),(1330,33854018585804027250196524),(1331,77078097884011393944461478),(1332,2069028632356399463574783756935207),(1333,69825297244231),(1334,9408924972110560370878),(1335,3800484196624749502471),(1336,14430150852),(1337,4362559520),(1338,360328107062009881),(1339,1819489987478298665),(1340,4706034071859284243751928628248601),(1341,572024229395554336),(1342,9408947493957323702462),(1343,9076798001594171441302),(1344,572010484828921881),(1345,9408947495606255362220),(1346,454903699236659205),(1347,12953510069),(1348,3800358072196287201305),(1349,463926292258414633),(1350,70126220906306276918108296),(1351,609133602681357536392912240786),(1352,109414628007944),(1353,1824027674583752780),(1354,1783495277937418316),(1355,8560329690577946796126),(1356,62129185620016),(1357,631424986976031819071848169606),(1358,436900845800923153),(1359,16845807780),(1360,9076798001593969721415),(1361,4990022472863264430258459691393032),(1362,7969714099905612619909),(1363,35737349496864),(1364,8560262142083443769477),(1365,633902378211994207992644591822),(1366,10133889062),(1367,8191327264457340936230),(1368,8523395679932774531204),(1369,112712559624337),(1370,12148162734),(1371,436892599463739424),(1372,391853301903335431),(1373,463926291318824992),(1374,55531914502217),(1375,2089231806845254059076751080964100),(1376,56630687965263),(1377,2555860939762476901350322098241609),(1378,77077913394053208803508400),(1379,1148538315999994054),(1380,124807321936022),(1381,67077457584181),(1382,1076486768202145926),(1383,119859250946199),(1384,33853944789819433645621292),(1385,495452588557590569),(1386,436900845800595473),(1387,905307647540011140),(1388,122601385640006),(1389,508962287794004021),(1390,508962288934920252),(1391,454910296508121096),(1392,4990042282926429514364092131991689),(1393,8191327264458147291289),(1394,508960090515644448),(1395,972865490711093381),(1396,508966138030718993),(1397,4990042282019698233650276585357446),(1398,689131017068421254),(1399,9445881489759759859872),(1400,125908377288905),(1401,463918595744276548),(1402,118757994471559),(1403,14698586308),(1404,571986635831251618216702820497),(1405,8892375604550803300525),(1406,8560329672983143260247),(1407,116004785676310),(1408,9076770979996407218326),(1409,2843658109979140628235030948469887656466202758),(1410,572019281391935567),(1411,1842020078028251140),(1412,232759931426677612220204130308),(1413,1153027620096917649),(1414,9445881505702342967468),(1415,454917444139032612),(1416,1031443076219551945),(1417,1031448024021876937),(1418,15101255893),(1419,508946894630887441),(1420,1035925232349929606),(1421,1736791),(1422,69826572460111),(1423,391858252256043033),(1424,9445602263833613959323),(1425,35737282355232),(1426,108314513285254),(1427,959382182304325766),(1428,123709354033305),(1429,9445818456959444771017),(1430,118761551634565),(1431,9408924968812025217169),(1432,1040457422299799716),(1433,9408884439714182586569),(1434,9445881521099398504670),(1435,9445881514501254799550),(1436,9445881516150522241214),(1437,8523368657784918950023),(1438,70126147096801536703266948),(1439,574468863618817452035002777672),(1440,9076770979996205965462),(1441,53330676359185),(1442,9076798002144061571207),(1443,436889297707253777),(1444,8523620439),(1445,8560329651539981819929),(1446,72846340893922941463986312),(1447,981897429447229585),(1448,1130525566757953671),(1449,8302034751047589240992),(1450,8523751527),(1451,125909182619849),(1452,14497259667),(1453,16108069005),(1454,62127776047141),(1455,972865490711134217),(1456,131957301805245),(1457,5172623584951930333818784113606856),(1458,508967236401635369),(1459,35737819324452),(1460,1040449724912705683),(1461,8892253978219376681096),(1462,77380661380308926557970608),(1463,4990042282019735149658621567631494),(1464,106115020046489),(1465,125908377215129),(1466,14430150809),(1467,62128917061649),(1468,7969898751338826875015),(1470,13503584177088541343783),(1471,91816133935174),(1472,1148524020133838998),(1473,38387564173822132165812249),(1474,12282405028),(1475,30829748465705265861550086),(1476,9445881521098123124919),(1477,34154552719551230071848964),(1478,4362510368),(1479,423386197419933721),(1480,123708816703633),(1481,1144046262788145329),(1482,1040435979809603750),(1483,77078097640790622163222678),(1484,67625804152854),(1485,69824827506767),(1486,9408924972660920205478),(1487,328798509677707281),(1488,34155954870293305093595161),(1489,79171347292193),(1490,83569393803297),(1491,1031444175731146949),(1492,51682885427222),(1493,51682885427225),(1494,302086084451810955135031590918),(1495,959377232287178888),(1496,67707742059733873673289873),(1497,9408852905718818726041),(1499,53330676514841),(1500,131957436235919),(1501,77380513828852892863684768),(1502,391858251249369095),(1503,252556090025577527100190015492),(1504,140200014946454),(1505,125908511531209),(1506,88512363937800),(1507,14315123807345938309124),(1508,1107989974488637606),(1509,364833905914200072),(1510,2398315446753523138568),(1511,436884902009765913),(1512,463901001746030614),(1513,47833453633555),(1514,463918595274121235),(1515,33539064520742),(1516,508960088569225241),(1517,495452590436966473),(1518,495452590638293065),(1519,9445818456959444754633),(1520,51682885181459),(1521,1085491219550249153),(1522,8560113501852780404871),(1523,100061397032985),(1524,51683154124822),(1525,4649011904371877331020),(1526,117112082866375),(1527,69825095983126),(1528,25389656068923175989297158),(1529,51682885427219),(1530,47832447107091),(1531,13503584176538181550119),(1532,3468379745206075965444),(1533,981893031400718469),(1534,1040437629076996246),(1535,972895727750684819),(1536,1013427027099984008),(1537,139652338819167),(1538,1080917243191697440),(1539,508966138299252772),(1540,14497259699),(1541,454896551404675113),(1542,9408852905719624155286),(1543,9445818456959444689056),(1544,62127776063527),(1545,999917878961823879),(1546,8191327264454791602311),(1547,572019281995980887),(1548,900799096821628960),(1549,38386900045993434027507756),(1550,123709689569425),(1551,15235457220),(1552,53332622811168),(1553,3800452665382795665449),(1554,463924642588205063),(1556,1071983720276615337),(1557,508967237542551600),(1558,436896997912944708),(1559,9445818439365111021713),(1560,56628540252207),(1561,999917878961954963),(1562,9445746393866908999833),(1563,463922444504735795),(1564,61026586763311),(1565,572024230469533775),(1566,105565935550637),(1567,1783478785128718412),(1568,436889300727177233),(1569,887268506998317097),(1570,117111478493317),(1571,47832447229977),(1572,963883583378350217),(1573,77380661420846272550281435),(1574,454892702644117512),(1575,30830929165428868883472390),(1576,3800484190580187258921),(1577,9076766458802244731033),(1578,463901001410486280),(1579,454917443333464069),(1580,77380661420849021798768812),(1581,1153045214564843665),(1582,463922444773285961),(1583,3210048751038498021398),(1584,38386900045993434497392686),(1585,549493036447842323),(1586,9445881507353221144751),(1587,495452590168531017),(1588,3800421132487614603289),(1589,1044961021927006341),(1590,47833453879321),(1591,508963389520404559),(1592,968378385771577497),(1593,2048766024654777453000669905854468),(1594,31131795439656287464644612),(1595,62126769381408),(1596,689131017068421252),(1597,161082346160172),(1598,125908511531141),(1599,56628540153878),(1600,328789163828871193),(1601,900782054391398432),(1602,1035941177416278183),(1603,117112150016204),(1604,972878135094739076),(1605,508963389520125993),(1606,8523710524),(1607,1787976884513071108),(1608,255045269985431156331758428169),(1609,38387490413872932851236908),(1610,1035941177416278159),(1611,255033179546553315131432206361),(1612,27203708975707365537005572),(1613,3959857188),(1614,277317913642401565425711497232),(1615,572024229798355023),(1616,30527516988283608685920260),(1617,97926681115946059326627910),(1618,2028481149447986733830678185058374),(1619,360328106927792153),(1620,16624611785777595736539140),(1621,62126769537065),(1622,69218862422775455957721223),(1623,1837530776884461600),(1624,7248240693),(1625,8449626716386238996613),(1626,27203708975711765798461486),(1627,508963389520388169),(1628,62126769537069),(1629,7583834157),(1630,62129789599789),(1631,53330676457497),(1632,30829748429675369062522886),(1633,7584202829),(1634,59380405968901),(1635,108308271325257),(1636,8485894127209840713753),(1637,67627347927078),(1638,3800421132488487018521),(1639,1463717709329129476),(1640,56630687752199),(1641,292766964819337257),(1642,118760209064086),(1643,1035942826683719814),(1644,40136872099845),(1645,463922444504342535),(1646,1080995317645107374),(1647,8486479664990051819654),(1648,567506335982796876),(1649,69520835587228885514117270),(1650,37936372719621),(1651,1148541615004565708),(1652,29017540436006924584230928),(1653,123616465476733266517180420),(1654,9076811516241478590662),(1655,9408884439714182652111),(1656,218256615088134),(1657,351293966282440708),(1658,62129789771824),(1659,12953329760),(1660,1753173),(1661,79169199546393),(1662,7248289851),(1663,1148524020133937302),(1664,869299194305052825),(1666,74356280566225577106915463),(1667,3221561349),(1668,1148518522441482390),(1669,123705863905296),(1670,9408924972109151125670),(1671,77380661420837475651690679),(1672,62129655373895),(1673,3726571094802340061209),(1674,490917101146767368),(1675,17593863946245),(1676,110511187370000),(1677,1148550411634647238),(1678,3763586205431351590988),(1679,1148550411634647175),(1680,224306882265164),(1681,9408695262138332397718),(1683,117661972742198),(1684,117660629770304),(1685,572013783632502857),(1686,212949263467218826628199448582),(1687,1744480366323456614227411000934406),(1688,4362510384),(1689,6107619398),(1690,802219301633099083632540696625),(1691,490945141982003278),(1692,4990022472863264961743147158880390),(1693,34155696606866874814832713),(1694,62129185398829),(1695,4990067045656777596600438381658295),(1696,123709353918617),(1700,14942268071505056833607),(1701,1013429225250824244),(1702,7637821338010592051336),(1704,9076798001594171441305),(1705,508942494772543524),(1706,62126769479721),(1707,436896997912920086),(1708,4990022472863264430258460295430169),(1709,4990005140187314409279372042436633),(1710,9445818456958974992544),(1711,59927746158624),(1712,8560329707622524969126),(1713,118761551593619),(1714,30831113686912801507434502),(1715,8302034749398523125920),(1716,11953940565911451246596),(1717,123709555384473),(1718,125908578640077),(1719,292756518317727752),(1720,1153061705292841113),(1721,77077913371533560258347208),(1722,9408965510005369061569),(1723,549472143847907354),(1724,4686022487208381456452),(1725,9408924967162288283820),(1726,118209782268051),(1727,125908377215123),(1728,594282553745404487982694662284),(1729,119857505992837),(1730,1013431976446263441),(1731,27203708975718360653381641),(1732,1144046262788145343),(1733,123708816695429),(1734,9408911456361728368806),(1735,8523571287),(1736,8560329705973458854023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12481110ef5 0xbae5e083208493 0x14643058249020e 0x1417485610abe) (w 0x9261b183010316 0xa8c4e581bd001d 0x3c0898796837b 0xa8c15d898102ee)) (q (w 0x15841b182650abe 0x6f612481bd05d2 0xe4c2ad852505b5 0x7840078053034e) (w 0x5dc0cf819b03ce 0x157415185190c16 0x1532002c00505d2 0x1415e8305061a))) (q (q (w 0x9941518249037a 0x157c3bb400586c6 0x15843b7800505d2 0x62c3bc400585d2) (w 0xc043ba4005800a 0x33e43bc4005800a 0x6f64c889ac8317 0x8042828acf0291)) (q (w 0x220447d81a107ca 0x12942538ba70a6a 0xf2c002810b0226 0x182c2ab855f0e46) (w 0x142124c1d10a32 0xf9421e80930152 0x123432082d08127 0x157c04984a708ae)))) (q (q (q (w 0x182c2ad85b70aae 0x146429a88fb03a2 0xcc2049c723000a 0x18fc16d40a9862e) (w 0x2e40a442e98c02 0x25403a8051027e 0x804049849d07ca 0x14d444088fb0342)) (q (w 0x1c8c1e58005174e 0x146430585570abe 0x146007824903a2 0x1f9c3c58d550f7d) (w 0x1904246879d0127 0x7445c082d110ce 0x182c2ad80030c16 0x3c0e887230a32))) (q (q (w 0x9240288779000a 0x215c5e44051801e 0x1442c782050173 0x1464305855b0b6e) (w 0x14600783cb03a2 0x25540c88b970409 0x926305856104ae 0x12945d3886708dd)) (q (w 0x7441ca838d009a 0x360212bc00f00a2 0x68410c858f11f2 0xe341e5800511f6) (w 0x3c02880490086 0x12612b849d174e 0x14d42c788570db9 0xf2c28c8ba70092))))) (q (q (q (q (w 0x1260078051009a 0x14bc1d681650a19 0x215c32086390b1e 0xe34251804d05a2) (w 0x14640e88553072a 0x2c6c04941a18c16 0xf2a180cd4b0127 0x14412b80490342)) (q (w 0x140432241a1801e 0x128a190c5ed0c9a 0xc8418b80050602 0x12425181a10a96) (w 0xe341ca81d10c16 0x3c0288257009a 0x1a040c88be48093 0x13412b80490ac2))) (q (q (w 0x1e6a024c00f00a2 0x14600283950126 0x3a049c1751039 0x39c3bc405180a2) (w 0x7445c0805082eb 0x11a2028c00f009a 0x1445d3874f0bfe 0x922024c0490c16)) (q (w 0x6444534051974e 0xba41ef82a90a62 0x158428c860b0492 0x12402884631852) (w 0xf2c0e88395009a 0x12b44434049801e 0x18cc11885c507ea 0x2b2c1eb83270c6a)))) (q (q (q (w 0x214a028c2f90c22 0x10e41df41a18552 0xc447341d186aa 0xf5c44240318066) (w 0x12b4308862b061e 0x92641c880507ea 0x1aca12bc5e9067d 0x316a174c99b16fa)) (q (w 0x5a45974301888a 0x345c01d86b4861f 0xc8607d8c6d0596 0x257a19fcb150ef9) (w 0x37c35443638c0a 0x19dc499439380b2 0xc9c106862a875b 0x14f436d43c585f6))) (q (q (w 0x136c1d684750536 0xeb61b8880513ea 0x337a1f2c65318c9 0x186c6874463809a) (w 0x128e2ae89aa88eb 0x22ba252c49d10c5 0xdb46ab45018c0e 0x14963058d3e8a0b)) (q (w 0xe6a29ec06b1921 0x7642b9439b9606 0x2fc11e80aa8a9b 0x110452e423d818e) (w 0xb8e40682e28883 0x312a2b9c357127d 0x11822c7c64f0c36 0xbec37a44618556)))))) (q (q (q (q (q (w 0x22d411c85528b5b 0x17aa11cc6030bea 0x84c44945bf9a3a 0x2baa2f6c2fd191a) (w 0x1886306800d0222 0x1ef231ac91305a5 0xb74163463d9a52 0x18142758b4485bb)) (q (w 0x2c7c6b2847a8c7f 0xfbc535464181f6 0xfb41f588308c8b 0x1be0aa806e87d7) (w 0xfb61d48d69074d 0x4ba32cc5b71169 0x1164589466f810e 0x1aa654d89168d03))) (q (q (w 0x86c48c8bbb0521 0x86e18b8339066a 0xa464ca85ff1275 0x2aa2018c02f0061) (w 0x11645944335886e 0x290c1b58aae8d5b 0x43424c8b788d67 0x1b7e15188768db7)) (q (w 0x1b6c37acbff001d 0x42422f89888db7 0x1324345471f892e 0x280430882f3045e) (w 0x554195820b10ca 0xe1c1de422f976e 0x130c26584168e47 0x1d3e12c8aa6882f)))) (q (q (q (w 0x135426884c90785 0xf8c2c94761995e 0x2f2c1d443e3844e 0x1cb439786d1081a) (w 0x193c5ef472f8b4e 0x1e5636789d08f13 0x11e23cbc8751561 0xcf44a8479b9a22)) (q (w 0x1f2e1a080b68f3b 0xb1a3ecc36d1421 0xd8423847dd91d6 0x9e6142827886c3) (w 0x13fa406c0df0d81 0x2ae433648318826 0x16f445a864c90ef 0x221604d88f09103))) (q (q (w 0x17dc2268ad90c99 0x11d63298474910f 0x163c327872b0795 0x22d4450472b8b56) (w 0x2b041e148a1840a 0x22be04e80c2914f 0x194c0ae83110435 0x86e30c8d7682bb)) (q (w 0x9aa468c57f04b9 0x6c435940af815e 0x239e02081d68d67 0xb2a475c3c91555) (w 0x102464a48f181f6 0x23e6601880491ef 0x1dc247dc4ed1285 0x13b41084919927a))))) (q (q (q (q (w 0x24b6273882a8423 0x160246cc8d90ee1 0xec451d49318cc6 0x14642ae8afa9267) (w 0x180c30d8646926f 0x95e12b8a069277 0x3b249ec5f105d5 0xb94102493f908a)) (q (w 0xd6e1ad83ba85cb 0x2cea4a1cb3b001d 0x49c1484953821a 0xa7465441278252) (w 0x257e27788ea8523 0x8da4bdc24103ad 0x8cc2d181b51412 0x8de500823692fb))) (q (q (w 0x186c277886d1065 0x18a462184709067 0x19bc56b812e90db 0x261e25088428cdf) (w 0xeda36dc9490db5 0xa646314949870e 0x57e275815e9313 0x1f7a4c9c49b1659)) (q (w 0x126c42149958006 0x26b652087709357 0x5324e8ca050f05 0x32c434549e98616) (w 0x284654387709403 0x3262520c4c91925 0x3744fc4a6b81c6 0x1006200844693f3)))) (q (q (q (w 0x21da49dc4e71275 0xa7a43bc0e301ba 0xf742004a879526 0x100621e851087bb) (w 0x572288c2fb0d85 0x2984384415d82d6 0x255e18e8956954f 0x130420988770785)) (q (w 0x250a43bc4ff1842 0xd43b84943948a 0x2bd40838aec806b 0x301a554c131026e) (w 0x236c0a64aab8af2 0x2ac6265868a955f 0x31e215ec2a70579 0x2fa2552c12f154a))) (q (q (w 0xd841e54ab989a2 0x11244a783bc86c3 0x23fc50043bb8776 0x226c01b80e8929f) (w 0x69c4f740e99046 0x27be411889b01e2 0xa4616382910595 0x142a500c5b5166d)) (q (w 0x11642354acf82ca 0x15e4481851e95af 0x225e44b8aca95b3 0xeea575c0fb0ef5) (w 0x10021ddc03f0096 0x263c4a8440182d2 0xf0a4c7c34515ba 0x276c411441f883e))))))) (q (q (q (q (q (q (w 0x2bee0d38b9c95db 0xb240d48a0f0d79 0x2f1a507c29501f6 0xffc6734b038d9e) (w 0x18aa1ffc4010a16 0x283a075c2fd01d6 0x6e2200c29512da 0x283e2e5803b045a)) (q (w 0x2c4e3db878f0e89 0x1c8e1e584370e45 0x1dc2594c1b11aa5 0x15f465143098612) (w 0x8fc0104b2f8af2 0xae615c87708043 0x2032236c5f708d9 0x1c220dac1b5036e))) (q (q (w 0x10c66b41b789ba 0x23dc04d88ef017a 0x11062b1844091df 0x20c247bcbd51b0d) (w 0x13bc5b1483189aa 0xa9c3b84b378792 0x11fc5e9888c854f 0xed42e6488d8cee)) (q (w 0x286c4fc4b3b8b3e 0x184447f82f5052e 0x1af406e8662968b 0x22341d18b3b168a) (w 0xfec02c861111fe 0x2b2c1048214911b 0x85617b8d5f065a 0x1a2c384842311a1)))) (q (q (q (w 0xf4c20e83aa968b 0x2de630886a096c7 0x1b0c38986fb1311 0x165c12e87a70daa) (w 0x198c1e98cc3083a 0x1b5c6468581168a 0x16c1fd861116f2 0x1dc202dcd8f00c6)) (q (w 0x6643b8425d861a 0x6360c687708333 0x1dc215bc2b70ee1 0xb643b842bb8576) (w 0xc36401877085b3 0x1dc2183c3070ee1 0x64c3b842bf857e 0xa8e15187708327))) (q (q (w 0x1dc2152c2a50ee1 0x66c3b84305860a 0x67e0cf87708337 0x1dc20d2c2af0349) (w 0x236c3b8458190b6 0x1c4e4b087708daf 0x1dc2401c8dd0ee1 0x26143b8485b932e)) (q (w 0x23764c0877091b7 0x1dc24b0c96b0ee1 0x26ec3b8496b92e2 0x46608c877092e3) (w 0x1dc24c0ca3f0ee1 0x2ad43b8498593f6 0x26ee5928770932f 0x1dc24fdcb210ee1))))) (q (q (q (q (w 0x2dc43b84a3f964e 0x2c861578b3c956b 0x1dc2592cb850ee1 0x1e943b849cb9396) (w 0x2c9e68487708f4b 0x1dc2347c68f0ee1 0x1a9c3b841fb83f6 0x2d605a87708d4f)) (q (w 0x1dc21fbc3f70ee1 0x14743b840d381a6 0x20f641e87708a3b 0x1dc235bc6b70ee1) (w 0x222c3b848499092 0xbfe17f87709117 0x1dc259ecc6b0ee1 0xbac3b841f783ee))) (q (q (w 0x2246448877085d7 0x1dc2157c2af05c5 0x1b7c3b84005800a 0x1b7e54f877085c7) (w 0x1dc249ec93d0ee1 0x49c3b842bd857a 0x24de49b8770824f 0x1dc2488c9110ee1)) (q (w 0x2abc3b8498f931e 0xcde18983368ee3 0x18cc40283f509bd 0x19141d444df8c22) (w 0x17042a64a9f87d6 0x4fc4ce88ea8a9b 0x17741ec8536955f 0x17541e545dd8b12)))) (q (q (q (w 0x18741528600968b 0x2a3624a8a8c8c03 0x2dc61528305056d 0x10c44885fb1621) (w 0xede6b183b7077e 0x29fa1dfc49d1ad5 0xbcc2884a7f8c0a 0x10b44b1864c8a23)) (q (w 0x121459985b50ace 0x182424185fb0bee 0x31ec4d3442d8712 0xc3a4d3c5790afe) (w 0x12444074b7989ce 0x165c40f480f88ae 0x115c24a846a96f7 0x2e160d888f096fb))) (q (q (w 0x19325cbc5e713f9 0x190a197c643065e 0x2e76302861b09de 0x414162837b172d) (w 0x308437b437b8362 0x2e5e071811d0cc6 0xe3c1e5843b0a0d 0x258c2fa855b0902)) (q (w 0x163c0ee8b350c92 0x77627585ab0c9e 0x1206571810f1279 0x34524b1c5f30575) (w 0x13ac4154bb582f2 0x19e61a286789057 0xd5c2c485690a5d 0x2eee01380a286af)))))) (q (q (q (q (q (w 0x1a2a5e0c3d70b0d 0x65429b4bc794f6 0x5b41984bc98ada 0xa4c15d427584ea) (w 0xf1c223823c9797 0x2404c881d0792 0x2c3a223c1610016 0xa9448b4b0f82ee)) (q (w 0x32c40bf8bc097bf 0xf2a5e0c1f91936 0x89c0164be58c36 0x21c20cec19d0a6a) (w 0x2d341e54227893e 0x2c84007835700fe 0x23cc5ac85fb08b2 0x11a62b4835908d2))) (q (q (w 0x2c84007842f1959 0x15a41ac845b0796 0xf2c217894891e7 0x2524445800e9293) (w 0x210c5888ad70bf6 0xd642348d630ad2 0x232457587ae88d3 0xf2c22c8af09293)) (q (w 0x10e6217843915d7 0x2c46234849b0ef9 0x14da590c04d1a09 0x16ba5a6c58b0336) (w 0x73e102800f039e 0x321a5f4cb491621 0x146457885f111c2 0x11a424885890fca)))) (q (q (q (w 0x2a5427c86ed06f6 0x1e2c264880509b2 0x2dcc1cf8be90ec6 0xdee58884690922) (w 0x201454a80e315d9 0x132464682ef0b02 0x11a42488b730ec6 0x2d241bd85771622)) (q (w 0x30c455f437b9622 0xa540718a810fca 0x16045a487628b03 0x17b464d85eb01a2) (w 0x2dcc5e482950c22 0x20d458884690922 0x14dc0bb852f0a26 0x3462b4835906f6))) (q (q (w 0x6c40f187930a8d 0x2d243c587e50b03 0x14dc289817701a2 0xd641bd852f106a) (w 0x10e423484910ad2 0x16043c040d19622 0x1dbc21c856906b2 0x14fc264864086f7)) (q (w 0x3ec58f82c91572 0x32d229fc5e50bce 0x78426484c117ae 0x6c440088150c56) (w 0x15dc29f87570ed2 0x17942898bbd0a5e 0xe7c1bd85e70bbe 0x2dcc588856906b2))))) (q (q (q (q (w 0x1d7467e86b886f7 0x176c2d386510e5a 0x7941268a090412 0xddc2ca83b900a6) (w 0x6c44fe854506d6 0x17043ab876d0ed2 0x2c7c27c8a788a7f 0x3ec5c782c90bd2)) (q (w 0x1dbc0d887808b03 0x144c2bb853f0b02 0xdec0bb88830a6e 0x10e42b48b7306b2) (w 0x2baa1bdc0d11622 0x14642b987851666 0x346068856906f6 0x1dea1bdc5ef14f9))) (q (q (w 0x346234849101a2 0x23ca29fc359183d 0x654578857388b2 0x14fc44183571966) (w 0x3463b9856901a2 0xf0c5208ad30d85 0x323426084c905fa 0x22643f2878b1962)) (q (w 0xe7420389ed0f0a 0x2401183b906d6 0x15dc2c583e711c2 0x11346438573032e) (w 0x14bc1ab85f10bee 0xd6460f8af11106 0x10e423484910ad2 0x24a1cec0d11622)))) (q (q (q (w 0xe1c1dc80790146 0x222c22d8c87001e 0x307c5788af706ae 0x2d3421c849b16e6) (w 0xe7450883590ad2 0x30fa03cc46901a2 0x24e33184ff0992 0x25ca051ca451301)) (q (w 0x242c23c40d180ae 0xd5e26a859906ee 0x19b21cec64f1671 0x66415b43b98066) (w 0x66c15b419984ba 0x97e288825e8873 0x13041068a73178d 0x5541a5832d0992))) (q (q (w 0x83630882f91596 0x6e21a5cc390c65 0x1574395445b8076 0x11e620a85c888d3) (w 0x3a229fc49715c5 0x14ac194456981ce 0xed41168cca8a57 0x15ce2d18838845b)) (q (w 0x183422f81110919 0x226c01b88228b03 0x83e10b820e8b4f 0x85e1d583e915bd) (w 0x8121f4c595081d 0x114c4b245e7814e 0x19061b88a428bdf 0x1dac3f78155116d)))))))) (q (q (q (q (q (q (q (w 0x1474169472b8f8e 0xfe23abc2a30c0e 0xfae1f585a109ba 0x1dba1fcc4950885) (w 0x4c1dc43f787ee 0x1972009c3ab074a 0x1b0207bc0f301ee 0x1d0c2ab43a59962)) (q (w 0x125c56743b98aa6 0x1d8e1c484e88e87 0xcaa3c5c5b7063d 0xf0c1948511076a) (w 0x18440ab84c90982 0x26cc18489ba8f27 0x4360868cd49003 0x1c4a0fac1f50edd))) (q (q (w 0x5c424b81370612 0x1bd2389c77b0efa 0xafa37ac49702e2 0x1bd43be48358612) (w 0xae237ac77b0e26 0x6543b747138bfa 0x195413b833a832b 0x220e62a878084ef)) (q (w 0x1df40b8849715e9 0x287a37ac77b0dea 0x287a400caf51002 0x58c40088998926) (w 0xaea37ac6f50ef6 0x27ec55a4801854e 0x17e415c48b782c6 0x1e763ce846e91c3)))) (q (q (q (w 0x2eea479cb730eed 0xcc40a1880913b2 0x39431d84f3133a 0xc4c11089e881cb) (w 0x11cc0b180e50c9a 0x1e94470883d0dea 0xae415382a5057e 0x81411f8d0081cb)) (q (w 0x50e07282b9054a 0xafc0a182191a01 0x214c31c879e8287 0xa9407281430632) (w 0x195c072c2bf0572 0x2c6c37a4143916e 0x46415c4219893a 0x1bd42398af50262))) (q (q (w 0x50c10c814302e2 0x1df423988f88233 0x39637a80e50f0a 0x4640728655116d) (w 0x34c35340e58612 0x1ec3b740d38ca6 0x46621d8c3480f7 0x4364e9810d001d)) (q (w 0x1dba0a1c1f10edd 0x35241d341f190fa 0x1b04031801d16c6 0x2fc417a88150cf6) (w 0x25b4503845308a2 0x184c3794219852a 0x1bec1b6841d0bd6 0x6c41d383ab12a2))))) (q (q (q (q (w 0x13ce03183b1003a 0x1894379841d1405 0x2a9a312c6110c26 0x18942f586fb095a) (w 0x2fcc23e896507de 0x1cdc2798663191e 0x326c35e86c10d86 0x25b450388151126)) (q (w 0xe8c0f244f3852a 0x267c1fe85da8c4b 0x194468d85ab1ae6 0x17d46ba45db8aba) (w 0x317a31cc4f119de 0x15442a9836b034e 0xdac57d463b81f6 0x1a9e07d8c6d0596))) (q (q (w 0x225a29dc53b0ba9 0xa0c11446f582fe 0xcde32883368f3f 0x18cc3d2c3f514c9) (w 0x214e2f188891013 0x1c3a43ec57d142d 0x22262d3870f8036 0x6fc36b48979046)) (q (w 0x137a45bc2a305a6 0xc47cc4c30996 0x20405e490b8f0a 0x41c121800f0132) (w 0x22dc4a382d30216 0x97436b885710b6 0xa8c15c86070546 0x53c0ab8ba50e82)))) (q (q (q (w 0x22be21e88ae90b7 0x1cc40a484bb0c99 0x10cc21e85bd0796 0x26c4d180bf050a) (w 0xf2a142c0470082 0x22761ce8445113a 0xf2c56b850311d5 0x3143988433088a)) (q (w 0x12ec4f64397872e 0x207439881ff047e 0x2ec21e8771028a 0x2f944f640bb801a) (w 0xc3c147823f081e 0x2fc04d809d0e62 0x2ee30383970176 0x97405fc09b0299))) (q (q (w 0xe5e24d8b58847f 0x4b41a682cf116d 0xa8c0c98085057e 0xc32167c607029e) (w 0x3c083834d8a3a 0x1d540fb8607059e 0x2ecc24e818a83ef 0x2c9c0ea804f1272)) (q (w 0x1de2027c60711b6 0x127441b8965089e 0x14c6b742cf8efa 0xb3c57381370e82) (w 0xb6442b82d3034e 0x42c083877b001e 0x1e0402780f1021e 0x1dbc30382a30efa)))))) (q (q (q (q (q (w 0x53c42d875503ee 0x1ddc029897e809f 0x1e0c132890903ca 0xf2a0fbc6490c9e) (w 0x7dc27384ed115e 0x2c6418e8243048a 0x7de3b781a703aa 0x348c122c23f10ad)) (q (w 0xa8c67d814f03ee 0xa3c06241f7809e 0x26c43238503113a 0x22d43bd84eb1826) (w 0x1b5c3bc82850006 0x10402381cb0176 0x7dc12282db1642 0x53c19182a319f6))) (q (q (w 0x181c1a6804f0c0e 0x11e02781550efa 0x103c2318d671635 0x10cc05385bb0a12) (w 0x12f41e586d709da 0x35c06c8b91028e 0x29e3bd8915001e 0x13401f80bb1635)) (q (w 0x29e3bd80a7008a 0x29c4cb81bf0ead 0x82053c3230546 0x2cdc32685030496) (w 0x1b5c1828aaf0c36 0xfe41878145103a 0x215c04c84eb11be 0x444089800f047e)))) (q (q (q (w 0x1df43038cfb014e 0x13c08d8155008e 0x2e943be4021829e 0xa8c4ab8996808f) (w 0x2e8c3be404f8042 0x127424b818a814f 0x62a05dc14f0262 0x2ec087887b024e)) (q (w 0x4b4087818a8177 0x53c05d8137093a 0x2c94015846e8177 0xc23d8779089a) (w 0x41c3be877b1806 0x13c078810f0216 0x236c35b402b8176 0x53c096802312c6))) (q (q (w 0x2ec3be40d78056 0x5165a4877a81b3 0x1e140a781310926 0x36606c804f0056) (w 0x236c1868799001d 0xa8c03a8bb10c1a 0x364053893d025a 0x2ec191804f029e)) (q (w 0x242a015c0d70056 0x6da053c04f09ea 0x32341eb880509b6 0xae43bd82ef0177) (w 0xa8c0538779162a 0x13e027878509ea 0x11a053cd330e11 0x297a015c02b009e))))) (q (q (q (q (w 0x1e02027c58307a6 0x2df43bc40d796aa 0x25c452280b481b3 0x1e43bb40b58ede) (w 0x72e20683a8836f 0x19fa0fbc0611119 0x15bc3b742458986 0xa1607287548497)) (q (w 0x257a147c5f30599 0x193c10842cd8c0a 0xb3e24d89408423 0x20aa16dc4f10859) (w 0x59c1884305892e 0xc461518634861b 0x1b6a1a6c45f0c41 0x193c0af440f8932))) (q (q (w 0x10b63038c5882bf 0xbfa219c0e50901 0x5a41ff443d85f2 0x8b6118822c87ff) (w 0x2fea118c6030771 0x131c20b400b8016 0x105e2f888868773 0xfaa227c1611549)) (q (w 0x15f469a437786ee 0x120628a8a6e87d7 0x238225dc86d102d 0xb962fc880305ca) (w 0x1dba13dc27b0edd 0x9fc3b7427d84fa 0x63e0c7876e84ff 0x1dba0c6c18d0edd)))) (q (q (q (w 0xa1c3b7427184e2 0xa26144876e850f 0x1dba281c56b0edd 0x15b43b7451d8ac2) (w 0x15962b2876e8ac3 0x1dba2b3c5670edd 0x9cc3b7428b8516 0x22e045876e84e7)) (q (w 0x1dba047c08f0edd 0x20c3b74085810a 0x1de03b876e8107 0x1dba03fc07f0edd) (w 0x6fc3b741938326 0x7060e0876e837f 0x1dba0e1c1c30edd 0x71c3b741c98392))) (q (q (w 0x6460c8876e838f 0x1dba0cbc1970edd 0x7143b740898112 0x7b60f6876e838b) (w 0x1dba0f5c1eb0edd 0x7bc3b741f383e6 0x74e0ec81d283df 0x68a0eac1d903a9)) (q (w 0x7642ba41a383b2 0x2460ec80908ad7 0x766195888f0651 0x15b617e8bb51919) (w 0x7ca2b7c1950a65 0x71c2ab45758512 0x160e2d186328aaf 0x1f0c3dd8b730f79))))))) (q (q (q (q (q (q (w 0x16ee32887848b47 0x17ce30389a905a5 0x188632882891ae1 0x15ba31ac24103a5) (w 0x182c2ab464d8a06 0x326c01b8ca08aaf 0x5fc47a8d13189a 0x71c168403780d6)) (q (w 0x13ac1cd8cec8cff 0x123c5be84570c0a 0x1b6e14483388737 0xad451c85e90e29) (w 0x19a45e08a768eaf 0x15c071872901ba 0xed4512476f81a2 0xa6c11a88528ee3))) (q (q (w 0x1cda3ccc2c70596 0x2b0c174845119d6 0x1e62174cbd506e2 0x1cde3088633096a) (w 0x16e20c8c19103dd 0x2142dc40238046 0x1e660448a448b73 0x50c5ca818f1225)) (q (w 0x20ae3068c528f7b 0x159241bc715177d 0x17d42a8855b03a6 0x6622a8cb350b56) (w 0x2cec34541998bf2 0x184426484d909ee 0x9fc139820490a7 0x23c12583bc90b7)))) (q (q (q (w 0x21b60e3895c877b 0xd7e2c4835f0a6d 0x328a23cc59908f1 0x19b437b86e9082a) (w 0x19b60308059081a 0xf6063803d0185 0x31e32486590c8d 0xda42f5851b0df1)) (q (w 0x1af41f08029089a 0xbbc17a814d08d6 0x86c02d851c87c3 0x12c41d585190a62) (w 0x15f42e1877f02ee 0xf846468a1b1126 0xd2c2cb87a30f02 0x17b441c833d07f6))) (q (q (w 0x1ddc308849d1a82 0x13d400187830ef2 0x214600405b852a 0x1136083813087c3) (w 0x335409b802510f5 0x12c624e81711a82 0x1e0a29acc1f0a69 0x1ac0fb45c396aa)) (q (w 0x7de33b8b6308ee 0xc2398c030e11 0xfec3aa81f70c5a 0x2c220fbc4db0eee) (w 0x7dc40244db81c6 0xb5c2fe880a83ef 0x182c0e3886f01e2 0x4dc03d800e8cb3))))) (q (q (q (q (w 0x202e02887748f47 0x12c4437cb490ef9 0x21ba405c80b0ef2 0x1dcc028883b00b6) (w 0x7dc40581f70b82 0x62202dcb550006 0x65c0f641f78036 0x221e0c781ea9017)) (q (w 0xb42086c07b0219 0x338a446c1c50226 0x183422b8b011682 0xbde17b8cb8911f) (w 0x20ce5968833158d 0x75240bc2f9102d 0xaac6be884f063a 0x23c03e800f16d2))) (q (q (w 0x1f60878133010e 0x79206dc13b01b5 0xbbc15f413b96be 0x223e087888e83ab) (w 0xe361c681c90891 0x22760bb824d03d5 0x2e02457c0850265 0x23a245bc10b038a)) (q (w 0x65e28e8519032e 0xd6e2b3838906b5 0x2412051c3170145 0x2408648db86ca) (w 0x81415487bc8013 0x50c13d8271034a 0x4362b381c703e6 0x43c41781c710cd)))) (q (q (q (w 0x1ef611a8cc0834b 0xafa417c4051909 0x10c58048e18326 0x71c2dc48eb807e) (w 0xb5c0d081f29217 0x6fc10241a185a2 0x1ce442b82a905a2 0x24e613f81f4922b)) (q (w 0x2c9249ec3d117d5 0x4041244941832a 0x71c2b281f2928f 0x33d411a88a292bb) (w 0xaac67f495f84a6 0x9ec042888692c7 0x17fc15588a1001e 0x21b445b81c70bfa))) (q (q (w 0x86610c84f2910f 0xfbe23e83ef08f5 0x11f646888c30b91 0x2a6a279c6e306a5) (w 0x17f448b85530ace 0x7fc10185b70bf2 0x221c43688b7038e 0x258a101c3170c06)) (q (w 0x181c05c4887820e 0x258e45a89ec8173 0x14ca4b8ca3714ed 0x14642ae81a713fe) (w 0xf5c568497f90be 0x71c28e8d609303 0xbcc34f815a933b 0x50e0d0814282b7)))))) (q (q (q (q (q (w 0x6162c281850a4d 0xc420d0c4d719b5 0xc4618388d9037e 0xe6453f84a90909) (w 0x12a60c68312890b 0x15d234fc3171119 0x223603f824b038a 0x104102818d03e9)) (q (w 0x6fc2f940418382 0x12a415f45f38b66 0x21d441244a98666 0x20bc61948258926) (w 0x4ac2dc800f1242 0x16ba095c07b010a 0x23522d7c5650386 0x98c62a45b98362))) (q (q (w 0x65429b482f80d2 0x18fc5b745378a06 0x2caa31fc60509d6 0x2b0417448d589d6) (w 0x14f455e8a850752 0x14da29ec51506e2 0x8e229bcba70b12 0x16262d58a5d1162)) (q (w 0xcca458c1731221 0x16dc10288d904f6 0x187632386490c3a 0x142c1f282e5065d) (w 0x123c676863f080e 0xb96275860508ae 0xcbe500893b0795 0x303a1f2c60302b9)))) (q (q (q (w 0x2f94323491182d6 0x206c606493b873a 0xb2c1b5859501e2 0x13ac0d88a430b72) (w 0x10602081ec9347 0x5c43c8892d0795 0x139c286492d893a 0x156c0258c0c89cf)) (q (w 0x16ac40d86030aa2 0x15462758b350bea 0xf2c21d858d0bb1 0x30322a8c551071e) (w 0x26a600781131642 0x5c422683e10f45 0x114426d43e1893a 0x4641e5444d8ffe))) (q (q (w 0x4660b8894509ca 0xb3c398849b0a15 0x3141ee80bc859f 0x16545dc85cd049a) (w 0x1396042800e87bb 0x88c0fa450b80f6 0x41c1754223843a 0x1e8e0c982ba8e63)) (q (w 0x44e0e2811305c5 0xf0a0e2ca1f0ef9 0x119c009426184c2 0x82c4f1401381c2) (w 0x11cc08d80e881c3 0x7cc0ca857085c7 0x27ac5c5494583d6 0x2d4456684829363))))) (q (q (q (q (w 0x181432386490bee 0x274e0238b8c9377 0x278e0aa802b0eb5 0x296419e85130add) (w 0x13940fa49fb956e 0x1adc5b882730082 0x1ade0ca88010a06 0xf0c4fec5110651)) (q (w 0x218e087886293ff 0x125c0b281350ee5 0x4ba512c71f0a16 0x2e340a78a37869e) (w 0x1c7c24b850b144a 0x218a512c1c519f2 0x125c51b4863892e 0x218c3d481650a16))) (q (q (w 0x289431e871f0a16 0x4da431c097038a 0x125c0b28c1509ca 0x714272c4eb0e3e) (w 0xe644da8d38944b 0xf241e3861b08ba 0x25043bf43c78c0a 0x26d63c18add0ee6)) (q (w 0x1a541d58347000d 0x171c16381390242 0x185467e829b05be 0x72a003c9eb0986) (w 0x48650486bd06de 0x4820e5c1690e81 0x17142a44121882a 0x1e32003ccfd000e)))) (q (q (q (w 0xca465d80070242 0x1e04193825513d6 0x1e3c18755136a 0x1ed41fb898f0fe5) (w 0x1dcc1fb877e8243 0x4861778121196e 0x1fd415f8515161d 0x4843fc87b707ee)) (q (w 0x238c406412185de 0x6d4165434783d2 0xbec1798347023a 0x2032090c1210f02) (w 0x6d6471832b1412 0x1d5400381210f05 0x1dd467c8863144a 0x8a2003c7790eee))) (q (q (w 0x186c1e5858d0142 0xe744d78647031a 0x48630284eb0c9e 0x12f42d982ed063d) (w 0x13ac327845d173a 0x10c45b642298c0a 0x140c0ca85dd0796 0x97409042ed8c9e)) (q (w 0xac0ea83288243 0x7143b9815f031a 0x17621a3c863000e 0x1d5222ec5930b62) (w 0x11741e544bd944a 0x934607844505da 0xca4193814f19f6 0x13ac32789af0452))))))))) (q (q (q (q (q (q (q (q (w 0x30f409042ed8c0a 0x218c00382ed04fe 0x12f41a382c1038a 0xbb61878cfa8243) (w 0x13ac17681b50f01 0xbb610883ca836b 0x48417d82f30369 0xd1c0e28007097a)) (q (w 0x1dd43bc8cf90eee 0x48613d8aee800f 0x28a0dac1670e99 0x716302831111c2) (w 0xc4a188c5f3124d 0x48419d434784f6 0x486329816b0612 0x1c2158305012e))) (q (q (w 0x1e3bc8cf90ef2 0x2bcc1d483d311ed 0x11761b8842306ae 0x1dcc003849900f9) (w 0x1e0c5bb83a080fb 0x3c441d8130897b 0x25c171807c8b27 0xb8e32788d480fb)) (q (w 0x1f667c807d0ef1 0xfbc27045b38ef2 0x17160c9800e89c3 0x31ca2e3c18d1271) (w 0x145450c801f0d96 0x13d4430840e8bbb 0x13ac219440f8eaa 0xe0c2de837a8867)))) (q (q (q (w 0x6fc27585611116 0xdee151860505a6 0xe0e215840f000d 0xfdc1bd823b03e9) (w 0x8ee0c980890ac2 0xdee26187051561 0xdea1fbc9610a61 0xfdc2bb85cb0b36)) (q (w 0xbbc17d82f304d2 0x25041fc8b130e8a 0x103e0ca85610b82 0x44c619823b001d) (w 0x1ed211dc49509d6 0x1704275823b081e 0x27b44c186d68477 0xa8c16c86df057e))) (q (q (w 0x16f62218b12881f 0x256c2a18a0f0a89 0x130c67e85bd05f6 0x1ecc45684cb0a2a) (w 0x103a2dec5c10f6a 0x44c619800f0326 0x13ac302823b0b7a 0x15dc1fb423b892a)) (q (w 0x16b417782f306f6 0x7a43a0878f04d2 0x6542b083f919f6 0x1e3c221874084d3) (w 0x29521fbc49509d6 0x1e043bf85790bba 0x8ec13483f705e6 0x10ac00384eb0706))))) (q (q (q (q (w 0x1e0a11dc7750b66 0x10ac003823b05c6 0x8ee0b28136800f 0x1e3bc800719f1) (w 0x8ee250808f0475 0x10aa134c2870d61 0x1de4003807d0242 0xce4138891c800f)) (q (w 0x1340a1407d82d6 0x14746b0823112ce 0x4860e386030a32 0xcd422f83bb001d) (w 0x247c1c4876312ea 0x216c4ae4335892a 0x2e54083831b0a16 0x15940e388191196))) (q (q (w 0x33bc403431b8b56 0x13ac59a85f50b12 0x1c0a19cc58f0c9e 0x155a1c1c68d0846) (w 0x8c21ddc86d0bfa 0xc5c16883bb009a 0xeee43685fd038e 0x19445ce86390795)) (q (w 0x17e449243f78b56 0x159c19a43f990da 0x39c1828754866b 0x103e431842b19f2) (w 0x2e5400782d910ad 0xa8c0e38d7d0226 0x16bc5b8820485b3 0x110e28c8937032a)))) (q (q (q (w 0x22603f8089001d 0x159413981c303e5 0x1431d87b084e7 0x17541fb445f8a32) (w 0xa2432885ab0aca 0xd9c012822287ef 0x14c429983df0b22 0xcd428c851d032a)) (q (w 0x88e003840f0856 0x1a8c1c982170d9d 0xbec33c801b030e 0x132c272875b0a3e) (w 0x1eac45687b30986 0xcd416c87a9118a 0x1c215840f0446 0xa4c0d382c48447))) (q (q (w 0xd9c01282b703de 0xf7c2c8821d044a 0x14740ca85310a66 0x1e0a112c0070a32) (w 0xcd43bf8777131e 0x1c19a8223044a 0xc3bd842b081e 0x89630184428447)) (q (w 0x18f429d814f0291 0xf8c17382e10c9e 0x16242e9885b13e2 0x22cc1e5843b0baa) (w 0x163c3278339044a 0x1c11185ab0aca 0x12a20a4c42b081e 0x1874189827b060e)))))) (q (q (q (q (q (w 0x5243298cf909d6 0x1c301840f0856 0x15e40fb40078ef2 0x1aac3618cfd1936) (w 0x2f3c3b0821504aa 0x80a0a4c2f902aa 0x7de18b81c718e2 0x198a02ac37300a9)) (q (w 0x30fc5724223908a 0x19f449f42258992 0xb861ef8b6085b3 0x7fc18e887913d9) (w 0x285466e828e85cf 0xa3e17382d1109e 0x2332168c5550f01 0x17e4147433586ea))) (q (q (w 0xcd4346883e851f 0x35543ba433597a2 0x25c2158305000e 0x32aa04bccf90f06) (w 0x11c572430585de 0xe4e17c8cd286cf 0x34ba1f1c02b0655 0x2a2c4cd86cb0066)) (q (w 0x31540d8817b0a2a 0x9943c0877f1652 0x9941f187728067 0x812207c097000e) (w 0x48c62a44438c02 0x544d3837a8943 0x16e45948c550b36 0x1dd21bdccbb04ca)))) (q (q (q (w 0x237405144e581ca 0xd43b982a30147 0x32ac179837a8a77 0x166e4cc82b686f7) (w 0x190a250c2650941 0x17e4152864b0f16 0x246048823c8b5b 0x17dc30d891b0795)) (q (w 0x16dc4e78a14847b 0x20404c88df0dae 0x125c6c5823d09d6 0x247c16d83ca847b) (w 0x125c219877285b7 0x1aca2d9c0970856 0xdec3ba45b989d6 0x1c2d980e50f02))) (q (q (w 0x15343bf437b812e 0x1ddc11e87410e76 0x1c072837b0eea 0x125c04b8c15001e) (w 0x8f6215871f09d6 0xdac5ad897709d1 0xd740cf8811005a 0x11cc3c080330362)) (q (w 0x3c43ba82db073e 0x8f45a9866f010e 0x13ac0038c15001e 0x125c2d9871f01ca) (w 0x10ac0b280970856 0xce12e8438805b 0xb6a043c313018d 0x1dd2063c49516a6))))) (q (q (q (q (w 0x25c207877301a6 0x263c3bf40d38856 0x34c3b980050eee 0x10dc284423d812e) (w 0x34c11e8495123e 0x1da2069c42b09d6 0xb43aa423d9346 0x994035888285b7)) (q (w 0xd7616d800701a6 0x31dc1ae84a10fa5 0x1dd416d800701a6 0xdee4d1878086bb) (w 0x1c069835d0ca6 0x16e43c0435d8856 0x10ac069835d092a 0x5dc15f40d3800e))) (q (q (w 0x25c18282651902 0xb6e16d8777000e 0x1dd2182c2a50c3d 0x153442c42db85b6) (w 0x1cfa1aec26712f2 0x103e3af835d047e 0x29d42e6856b0e65 0x99c213854d1212)) (q (w 0x99c11f874084cf 0x194c043840f0eee 0xb4275860505b6 0x25c21580d3000e) (w 0x34c21584eb018e 0x6f41958558805b 0x10ac016814f02d2 0xb4215816b000e)))) (q (q (q (w 0x125c219402d8f06 0x85c01c8244810f 0x1ac1a2812515be 0x1d2c08280de812f) (w 0x31e0d8890912e2 0x2d92016c02d19f1 0x1ac20a83a907e2 0xb6016877881a7)) (q (w 0x3dc08f86a3125d 0x249c05440df8762 0x17e415482e713b2 0x253a07bc16d19fe) (w 0x6f64af85791a22 0x19ea068c0d10ec1 0x30fa10bc295140e 0x308c57987a707aa))) (q (q (w 0x5433886630846 0x33445948c5517ea 0x24a122c2650362 0x2fd400a81570852) (w 0x33445948c55048a 0x11ea00ac2650362 0x184c3d38705127a 0x99445d857f0bc2)) (q (w 0x24c68382908127 0xf8a049c0fb04ca 0x194418a42459aaa 0xb2216dc7c50ed2) (w 0x2b4214ec29d0196 0x1d72173c62b0996 0xb432783159222 0x53c4f38314868b))))))) (q (q (q (q (q (q (w 0x141c2868729092e 0xf342e0862b0b0e 0x155421c43158876 0xcca1d8c7c50f86) (w 0xc5417783b10506 0x16ac30785f9000e 0x191c30d83cb0c92 0x13ac30289af073a)) (q (w 0xb432780030ef6 0x277c48887c4862b 0x19242d58595000e 0x1814323861b0796) (w 0x193c001877b09d6 0xc5618a802d073a 0x193c30284eb135d 0x217c68f86348763))) (q (q (w 0xf8e14a896c87ab 0x13ac302864f1275 0xfc411482ec87e3 0xcac0a7802b181e) (w 0x13ac191802d0c9e 0x8a667c842b1a62 0xd12176c4eb0e85 0x193c1f882ed01ce)) (q (w 0x26a2176c02d09d6 0xe741718199069a 0x17dc32485ab0762 0x193c27586470bf2) (w 0x1dec17687a90c0a 0x10ac114802d0006 0x13ac32783f11222 0xb421580030ef6)))) (q (q (q (w 0x13ac32787428333 0xc64141892a868b 0x193c1a280b30626 0x8a43ba40b3805a) (w 0x66431689f307e3 0xec410383148333 0xc5601680030ef6 0x15421a2c3450059)) (q (w 0xfc4189899f0632 0xc543c085ab0b1e 0x1dec0cc82c11346 0xc215864f0452) (w 0xe9a0ccc02d000e 0xf5c52481df06de 0x96467e84671936 0x177c61241df8986))) (q (q (w 0x77c35e82e70206 0x40e17c8259049e 0x77e17c84670e35 0x193c2d5858f0aa1) (w 0xc043a4422983fe 0x10ac275802d0c9e 0x40c180875085cf 0xb432785c105ce)) (q (w 0x10ac275819904c6 0x10ac01682e3000e 0x193c18087448207 0xa8c019430189d6) (w 0x98c081830102be 0x1c215802d0332 0x1c13182e68067 0xcc3bf41038332))))) (q (q (q (q (w 0x25c187873e8067 0x132c0cc8263005a 0x40a04bc0070856 0x21c010809705c6) (w 0x98c01681df0602 0x10ac2758199000e 0x25c3bb40218066 0x77c18080870056)) (q (w 0x110400382630efe 0x15742758199049a 0x84016842b0672 0x125c35987508043) (w 0x13ac003802d0a1e 0x8f406387808067 0x84019802d0c9e 0x10ac0cc800704c6))) (q (q (w 0x10ac01682e30eee 0x2b2c17f862a8067 0xf2c21d85d90aee 0x22d4120855b071e) (w 0x19242fa85f90c1e 0x16ac2c78b350452 0xb4327824d0066 0x10ac27586050332)) (q (w 0x8667c80210582 0x1dd2019c0b305d9 0xcc2758773135a 0x10ac01080030ef6) (w 0x193c1bd4033805a 0xb43bd80070066 0x35ea019c42b0006 0x16ac32483170452)))) (q (q (q (w 0x2302043c64f09d6 0x14fc0ee87551542 0x16ac40d8605000e 0x22ac3dd84eb0c9e) (w 0x6641268441010e 0xc3bd83390aba 0x25e010802d0856 0x156c3ae836b1181)) (q (w 0x8a445a8241068a 0x21c3dd88ab012e 0x2cd4324855d0bea 0x9342d583390882) (w 0x1814003864f0332 0xb4010877b09d6 0x1de4019842b0006 0x5543b78bce800f))) (q (q (w 0xce0bf87568043 0x1a043c34f090d 0x1814043409796ea 0x2d9a043c00708ae) (w 0x210c1e540b3912e 0x40e47189b0818f 0xdac1d188bd14fd 0x2adc19e8a7082bf)) (q (w 0x1dc041800e8333 0x25e04b87548107 0x11cc264819909c5 0xbcc35e4199895a) (w 0x28a4295840d04aa 0x7760aa89eb176e 0x1dca0efc6e71945 0x2b942678aa303ba)))))) (q (q (q (q (q (w 0x1c22b86050846 0x1ddc3c1809702aa 0x24120eec7750efa 0xf2c114c3550922) (w 0x8f6407865b059a 0x1d520eec00703ba 0x956003824191fa 0x1d7a166c493111d)) (q (w 0x772171c76b06ce 0x23ac09942e784aa 0x1c2448493021e 0x133c17182ed8c0a) (w 0xbb43b281dd05ce 0x15e433642e383ba 0x138c06e847906de 0x12b455187810992))) (q (q (w 0x11943168ae50846 0x11cc00384570c0a 0x2c32173c77702aa 0x1e0c17382a31006) (w 0x77617181dd0cb6 0x1e0c0aa84cf1905 0x1df417181dd05cf 0x776003823d0eea)) (q (w 0x1df211ecb750ea9 0xbb604b82e3997e 0xbfe642804b0919 0x7be0ca850303dd) (w 0x12ac03b84e31831 0xd7c42d83cb03de 0x65428189fb16e2 0xc0600387770c5a)))) (q (q (q (w 0x145452c84c113fd 0xc3e0aa84c91576 0xf2c1e382ff0601 0xd7c22b860508e6) (w 0xc060ca80070a06 0x1234025803f03dd 0x57c66c43158722 0x11940928aa306fe)) (q (w 0xc6600384570c0a 0x3040628141056d 0x90c21a81ff03f6 0x7bc3a081d712f6) (w 0xc5418c805300ce 0x6545b8885b0602 0x1324471830f0efe 0x46c22b86050eee))) (q (q (w 0x1dcc3c08155000e 0x1df4176809703ba 0x774247846a8183 0x21c20a0c00708ae) (w 0x124c4128085810a 0x7be285887083af 0x1d54003845703ad 0x6fc6c641d78282)) (q (w 0x11b20ffc3dd124e 0xcf42fc82d508c6 0xdac20388d3142a 0xc4c44042ed8c0a) (w 0x2512180c27b04e2 0xc3e1cc8c850086 0x123417f803f1289 0x2541f442ff861e))))) (q (q (q (q (w 0x251412682871856 0x12340258045007e 0x1c22b86050722 0x11632982e4807f) (w 0x12e07888230ee5 0x12341b5811f0751 0x1c22b860501e2 0x75c41180958846)) (q (w 0x1ddc3c187730efa 0x26ec04389f285cb 0x18b4172848f0ca6 0x7fa043c141000e) (w 0x282c3a08a1d0106 0x3c43be8423168e 0x18141a68301090a 0x1a7c18b81d70236))) (q (q (w 0x35320ffc141010e 0x1d0414380830132 0x123400780f1168e 0x115c30282ed0b02) (w 0x1a7c18b81d7000e 0x20e0ff80870282 0x7fe302828f05a9 0x1ddc3c180830ef9)) (q (w 0x1a7c0ff81110736 0x46c0038087062e 0x1dfa041c14103ae 0xbbc0bb81951556) (w 0x21e15388490576 0xc0418782ff1a71 0x7fe00384570c0a 0x1b7c20383071445)))) (q (q (q (w 0x4540c9848d057e 0x21c0ff803f001e 0x75c08d84570c0a 0x1c0a08083008a) (w 0x50404180450efa 0x20c0e28783000e 0x31a01fc7770282 0x1c40784911066)) (q (w 0x554081403f807e 0x121a022c7750d1a 0x115c30284930096 0x32fc3d44083800e) (w 0xe0a063c0830eaa 0x40e4f5889b0b4e 0x1160228cbf0f8d 0x31c0228cbf0f75))) (q (q (w 0xfc0038a310eaa 0x1e5a022c77d0106 0xfc0038493010a 0x2e9c5384045808a) (w 0x2b9405783a8810b 0x1ae41fa8d110d8e 0x32c42e48c391186 0x2be21185791532)) (q (w 0xe3c063c34f0919 0x45600384570c0a 0x1ddc01f85390205 0x1e0c01f80071462) (w 0x1df402287730eaa 0x1140258362808b 0x1c1208045800e 0x348c1ca88548097)))))))) (q (q (q (q (q (q (q (w 0x71c3028a45091a 0x71620683a68283 0x1df43ba8cbf0095 0x7ac0128a708097) (w 0x16dc450827b031e 0x21b40a08d8d0bfa 0x71c22b804b062e 0x960038045007e)) (q (w 0x12e17c8ad90efd 0xfe43ba81970f06 0x942478363148a 0x96003803f008a) (w 0x1d5424987a30f2d 0x1c01f86050b5a 0x9414280250cb6 0x18b40cc8ae4808b))) (q (q (w 0x1df43bb8783000e 0x28c40a0c11b008e 0x1dd40038045007e 0x7241ca8bde808b) (w 0x28fc0c682b90e26 0x1c22b88350612 0x1160228025007e 0x1120ccccc709c5)) (q (w 0xfc01280b5162a 0x3043ba4025800e 0x20cc4218a34807f 0x11624884830922) (w 0x1c22b8605007e 0x1d0450588ee807f 0xa246b887551882 0x52a05ac36b0ca2)))) (q (q (q (w 0x2d406340a18142 0x1c22b87730eee 0x11401286051506 0x115c302803f0efa) (w 0x3c416340b5800e 0x115c3028493090e 0x1dd2060c295000e 0x3043aa814b997e)) (q (w 0x1df401283f70ee6 0x2cc3ae40b5816a 0x75e4ed88e48393 0x7fe22b86050089) (w 0xfc541818d1069 0xfe05a80250c0a 0x97415b85f90c95 0x171212ec18d187a))) (q (q (w 0xe541028b7101b6 0x3c452d848d0456 0x764195852b13d6 0x942e084570c0a) (w 0x184033825d000e 0x1ddc02388e30632 0xfdc3b980970eea 0x2d401f8a3116ea)) (q (w 0x1d6a01fc007004a 0x70c22140618392 0x2d642f8519126e 0xfc00388fd13a5) (w 0x7e45248cb081b7 0xc5c18583328393 0x1dd414486511506 0xfc012860501b6))))) (q (q (q (q (w 0x7660a5877c81b7 0xbac15d81931489 0xfc06d89ad0546 0xce201fc0250c0a) (w 0x26f431f40db8aca 0xfc5be848f01b6 0x960038457004a 0x1d6c211896f1ab1)) (q (w 0xfe22b87b70f56 0x1d7c19a81b10539 0x1dda06dc76b0ed2 0x2560128bd1012a) (w 0x31e467836b018d 0x115c30280950fa6 0x2f0204ac025000e 0x276c5048abf0e4a))) (q (q (w 0x2f4403581e501e6 0x2543fc87d50362 0xa541f180db01c6 0x18140038473007e) (w 0x114041877d004a 0xfe00384570c0a 0x236c06084bb0f65 0xfc01284930f2e)) (q (w 0x31c3aa4095800e 0x9400384570c0a 0x28c404a87730eee 0x1df43c1803f000e) (w 0x108c4fb8d58807f 0x322c63e877e812b 0xdac2468a450f02 0x18143bb8457119e)))) (q (q (q (w 0x23d401d8bbe8183 0x37463e877f02fe 0xdac2468a4501c6 0x115c302806b119e) (w 0x3043bb85390582 0x94003803f04aa 0x115c30280450f06 0x2ca01fc77d000e)) (q (w 0x29c2060c00708ca 0xf2c2c685d907b2 0x1da42d58115173a 0x194454185550506) (w 0x20c3ad80c10eba 0xfc0128605000e 0x1bdc01b84f28107 0x130406e84131182))) (q (q (w 0x38c6ac815f0992 0x119430281551426 0x1dd4012800708ae 0x1eac1c987ba8183) (w 0x1dca063c0250182 0xda06dc02505a2 0x1dfc41189eb01c6 0x36c53683d50ee6)) (q (w 0x20c0638777004a 0x115c3028045007e 0x3043aa4083800e 0x1ddc003808311fa) (w 0x4fc18580a08183 0x16c41e5834d0402 0x2e2453686490c36 0x3043288a83062e)))))) (q (q (q (q (q (w 0x114041803f0c0a 0x1df400384570c0a 0x1160828318807f 0x20e012806b02aa) (w 0xdac19e88d30f05 0x18140038d511366 0x1eda050c7770eaa 0x20c3ba4095812a)) (q (w 0x115c30280950107 0x1eea04ac025000e 0x28404a87d517b2 0xa1404ac025007e) (w 0x11cc29d40a1807e 0x7414840c1804a 0x23441b5848d01e2 0x181421188cf13aa))) (q (q (w 0x94035800708ae 0x940358044818f 0x3040638782808b 0x1ddc01f80950142) (w 0x28634186e8812b 0x57c00083ed01de 0x356450983190196 0x18143d489e30183)) (q (w 0x46c003845708ca 0x11cc01a851b00d6 0x1d02041c083004a 0x1dcc02281530136) (w 0xc1c0cd858b0f3e 0x25c01a80831506 0xfc012860508e6 0x904022c777012a)))) (q (q (q (w 0x302041c00703fe 0x115c23286050056 0xd428d806b000e 0x28c3ba802508e6) (w 0x942398083006a 0x1c0ff80450546 0x1c0ff8777007e 0x2c5400340258efa)) (q (w 0x19fc1664025804a 0xd8443a403f821e 0x133c54e83a10262 0x124c01284ef09e2) (w 0x94275877d000e 0x1c23280610eea 0x11601284eb03b2 0x124c66a836110e5))) (q (q (w 0x13bc00384930012 0x1143aa802509e2 0x8ac6588abe8013 0x3242bc8d3d015e) (w 0x2acc40e877f124e 0xa54191862d010a 0x2743c1868d029e 0x2b540228c050e82)) (q (w 0x2426780070ee6 0x9427884ef0796 0x18601284eb0efa 0xf406189c50155) (w 0x94275877c8107 0x282c04e8082812b 0x1d0421f86510512 0x18404a800915aa))))) (q (q (q (q (w 0x13bc1e584cf008a 0x250a004c02509e2 0x43c0e388af1afa 0x115c3aa81dd0926) (w 0x11601284eb000e 0x207449381bf1af9 0x1d52030c09d04d2 0x1c0228317007e)) (q (w 0x1dd201fc009073e 0x9401f839f05ce 0x20744838d7c808b 0xa1c04e81670186) (w 0x2b5427f87530822 0x13bc1e584cf15ca 0x1d02041c02509e2 0x20c0a7815300c2))) (q (q (w 0x13bc1e58045062e 0xfc004802509e2 0xfe01284eb0efa 0x13ac3be814b012d) (w 0xc441994045804a 0x11418b82890ca2 0x1dd2004c009007e 0xe7c27587550282)) (q (w 0xfe003802516ea 0x27fa022c5651589 0xf7c02287811576 0x1044209828b14e2) (w 0x11c27f8c190982 0x13ac26787750efe 0x14dc5ba839f079a 0x13bc1e58009007e)))) (q (q (q (w 0x1df4003802509e2 0x1d0201fc02509d6 0x53c0a98087169e 0x133c04b878315ca) (w 0x9427884ef0796 0x1a1446c40458012 0x104453884a907be 0x194448c814f09fe)) (q (w 0xf2c26780450512 0x1c01284f109de 0x13ac3be8009007e 0x189c0de4009804a) (w 0x1304042877f1392 0x1c04b8783119e 0x13c427783cb079a 0xd201fc009004a))) (q (q (w 0xfc04b8045810a 0x13c4277800708e6 0x1dfa01fc009004a 0x38c06e8085006e) (w 0x13bc27880071426 0xde0048097004a 0x27401e8d830121 0x27dc3a0843f051a)) (q (w 0xf608d83cb029e 0x2b5401e80370089 0x1c239803f012e 0x9427784f1099e) (w 0x13ac3be8009073e 0x8a43bb4009804a 0x13c427783cb000e 0x742004c009004a))))))) (q (q (q (q (q (w 0x112a012c24b011e 0x13643bc80138026 0x2457284230f0a 0x243c240378f06) (w 0xea41b58580807b 0x156a01fc0530a16 0x219c2fe848d0816 0x182408781c71056)) (q (w 0xdc3bb4045871e 0x4e26c8012806f 0x1dcc030c10f0259 0x22c3a040838742) (w 0x109423980e90106 0x4e01e87550026 0x13fc21284130771 0x4e01b85c10026))) (q (q (w 0xde53987930ee1 0x1de2041c0cb0cc5 0x4e3bb81750026 0x182043cc390c6d) (w 0x133c27d8773007e 0xfe01e8805029e 0x4c01f847301d1 0x1de407387770eaa)) (q (w 0x1b9c1a98d788027 0x270c393817d1492 0x32c417a8bc11936 0x132430881f9052e) (w 0x1474298403f8982 0xdbc1ba8a6a80c3 0x3c5c9880a812b 0x153c6be8553071e)))) (q (q (q (w 0x183428c81c70aae 0x195408c40978a3a 0x3440e40a3892e 0x8cc60882368157) (w 0xbd417e86bc815f 0x30e28581328183 0x31e0d6822d03c9 0x3260f688e703e9)) (q (w 0x43206dc89f0cd1 0x3a643682ab0112 0x154a030c51900c1 0x3be28c81c70a3a) (w 0x3ce3088d370c55 0x154c2fd83af183d 0x181c2d581c71a1a 0x166444a41158496))) (q (q (w 0x4662e785cd165e 0xb3a09fcc8f0521 0x41c28541418ca6 0x21ec5ac844e820f) (w 0x12740b283c90016 0x9ec2c8400b9a82 0x2cba0a5c1f50a62 0x2a5404a8a170dc6)) (q (w 0x21ac211887d09a6 0x59e27c80d082bf 0x1e820d6c3ff0e81 0x74626484f917c2) (w 0x7663eb80790fed 0x1a220eec2350a8d 0x32920fcc39d0b62 0x135456141ff89ee))))) (q (q (q (q (w 0x40c3c1422989a2 0x33040eb422d8efa 0x30e405741d78d7a 0x30ec37940af852a) (w 0x15e436084c90982 0x1d52119c61105ea 0x276c349422d845a 0xb7c26988230272)) (q (w 0x224c00d861914c6 0x2a4a11bc29501ba 0x57c3c142418cee 0x4c3bd415f88ca) (w 0x57e1cf867302be 0x95661c8a091855 0x26320afc15f0f09 0x6c06e8abf0426))) (q (q (w 0x1af2109c2951126 0x152414a897d19e2 0x294212ec5970542 0xa84109825d0416) (w 0x1fbc3f8859712fa 0x57e116829502be 0xa8435e8083058d 0x165c12a8cbd0a92)) (q (w 0x1d943b684230d1a 0xa54116815f0ed6 0x374206841a8107 0x1b044328b1d0de6) (w 0x9ac2e7415f8d7a 0xe044f08523168e 0x198437586c70846 0x37415a801b13f2)))) (w 0x17ac25784548427 0x6260c486a30a2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,127008962437172),(3,2089172),(4,2089175),(5,8301994213701663793297),(8,628947897750361596845895303334),(9,7933054824773782511656),(10,279805582297411218033504231448),(12,1157565304919687264),(16,277327888461077072125037453337),(17,7932924201697455186054),(18,72845750584600684364242984),(21,100609676443681),(22,17114726612),(24,47832446869511),(25,250090185171618751255503347753),(26,8412152194057900466201),(27,21103969164385073115175331396954947616),(30,1761406),(31,314470623480482492245755732009),(32,70124560519167615516966952),(34,8523364149785433153576),(35,123155503390753),(36,42374010715946587046437488984683856004),(37,8412688192236639756341),(39,6913040461),(40,69825834000437),(42,508954591547760647),(43,391835709717291015),(45,900789752046477365),(47,454889953395154949),(48,1062976521021718568),(54,255041945181172799619350069264),(55,653661659850430338636724617220),(57,1085491218207924384),(59,79723788034088),(60,132506520821961),(61,84121834545192),(62,1153045212618539048),(63,110510113611816),(65,628946083770975989700342751272),(66,1031444175865422030),(67,572008833413980207),(68,110510717607976),(69,84122371432488),(71,110511187370024),(72,34564106562010543295006309156171841577),(73,311995045596486653606399123481),(74,31133160611323677587709977),(75,76775645023141755612487720),(79,13758627973),(80,2662677),(81,1085491219684401305),(83,3542166721504538624070),(84,9408708775686329204896),(85,119857505992839),(87,4685981945464275509295),(89,378338106518446104),(90,631423777865821340842898915368),(91,42336097173512),(92,1148520721599004838),(93,572009935073345596),(95,103365704155281),(96,217707396374574),(97,972861642219077672),(99,572013780679335944),(100,70126183859674299409661992),(104,34155733464305881229557785),(105,4169319985165457760281),(106,14905478150204336472081),(107,15436079217),(108,123709488177236),(109,122407539449927765715992580),(111,30225174866423560580309015),(112,62127776178221),(114,12953264180),(116,631419243914247312285203079208),(117,67073766473773),(119,9076870067985376010280),(121,4685905389770114711612),(123,77077212224096680593768593),(128,69826572197948),(129,279805280065893258483735003161),(130,247720521641435143),(131,824242854582886440),(134,571997214338024133840117080104),(137,968374534258720808),(138,77077913371524763292721192),(140,2292167328064661900905964781486128),(144,77077544427636639535652904),(147,7859002109165579575348),(149,569517405213601089508321861672),(154,7969961814378463568008),(157,65287897906426772071981094),(159,14647106637932488105988),(160,9408852904619508506784),(161,74357498019799896817729576),(162,14362337377),(164,34155733464312479104696345),(165,4868352778273971338294168334172200),(173,237704134838071717271615766544),(174,9408947495056700874935),(175,2576145823431785251310865729552409),(179,34155733500353370751574041),(186,14227513369),(194,55531914305581),(196,166074744742818139288717544263689183576068),(197,1753300),(198,95118829191208),(199,95118829854760),(200,70126146939162904421793832),(201,90718635196456),(202,125905154768936),(203,1040457422299242536),(204,59544245623418510056718409),(205,125905692565556),(206,8449626707038510841989),(207,125905155432500),(208,4685936918815997894663),(209,1026915284114505769),(210,8523364146486898270248),(214,1153061707440652304),(218,1008912430208385040),(219,132506520821832),(220,17531416839961858464342022),(222,302091525466684568991571550249),(223,100617059360808),(224,96218475716648),(225,127005338427432),(226,14647043595785652609042),(227,127005875298344),(228,33853612703391211319681077),(229,15100813328),(231,4990069519723467428909853051076740),(232,255044967864719776856884322308),(233,819750800901324841),(234,11006353460),(235,16948833462204113462208488191410880516),(236,9372031474061093404744),(238,499956190064197679),(239,122407428963142300114427974),(244,62126769430560),(245,792724804889280552),(246,1044931881714614312),(247,972883632652959784),(248,8892235973167118614568),(249,1044931881714384936),(250,1044931881580167208),(251,9408879915220948164648),(252,633902378027490735708811419831),(253,77077913330979720786182196),(254,220455974060076),(255,247617327813474943094296748102),(257,77077544360071099111907368),(262,572010483352510489),(263,55529901105197),(264,1148550411231813792),(265,5675125299562106450692815805896217224615531963890386356871174),(266,35737685041184),(267,215426956307248636475016888324),(268,18777292767210844236467410588609576984),(269,571990141984759834),(273,1787976884512931844),(274,14610330266468010762272),(275,959377234501771400),(276,2555860939762476932879918140325961),(279,572010483352526873),(280,631419546256495281921452195974),(281,314470925859569888690409160748),(283,38386973711363192876605465),(284,77078282337941882249027756),(285,123708548259880),(286,14430150680),(287,95118494408756),(288,14942434710190102749254),(290,824220858578239529),(292,572018732172845116),(293,132506789158952),(299,391853303446970375),(301,1783457341564592145),(303,15089729411561979904017),(304,34155475169369098644045873),(307,594281041702271853163058503697),(308,869299194304798760),(311,69826572197941),(312,106114751782952),(313,1085494515534463016),(314,7121298999746925633681),(315,8892344059559652221088),(316,132503634845841),(317,106114751766568),(318,97318390079528),(319,132503030833192),(322,12952436760),(324,132504104607784),(335,1819516376227160096),(337,12282388532),(338,12550823988),(339,12013690932),(342,1085494519158989007),(343,7268881950738757058613),(347,103366039732276),(348,12617924660),(349,11946721332),(350,103365100068916),(351,12617809972),(364,14647106653876144766980),(365,77077913367004664346181656),(366,33539064520726),(368,131957301747901),(369,123149664821273),(372,20937612818534210665140840690178269188),(373,1107991073731559476),(379,62126769479725),(386,9076816018191838306356),(388,12953559092),(390,140750441865361),(393,140200686117036),(397,9408924972107942797352),(400,391859350760849433),(407,9445881510652964077758),(411,77077913200374231879483552),(415,14430150752),(417,38084963779533401053650969),(419,1148524020670799912),(421,572024226576769071),(423,10133889077),(424,14647093138680357363716),(427,508963389251969103),(429,571993588077164205907767263272),(430,5608319145300522631185),(443,69825901289551),(444,463918594066161671),(448,98531217821736868141146180),(450,70126220906302428560302216),(453,1040449723704950919),(454,8781695141206379520040),(457,35737819324457),(459,123709353959571),(464,10805780496),(466,1819513626642726956),(470,38387490413867435091746860),(474,69827176046639),(475,574473397201542205999301558324),(477,631419546256441231028872732712),(478,72845750562080487002808360),(479,15101239449),(481,224306412503116),(482,8187813933),(490,77077913371533558714646569),(493,8855482116403384426692),(496,8301994206005082398760),(497,30240126902313),(498,9408920468511134326967),(501,97927160843884165281136689),(502,97926681115942210632744964),(503,47834259382294),(505,572024230469533743),(509,572019280922140745),(512,3209994707843976339481),(513,7637744768020833730696),(518,1787969185918369801),(523,9408911450314413629510),(524,490947890223923237),(527,15052948532648913477649),(534,9445881521099196784812),(539,123709689569481),(542,11945910333),(547,72543814219026820207018117),(548,1071984270166769830),(550,255044061059634071797563301913),(557,21460573363691889757585447),(558,34155954870291106070339609),(559,40878588658345834333469803795362250777),(560,120408805392531),(564,9408924972111030395086),(570,1148541614736023735),(574,2555863417153749595076360365522985),(576,463926289104052231),(581,972888032712851609),(593,9076883578784258318534),(594,1013427024415604872),(600,1013427027100229785),(601,14757823148216879308818),(602,67076987822125),(604,122610244649100),(605,972894624278814761),(606,1080952431523405889),(607,216057591832582),(610,463926291520200745),(621,232759931426677612220204359705),(623,572009935274688588),(624,866596112205286806849086701590),(625,4649007398023202455628),(626,10268180532),(627,9445881507354026573984),(640,9408924972660920164535),(641,132506789388328),(642,436896997912944662),(645,84122438541352),(648,224854490456110),(654,128108608659496),(655,59380406452284),(658,594283158466672309414565298359),(666,1062975420436611236),(670,311994743623349229471658328089),(678,1031386441974095889),(679,8560329705974398378119),(682,56628540252201),(688,128108474212392),(690,132506789404712),(691,128108608430120),(692,47284704698421),(694,571986292754423816),(695,8560320698773867495464),(697,8523669551),(698,8892375584755567099944),(701,34155881069802362142638084),(705,69827176489007),(708,633902378396466153429483135184),(711,1148550411634614491),(713,118757523980311),(717,846774597219033140),(721,7084238830028674629696),(723,3691421703),(727,9076883578784056729640),(733,141303418986622),(735,302088200883787143912926838834),(737,16107167847),(739,8892375573758436868136),(744,636374026570292702559656329352),(749,77077913371533560258298049),(755,932347388990988431),(758,69822679785517),(759,463918595274096659),(784,1148550409083887656),(785,118478530806414892184436742),(786,2988701341749629755430),(791,21103786592985056144139077716493352964),(797,609138438975003871652071530521),(800,463918595274367017),(802,8523472967),(805,77078245412924138787963070),(806,8892362092100639424552),(812,8523219990610918957096),(814,213856219611140),(815,4827785482278566801817606686490711),(817,218254266122244),(818,1080989268317151304),(819,213858904293420),(820,222652312633348),(821,1148518514588811287),(825,463918595274367001),(826,3350793),(827,5167980614),(829,378315564046663684),(830,3252501),(831,1040435979809374248),(832,1031448024424554697),(835,3252503),(837,3320765255823988736044),(838,62128917127173),(839,1144049557564473396),(840,3219739),(843,8523210791),(848,69827176570927),(850,499956188252135446),(851,77077913376038250873282585),(852,2843685336058022055627456749924779373289062534),(854,123709756711065),(858,3210111801432408637444),(859,1085493414545752104),(860,216057927548972),(861,14646976032994075500562),(862,217707194990636),(863,222855504012178968679329153063),(864,222105241501740),(865,224854020571180),(866,1040449725718405270),(868,29319956398883712532529156),(869,508963389318815791),(870,167681563672652),(872,216060075294796),(873,27204004159657838140555282),(874,2361457992901419450412),(875,12685000756),(876,131407545245776),(877,9445818439365110792232),(878,1040435979809554582),(880,3219781),(881,3252549),(882,77078097884011393944436902),(883,3318085),(886,3252551),(887,3318087),(889,222657145061452),(890,486444289455726633),(891,217709342736460),(892,218259904036963),(893,224307217989731),(894,216060880781411),(895,2662693),(896,243207575561093124),(898,62129655373872),(899,3187055),(900,432395047888601164),(902,122408425141369324249194521),(903,378322711275036678),(906,391858250309730311),(907,328798508603850769),(908,3285359),(909,454900949786730537),(910,1148541615004664012),(913,574472188349523076264823423111),(917,72543814182997471216967728),(919,20937612838337926415639070233078210578),(920,9076662876009137332276),(923,38387527302859678928003094),(924,1148518522240204950),(925,508962288129548305),(926,32946549349750620708782124),(935,35737148137504),(940,30240126918697),(944,1837530776884404256),(947,463924642386616327),(951,277324865334817247065232637977),(963,131957301674144),(964,9408924968812025651401),(968,9445818456959042035872),(970,27203930345656096844718084),(972,7933005275835657166888),(973,4169450601101000327247),(974,959382176934961188),(976,31133160660864922755940356),(978,33854018585813373099032620),(979,508966136890007593),(990,33551454891329966674599942),(997,55530505183240),(1004,436896997912944648),(1005,977365238222061640),(1006,47833453879318),(1023,463922444504809545),(1024,11007057972),(1025,11946795060),(1026,1040478),(1028,314473646348514927917832454188),(1033,463922444504735766),(1034,30239925592105),(1035,7969952762092855926825),(1039,69826370789398),(1040,51682885394454),(1041,3691421718),(1043,508967237810921513),(1044,132506252427473),(1045,968374537145335961),(1046,8006751703236677795904),(1047,3800358077694784905233),(1048,436896997912944672),(1050,12953354292),(1051,2069021205924277774537687931355140),(1052,1040494),(1053,10805780544),(1054,16577429556),(1056,436889300727111688),(1057,118761551667401),(1058,5838921747),(1059,495452589698260999),(1060,12617670708),(1061,436889300593090577),(1062,14497276117),(1064,250093509938992619872183500836),(1065,38387564173826531353116716),(1067,140200551833772),(1070,56631627382820),(1071,1148550411634647206),(1072,10805780576),(1074,8523620443),(1076,3579060193706555678737),(1078,9408879915220948369448),(1079,15033426007),(1083,29319919505393918195007513),(1085,100615582834820),(1087,807160482324201356930176049158),(1090,8892267487368991350926),(1091,1148524020133732499),(1092,3099300731502251409431),(1094,8892235973168259457064),(1096,70126147164364874680680500),(1097,32989040255012),(1100,119311441272929),(1101,3691421734),(1102,747672308222853157),(1103,463893304023654407),(1104,77077544414123640489361580),(1105,454892702644117542),(1106,1085498917339742412),(1107,15053007084392475664460),(1108,1153054008711504032),(1111,972861642218971176),(1112,9445881507352281227316),(1113,9408924972660719100111),(1115,9408708772935536533544),(1116,4685909891719534927897),(1117,67077793128493),(1119,8560329707621518287023),(1121,38085258954455229361668140),(1123,14647106647829904506884),(1124,100061396803607),(1127,4169401049959085973529),(1128,62127776047145),(1129,508960089106333764),(1131,216060074876946),(1136,103363018915880),(1137,328793011515498503),(1140,8560320698775009263749),(1142,454892702174330888),(1144,47832447107097),(1145,125908376821832),(1146,3726571094801937383449),(1148,69825431519317),(1149,77380661380305078804144288),(1151,67077793030189),(1152,436884902009708561),(1153,14497259589),(1156,328789163828887577),(1157,69823399006939383589814312),(1158,495452589698629654),(1159,9445881489759759761553),(1161,106115691372716),(1162,1148518521837371432),(1163,77077544414117043620905126),(1167,1040455223679312073),(1168,972895730301067411),(1169,1085497268072390820),(1171,12953559214),(1172,56631627227183),(1173,1153045212618424494),(1174,633902378027459203914215727257),(1175,88255274414892394825711620),(1176,21103786568223535939442643953273323524),(1177,3099287214106366590982),(1178,463922444504735782),(1179,1085494519158644788),(1184,125906362728488),(1187,69825834000444),(1188,117659958190103),(1189,67077793423420),(1190,9076870067985173766183),(1192,62129185521700),(1193,8523368657784918974599),(1194,9408884439714383716527),(1195,1148544910854865071),(1196,463926292795432998),(1198,8892371075659052679208),(1199,508962286787223593),(1201,9408911456361258533036),(1202,463918595878494230),(1203,9076843046387410083975),(1204,1826943),(1205,15235055668),(1206,29140413947945),(1209,224853684854790),(1212,508966136420106257),(1214,572013781216280623),(1215,77077913371533559049035784),(1216,4132561619849797025836),(1218,12617965620),(1219,1013427027905683609),(1220,549493036447866899),(1221,117659959222405),(1224,1080943079768596521),(1225,123709353959557),(1226,139652204838999),(1227,11946803252),(1230,1040457421293019176),(1231,1148550411634352305),(1232,8855473062466562695209),(1234,8855337954475728314409),(1237,123709353992393),(1243,62126769250321),(1244,824242854582960260),(1246,1148550411231887567),(1247,117112149426308),(1248,508929300297359377),(1249,454896551270432809),(1251,7858736361599366930502),(1252,508962287257034793),(1253,125906363392052),(1254,39587049259014),(1255,7047444454062500708488),(1256,123708011634800),(1258,508960089106317320),(1259,31131979875570177766735876),(1260,106115355779217),(1262,224307956162641),(1266,30239925477401),(1268,106114483224716),(1269,3691192339),(1271,70126220933327874010046517),(1272,9445881521099398504638),(1273,106115690905654),(1274,463918595274366998),(1278,224854490333216),(1280,9445881510652964102334),(1281,906210194089666827543739220009),(1282,132506252222647),(1283,391843407506776071),(1285,12953329680),(1286,105560699969577),(1288,12953509940),(1289,328785314934104086),(1292,62129185767492),(1293,69826572492860),(1294,72543814187520866819375264),(1295,1736801),(1296,14905216937577322717223),(1299,33852284393686771224117264),(1300,53330676416537),(1301,59380406231045),(1302,125357748953229),(1303,8412674679794329682080),(1305,14430150857),(1306,981902929958609095),(1309,378330957209452548),(1310,6778396717),(1312,4685972950912223100972),(1313,56629546901545),(1315,572024229798141991),(1316,33853944789827131569438764),(1317,292764215503224854),(1318,314470926228392185669124931588),(1319,688378080897443154994013593618),(1321,56631425687559),(1322,59380540940324),(1323,123616428434603792144596998),(1324,463924644199129120),(1328,6778626084),(1329,8523595835),(1330,33854018585804027250196524),(1331,77078097884011393944461478),(1332,2069028632356399463574783756935207),(1333,3320765255823653019654),(1334,9408924972110560370878),(1336,14430150852),(1337,4362559520),(1338,360328107062009881),(1341,572024229395554336),(1346,454903699236659205),(1347,314470925711986937148620578848),(1348,3800358072196287201305),(1350,70126220946838673564442760),(1351,609133602681357536392912240786),(1352,109414628007944),(1355,8560329690577946796126),(1356,62129185620016),(1357,631424986976031819071848169606),(1359,69824290562056),(1361,4990022472863264430258459691393032),(1364,972878135564640401),(1365,62129185456164),(1366,10133889062),(1372,53332421566486),(1373,463926291318824992),(1374,55531914502217),(1375,2089231806845254059076751080964100),(1376,56630687965263),(1377,2555860939762476901350322098241609),(1380,124807321936022),(1386,436900845800595473),(1387,14698610901),(1388,972894625084514364),(1389,508962287794004021),(1392,4990042282926429514364092131991689),(1394,508960090515644448),(1396,508966138030718993),(1401,463918595744276548),(1404,571986635831251618216702820497),(1406,8560329672983143260247),(1407,116004785676310),(1409,30226466282644251840389124),(1410,572019281391935567),(1411,1842020078028251140),(1412,232759931426677612220204130308),(1413,1153027620096917649),(1418,15101255893),(1419,508946894630887441),(1421,1736791),(1425,35737282355232),(1426,12282265652),(1430,118761551634565),(1432,1040457422299799716),(1434,9445881521099398504670),(1437,572024230469304367),(1438,1044961021926613044),(1439,574468863618817452035002777672),(1441,53330676359185),(1442,77380144857964064479494320),(1443,436889297707253777),(1444,8523620439),(1445,8560329651539981819929),(1450,8523751527),(1451,125909182619849),(1452,14497259667),(1454,62127776047141),(1456,131957301805245),(1457,62127574949896),(1461,8892253978219376681096),(1464,12550701108),(1465,125908377215129),(1466,14430150809),(1468,1148550411231912081),(1469,572019281995685910),(1470,123709488275657),(1471,91816133935174),(1473,38387564173822132165812249),(1474,463918594066292761),(1475,30829748465705265861550086),(1478,4362510368),(1482,1040435979809603750),(1483,1967626491485306554723745220673542),(1484,67625804152854),(1485,69824827506767),(1487,328798509677707281),(1488,34155954870293305093595161),(1491,1031444175731146949),(1492,51682885427222),(1493,51682885427225),(1494,302086084451810955135031590918),(1495,959377232287178888),(1498,490921499461754888),(1504,1639371840973873193),(1505,125908511531209),(1506,88512363937800),(1509,11006279731),(1510,2398315446753523138568),(1513,47833453633555),(1514,463918595274121235),(1516,508960088569225241),(1517,495452590436966473),(1518,495452590638293065),(1520,51682885181459),(1521,1085491219550249153),(1523,100061397032985),(1526,117112082866375),(1527,69825095983126),(1528,25389656068923175989297158),(1530,47832447107091),(1531,13503584176538181550119),(1532,3468379745206075965444),(1534,1040437629076996246),(1540,14497259699),(1541,454896551404675113),(1547,572019281995980887),(1549,38386900045993434027507756),(1550,123709689569425),(1551,15235457220),(1558,436896997912944708),(1559,9445818439365111021713),(1560,56628540252207),(1563,463922444504735795),(1565,572024230469533775),(1568,436889300727177233),(1570,117111478493317),(1571,47832447229977),(1572,963883583378350217),(1574,454892702644117512),(1575,30830929165428868883472390),(1576,3800484190580187258921),(1578,463901001410486280),(1579,454917443333464069),(1582,463922444773285961),(1584,38386900045993434497392686),(1587,495452590168531017),(1588,3800421132487614603289),(1590,47833453879321),(1591,508963389520404559),(1592,968378385771577497),(1594,31131795439656287464644612),(1595,62126769381408),(1599,56628540153878),(1600,328789163828871193),(1603,117112150016204),(1604,972878135094739076),(1605,508963389520125993),(1606,8523710524),(1607,1787976884513071108),(1611,255033179546553315131432206361),(1613,3959857188),(1614,277317913642401565425711497232),(1615,572024229798355023),(1617,97926681115946059326627910),(1619,360328106927792153),(1621,62126769537065),(1624,7248240693),(1629,7583834157),(1631,53330676457497),(1632,30829748429675369062522886),(1633,7584202829),(1634,59380405968901),(1636,8485894127209840713753),(1638,3800421132488487018521),(1639,1463717709329129476),(1640,56630687752199),(1648,567506335982796876),(1650,37936372719621),(1651,1148541615004565708),(1652,29017540436006924584230928),(1653,123616465476733266517180420),(1657,351293966282440708),(1659,12953329760),(1661,79169199546393),(1662,7248289851),(1667,3221561349),(1669,123705863905296),(1670,9408924972109151125670),(1673,3726571094802340061209),(1675,17593863946245),(1676,110511187370000),(1677,1148550411634647238),(1679,1148550411634647175),(1680,224306882265164),(1683,117661972742198),(1685,572013783632502857),(1686,212949263467218826628199448582),(1689,6107619398),(1693,34155696606866874814832713),(1694,62129185398829),(1696,123709353918617),(1706,62126769479721),(1709,4990005140187314409279372042436633),(1710,9445818456958974992544),(1715,8302034749398523125920),(1718,125908578640077),(1721,77077913371533560258347208),(1726,118209782268051),(1727,125908377215123),(1730,1013431976446263441),(1732,1144046262788145343),(1734,9408911456361728368806),(1735,8523571287),(1736,8560329705973458854023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac13584af0d99 0xd0429185210b9e 0x27541d48039168e 0x3740c4821300b2) (w 0xa5c07382b50036 0x6e211815f0c32 0xe62ce84d90c61 0x135c26084c909b5)) (q (w 0x57c30c80390036 0x6c3088b3a8037 0x182c077401b8846 0x57e2f188fe8073) (w 0x108c00d8b5d056a 0x21945b1868a8037 0x167417a80c1081a 0x108c00d80e10b3e))) (q (q (w 0x20c3c1883901ba 0x1bbc1e983808037 0x2b9414f8a8709b2 0x20e0aa84231706) (w 0x38656a84cf1545 0x1e1400d80830f05 0x6c2e187848037 0x2b9200dc7550efa)) (q (w 0x2c0a041c4231ab6 0x275426081bd01c6 0x1914308806b16c6 0x1e1400d84c7119e) (w 0x6e3aa877d0f06 0x6265a384771881 0x1dea081c1030ee5 0xc2c48b41bd8012)))) (q (q (q (w 0x9a46c6854b0427 0x21b41dd85fd0552 0x1dd43a081c7062e 0x6f40a481890f02) (w 0x6c0048ae5099e 0x84a0a4c103073e 0xaac1348117009a 0x19fc0e385fd0552)) (q (w 0x1e043a0831710da 0x5240aa81530eea 0x1e0c00d80090206 0xb448189d4809b) (w 0x1ac00d8009094e 0x1b22026c04d073e 0x132402b887701ba 0x5f452b410381c6))) (q (q (w 0xea458483c306e6 0x13e427e84c90982 0x45e081806b0fb2 0x1172026c04d0f05) (w 0x1dec3c18ba109a2 0x1df4026801b0012 0xdb420a8a748037 0x6e00d8754809b)) (q (w 0x56402a84f917f1 0x52634682d90d3a 0x1a3410b80fd058d 0x15f43684189852a) (w 0x1a64383869b1406 0xf041b68ca28427 0x84e34d86e10426 0x24a41f58a3d0749))))) (q (q (q (q (w 0x1bcc08c8b030dc6 0x5e1d480170dee 0x2bc04386171a75 0x1b6429740878d42) (w 0x182c28c851d01de 0x46658a877a815f 0x1de2116c01b02ea 0xa544f24255962a)) (q (w 0x150c22d854484bb 0x6fe0df82d284d3 0x572048c0ab0121 0x16c3c240ab8c0e) (w 0xe9a0aec22d073e 0x2d8c58186f7118e 0x10541d4426b8006 0xc3e5870906da))) (q (q (w 0x134035826a8507 0x9ae256857a809b 0x1334141840d0e15 0x2b6c4a583410c26) (w 0x29a143c2f90006 0xc28a8c6f157a 0x333c1f640a786e2 0xa3e05587728517)) (q (w 0x109c58b833d015d 0x642057c7470f86 0x12422c88a104fa 0x25542da8c49001a) (w 0x1474077899d0462 0x71c3018519032e 0x126623828e801b 0x6463d489b70e89)))) (q (q (q (w 0x8c63a889b70f89 0x19a465880d512f1 0x2bc02a85791a7a 0x26dc3a040558e8e) (w 0x311c0c8823100aa 0xa1c3bf40558092 0x2f9c3c0800d0eea 0x38c06e804900aa)) (q (w 0x11cc00d84f5073e 0x36116815d005a 0x26842a68c4d0fe5 0x1d02016c06b0ea2) (w 0x341cf802d04ce 0x12b44a4847a805b 0xbbc4e4804d08a2 0x3740718473121e))) (q (q (w 0x242024c1730ca6 0x280402ac09d013e 0x11d418b8c1d065e 0xb40b987810092) (w 0x574006839f0ca6 0x1bea016c01b045a 0x12b423d85eb160e 0xac4026861308a2)) (q (w 0x38c0358c81189a 0x340168a0d01ba 0x19dc384400d845a 0x24342568599005b) (w 0x1261b880031026 0x29c026c11f0515 0xc27a804901c6 0x34116801b06e2)))))) (q (q (q (q (q (w 0x1e9441c400d8f06 0x1ca45e0401b900a 0x12612b840112e6 0xacc15881ab1759) (w 0xed426e8c8103ca 0x184406e806b100a 0xf5c38687268123 0x24400d8cb11782)) (q (w 0xb2048c06b0ada 0xb61b883771a56 0x235a006c00d0ea9 0x298c35780cd096e) (w 0x33040dd82f10436 0xb1417b85a7010e 0x2fbc2df4087852a 0x5f4317845301fa))) (q (q (w 0xa5464688930afa 0xacc10c409d8c22 0x27c4e4809c813f 0x1094070409d87f6) (w 0xf43bd409f82a6 0x1ebc00487b8814f 0x153c2fe838a815f 0xa242ba81ed0046)) (q (w 0x1dd4011c1c70aca 0x1fec00487e4819b 0x3860e38afc81ab 0x197a08fc5e9106d) (w 0x17d42fc88f5034e 0x169441c415d899e 0x1cb20b9c61114f6 0xd2c0b988e3097e)))) (q (q (q (w 0x17043be825d0c22 0x1b4c20c4173801a 0xbf42c28c8c8323 0x5ce0b987728357) (w 0x8343c080cd0ef5 0x33600681730efa 0x5fc6898c9b0035 0x7920b9c06b0ada)) (q (w 0x6ee30883b50d2e 0x15b400d84c7007d 0x248a01fc06b0376 0x326c65881770aee) (w 0x15b40b9801b0fd6 0xfc3f6806b0376 0x334006803f8b82 0x5ce67b8d5c819b))) (q (q (w 0x5d427a87750caa 0x1dec00680cd00a2 0x6ee5028774819b 0x1962106cbe70199) (w 0x3343be878109ae 0x2a4460f4219841a 0x862116c5530892 0x6ee006820d0376)) (q (w 0x6ec01f84f50121 0x14400685c1019a 0x1f2400487be807f 0x140401187e88123) (w 0x19c04f40238aca 0x27e01f80a680cf 0x3363f080090fe1 0x1e142b283bb17cd))))) (q (q (q (q (w 0x341cf87810eea 0xb8c04f8473007e 0x83601f87848377 0x17d45a2827f0859) (w 0x71c07785531166 0x193c2c78c470ee6 0x159410686030b56 0x27c00681bb0f02)) (q (w 0x12408b877c81df 0x3407785c1013e 0x1dfc0ae89f0822f 0x1dd42ed89f314da) (w 0x1e142d5864f0ee6 0xe7c02481170f02 0x11cc01f800d0b82 0x40a08bc09f01de))) (q (q (w 0x1dbc5e6410382aa 0x5fc08f89c282bb 0x1dfc1088d72823f 0x57408f814f0f0a) (w 0x3743c081030efa 0x45c17c804901c6 0x27c23980ef00d6 0x342e0839f007e)) (q (w 0x12617a8236807f 0xa544be8295192d 0x90204fc0490bda 0x1b04334880506ea) (w 0x13040c881c881df 0x40e14b8c9b1962 0x25437b8b030389 0x39c64f81ab0982)))) (q (q (q (w 0x184426480dd01c6 0x327c2b9810301de 0x132406e80e301ce 0x342e0803f0c22) (w 0x12dc26f40958efa 0x32c410d8a6307ae 0x38c06e8abf05ea 0x13d414a897d0bda)) (q (w 0x5cc50287ac81df 0x1dec32a80ef01ce 0xfc006809509ea 0xfb204ac0a70eea) (w 0x19a420683750902 0xfb2077c6bd0dce 0x1b9c334811786ea 0xb7c25b8138823f))) (q (q (w 0x1ae414b8a630c32 0xc9c13686c70d22 0x29cc07786c08273 0x54409c40ef8ae6) (w 0xbe4073857301de 0x11a077c0dd01c6 0x3bc10a877b04aa 0x170401f809501ce)) (q (w 0x2e5a04ac0a7001a 0x68463388130b42 0xb46958bd509ae 0x77439740ef8006) (w 0x24342f2845107ea 0x2f541b8881312ca 0x13425f86228273 0x38c623813901f2))))))) (q (q (q (q (q (q (w 0xc1b885c101de 0x25601f800d012a 0x47a077c4b30bd5 0x1ac4eb86c111ea) (w 0x3e606e80e301ce 0x1c9c32e86e7022d 0xbd44e18bc10e42 0x39c2e080f9052e)) (q (w 0x1ac06380dd01c6 0x178c52383ec81f3 0x82c4b982b50dd2 0x320444f81e314aa) (w 0x39c07c8179176a 0x34053806b01c6 0xb207cc095007e 0xf3c226800309ae))) (q (q (w 0xdc453a8ac1199a 0x38c174804c805b 0x2b041e7802d0272 0xdc4666800314ea) (w 0x170401f809501f2 0xb1a006c755001a 0xb614a8c9b1112 0x224c2d385690e1d)) (q (w 0x20e201fc2f91046 0xfd43ff4095875a 0x177c2f08cf317b6 0x224c07e80eb0306) (w 0x3e617e829519a2 0xdc4409867703fd 0x7fc61b40fd8006 0x3e45cc80ea822f)))) (q (q (q (w 0x228a075c371052a 0x3e630883b50d2e 0x10c450081f907a9 0x47e3278d730aba) (w 0xc6518d33114d 0x4e636186e906e2 0x6cc49a41518992 0x326c26481ff0e1e)) (q (w 0x77a0aec3710006 0x2f0452487271582 0xc65886771a66 0x93c193417386e2) (w 0x5cc33b813882f3 0xd2463a413986e2 0x4e426289591386 0x5ce21b8a8c8273))) (q (q (w 0x60e3fb80090fc5 0x6460cb8d7f001d 0x6863f380090ff9 0x27bc0d384cf152d) (w 0x36440c841b39136 0x6ee2b381918a32 0x716402886510a5 0x1242f685a703ad)) (q (w 0x12607186110696 0x1244362879906b5 0x1ddc3c0877b0ee6 0x39c0248779001a) (w 0x243eb40499692 0x12405341c98f9a 0x3a60dd80e883af 0x6ee3c287750ee6))))) (q (q (q (q (w 0x75c3c08c470eee 0x1f7a0eec00d0092 0xc0ee81df800e 0x1e0a024c04903ae) (w 0x32fc0244115822a 0x27e04f80a68093 0x14542c18a4104d1 0x28d20ebc6110f66)) (q (w 0x3c490811108c2 0x1dec2488b2d1086 0x40a0eec775111a 0x1ecc0d581d70992) (w 0x2d543c1807903ba 0x184464f809f01ba 0x119400680490eee 0x27e65f80a702ea))) (q (q (w 0x11fa081c4c91a41 0x47455c84f903a2 0x135456084fe83a3 0x17943b3812483af) (w 0x1e844b98ceb160e 0x38c26484c10206 0x38c0e881d701ba 0x1dea024c049013e)) (q (w 0x1ddc3be809f81b2 0x3660738049001a 0x1fc43d880e9000d 0x3a63f687cf0f82) (w 0x1eec3eb83e50f55 0x5043c241d78fa6 0x1dca0eec77519ee 0x1df40fcc77513a2)))) (q (q (q (w 0x133c1d98d6683ff 0x64432c810d08e2 0x33dc3c085670ee6 0x16c3bc87750936) (w 0x364073877d188e 0x6ec3c0405b8092 0x77c62380e903ae 0x36407385c100b6)) (q (w 0x7fa02dc00d0092 0x364024805b188e 0x330c4238a6a80b7 0x7fc1bb8c170b2e) (w 0x2ac3d540e9988e 0x1df40ee87bb0fae 0x311c2e0800303be 0x6436d40ab81d2))) (q (q (w 0x1f043f889f319ee 0x311c055878303f2 0x3406c805b01d2 0x5ac0a040198092) (w 0x126c5ab804a80b7 0x1df43bb800303be 0x2d5c3bf404b84de 0x1e0408a87848157)) (q (w 0x77c3bb8c470ee6 0x6402580510006 0x3ca06cc00d0092 0xc17c83771b1e) (w 0x1e244de8ce681d3 0x1e0c4d5849b0f0a 0xc0ef877701e7 0x12c06c80e90efa)))))) (q (q (q (q (q (w 0x6600680190092 0x64006809f0eed 0x2df43bd401981ce 0x12400c877c8097) (w 0x3402587768033 0x36c00d404982ea 0x3e40d58c9b0d82 0x1dfa025c7e302fe)) (q (w 0x12c04fc4910976 0x374071878300f2 0x27244af82328097 0x14d206cc61111fe) (w 0x326c65881770aee 0x3643f18359038a 0x36e30888ff0fc2 0x12c06d8bc3013d))) (q (q (w 0x2954432873c8097 0x326c00d8c9f098a 0x18440bf80f90356 0x6402581748037) (w 0x12600687770092 0x12e24d84bb0155 0x27e26e8b051735 0x1243bb804b1635)) (q (w 0x124437800d0032 0xd42055c0a70093 0x254406080e307a6 0x36e4e4817f12be) (w 0xca073c15f12d9 0x62074c6f507ae 0x2ac00181df0096 0x12e00687770092)))) (q (q (q (w 0x1faa074c2f901d1 0x1dba010c2f90042 0x1e43f7872b02aa 0x3419180e90042) (w 0x119402580ab0032 0x5fc53080328043 0x8601087748067 0x79c02b866304b5)) (q (w 0x1d04032815301c6 0x19444f98c2f0efa 0xcc1778c470042 0x5fc06e8c9b0f0a) (w 0x12c05580490032 0x1dfc006878308ca 0x2652010c78300f2 0x843bb4033800e))) (q (q (w 0x1240558033001a 0x47427c88208043 0x5f40e84065856a 0x2cc43c080d100ca) (w 0x1dfc068806502ee 0x3423280db0efa 0x12402580330042 0x11fa019c0190156)) (q (w 0x275c5c3803b02ce 0x48c0f381e304a6 0x38c06e82b3023a 0x39c62382f501a2) (w 0x12c010877d0066 0x343bb80190156 0x661df800d8eaa 0x7ba010c5891669))))) (q (q (q (q (w 0xf2019c1310212 0x28c006404980a2 0x5ca024c0490eea 0x1e0a025c08f0ace) (w 0x1263be877b0092 0x71c0878d7d0185 0x12a028c00d092e 0x1443b9404b923e)) (q (w 0x1dda028c77b0f02 0x1e040258051010e 0x1263bd800d0092 0x125c0b280330ee9) (w 0xf43bd8049001a 0xbe450d40498ef6 0xe540c7800e8097 0x142c13d852503d6))) (q (q (w 0x35f45fe85fd1b12 0x694022882b18e2 0x3400481c7021e 0x126024877c808b) (w 0x8621884ed0041 0x1dd2019c0330019 0x1463b9800d07c2 0x1e12032c08f175d)) (q (w 0x1dda043c00d0636 0x28e3a0877f0e76 0x7ca055ca2d0299 0x442038c49117e) (w 0x182c0e38039133a 0x1df2008c5190a3a 0x8423440198032 0x48400840218c9e)))) (q (q (q (w 0xe6098800c8023 0x1de2061c6030f09 0x6602480030032 0x1dcc087890b0265) (w 0x1dec249845712a6 0x21c0084049801a 0x4602484730ee6 0x147400880e10ee5)) (q (w 0x4602485390032 0x2aac045889d1531 0x1e0c05182f90846 0x71c00687770efe) (w 0x14e400c8773010e 0x12c12440878022 0x135c32c87b305f2 0x14e400c8011010e))) (q (q (w 0x311443d40118092 0x1dcc0e3860b0286 0x442b3800d011e 0x3408d80b28023) (w 0x4600884650093 0x3408d870f0569 0x1dec24980328097 0x52416c8224810f)) (q (w 0x2ce00c800d0236 0x34614a80ff0095 0x1a3405940db9046 0x443ba40b38032) (w 0x109402e83aa81bb 0xa242dd833a81c3 0x1e0c059877681c7 0x36c177816301c6)))))))) (q (q (q (q (q (q (q (w 0x14e42328011014e 0xb1a06dc00d01ba 0x3424f82950b26 0x1e1206dc01101b6) (w 0x36c06e87730406 0x112071c473001a 0x7dc01187e9012e 0x36c07180af0122)) (q (w 0x645a48011001a 0x58c01940118a72 0x58c043800c8047 0x4600680dd0022) (w 0x1dec0038b491329 0xce00885390032 0xe240d94045807a 0x4401980130ace))) (q (q (w 0x11602285390032 0xcc00981a50ee5 0x14e400c8011008a 0x1243ba4011801a) (w 0x18843fc403388ca 0x343fd87d30166 0x2fc2022c3230022 0x3408d80d10bde)) (q (w 0x18843c1404999a2 0x341638c8f0d1a 0x1243c280c1052a 0x1ddc23280451862) (w 0xd3c01c40458066 0x1df40068171093a 0x1163bd8033008a 0x11404782270065)))) (q (q (q (w 0x41c01c4033801a 0x1e02022c00d026e 0x252c11440498022 0x21e1b888131732) (w 0x294c02582970371 0x256455e8235010e 0x1ddc28a818517ba 0x3b2043c2f908ca)) (q (w 0x401783ed0142 0x45c02540018196 0xdc407e84c90002 0x21c3bb800d0236) (w 0x1dd402482f908ca 0x594022402f8066 0x3424e8773010f 0xbe019802f0efa))) (q (q (w 0x2e32019c0330ee5 0x3424f8045029e 0xbe019802f0eea 0xbc3c286210019) (w 0x16545bf8d8c808b 0x259448684cf0bca 0x3c43bb83711026 0x672024c049062e)) (q (w 0x63c0fa857106ca 0x12448a8ac904f6 0x221c18b850b001e 0x1260068011116e) (w 0xd5c46984c9002d 0x1ff41b884c10846 0x11402487fb0fae 0xf843be84650022))))) (q (q (q (q (w 0x5e006802f0066 0xbc00b808f044d 0x2d2400bc77b001a 0xce0758094805f) (w 0x3408d87a90f76 0x12617c80ba808b 0xbc00c804508ca 0xcc3bb402f802e)) (q (w 0x1df4028800d0236 0xc8c00b8b490032 0x1243ba4019805e 0x89c00b8b4908ca) (w 0x660068019011e 0x1df4006849d010d 0x1dec00c80171692 0xfc3b940178316))) (q (q (w 0x11cc3ba800d0236 0x12640114019802e 0x32017c017001a 0x124c011c0170046) (w 0x3400b802f0026 0x125c3be402f8032 0x5c00680230067 0x4ca00cc019005e)) (q (w 0x640878499011e 0x3222011c017001a 0x124c01c88af0256 0x6408780110026) (w 0x142a009c017001a 0x43c306801115c2 0x4600b800d0032 0xbe01180130ef9)))) (q (q (q (w 0xbc00888610269 0x4c00b800d0032 0x8c00980330046 0x1d02008c017001a) (w 0x213450f40139202 0x226400640178efa 0x1de200bc77d002e 0x11cc27a801991f2)) (q (w 0x5e01e8017162a 0xe4c0084023828a 0x1c5433d402f8eea 0x1c6c2f482990692) (w 0x3408d817f1386 0xbc3b940338022 0x3408d802c805f 0x208c2d3804a805b))) (q (q (w 0x5c3bd4039852a 0x116479800c807f 0x180c53340498efe 0x12e3c287770f02) (w 0x740d385290a26 0x3041638c8f1136 0x5fc2aa8c0b102a 0x2d2400882950092)) (q (w 0x289a028c783007e 0x323c00e8d0701c2 0xa5417a80c1058e 0x205401c801107c6) (w 0xfc0288011052a 0x1dfa01cc4650646 0x624028c77716e6 0x3408d80110072)))))) (q (q (q (q (q (w 0x2732043c465007e 0x21c0bf8951108a 0x3408d80390312 0xfc0088295140e) (w 0x2f8c3bb403988ca 0x107c51340878f06 0x18c6838a9f0756 0x17ac10b8451003a)) (q (w 0x1af436186f91312 0x18443ac8295005a 0x46c00883e3012a 0x119404384bb001a) (w 0xe43be849d0646 0xb601f8011001a 0x46c02880950139 0x4425d83e308ca))) (q (q (w 0xb4006877d093a 0x24b2016c03f0072 0x5c432a878511f6 0x1df43c1800d093a) (w 0x21e017802d0072 0x443bf854d0359 0x1e14329800d093a 0x12ec016800d00a2)) (q (w 0x1df424e8011010e 0x1dcc006802f0072 0x17a44b68150805b 0xbe49a823502ba) (w 0x1a6c10983570da1 0x46c57284c902b2 0x13042118011001a 0xb458d803e8073)))) (q (q (q (w 0x1460b68aa8805b 0x2340978b2d10f5 0x122a046c49f010f 0x2e9a047c163093e) (w 0xbe4009409595ae 0x1c02009c0110efa 0x4e412c8d070002 0xb041b880fd02f2)) (q (w 0x46c17c8003005a 0x6008803f001a 0x1014204888512c5 0x217c68d8435039a) (w 0x1e0404bc5ab1ae6 0x2dcc0b080170f0a 0x1140008783001a 0xb43be8b490a36))) (q (q (w 0x1f42000c013007e 0xb400880e9011a 0x340b0803f0006 0x234019877e811b) (w 0xfc17c80030002 0x60088d550026 0x1d2409c84a30ea1 0xc9c131824f1322)) (q (w 0x12941578043040e 0x21ec007800b0be2 0x2b5c1b28ba708d6 0xb40b28d4116b2) (w 0xbe401f80110646 0x345b98001093a 0x1e4427383ca8027 0x1dfa021c64f11f6))))) (q (q (q (q (w 0x3424e88170026 0x446aa80010022 0x4e32888a88003 0xea44bf837105b5) (w 0x212c2128069067a 0x44016800d0236 0x4c3a3408d807e 0x20ec0168785011a)) (q (w 0x1140118783001a 0x1e12046c77d0002 0xbc633409d8046 0x3408d88130ffe) (w 0xb6a017c03f0022 0x5c08d809d012e 0xbc0068161005a 0x2bfc45040978a36))) (q (q (w 0x2be413a828101e2 0xc5c006803f0152 0x17e4354409d805a 0x1b744ab81cd0216) (w 0x27418589270606 0x1fe430383170a32 0xbc04b87fd0f8e 0x146c01680170046)) (q (w 0x1dd200bc00d02c2 0x340b087850026 0x11400b84d70f06 0x401f802d011a) (w 0x4e0068b730efa 0x146c024854d0e81 0x111c00740178022 0x221c07b810b0252)))) (q (q (q (w 0x133c3c2877500a2 0x2b40228b490072 0x2dcc00985c1002e 0x4001802d0a36) (w 0x4e006803f0efa 0x19443e8801b0fad 0x20ec3ba88a9011e 0x44016800d0f06)) (q (w 0x210412886be802f 0xd042608c4d11da 0x1d1c3e1884b00d2 0x4401f802d0582) (w 0xb42dd88a88037 0x8c41d801b0f06 0x5e000800d002e 0x5843dd882d010d))) (q (q (w 0x19445a487d68037 0x1e0c00d830d011e 0x3401f8003005a 0xe60008774805f) (w 0xbbc19880bf1225 0xa3432887f70066 0xc340b0803f0006 0x2e2022c02d001a)) (q (w 0x276414081e1034e 0xcc1778a1d049a 0x1143fa87fd02fe 0x58401780390046) (w 0x4001802d002e 0xfc009800d0efa 0x199457440178022 0x1dd40478749134a))))))) (q (q (q (q (q (q (w 0x3401685c10022 0x30426483508047 0x27244af89511456 0x23c3e8866502fe) (w 0xb400680230036 0x1704008803f0006 0x179426a879a8037 0x322c64d852708fa)) (q (w 0x5fc06c857912be 0x1dfc211803f0022 0x400980170036 0x12ec2d140138efa) (w 0x12c424e80110006 0x4009802d001a 0x25a42844017807e 0x2544de84310f92))) (q (q (w 0x12c46a08165093a 0x4009802d001a 0xcc17780aa8037 0xfc1cf80030f86) (w 0x1f1c2a687468047 0x8c04a801b0016 0x446a084b1002e 0x4c0b2849d005a)) (q (w 0xc3bc8001001a 0x43c3474001807e 0x3600083048017 0x16bc3268ba7040a) (w 0x182428c8937055a 0x26fc05a40118002 0x468f8603032e 0xec4988a4c8027)))) (q (q (q (w 0x27ac165859d05ba 0x207c1938bef18da 0x5e1328d0701f6 0x126c2af83db076d) (w 0x6e000851906b2 0xdc4092801d0099 0x3a011c06b199a 0x259c007402d9002)) (q (w 0xf7c5b0814b1092 0x147403081970ade 0x40ca86090a32 0xce0008940805f) (w 0x1dea01ccbc30eed 0x435b403b847a 0xee5a4803a807f 0x1df4022c3bf0ea9))) (q (q (w 0xa1201dc03b0093 0x10dc1db404d8002 0xd642b086810936 0x2c543f640518002) (w 0x184170853280d3 0x21e00081950a3a 0x2c0a046c03f0f05 0x1b426483a900ba)) (q (w 0x108c1b8835715e6 0x23cc04684c10f02 0x1df43bd84650a36 0xfc0438b75077e) (w 0x40ca896b057e 0x18ac2888102807f 0x8e411585d70aee 0xff454d81d30c1e))))) (q (q (q (q (w 0xf5430185ab07ce 0x35cc68d885f1a3e 0x1e14000855d126e 0x2dcc16086410f02) (w 0xada02ec0a708e6 0x18ac177846f0a5a 0x183c11c85d70aee 0xff454d841703f6)) (q (w 0x180c2d5836b080a 0x35cc68d8d1f07aa 0x19043e289370aba 0x394160805d0f92) (w 0x4053847316e6 0x1bdc031813e80bb 0x271a031cc2d13aa 0x339458184d506da))) (q (q (w 0x23443d3857d00c6 0x1e0c13284230982 0x23cc02e84650a36 0x17601d803f014e) (w 0x174031c00109c9 0x342c021878480bb 0x236218849d105e 0x2343c2811f0f01)) (q (w 0x35b41e5847316e6 0x1f12046c6ad093a 0x2343e4811f0c82 0x42398b7301ca) (w 0x1d0460e8d84811b 0x3c40d4813a811f 0x32ac19587dd02b6 0x1df468582651976)))) (q (q (q (w 0x1e0c2a6808e812f 0x35b41e5878509da 0x23cc04686ad093a 0xfc053805d0efa) (w 0x2534165403b8076 0x67c474403f8fba 0xec3aa405d8002 0x432988b08077)) (q (w 0xb2c51082c6811b 0x5541e28036811f 0x1f5201bc6111452 0x6dc04ec7e71786) (w 0x8bc01787ba8143 0x2a65e187cf0fa6 0x2a43e68561167d 0x17040ca851b16aa))) (q (q (w 0x28605380010142 0xde01d80370ee9 0x7b406481c10059 0x140c01b8289167a) (w 0x1e0c00081950582 0x1df429c8611193e 0xde41a87c4805b 0xec0ca8011045e)) (q (w 0x1f1a054c001005a 0x2a43fc822f005e 0x1fba054c02d0076 0xb405487ed0022) (w 0x8bc41a87be8023 0x654008802d8fc2 0x4605380010076 0x1dd201bc001006d)))))) (q (q (q (q (q (w 0x2d541178037005e 0x1df400085c1032a 0xec0088195005a 0x664538402d8002) (w 0x55457284c90982 0x2a60008834805f 0x11c427183e70129 0x2b9426484c1094e)) (q (w 0x2a40488155005e 0xe7c008802d019a 0xec0ca811b0142 0x6dc3c140118002) (w 0x16411186f6805b 0x132441881251a2e 0xbe07d8ab902aa 0x1f1c00989f50f89))) (q (q (w 0x21bc01780fb0f92 0x69c5e582c8805f 0x654281828903da 0xba02cc00101f6) (w 0x440ca802d0152 0x1fb2017c0010076 0x1e43e780130686 0x21bc01787f10fde)) (q (w 0x1d82009c0110076 0xbe0aa81e913fa 0x65401780a90ee9 0x4009803b0022) (w 0x2c543e640118efa 0xbe14982b68027 0x1f4a048c1190021 0x2d2c3ee82cb0a82)))) (q (q (q (w 0x25607d86110c66 0x2860db80510fa9 0xb2c14d83730f79 0x18cc16387dd078a) (w 0x2ae07d86110ce6 0x2b63c280210f01 0x28405583430a06 0x2d2c3e240b389ea)) (q (w 0x1f1205ac5030ce6 0x2d43e480210ce6 0x28428180590166 0x4401d80910f06) (w 0x12cc01785ea8043 0xbcc28881fd0df6 0x2d544f586a105de 0x184408088051176))) (q (q (w 0x40ca84650a36 0x2a43df402f814e 0x40ca802f162a 0x25428e87d2805f) (w 0x16607d80ab16f6 0x146403080870f0d 0x72c3c08001032a 0x1ddc1a180fb0e2e)) (q (w 0xbc2e0805100b2 0x2a43dd405989ea 0x80410e80408123 0xf7c15e85911122) (w 0x147403080870ade 0x42e081950a32 0x1044fa80368083 0xbc07d80590122))))) (q (q (q (q (w 0xec008802100a2 0x2002008c001032a 0x191469640218002 0x1f4c5218b2314e6) (w 0x2a7c532402f8392 0x6a406a883914e6 0x1ac09280df0362 0x4082874f005e)) (q (w 0x29cc4048804805f 0x1e1201bc6111646 0x49406f81a710be 0x1d3c01b81c900d6) (w 0x146c03c802f0a72 0x14e401740418002 0xca417d80371786 0x146c02081a10fce))) (q (q (w 0xa6c4c0862a805f 0x93c19282c50bc6 0x6c45448c550412 0x1a43f2403780d6) (w 0xde0aa8777006e 0xc9453281a91211 0x18cc54f83c505e6 0x1ac0538611128e)) (q (w 0x1e401b85390eee 0x2c543f740378a36 0xbc0aa80370fce 0x29a01bcc77005f) (w 0x6c023404181ae 0x4e00987ce80a3 0x5dc00081d5064d 0x10402880131902)))) (q (q (q (w 0x1704132803702aa 0xec08d8011005e 0x2f4c1f7887e8027 0x1bb4331845317ea) (w 0x1d3c03586bd01f6 0x292c5398d1700ae 0x24a017c0fb024a 0x6dc3c18017802e)) (q (w 0x117a01bc02f02aa 0x15743f886030b56 0x2d2c05680418002 0xbc0aa8cc90aba) (w 0x5c3c1803718d2 0xec009802f02aa 0x1bf407740138022 0x20142d2872d0e32))) (q (q (w 0xbe3088a9f1072 0xb0c0d881a901aa 0x1ac09280cb01be 0x82464e40378002) (w 0x6c45448c55018e 0x54c3c0805180d6 0x146c232802d006e 0x24bc37f835280b3)) (q (w 0x2c4653801f07a6 0x6c45448c5500a2 0x1f92028c00100d6 0x1643be8051162a) (w 0x146c232802d006e 0xbc0534037814e 0x32c06f81a90586 0x1ac232851b024a))))))))) (q (q (q (q (q (q (q (q (w 0x401b8539005a 0x3409e81ce805f 0x24dc1848085028e 0xab428c855d00ba) (w 0x53c3ba80010c12 0x1e0c01b802f0ef6 0xbe01c877a801b 0x4400980d70019)) (q (w 0x298c36140378076 0x108c46884f90206 0x18443508a9f0106 0x115c304833f00d6) (w 0xbc01b877b001a 0x29c01d80110026 0x1c241e980b6801b 0xb40358a9f1692))) (q (q (w 0xb607d8bef08ca 0x22e447884c914d1 0x1f3c2af8b4a805f 0x6e00d8776806f) (w 0xbc2e08781006e 0x3ec5f7802d013e 0x2d24674402f970a 0x1ac2a6812516c6)) (q (w 0x2fbc016809f005e 0x3407d80130022 0x31fc3e9402d8076 0x1e40ec87bb0bb6) (w 0x3ec239851b0f06 0x2294061863a805f 0x157428c8d6d15ae 0x13d425387810f06)))) (q (q (q (w 0x31a41cf84730236 0x44009802d005e 0x1e1201bc03b001a 0x1e0c2398041023e) (w 0xbc6348781073e 0x340098011006e 0x14ba017c02d0076 0x14641ac855f0f0e)) (q (w 0x282c1848777006f 0x21a45c287810eea 0x170401d800d0022 0xe60008013005e) (w 0x2fd4020c0011265 0x1fb2028c1b119a2 0x1f4c3fd87c500b6 0xdc4e081b480b3))) (q (q (w 0x1f04598830902ee 0x6c00085c10f9e 0x1704232805100b2 0xec00680130072) (w 0x6e008802f005a 0x13d44ea84a71205 0x1ac1cf84730236 0x34017801b0efa)) (q (w 0x1d02006c03b0022 0x343ba8785011a 0xbc00d854d005a 0x2a006c0110026) (w 0x2e3aa80010c1a 0x343bd80090ee6 0x4e00687728023 0x181c39c87311371))))) (q (q (q (q (w 0x272c0cd8b490f0a 0x415180e5164a 0x44009877d0eaa 0x2d543f24011808a) (w 0x6e00080051786 0x1400d8b550fa5 0x2f0c3bd401b8002 0x6dc04e801b0392)) (q (w 0x19f43438a4e8037 0x29cc09286bd0196 0x1ac015874f1646 0x284423287750002) (w 0x4c000801b0066 0x1e0a006c011001a 0x4c01981b717b2 0x2d5c3f7401b8022))) (q (q (w 0x994122402d8faa 0x6c0db802d005f 0x28443ba80130066 0x1e0200dc0010026) (w 0x8e000802b0046 0xb60008a110ee9 0x146c23280050046 0x4c019800d0036)) (q (w 0x287c002c0010022 0x4600082be801b 0xae2009c0010575 0x415b401b8002) (w 0xce00082a68047 0xa8a01bc001030d 0x415240398002 0x11600086d68077)))) (q (q (q (w 0x1aea028c0011005 0x44c240598002 0x1760008a3a80b7 0x265a01ac0010069) (w 0x433540618002 0x1e6000883c80d3 0x2122041c0010da9 0x417540858002)) (q (w 0x2360008b24810f 0x49a048c0011421 0x418440938002 0x2760008b70812b) (w 0x8fa04fc00101c9 0x40c940a18002 0xae000802a8157 0x2382056c0010319))) (q (q (w 0x42e340b18002 0x2d600081128167 0x8a000c0010b35 0x1400c40b782ee) (w 0x3601e8473001a 0x1600680050315 0x812006c0950035 0x18c3aa40198076)) (q (w 0xce019800e807b 0x5ac03e83470675 0x2a031c653012a 0x2c4007400b8c5a) (w 0x2c6055801280fb 0x2c40078111010d 0x2c63068039016a 0x1de411e822f0ee5)))))) (q (q (q (q (q (w 0x2d63ba877d0ef6 0x1405880350015 0x131c3bd80b50efa 0x143bf400b8efa) (w 0x1f6042807c8163 0x2d603f81c103e1 0x29432b85d103e5 0x1d045058b0b00ee)) (q (w 0x704519877700ce 0xec102800f04e2 0x6c03c80ad0156 0x18b40548095010a) (w 0x2c026877908ae 0xd4026401b8efa 0x1df4002801b0016 0x2e3bd877d098e))) (q (q (w 0x2b401d80b50409 0x2a404a800d00fa 0x321c1c3800e8037 0x31141de846b16b2) (w 0x2a012c49f004a 0x64030400b9692 0x662b282730166 0x3201dc0510345)) (q (w 0x1cda033c4a71812 0x3ec40f87dd0d4a 0x2e005877c80ef 0x17c2f5845110a1) (w 0x17e33480590302 0x4941f7806b06f9 0x15c07a845317a6 0x21624b884c80f3)))) (q (q (q (w 0x29622b8b59151d 0x2ae00584f511f1 0x2ac00581190ef1 0x25413b892a8157) (w 0x2c144865502d6 0x14c126895c816b 0x3c401581250656 0xe430581c705ae)) (q (w 0x1560b480548173 0x2c00183bf0ef1 0x31b205dc7550156 0x207c47887370a82) (w 0x2ac46480b10ee6 0x1dc05540bf8eea 0x1642f540778162 0x306c35e845117c2))) (q (q (w 0x13c2b983770d16 0x2e453987810a2a 0x1dc19180bf0056 0x2c40558611096a) (w 0x2d605a80be80b3 0x2e600589d10ee9 0x16605d8059016a 0xddc60d8be100bd)) (q (w 0x18440588515009e 0x13e36086bd0156 0x13c03c8b870081 0x15c00186c30de2) (w 0x1e4020404f8156 0x15c3618b870de2 0x2c8c539804e80bf 0x2c430884b50056))))) (q (q (q (q (w 0x17fc517404f80ee 0xc8c02780be80ef 0xf4027c0590176 0x8c11081a280f3) (w 0x28bc2ff80018002 0x2545f18023829a 0x2c00284f519ee 0x1bcc04740b5817e)) (q (w 0x2d605c80b4811f 0x600280010299 0x13c03c80b50ef1 0x13e02c80ab0006) (w 0xee002803b0025 0x32027c04f0f05 0x166002809500ee 0xde33386a3006d))) (q (q (w 0x15e464682ef00b5 0xe3203bc04f0162 0x5ac03e80590ace 0x1e624d8a2e80b3) (w 0xfcc5308c611009 0x13c05585790c22 0x2d40bb8010816b 0x2c42bc8c8d05de)) (q (w 0xf4c1074011809e 0xc27a87090106 0x18441f98c3b0016 0xb7402780ab0af2) (w 0x323400880fb17de 0x20e055804f0af2 0x1ea469380590f69 0x20e42ca85970106)))) (q (q (q (w 0x15e464682ef007a 0x11cc027800b0162 0xf202cc0110156 0x20e00880b10106) (w 0x42ff807908d5 0x1ea4693800182d6 0x2c450d82ef0106 0x11cc027800b00b2)) (q (w 0x1dc00280110156 0x1404a80008017 0x4600580a68003 0x92027c00b0f09) (w 0x210c56b83cb085e 0x97c3454025893e 0x296426484c10206 0x16628a8a731576))) (q (q (w 0x1de3c180250ea9 0x1e5401b842116b9 0x1b2c2608cfd003e 0x15e46378a1914aa) (w 0x1de001851500ee 0xcf44de8a190ed5 0x2b5c23883cb0eda 0x1df424d89ab0476)) (q (w 0xc0ef851500ee 0x1de00580110162 0x1dda02cc15700b1 0x8a462e407780ee) (w 0x1b420984231586 0x2c28a8abd00b2 0xc0ef80770092 0x1dcc00580b10022))))))) (q (q (q (q (q (q (w 0x1c433a81028093 0x49468b867300b2 0x3ec28a815514b2 0x3cc3be405986f2) (w 0x1c22036c00b00b2 0x22ec5ae861307a2 0x7c2bc8cfd006e 0x286452a8c6f0d96)) (q (w 0xc28a806d0af2 0x1641a1877700b2 0x77c02487730016 0x2c00880b10006) (w 0xe418e81be8007 0x13c030801f8c0e 0x182001c0030072 0x3a00fc01f0072))) (q (q (w 0x210c4c980890e46 0x343201bc39715ae 0x12f43be404997da 0x1d5411d8065004a) (w 0x1dda012c04f000e 0x1f402281c3045a 0x16ac00c805300f6 0x6630180070aca)) (q (w 0x4b413080f10a09 0x22c0b08a990992 0x28c21184c119fa 0x1ddc3bf87830af2) (w 0xc3c08019000a 0x660278011004a 0x1c00c83bf0ef9 0xc8200cc755009e)))) (q (q (q (w 0x126c01b402582aa 0x1e042b380250efa 0xc3b9800708ca 0xde00c804f0022) (w 0x1382022c5650d4d 0x15ec2298711095a 0x238c68b805d0446 0x3382029c00b01f6)) (q (w 0x173c3828bab083a 0x1c2202cc00b064a 0xd042f0861307de 0x14c02c851f1296) (w 0x3ec3bf87830af2 0x1140128777000a 0xc00384650f02 0x640088037009e))) (q (q (w 0x7c3fd40198ee6 0x2b4009401f8016 0x71c5ca804f10ae 0x6401c8003003e) (w 0x2cc18940038eea 0x25403e833300fe 0x6c03340138496 0x19440094019813e)) (q (w 0x13c00187770512 0x5dc3ce40138f06 0x2c400680a90bfe 0x4c006c1df0006) (w 0x27c03340138016 0x13d402780090006 0x2c00981df073e 0x18c00c87ee8027))))) (q (q (q (q (w 0x19cc3f94019809e 0xa00dc0050f66 0x77c02780090032 0x2c006800b0026) (w 0x3613582828007 0x13c0018465000d 0x4e00581de8007 0x4ba00ccc7f0005)) (q (w 0x7e1d0849f1a32 0x6c43ba8b43155a 0x9600987770006 0xde3ba8b430005) (w 0x1e0468c85630709 0x210c56b83cb085e 0x9401b8777093e 0x1df43c187550026))) (q (q (w 0x2f2012c773009a 0x90c622874902c2 0x98c001803b00c2 0xbbc015832d049a) (w 0xe401d802700b6 0x1eea01bc003011a 0xec0498037188a 0x215c169809f010e)) (q (w 0x13c303801300a2 0x1d5400180250072 0x10dc38e8d66804b 0xde0b286ad130e) (w 0xdc3ea88290085 0x13d43ed86ad02ca 0xea012c025009e 0x943aa40458bfe)))) (q (q (q (w 0x643c040258026 0xd407d85630033 0x62026c0050006 0xd407d804d0d4e) (w 0x943b980050006 0x663c1877d009e 0x76c4eb801d10b9 0x5543a78a2914e6)) (q (w 0x14001803501ea 0x3d40aa80570082 0x1400180350efe 0x12c2fd8048803b) (w 0x102024c00b0f02 0x15c00e8049034e 0xd407a804f02aa 0x1260028003004a))) (q (q (w 0x17ac30a86c30205 0xc3a785151576 0x12c2648c4e8097 0x33c5e983ef0efe) (w 0x130468b805d08a6 0xd40aa80570092 0x1dd40018005004a 0x1df43c180190122)) (q (w 0x26f464340198eee 0x6424d846b1356 0x77c3bb8783009e 0x12e432540198016) (w 0x11bc30d83690052 0x9600283cb190e 0x100c062809b0bcd 0x9e45b58025086a)))))) (q (q (q (q (q (w 0x1d4010800e804b 0x321c237400f8102 0x2640628369086a 0x9418f89cf048e) (w 0x27413c800f16d6 0xcc01d400f800a 0x86001808100ea 0x4b44c580a10345)) (q (w 0xe843a0800f0042 0x19043aa87811686 0x6f41cf80090646 0x1dcc00280030efa) (w 0x8a007c04f0032 0x2f2010c003000a 0x93412187410742 0x24c013832d05a6))) (q (q (w 0x18421e8b9f10ae 0x5dc10f80870076 0xe4191808d00b6 0x1d54001802b0c0e) (w 0x3e0278019001e 0x46c4a480471425 0x13c00c80090006 0xdac3724023801e)) (q (w 0x2a140d387810a26 0x174020801d18ae 0x181c01a80570efe 0x6403581250196) (w 0x1df400280030056 0x3e0078023009e 0x26c4f4401d807a 0x53c4cf8095066e)))) (q (q (q (w 0x21a450987810e82 0x1dd43b9894918d2 0x1dec3be80030012 0x13c00c801d0012) (w 0x77c007802d001e 0x10a004c7830016 0x1ab424e882902ca 0x2402780130eaa)) (q (w 0x2cd42fa803e801f 0x2ea426785ab0c06 0x84402a83ca803b 0x46c67d8b79088a) (w 0x3ec0928003029e 0x1dcc001839f00d6 0x181405240238022 0x62012c48f09d6))) (q (q (w 0x24027800f0046 0x1e0429e877e8047 0x9e002800b0582 0x29cc195824f00bd) (w 0x4401385390e9e 0xac1608019001e 0x1e02011c0030046 0x6c001877318a2)) (q (w 0x7400087a88037 0x46c01289490c9e 0x943bd801b0006 0x6402781df0236) (w 0x2c011800f0012 0x1cc0348bc48037 0x13c001806b0eea 0x6400780230036))))) (q (q (q (q (w 0x23a004c7830012 0x3c426087050842 0x7c2bc8a9905f6 0x1d543bf849f15b2) (w 0x2d0c002800304ca 0x1ba007c0030efa 0x7a40f28031198a 0x19d439a85a917ee)) (q (w 0x1c1421089dd0de6 0x199454c88270982 0x170400a800f0fa2 0xc3be801104ca) (w 0x243b980050016 0x565ec8002801f 0xc00a80170199 0x2f643d840158016))) (q (q (w 0x2200ac003002a 0xc007802b18ee 0x1d52007c00b03be 0x1ddc027800f006e) (w 0xd4066400f8026 0x4e0058003000a 0x2400a802f0005 0x5c3b94015801e)) (q (w 0x2427a8011002f 0x3e00a800f0006 0xac0048c770005 0x140c1400f801e) (w 0x18a465540158016 0x2421182650b9e 0x663be8003001e 0x77c3b680850fd1)))) (q (q (q (w 0x6e00c81bd0016 0x230c04b81a90c49 0x13d424e8ad905f6 0x173c4138cfd12f2) (w 0x314413285790e0a 0x763aa800b0006 0x5bc56c82ef0041 0x743ad8745093a)) (q (w 0x15e41cf826512f2 0x2400d80b10006 0x2c0ef8019001e 0x34c46188268037) (w 0x5ec0d881a919fa 0x99405781e703ca 0xc005857900d6 0x13d400b4015802a))) (q (q (w 0x2400d80150006 0x8200ac019001e 0xd74177873f02d2 0xe7c132832d077e) (w 0x3c00480030056 0x2c00a81df0032 0x79c17780b6802f 0x994001806b065a)) (q (w 0x5c001802b0072 0x3e004800f002a 0x3c3ba4015807a 0x6bc51586b4802f) (w 0x2407d85790596 0x5400980150006 0x5a009c7730162 0x4e00980178122)))))))) (q (q (w 0x126c4c9804508d5 0x3c00080030f76 0xc005801303be 0xc00087c28033) (w 0x28ac0064005800a 0x4427a87a901f6 0x15e400a801900d6 0x3c0ef8013000a)) (q (w 0x400580030012 0xc005801303be 0x13a000c465002e 0x1000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z178,Z1222,Z2205,Z3418⟩,⟨(R Z533 u15 15),Z1527,Z2467,Z3694⟩,⟨Z899,(R Z1791 u33 33),Z2769,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1108 85),Z2025,(R (R Z3155 u117 117) u126 126)⟩,⟨(R u78 Z293 78),(R Z1256 u17 17),Z2267,Z3475⟩,⟨Z570,(R Z1603 u79 79),Z2551,Z3810⟩,⟨(R Z930 u81 81),Z1822,Z2823,Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),Z2054,Z3257⟩,⟨Z402,Z1341,(R u62 (R u46 Z2332 46) 62),Z3524⟩,⟨(R u78 Z711 78),Z1724,Z2613,(R (R Z3897 u15 15) u79 79)⟩,⟨Z968,(R u37 Z1873 37),Z2859,Z4070⟩⟩,⟨⟨Z156,Z1197,(R u121 Z2109 121),Z3319⟩,⟨(R u10 Z469 10),(R u85 Z1475 85),(R Z2406 u15 15),Z3633⟩,⟨(R u78 Z814 78),Z1756,Z2677,Z3929⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u57 Z2924 57),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨Z183,Z1226,Z2220,Z3427⟩,⟨Z542,(R u78 Z1538 78),(R Z2483 u110 110),Z3742⟩,⟨(R Z906 u17 17),Z1799,Z2791,Z4023⟩⟩,⟨⟨(R u65 Z68 65),Z1128,Z2031,(R u62 (R u46 Z3178 46) 62)⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1274 121),(R Z2275 u124 124),Z3495⟩,⟨Z600,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3817⟩,⟨Z941,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2832 u53 53),Z4050⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),Z2062,Z3261⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 (R u46 Z2343 46) 62),Z3547⟩,⟨(R (R u78 Z721 78) u110 110),Z1728,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3906⟩,⟨Z972,(R u101 Z1895 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4078⟩⟩,⟨⟨Z160,Z1202,(R (R Z2164 u110 110) u122 122),Z3325⟩,⟨(R u10 Z479 10),(R u85 Z1488 85),Z2413,Z3641⟩,⟨(R u78 Z818 78),(R Z1761 u97 97),Z2685,Z3933⟩,⟨Z1018,(R u37 Z1959 37),(R u57 Z2928 57),Z4132⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1082 21),Z2011,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z191,Z1231,Z2251,Z3443⟩,⟨Z554,Z1580,(R Z2487 u110 110),Z3753⟩,⟨Z922,Z1809,(R (R Z2803 u117 117) u126 126),Z4027⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),Z2045,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z373,(R u10 Z1296 10),(R u46 (R u37 Z2285 37) 46),Z3501⟩,⟨(R (R Z614 u74 74) u92 92),(R Z1653 u92 92),(R Z2589 u122 122),Z3822⟩,⟨Z945,Z1855,Z2840,Z4056⟩⟩,⟨⟨Z139,Z1188,(R u57 Z2076 57),Z3299⟩,⟨(R u10 (R u1 Z415 1) 10),(R Z1388 u92 92),Z2383,Z3557⟩,⟨Z794,(R Z1734 u33 33),Z2641,Z3911⟩,⟨Z982,(R u46 (R u37 Z1907 37) 46),Z2902,Z4106⟩⟩,⟨⟨Z164,Z1213,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3351⟩,⟨Z512,Z1501,Z2425,Z3651⟩,⟨Z822,Z1773,(R Z2694 u124 124),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1039 u92 92),(R u37 Z1970 37),(R u121 Z2937 121),Z4140⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u85 Z1103 85),Z2020,(R u57 Z3118 57)⟩,⟨(R u78 Z284 78),(R u57 Z1245 57),Z2258,Z3469⟩,⟨(R Z564 u79 79),Z1588,(R u121 Z2516 121),Z3767⟩,⟨Z926,(R Z1814 u97 97),Z2812,Z4038⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2049,Z3246⟩,⟨Z388,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u101 Z2317 101),Z3517⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1657 u92 92),Z2594,Z3854⟩,⟨(R Z957 u17 17),Z1867,Z2851,Z4064⟩⟩,⟨⟨Z150,Z1193,(R u121 Z2096 121),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u65 Z447 65),(R Z1392 u92 92),Z2390,Z3602⟩,⟨(R (R Z798 u14 14) u15 15),Z1752,Z2645,Z3923⟩,⟨Z989,(R u101 Z1932 101),Z2909,Z4114⟩⟩,⟨⟨Z174,Z1218,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3376⟩,⟨Z521,(R u62 Z1513 62),(R u46 Z2439 46),Z3666⟩,⟨Z894,Z1785,(R u62 Z2764 62),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u121 Z2941 121),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1066 85),(R u101 Z1988 101),(R u121 Z3036 121)⟩,⟨Z179,Z1223,Z2217,Z3420⟩,⟨(R Z534 u15 15),(R u78 Z1529 78),Z2478,Z3696⟩,⟨Z900,Z1796,(R u62 Z2770 62),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1109 85),Z2028,(R u62 (R u46 Z3166 46) 62)⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R Z2270 u124 124),Z3488⟩,⟨(R u10 Z576 10),Z1606,Z2560,Z3811⟩,⟨(R Z932 u81 81),Z1825,Z2824,Z4043⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),Z2055,Z3258⟩,⟨Z403,Z1355,(R u62 (R u46 Z2335 46) 62),Z3525⟩,⟨(R u78 (R Z718 u74 74) 78),Z1725,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3901⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2862,Z4071⟩⟩,⟨⟨Z157,Z1199,(R Z2112 u97 97),Z3321⟩,⟨(R u10 Z473 10),(R u85 Z1481 85),(R Z2408 u15 15),Z3635⟩,⟨(R u78 Z815 78),Z1757,Z2679,Z3930⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2925 57),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨Z184,Z1227,Z2221,Z3428⟩,⟨Z546,(R u78 Z1540 78),(R Z2484 u110 110),Z3745⟩,⟨(R Z908 u17 17),Z1800,Z2792,Z4024⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2035,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1277 121),Z2276,Z3496⟩,⟨Z609,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3818⟩,⟨Z942,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2837,Z4053⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),Z2063,Z3262⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u62 (R u46 Z2346 46) 62),Z3548⟩,⟨(R (R u78 (R Z722 u74 74) 78) u110 110),Z1729,Z2626,Z3908⟩,⟨Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4103⟩⟩,⟨⟨Z161,Z1203,(R (R (R Z2166 u74 74) u110 110) u122 122),Z3326⟩,⟨(R (R u10 Z480 10) u14 14),(R u85 Z1490 85),Z2414,Z3644⟩,⟨(R u78 Z819 78),Z1765,Z2686,Z3936⟩,⟨(R Z1036 u92 92),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1083 21),Z2016,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z192,Z1235,Z2253,Z3445⟩,⟨Z558,Z1583,Z2488,Z3756⟩,⟨Z923,Z1810,(R (R Z2804 u117 117) u126 126),Z4030⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),Z2046,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z375 u136 136),(R u10 Z1305 10),(R u37 Z2287 37),Z3503⟩,⟨(R (R Z615 u74 74) u92 92),(R Z1654 u92 92),(R Z2591 u122 122),Z3823⟩,⟨Z946,Z1857,Z2841,Z4057⟩⟩,⟨⟨Z141,Z1189,(R u57 Z2080 57),Z3300⟩,⟨(R u1 Z417 1),(R Z1389 u92 92),Z2385,Z3560⟩,⟨Z795,(R Z1737 u33 33),Z2642,Z3914⟩,⟨(R Z983 u81 81),(R u46 (R u37 Z1910 37) 46),Z2906,Z4107⟩⟩,⟨⟨Z165,Z1215,Z2170,Z3352⟩,⟨Z515,(R u62 Z1504 62),(R Z2430 u79 79),Z3661⟩,⟨Z823,Z1774,(R Z2698 u124 124),(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z1040 u92 92),(R u37 Z1971 37),(R u121 Z2938 121),Z4141⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1104 85),Z2022,(R u121 Z3143 121)⟩,⟨(R u78 Z287 78),(R u57 Z1248 57),Z2260,Z3470⟩,⟨Z565,Z1592,Z2541,Z3769⟩,⟨Z927,(R Z1815 u97 97),Z2813,Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2051,Z3247⟩,⟨Z395,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2322 101),Z3519⟩,⟨(R u78 Z650 78),(R Z1658 u92 92),Z2606,Z3866⟩,⟨(R Z959 u17 17),Z1868,Z2852,Z4067⟩⟩,⟨⟨Z151,Z1194,(R u121 Z2100 121),(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z455 u74 74),Z1393,Z2394,Z3604⟩,⟨(R (R Z799 u14 14) u15 15),Z1753,Z2646,Z3924⟩,⟨Z990,(R u101 Z1934 101),Z2910,Z4115⟩⟩,⟨⟨Z175,Z1219,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨Z522,(R u62 Z1515 62),Z2444,Z3668⟩,⟨Z896,(R Z1787 u33 33),Z2765,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),(R u121 Z2942 121),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u121 Z3037 121)⟩,⟨Z181,Z1224,Z2218,Z3424⟩,⟨(R Z538 u15 15),(R u78 Z1532 78),Z2479,Z3697⟩,⟨Z901,Z1797,(R u62 Z2771 62),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),Z2029,(R u62 Z3167 62)⟩,⟨Z332,(R u121 Z1268 121),(R Z2273 u124 124),Z3491⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1620,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3813⟩,⟨(R Z934 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4046⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1168 85),Z2057,Z3259⟩,⟨Z404,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u46 Z2340 46),Z3545⟩,⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z1726,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3902⟩,⟨Z970,(R u101 Z1889 101),Z2863,Z4072⟩⟩,⟨⟨Z158,Z1200,Z2117,Z3322⟩,⟨(R u10 Z474 10),(R u85 Z1482 85),Z2409,Z3637⟩,⟨(R u78 Z816 78),Z1758,Z2680,Z3931⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1957 u110 110),(R u57 Z2926 57),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨Z185,Z1228,Z2222,Z3430⟩,⟨Z547,(R u78 Z1543 78),(R Z2485 u110 110),Z3747⟩,⟨Z920,Z1801,Z2795,Z4025⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1130 21),Z2042,Z3211⟩,⟨Z353,(R u121 Z1280 121),(R u46 (R u37 Z2278 37) 46),Z3498⟩,⟨(R (R Z612 u74 74) u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2586,Z3820⟩,⟨Z943,Z1845,Z2838,Z4054⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2064,Z3263⟩,⟨(R u10 (R u1 Z411 1) 10),Z1381,(R u46 (R Z2351 u14 14) 46),Z3551⟩,⟨(R (R u78 (R Z723 u74 74) 78) u110 110),Z1730,Z2630,Z3909⟩,⟨Z980,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4104⟩⟩,⟨⟨Z162,Z1205,(R (R Z2167 u74 74) u122 122),Z3327⟩,⟨(R (R u10 Z481 10) u14 14),(R u85 Z1493 85),Z2416,Z3645⟩,⟨Z820,Z1770,Z2689,Z3939⟩,⟨(R Z1037 u92 92),(R u37 Z1961 37),(R u121 Z2935 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1084 21),Z2017,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z193,(R u57 Z1239 57),Z2254,Z3446⟩,⟨(R Z559 u79 79),Z1584,(R u57 Z2490 57),Z3757⟩,⟨Z924,Z1811,Z2806,Z4033⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1142 21),Z2047,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z376 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3505⟩,⟨(R Z616 u92 92),(R Z1655 u92 92),(R Z2592 u122 122),Z3824⟩,⟨Z954,Z1859,Z2849,Z4058⟩⟩,⟨⟨Z148,Z1191,(R Z2086 u33 33),Z3310⟩,⟨(R u1 Z420 1),(R Z1390 u92 92),Z2387,Z3598⟩,⟨Z796,Z1749,Z2643,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),Z2907,Z4110⟩⟩,⟨⟨Z172,Z1216,Z2183,Z3359⟩,⟨Z516,(R u62 Z1507 62),Z2435,Z3663⟩,⟨(R Z828 u79 79),Z1775,(R Z2699 u124 124),(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z1041 u92 92),(R u37 Z1972 37),(R u121 Z2939 121),Z4144⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1106 85),Z2023,(R u121 Z3144 121)⟩,⟨(R u78 Z288 78),(R u57 Z1251 57),Z2262,Z3471⟩,⟨(R u10 Z566 10),Z1597,Z2547,Z3773⟩,⟨Z928,(R Z1817 u97 97),Z2814,Z4040⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1158 85),Z2052,Z3251⟩,⟨Z400,(R (R Z1339 u74 74) u122 122),(R Z2325 u110 110),Z3521⟩,⟨(R u78 Z651 78),Z1712,Z2607,Z3868⟩,⟨(R Z962 u17 17),Z1869,(R Z2855 u117 117),Z4068⟩⟩,⟨⟨Z154,Z1195,(R u121 Z2102 121),Z3317⟩,⟨(R u10 Z462 10),(R u21 Z1452 21),Z2399,Z3613⟩,⟨(R (R Z800 u14 14) u15 15),Z1754,Z2674,Z3925⟩,⟨Z995,(R u101 Z1935 101),Z2911,Z4120⟩⟩,⟨⟨Z176,Z1220,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415⟩,⟨Z528,(R u62 Z1518 62),(R u46 Z2450 46),Z3670⟩,⟨Z897,(R Z1788 u33 33),(R u62 Z2767 62),(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R u121 Z2943 121),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1076,(R u101 Z1996 101),(R u121 Z3038 121)⟩,⟨Z182,Z1225,Z2219,Z3425⟩,⟨Z541,Z1537,(R Z2482 u110 110),Z3703⟩,⟨(R Z904 u17 17),Z1798,(R Z2776 u53 53),Z4022⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),Z2030,(R u62 (R u46 Z3168 46) 62)⟩,⟨Z336,(R u121 Z1271 121),(R Z2274 u124 124),Z3493⟩,⟨Z596,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩,⟨Z936,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),Z2058,Z3260⟩,⟨Z405,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u62 (R u46 Z2341 46) 62),Z3546⟩,⟨(R (R u78 (R Z720 u74 74) 78) u110 110),Z1727,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3903⟩,⟨Z971,(R u101 Z1891 101),Z2875,Z4075⟩⟩,⟨⟨Z159,Z1201,(R u46 (R u10 Z2135 10) 46),Z3323⟩,⟨(R u10 Z475 10),(R u85 Z1487 85),Z2411,Z3639⟩,⟨(R u78 Z817 78),(R Z1760 u97 97),Z2683,Z3932⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,(R u57 Z2927 57),Z4129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1081 21),Z2009,Z3105⟩,⟨Z187,Z1230,Z2250,Z3441⟩,⟨Z548,(R Z1548 u126 126),Z2486,Z3752⟩,⟨Z921,Z1808,Z2798,Z4026⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1132 21),Z2043,Z3225⟩,⟨Z370,Z1288,(R u46 (R u37 Z2281 37) 46),Z3500⟩,⟨(R Z613 u74 74),Z1642,(R Z2588 u122 122),Z3821⟩,⟨Z944,Z1846,Z2839,Z4055⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u57 Z2067 57),Z3298⟩,⟨(R u10 (R u1 Z414 1) 10),Z1384,Z2382,Z3553⟩,⟨Z777,Z1732,Z2639,Z3910⟩,⟨Z981,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4105⟩⟩,⟨⟨Z163,Z1206,(R (R (R Z2168 u74 74) u110 110) u122 122),Z3328⟩,⟨(R (R u10 Z484 10) u14 14),Z1500,Z2420,Z3649⟩,⟨Z821,Z1771,Z2692,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z2936 121),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),Z2019,(R u57 Z3117 57)⟩,⟨(R (R Z272 u5 5) u14 14),(R u57 Z1242 57),Z2256,Z3449⟩,⟨(R Z560 u79 79),Z1586,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3765⟩,⟨Z925,(R Z1813 u97 97),Z2811,Z4034⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u151 151),Z2048,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z377 u136 136),(R (R Z1336 u92 92) u122 122),(R u37 Z2291 37),Z3506⟩,⟨(R (R Z617 u74 74) u92 92),Z1656,(R Z2593 u122 122),Z3825⟩,⟨Z956,Z1865,Z2850,Z4061⟩⟩,⟨⟨Z149,Z1192,(R u121 Z2093 121),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),Z2388,Z3601⟩,⟨Z797,Z1750,Z2644,Z3922⟩,⟨(R Z988 u81 81),(R u46 (R u37 Z1913 37) 46),Z2908,Z4113⟩⟩,⟨⟨Z173,Z1217,Z2188,Z3375⟩,⟨Z520,Z1511,(R u46 Z2437 46),Z3665⟩,⟨Z883,Z1782,Z2753,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u121 Z2940 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1107 85),Z2024,(R u121 Z3150 121)⟩,⟨(R u78 Z291 78),(R u57 Z1254 57),Z2264,Z3473⟩,⟨(R u10 Z567 10),(R Z1600 u79 79),Z2548,Z3774⟩,⟨Z929,Z1818,Z2815,Z4041⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),Z2053,Z3252⟩,⟨Z401,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u46 Z2330 46),Z3522⟩,⟨(R (R Z670 u69 69) u79 79),Z1723,Z2610,Z3895⟩,⟨Z967,Z1870,(R Z2856 u117 117),Z4069⟩⟩,⟨⟨Z155,Z1196,(R u121 Z2106 121),Z3318⟩,⟨(R u10 Z463 10),(R (R Z1470 u31 31) u157 157),(R Z2404 u15 15),Z3632⟩,⟨(R (R Z801 u14 14) u15 15),Z1755,Z2676,Z3928⟩,⟨Z1001,(R u101 Z1937 101),(R u57 Z2923 57),Z4123⟩⟩,⟨⟨Z177,Z1221,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417⟩,⟨Z532,(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z898,(R Z1789 u33 33),(R u62 Z2768 62),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
