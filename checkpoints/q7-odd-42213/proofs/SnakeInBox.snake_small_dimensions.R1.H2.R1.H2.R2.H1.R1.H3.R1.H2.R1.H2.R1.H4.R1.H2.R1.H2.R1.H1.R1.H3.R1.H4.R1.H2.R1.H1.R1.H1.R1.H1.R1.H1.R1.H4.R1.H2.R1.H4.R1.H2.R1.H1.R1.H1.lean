import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2692193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549069316126) (lf 57349) (lf 57349)) (lf 3154452519) (lf 16040714439) (lf 1728691)) (node (node (lf 9731907717) (lf 1925187) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 999917328870719638) (lf 3326223)) (node (lf 46732801122309) (lf 12819341499) (lf 193520556802128) (lf 3244363)) (node (lf 86322065875085) (lf 12027736546106338197510) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 132506252353743) (lf 16980598971)) (node (node (lf 9961593097067841052678) (lf 138552693194836) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 7583703085) (lf 53332555816989) (lf 3490077)) (node (lf 5838659603) (lf 4094009373) (lf 6778560549) (lf 3359063)) (node (lf 1288081172555022350) (lf 114362498449544) (lf 9298226494919463764140) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 6107603027) (lf 25636585582)) (node (node (lf 97317584773257) (lf 126459138850916) (lf 97317584773257) (lf 97317584773257)) (lf 434227) (lf 105181121517887267174711324) (lf 3359023)) (node (lf 153933104447496) (lf 21475328048) (lf 1108016365720846534) (lf 3539297)) (node (lf 123705863954589) (lf 1925327) (lf 1974385) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 12544200348022960848916) (lf 3260675)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 12685058213) (lf 123710025195735) (lf 3350935)) (node (lf 120409073901723) (lf 55531042086981) (lf 1621361844068073572) (lf 3342703)) (node (lf 55528894308389) (lf 15906480269) (lf 1153054011597390000) (lf 138548935098396)))) (node (node (node (node (lf 548883) (lf 12080930868) (lf 548883) (lf 548883)) (lf 56627600613383) (lf 1712209) (lf 16577781975)) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 9076798001593970114710) (lf 3326229)) (node (lf 117110136283283) (lf 12819325083) (lf 140752589668560) (lf 3178833)) (node (lf 103914654638221) (lf 15503909063) (lf 139104396091621) (lf 3441021))) (node (node (node (lf 1409392645) (lf 1335403) (lf 1409392645) (lf 1409392645)) (lf 3288670217) (lf 16174948557) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3522847)) (node (lf 188423) (lf 68723570745373) (lf 129757741858980) (lf 3539287)) (node (lf 87421577519247) (lf 630851) (lf 7584210991) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 102157552558725185994768402) (lf 141304224751857)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 417811) (lf 6510338139) (lf 3326257)) (node (lf 32437673631771) (lf 2621488) (lf 1108016365720617126) (lf 3457383)) (node (lf 123156108116112) (lf 1679437) (lf 7584194641) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 117112082825364) (lf 3350935)) (node (lf 3556941843) (lf 20804157478) (lf 123710025097375) (lf 3473729)) (node (lf 981886983818403986) (lf 15369609413) (lf 909419) (lf 3359091)) (node (lf 99517413531813) (lf 6376005711) (lf 811059) (lf 98966650126366)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 62128917192781) (lf 17181909238)) (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 14967070931) (lf 3490073)) (node (lf 117110136283269) (lf 1548349) (lf 1153045214564843680) (lf 3227987)) (node (lf 846764701413228692) (lf 118211393151111) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 10000343173) (lf 16643981347) (lf 10000343173) (lf 10000343173)) (lf 11342766217) (lf 132505178579089) (lf 1711436585126035516)) (node (node (lf 26939175854089) (lf 138552827412566) (lf 26939175854089) (lf 26939175854089)) (lf 97318390276241) (lf 53332555702301) (lf 3309863)) (node (lf 5838725143) (lf 139100906021021) (lf 1892455) (lf 3211615)) (node (lf 122608365592731) (lf 745539) (lf 110620845065368920025317422) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 14698602707) (lf 141304157634800)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 837768498751226002) (lf 6510338127) (lf 3506485)) (node (lf 87421711769747) (lf 581699) (lf 6913040425) (lf 3309929)) (node (lf 417827) (lf 5436448781) (lf 141303419363565) (lf 117658213859356))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 8707709976289488437388) (lf 52232641372183) (lf 3547567)) (node (lf 1946329093) (lf 16711590057) (lf 1008928926708908190) (lf 3178821)) (node (lf 51129237069845) (lf 15369543813) (lf 1958123) (lf 3252619)) (node (lf 125905424130181) (lf 7449731143) (lf 2023651) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 12396716465226540220432) (lf 8389615675)) (node (node (lf 918828891648401540) (lf 14227955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719377) (lf 16846119067) (lf 3293467)) (node (lf 954862087519248516) (lf 68723570860085) (lf 15504023779) (lf 3424597)) (node (lf 1302559) (lf 14027382981) (lf 130307497500845) (lf 3506559))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 132506252353681) (lf 140754468946108)) (node (node (lf 10035389090457605734408) (lf 15772418144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1080961229026328744) (lf 68725718556701) (lf 3244331)) (node (lf 86871553228934) (lf 139100905906333) (lf 61029808136231) (lf 3408225)) (node (lf 8191210140627843104910) (lf 1794253) (lf 131407143362735) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 51132995510293) (lf 3162371)) (node (node (lf 14161191059) (lf 16108052592) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 6376054863) (lf 3424567)) (node (lf 120407060603027) (lf 1630403) (lf 8121098341) (lf 3211631)) (node (lf 1466531) (lf 14027432133) (lf 1153054011731837136) (lf 10469859356))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 1540282755446259734) (lf 3227913)) (node (lf 5704425477) (lf 1531963) (lf 1585320401457348688) (lf 3227975)) (node (lf 10478164998020038606860) (lf 8412670172895966150788) (lf 68727060930661) (lf 3449251)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 2056403) (lf 10604077086))))) (node (node (node (node (node (lf 155653) (lf 11274616867) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 16040845519) (lf 1126035161941164210)) (node (node (lf 11342520453) (lf 1597547) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 1108007568553951382) (lf 3457297)) (node (lf 83418980840616371454885892) (lf 12685107379) (lf 141302345490641) (lf 3260747)) (node (lf 103914386186381) (lf 14430101703) (lf 68726792429613) (lf 3375485))) (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 3288670247) (lf 123709085573265) (lf 16846119099)) (node (node (lf 9961593105863934074886) (lf 123159664394326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288670225) (lf 68725718605909) (lf 3522845)) (node (lf 2080563207) (lf 8389107757) (lf 13134568224772871192612) (lf 3408215)) (node (lf 88521357615255) (lf 13289160840) (lf 1957999) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 5704933395) (lf 25636585566)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 105181121531399715324264476) (lf 3178801)) (node (lf 18790662152) (lf 21475328048) (lf 1108016365720846502) (lf 3391845)) (node (lf 123705863954577) (lf 1794243) (lf 62129856946225) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 1531274456545656852) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058197) (lf 123710025195679) (lf 3375425)) (node (lf 837756402579759250) (lf 55531042021381) (lf 1621361844068073512) (lf 3457393)) (node (lf 55528894341157) (lf 1062963875027648652) (lf 1007715) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 62128917192783) (lf 2039929)) (node (node (lf 42333143965709) (lf 16644595832) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 6376104027) (lf 3375385)) (node (lf 99516339626117) (lf 16845889723) (lf 123709957996704) (lf 3211601)) (node (lf 103914386137229) (lf 14430036103) (lf 132507057823949) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 68725987057749) (lf 3309861)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 125909249589412) (lf 3178845)) (node (lf 105014032031895) (lf 745549) (lf 7449927759) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 14430150867) (lf 141304224751841)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 53332690034719) (lf 3375413)) (node (lf 50029859676187) (lf 21475328048) (lf 9076870067985174806694) (lf 3539303)) (node (lf 1335331) (lf 5436448837) (lf 7584194609) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 117112082825364) (lf 3416479)) (node (lf 5704425491) (lf 20804157462) (lf 122610245099679) (lf 3506497)) (node (lf 981886983952621714) (lf 13758931077) (lf 876643) (lf 3391859)) (node (lf 125905692598437) (lf 7449747535) (lf 679987) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 53331750395921) (lf 2056315)) (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 16846151899) (lf 3522841)) (node (lf 810733704834072708) (lf 4094124085) (lf 140752589553824) (lf 3342675)) (node (lf 846764701413228684) (lf 127007486173319) (lf 132507057627309) (lf 3408255))) (node (node (node (lf 11074084997) (lf 16644333688) (lf 11074084997) (lf 11074084997)) (lf 11879653541) (lf 16175079633) (lf 141304224653501)) (node (node (lf 44533509398537) (lf 125359358771296) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833321) (lf 68725987057693) (lf 3424553)) (node (lf 5838659591) (lf 103915996946589) (lf 7449927751) (lf 3293535)) (node (lf 122606218043535) (lf 12175328519692063703106) (lf 132507192058063) (lf 125353990062096))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 14430134419) (lf 141304157634784)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 6510338079) (lf 3522869)) (node (lf 102815008792731) (lf 680003) (lf 8121098343) (lf 3342697)) (node (lf 811043) (lf 6241755205) (lf 141303419363537) (lf 123155772080156))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 1433647) (lf 1540282755446358086) (lf 3358983)) (node (lf 3557007381) (lf 1474728) (lf 1004422578034032798) (lf 3227973)) (node (lf 51131384569883) (lf 125908377247941) (lf 1925347) (lf 3375481)) (node (lf 125906229502117) (lf 7449862223) (lf 2023635) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 15101206735) (lf 1007707)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703087) (lf 1126021967331868826) (lf 3326235)) (node (lf 1237015) (lf 4094074925) (lf 8634112179769926238370) (lf 3473749)) (node (lf 1288046537603203086) (lf 13356277897) (lf 9298240007368016167116) (lf 3539327))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 8855446076609906966672) (lf 139105000063164)) (node (node (lf 97316510998665) (lf 131956428636256) (lf 97316510998665) (lf 97316510998665)) (lf 1080961229026295952) (lf 68725718491165) (lf 3260715)) (node (lf 117657878806662) (lf 851282596235411612) (lf 13208364209366475784230) (lf 3440993)) (node (lf 8191210140627843072142) (lf 1925325) (lf 1080995317913796814) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 1531274456545771588) (lf 3187075)) (node (node (lf 10403111059) (lf 16643981419) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 6376054815) (lf 3506487)) (node (lf 120409073885339) (lf 1728707) (lf 7584129065) (lf 3244399)) (node (lf 1859747) (lf 15906513101) (lf 1153054011731837104) (lf 15771861020))) (node (node (node (lf 9731907719) (lf 15435874371) (lf 9731907719) (lf 9731907719)) (lf 3154436111) (lf 12617996332616565440534) (lf 3211535)) (node (lf 5704687637) (lf 4094124083) (lf 193520556818524) (lf 3342663)) (node (lf 10478164998020038557708) (lf 1630279) (lf 62129722662989) (lf 3506553)) (node (lf 8412526037914533249156) (lf 14966989007) (lf 2056371) (lf 15771877406))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 2751782919) (lf 16040714383) (lf 16712130791)) (node (node (lf 11342585993) (lf 16107044931) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 1108003719927611542) (lf 3522833)) (node (lf 99516339626131) (lf 12685107355) (lf 141302345490593) (lf 3293515)) (node (lf 88521223348365) (lf 15503843527) (lf 110016382146554406048989228) (lf 3391869))) (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 2751782921) (lf 132505178595473) (lf 2072701)) (node (node (lf 9961593105864873598982) (lf 125358687682646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7583703081) (lf 51133398294557) (lf 3359007)) (node (lf 253975) (lf 8389107741) (lf 130307497435301) (lf 3424599)) (node (lf 88521357615247) (lf 13960265864) (lf 7584211047) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 6107619411) (lf 25636487262)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 1826911) (lf 3211569)) (node (lf 18790645768) (lf 2621500) (lf 1071983720075411622) (lf 3457381)) (node (lf 123705863938193) (lf 1925339) (lf 7584210993) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 14295908548) (lf 3318163)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 123710025162959) (lf 3408193)) (node (lf 981871590655615122) (lf 11953940561512599404548) (lf 1925227) (lf 3482023)) (node (lf 55528894275589) (lf 1695823) (lf 1007699) (lf 10940039198)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 53331750412305) (lf 3080313)) (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 6241869851) (lf 3408153)) (node (lf 117108525670533) (lf 12550824091) (lf 140752589668512) (lf 3293521)) (node (lf 6936696433977169445004) (lf 15503777927) (lf 132507057823917) (lf 3539325))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (lf 11342766245) (lf 132506252353741) (lf 1711436586065559612)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 53332555767837) (lf 3211559)) (node (lf 712727) (lf 103916399665309) (lf 1062975421309026468) (lf 3277149)) (node (lf 122606218076311) (lf 647235) (lf 7449927727) (lf 116557896908816))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 14698586323) (lf 141304224686305)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 53332690001999) (lf 3391797)) (node (lf 10404369013426366930962) (lf 1597507) (lf 7584145509) (lf 3211625)) (node (lf 303139) (lf 6241787981) (lf 7583965233) (lf 13087506460))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 14295793812) (lf 3449251)) (node (lf 29139004465171) (lf 170427658059798) (lf 122609976598687) (lf 3522881)) (node (lf 1286173) (lf 15369674949) (lf 1007723) (lf 3506547)) (node (lf 99517145063557) (lf 5436465167) (lf 1666398938913718322) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 62127843418129) (lf 1024123)) (node (node (lf 112711552966797) (lf 125358553464916) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 14967070875) (lf 3244315)) (node (lf 954862087519248530) (lf 4094124061) (lf 1859683) (lf 3375445)) (node (lf 846763051944411276) (lf 127008023044231) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 13221568645) (lf 16912449571) (lf 13221568645) (lf 13221568645)) (lf 11342749833) (lf 15101206673) (lf 140754468946156)) (node (node (lf 10035389073414974177288) (lf 126458870415456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030800529) (lf 68725718556749) (lf 3162411)) (node (lf 118208171532435) (lf 139100905971885) (lf 7449927719) (lf 3318163)) (node (lf 7010483411371519295630) (lf 1695949) (lf 132507192058031) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 14698569875) (lf 141304157569248)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125476) (lf 6376087639) (lf 3359031)) (node (lf 120407194837147) (lf 811075) (lf 7584145449) (lf 3309933)) (node (lf 1351843) (lf 7315497029) (lf 141303419347153) (lf 125354795368476))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 1540282755446358038) (lf 3383707)) (node (lf 5704491029) (lf 2031796) (lf 1843297) (lf 3260741)) (node (lf 10478164980977407000588) (lf 125907840311429) (lf 2056427) (lf 3408249)) (node (lf 125906229436549) (lf 6375989263) (lf 2023603) (lf 125354929586206)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 16174948559) (lf 1007675)) (node (node (lf 1171471) (lf 131955623329876) (lf 1171471) (lf 1171471)) (lf 3288703017) (lf 53332555817045) (lf 3391773)) (node (lf 2080563219) (lf 4094074909) (lf 1876069) (lf 3490133)) (node (lf 1288081172555055126) (lf 13960265924) (lf 8855504637150434525356) (lf 85771570872336))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 876591) (lf 1728595) (lf 140754468831420)) (node (node (lf 114908697043081) (lf 136354475212896) (lf 114908697043081) (lf 114908697043081)) (lf 1080961228892078224) (lf 105181121531399715726983196) (lf 3309867)) (node (lf 153933104447496) (lf 1135011022429847708) (lf 127008828350631) (lf 3490145)) (node (lf 8191210140077751713934) (lf 1695939) (lf 1080995317913600174) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 1531274456545771540) (lf 3227907)) (node (node (lf 14161207443) (lf 16644923512) (lf 14161207443) (lf 14161207443)) (lf 12148170917) (lf 6375989279) (lf 3522871)) (node (lf 102815008776339) (lf 1859779) (lf 8120999977) (lf 3285391)) (node (lf 1351717) (lf 15906480325) (lf 1085498367919390896) (lf 131951865233436))) (node (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 135804653068439) (lf 3244303)) (node (lf 29139004465157) (lf 4094124059) (lf 1585320401457348688) (lf 3162443)) (node (lf 88521223397525) (lf 56630687948871) (lf 68727060930637) (lf 3539321)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 1859795) (lf 131951999451166))))) (node (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 6912548903) (lf 8781650092566125265038) (lf 16712130775)) (node (node (lf 756683911430455428) (lf 16107724912) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 1108007568553853078) (lf 3277077)) (node (lf 117108525670547) (lf 16845873339) (lf 141302345375905) (lf 3342667)) (node (lf 103914654638229) (lf 13893165191) (lf 110016824881924623630434348) (lf 3416479))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15101206733) (lf 68727732019293)) (node (node (lf 87420906365063) (lf 126458199326806) (lf 87420906365063) (lf 87420906365063)) (lf 7583703057) (lf 68725718605853) (lf 3490079)) (node (lf 5838725143) (lf 68723570810909) (lf 129757741859012) (lf 3490135)) (node (lf 122606352326811) (lf 13960249480) (lf 7584211023) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 5839151123) (lf 210014909087838)) (node (node (lf 7674638247921714299016) (lf 131956697071716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483379) (lf 53332690034775) (lf 3309873)) (node (lf 1269787) (lf 21475328048) (lf 1108012517094375590) (lf 3424615)) (node (lf 88521290514576) (lf 1053962173398220994) (lf 62129856716849) (lf 92369446043676))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14295908500) (lf 3326211)) (node (node (lf 1946329107) (lf 138555109113976) (lf 1946329107) (lf 1946329107)) (lf 846776247694688404) (lf 123710025162911) (lf 3440961)) (node (lf 981886983952629915) (lf 14295867589) (lf 893035) (lf 3539313)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 1007667) (lf 92369580261406)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 62127843434513) (lf 17249018103)) (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 6376087635) (lf 3424537)) (node (lf 117110136348821) (lf 16845856923) (lf 1153045214564843680) (lf 3162451)) (node (lf 720662262378037388) (lf 127008023109831) (lf 139104396091597) (lf 3359103))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (lf 11879653543) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 68725987057741) (lf 3227943)) (node (lf 5838659603) (lf 139100906021045) (lf 129757741613220) (lf 3293533)) (node (lf 105014032031887) (lf 745551) (lf 7449731119) (lf 117657408552976))) (node (node (node (lf 2617368583) (lf 136350717116456) (lf 2617368583) (lf 2617368583)) (lf 1532067) (lf 14295916691) (lf 141303956250849)) (node (node (lf 1543675923) (lf 15772467302) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 6510338135) (lf 3424565)) (node (lf 10404369013426501148690) (lf 565315) (lf 8121016421) (lf 3228009)) (node (lf 319523) (lf 7315529805) (lf 13577312605488510795824) (lf 116558702215196))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 15906218125) (lf 1761367) (lf 3514795)) (node (lf 46732801122323) (lf 20804059158) (lf 1008928926708973774) (lf 3547567)) (node (lf 33537051025429) (lf 14295801989) (lf 1941739) (lf 3539315)) (node (lf 125906229469349) (lf 6375989319) (lf 2056439) (lf 116558836432926)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 62128917192721) (lf 8389615707)) (node (node (lf 918820095555379332) (lf 126458065109076) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719401) (lf 14698569883) (lf 3277083)) (node (lf 954862087049461892) (lf 8389107771) (lf 6913040483) (lf 3391829)) (node (lf 846764701413179532) (lf 8486466157489704943750) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 10000375941) (lf 16912769148) (lf 10000375941) (lf 10000375941)) (lf 11879653513) (lf 16174948497) (lf 1153060609606910140)) (node (node (lf 10035389090457605750792) (lf 15033262176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 797232803100295312) (lf 51132995575837) (lf 3195179)) (node (lf 118208171532423) (lf 139100905971869) (lf 6912794663) (lf 3375457)) (node (lf 8191075032088930599054) (lf 1679555) (lf 132507191861423) (lf 9664552976))) (node (node (node (lf 79187223900077411688054791) (lf 116560312827956) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094042157) (lf 1744981) (lf 141303889133792)) (node (node (lf 12013707411) (lf 16107044971) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125460) (lf 6376087583) (lf 3408183)) (node (lf 102814874558611) (lf 1614019) (lf 8121016361) (lf 3342701)) (node (lf 1368227) (lf 7315628109) (lf 141303419117745) (lf 126454307012636))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 3288719375) (lf 1540278906820018198) (lf 3178761)) (node (lf 3556941829) (lf 2031784) (lf 53332690051153) (lf 3293509)) (node (lf 10478164998020038606868) (lf 125908377182341) (lf 1941613) (lf 3424633)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 2056419) (lf 126454441230366)))) (node (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 14027448465) (lf 16980599003)) (node (node (lf 43432789811215) (lf 136353669906516) (lf 43432789811215) (lf 43432789811215)) (lf 3288702993) (lf 68725987057755) (lf 3440925)) (node (lf 188435) (lf 8389107765) (lf 7315693637) (lf 3539285)) (node (lf 1288081172555055118) (lf 114362498449544) (lf 9298240007368015970476) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 5839167571) (lf 210014909087838)) (node (node (lf 114910844559501) (lf 138553498501216) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 18790662164) (lf 12819316910) (lf 131407143297191) (lf 3514795)) (node (lf 88521357631633) (lf 1794255) (lf 1076488969238724782) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 12013756563) (lf 16912449643) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 120407194820755) (lf 1613893) (lf 8121098281) (lf 3309935)) (node (lf 29140078370853) (lf 13758931085) (lf 1153054011731607728) (lf 136349911810076))) (node (node (node (lf 92918464454789) (lf 876611) (lf 92918464454789) (lf 92918464454789)) (lf 11142328842871013425166) (lf 1108007568553951430) (lf 3293455)) (node (lf 46732801187861) (lf 8254890043) (lf 193520556818512) (lf 3195211)) (node (lf 103914654638235) (lf 56630687883271) (lf 68727060930605) (lf 3187075)) (node (lf 1368103) (lf 14966972615) (lf 1859763) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a634787790e75 0x11d2475c6150c85 0x179422d48ed887e 0x179432148ef8c52) (w 0x6ec033840691e3 0xa0c143816b09d2 0x1e1c3a148f38496 0x19d439084788e87)) (q (w 0x23de0a188f58d16 0xb5a04cc3df0131 0x23ee16088f981f6 0x1b5247ec7910e41) (w 0x240634588ff8f22 0x240e160813f05d6 0x134c475490581f6 0x24263c38784920f))) (q (q (w 0x242e27d86290e72 0x2a486c3df0329 0x4fa487c07100ea 0x16943204911825a) (w 0x245647e868a9227 0x245e32185e705d5 0x19b433787950db6 0xf1a48cc7250e4e)) (q (w 0x11d248dc4e909c6 0x41c00f491d8bd6 0x247e2328467007e 0x18d4490c5f908cd) (w 0x249616082ea9247 0x10fc22e49278262 0x24ae3c8878e9253 0x246423a492d8f06)))) (q (q (q (w 0x24be21f813109b6 0x120624085f3090d 0x11a2243c4e50706 0x24ce088893186de) (w 0x86a49ac0f305ad 0x1e3c32249378512 0x162444a49398cea 0x1a7249dc89d1142)) (q (w 0x1dca34ec7390f0e 0x24f6306878f0f22 0x24fe36787790d3d 0x1bfa4a0c7870dc9) (w 0x10cc28449438f02 0x251e3c88736928b 0x252e27f89498f1e 0x1da633a87690bd9))) (q (q (w 0x1b8c33a878f0c85 0x253e3bc86ce929b 0x1b2a4a8c38b00d5 0x1e1c38b495391fe) (w 0x149a4abc73912ab 0x1ddc30649598b12 0x251c390495b8cda 0x24e649c8736928f)) (q (w 0x1cf24aec3890a8d 0x257e375873d8e7e 0x2504366496189fe 0x19ac36682d892c7) (w 0x259e1c4848492cb 0x1c624b4c6150c7d 0x1b4416c496b8ef2 0x120a4b6c71d0cde))))) (q (q (q (q (w 0x179431f496f89ce 0x25ce337879892e3 0x1c5c33587390a01 0x25de4ad873a92eb) (w 0x19024bcc36708c9 0x2314129497b8c2a 0x25f60ea81e903de 0x1b8a4bfc38b0901)) (q (w 0x1dd430649818f22 0x261638b866b1307 0xd244adc95b0dcd 0x26262a788b2930f) (w 0xd224c5c4330749 0x26363c786750dc6 0x23fc371498f8c82 0x264e1a482e91323))) (q (q (w 0x144a4cac36708d9 0xb0416c49978866 0x5d434e85009333 0x266e2f386408d3b) (w 0x1a824cec5890c79 0x25dc27f46a18cde 0x1af439a8704933f 0x7a4d0c23f0766)) (q (w 0xe2c00f49a38212 0x19b438c8462934b 0x5d625681750d3e 0x1a7e11f86690d7d) (w 0x11ca35fc44b08cd 0xcdc31c49a791e2 0x26ae26784fe9353 0x26b627e894911d5)))) (q (q (q (w 0xe924d7c5a50c89 0x1b324d8c3a307b2 0x222c00f49b38f0e 0x163c31e488b9066) (w 0x1c7439f86d0936b 0x25b64b6845e936f 0xe2c24249b98582 0x26064c0878e9377)) (q (w 0x118a4dec98d0c89 0x1cfc38e497592ea 0x26de4db845e937f 0x1dda4d2c3591349) (w 0x270e37389c18ef2 0x183422f89550ee9 0x22ea4e3c43f138b 0x186c32149c98a9a))) (q (q (w 0x27362f386429397 0x117a4e7c61f0935 0x1af411f49d18bd6 0x275620085be93a7) (w 0x126a4ebc3dd0bb1 0x244a4ecc45502b2 0x17bc31c49db931a 0x277e478847493bb)) (q (w 0x1fb63f287ed003d 0x1e224f0c9910689 0x1de43c4494f929e 0x27964a7862c93c7) (w 0xd124d1c1111345 0x1b3433589e78dca 0xb044f5c2d713d3 0x27be259862c93db)))))) (q (q (q (q (q (w 0x3cc4f8c31d13d9 0xf1a4fac85913e7 0x268c233844d132a 0x268e45581d713ea) (w 0x7c1b3810d08d9 0x247c226844f078e 0x27d61528992923f 0x22924fbc649115a)) (q (w 0x7740f085770a52 0x1b343c282d50c62 0xc7c1a286e50cd6 0xb044fb88b10956) (w 0x27ee30a862c93f3 0x18aa4fec2950695 0x1e0a4ffc5770c2a 0x13143214a0191fe))) (q (q (w 0x281637183449407 0x1e12503c9e105d1 0x282e1a28a099282 0xffc506c49509dd) (w 0x1ca2507c1bb036a 0x284636e847b0ce2 0x180a509c36d0a55 0x133c2394a158c46)) (q (w 0x286633a8721142f 0x16c41d989430eb1 0x1e5439389a68eb3 0x1b6436d866d0cde) (w 0x1c924d3c4cf05d2 0x28763ca8a1b8ef2 0x17ac50fc64308e6 0x269e26789a70bce)))) (q (q (q (w 0x1e5436cc7790db1 0x288e32182e91443 0x1ae4512c7710cb9 0x9a42cf4a278016) (w 0x94a514c5270a56 0x1de43594a2b866a 0x28ae1978a2a945b 0xecc0058a250e01)) (q (w 0x28be3b88700944b 0x126a518ca190e29 0x16542934a3382aa 0x28de2ca8528946b) (w 0x28e616786210c05 0x94a51dc2c105d1 0xcfa19cc3310672 0xc260dd81b70612))) (q (q (w 0xba2333c6690ccd 0x28f622d86698bd6 0x1c9a51fc35f0a4d 0x290e36d8a418e7e) (w 0x7fc522c37b134d 0x19b43ca88ea948f 0x10fc23987258e4a 0x292e30a86289493)) (q (w 0x1244526c61f0c05 0x181430844ef89de 0x29460ee82d8949f 0xd12529c7830c59) (w 0x18b252ac4fb12be 0xc7c4f54a0b9416 0x296607d8a578582 0x296e33a86d51475))))) (q (q (q (q (w 0x98e2ef82630bb1 0x168252ec2a50691 0x862131c5d904c6 0x18aa52fc281045e) (w 0xc7c1a58a619412 0x299618f8a0694c7 0x18aa521ca4305d9 0x170c3154a678afe)) (q (w 0x1a4e338869294d3 0x1f22535c55b1139 0x25ac3c44a6d81ea 0xd7c314846312d7) (w 0x29be294852b0aee 0x1c7431685e508b9 0x1b44336866f0f12 0x197400546cf8d9e))) (q (q (w 0x1172538c65f0e3b 0x1e242f5866d0e32 0x29ce367862d05ae 0x15dc2bc85271149) (w 0x10fc518845c94eb 0xb642f5845c9463 0x18a253bc6cd0e2e 0x22b253cc45b0a3e)) (q (w 0x29744204a7594ea 0x179c1764a7b934e 0x29fe03b814294fb 0x19b436a87191479) (w 0x2a063c187890cea 0x29ca541c4511429 0x1772542c0fb063e 0x140431484090aee)))) (q (q (q (w 0x19b439c8789150f 0x12ac38b87190cd6 0x1cdc3c18a868e33 0xf543144a878956) (w 0x2a2614a834887ab 0x118a543c6e3150e 0x19c436e4a8b81ca 0x2a3610982528dbb)) (q (w 0x1b4a4ccc0fb1331 0x289c11f46718ce2 0x289e2bb86288da7 0x1b3e2f386cf05ad) (w 0x2a16542831f01f6 0x1ae411f4a8f9072 0x2a4e38083b29523 0xcce199832d04a5))) (q (q (w 0x1e1422d85e50c59 0x1d8a54ac66b0e2e 0x114c51c47638eca 0x1b343c3868c9473) (w 0x2a6607d82d8952f 0x29b254dc1251209 0x37c1684a6d81f6 0x1e3c4e682e8953b)) (q (w 0x1cdc54fc6750daa 0xafc4c94aa189fe 0x2a9637383489547 0xbba553c5970a51) (w 0x24040a24aa9824a 0x50a555c0fb1476 0x2abe1778aad9202 0x117c558c9550d19))))))) (q (q (q (q (q (q (w 0x2a55ac1451567 0x200255bc65b0cb2 0x12b422e4ab99536 0x2af62ad88ca9577) (w 0x19bc55fc6db05dd 0x4b423b866f8e4e 0x10fc0ff837b1583 0x11da561c3891162)) (q (w 0x10fc0968911122a 0x1c9c4b9863e958b 0x179c50b83eb0e4f 0x7842668a9909fe) (w 0x1bc438083650766 0x196432e865b0cbe 0x1c403a81210016 0x1cdc0a2813f08be))) (q (q (w 0x10fc34586cb0e2a 0x25ce24e84a901f6 0x13ea563c43f142d 0x290c23b4ac9895a) (w 0x29262678a489487 0x2b2e22e8ab1027d 0x2a62524c37b1491 0x2a1a566c1cd03a2)) (q (w 0x13d432a82e911fe 0x29641788858950f 0x2b3e1c48ac31492 0x19ac45686e514b9) (w 0x17ac22e87170e32 0x243a38cc4ab0bce 0x2b4609f8145023e 0xa0438c8615150d)))) (q (q (q (w 0x75c56782191082 0x292429f806903fe 0x1c661c48ac3149e 0x862543c3250689) (w 0x27ea567c1d705e2 0x1b943358ad38f0a 0x116a56bc34515ab 0xecc53a844106be)) (q (w 0x21bc2bb83cf0bba 0x18a253ac4091152 0x14041fa8a7514fa 0x1b5439d805709f6) (w 0x1a3c33a866d0ce6 0x2c09481430d16 0x199432e8705121e 0x8fc35c86bd0cbe))) (q (q (w 0x1e145698323062e 0x205c43784ab0e2e 0x4a40a140579152 0x1974487800b0ccb) (w 0xc5c11f86b90cbe 0x1a3437283450646 0x84c42080570cd6 0x3e456782730502)) (q (w 0x296442c871901d6 0x292443788171152 0x14fc03481ff06f6 0x15e56183890a7a) (w 0x9432d867700f1 0x19ac11f8a770d6a 0xc4c18d82a70536 0x281c4c986d70252))))) (q (q (q (q (w 0x27e41748aab120a 0x205c45488ad0582 0x14f40ff837b1462 0x235a29fc0fb0c92) (w 0x1bc41b289730ab6 0x2b3400586590cb6 0x4fc090812b0d96 0x51401384a9069e)) (q (w 0x3ec38a845f0d16 0x235c1d94673887e 0x19cc03c8417081a 0x196c32f86770e02) (w 0xd3c00586590cba 0x13fc090812b004e 0x4fc0a28acd08be 0x1a2c36587150e6e))) (q (q (w 0x133c50b87210cea 0x3ec324837b087e 0x14fe29f849d0952 0x266432f80250e39) (w 0x19d411f86cb0d72 0x4a4189831b0536 0x281c4c986d5023e 0xb041748aab120a)) (q (w 0x19ce3bc868e8cb3 0x1ae609f868f8dce 0x205c45486591159 0x19240ff853f10de) (w 0xdec4d388588a7f 0x171c280465983fe 0x19ac37287390692 0x179c22e86410e2e)))) (q (q (q (w 0x291c45681ff05d2 0x12b402b86490712 0x19a43c786d501ea 0x8aa35ec6d503fe) (w 0x2b4403c422b83ba 0x196c32f86770cba 0x105c1d986fd0e02 0x9c26884c90822)) (q (w 0x118c27d8501008e 0x1c5439b813f028a 0x3d435e86750d16 0x22a440b886f095a) (w 0x19241c48a47115a 0x1dc115465b80ae 0x6fc0be87af05ce 0x46c3f881bb037a))) (q (q (w 0x1b5435982ef1552 0xafc33a866d09de 0xa2437186e7070a 0x29ec15289f70516) (w 0xcdc17888410432 0x291c456865b0fa2 0xdec324853f0cb2 0x7fc0eb84f50c0a)) (q (w 0xe2402b853d00d2 0x5f60eb8a5e80af 0x1842277c9410e2d 0xb6202bc60500ae) (w 0x224229ec145152e 0x7fc1bd89a70712 0x1b40a1405780ae 0x196607284668a7f)))))) (q (q (q (q (q (w 0x231232dc9a30fa1 0x269c455465d8ab6 0x19b62e384fe8cbf 0x197c48f8a450cb5) (w 0xdec1ac8389070a 0x15c03481ff03ae 0x11dc2f582ec80af 0x197e1bb852a8cb7)) (q (w 0x50a359c5eb08ed 0x51235ec34b0d1e 0x1b54176470181ee 0x131424146758cea) (w 0x1c5e0a881908dab 0xb5c38cc5e70c59 0x19ac36687850e3b 0x11e44a384fe8cd7))) (q (q (w 0x1c861bb846c8d9b 0x2b5a3c2c4cf1081 0x1b4438e478f864a 0x257c280471d8f16) (w 0x1ff248fc349121f 0x29ac44a49418ab6 0x257e0aa8190928f 0x18a24b9c9e905a9)) (q (w 0x112c24149a38af2 0xecc4a18730934f 0x250e151834a8e63 0xbba4f4c95305ad) (w 0x142a4fbc3491322 0xf7429449f989ce 0x3d45624a318a56 0x291e2258468948b)))) (q (q (q (w 0x190a524c3250695 0x12e45394a5f89b6 0x25ac3164a6b864e 0x4945568aa892d7) (w 0x12e44b5845c94eb 0x169431f496b8c2a 0x5240a589a094ef 0x181428c85468293)) (q (w 0x29ee272847e8297 0x29f622884e108fd 0x268254bc4010b79 0x23aa555c5ab0b5a) (w 0x109c2894aad89b6 0x218c48d87e89587 0x1d943a4491b90aa 0x2b3e270850c8e93))) (q (q (w 0x1d12568c5790c55 0x278c3bb47458eca 0x23f43b947778c5a 0x287650e88ec93c7) (w 0x225a569c5890c6d 0x2ab256cc89d0b4a 0x287609884db143a 0x177a56dc05f0a8d)) (q (w 0xf8404d4add8866 0x199e333800a8137 0x151a56fc4e10901 0x2b8e28c8ae18c12) (w 0x2b962af855d118d 0xe92573c0a70195 0x290423d4ae9871a 0xa8c3dd4aeb8f32))))) (q (q (q (q (w 0x1bbc3764aed854a 0x2bbe01c81968ddb 0x25aa578c0ad080d 0x1d1a4b5c0f5087e) (w 0xda429347478ef2 0x155446947798b16 0x2bd628c854095e7 0x262a354c6ef0d51)) (q (w 0xc943eb4af7871a 0x28bc3794af991aa 0x2ab2379c3650766 0x99c0fc498d931a) (w 0xec04c40398072 0xe60ea80388133 0x16fa133c1d905a1 0x15c42dd42d18ae2))) (q (q (w 0xe5e1ac83968b77 0xde228dc35d0a35 0x75c10c437986ae 0x86e0eb821a8433) (w 0x166a2dec5710b79 0x15bc2ce459b8ade 0x167e2b7859e8b3b 0x7e22d0c56f0b41)) (q (w 0x7540fb41f983aa 0x7ee0ea81fa83ef 0x24da0fec1d503f9 0x15c44ea45bf83ae) (w 0x27563038610926f 0x2a5a517c30d1539 0x159c2c34a978ae2 0x16162b385848b0f)))) (q (q (q (w 0x1122107c1cf041d 0xd3c1b2444986a6 0xe061a8838086cb 0x79a2d8c5690b61) (w 0x4c417741e7839a 0x29ae07f8a6a953b 0x23ca555c5691555 0x198c0054285850a)) (q (w 0x2e330800a8cc7 0x8fa330c6b5047d 0x1aec11f46b58d6e 0x9fe360827e847f) (w 0xeca35bc6fd0765 0x1c0c1d946bb8dfe 0x1bf638283b28d83 0x11221d9c7070765))) (q (q (w 0x1c4c22446ff8e22 0x112638784488e07 0x17b2382c76b0bd9 0x1db42f647078ede) (w 0x1a963c886a48bdb 0x1c1213fc79104fd 0x1d9434147058f0e 0x1a4639f86908d07)) (q (w 0x1a8a353c73f0d4d 0x1bbc34246a38dde 0x19863bf86608d0b 0x112235bc77f0d6d) (w 0x1e0435a44498efe 0x1aee3c086ba8d6b 0x1aba33cc7710cf1 0x1dc437c46af8ee2)))))))) (q (q (q (q (q (q (q (w 0x1be63b8874e8ddf 0x1bd237fc7710dfd 0x1d7400546f58eba 0x8fe3ae823e8017) (w 0x19fa360c75d0d81 0x1cd434c467f8e6a 0x1bde39a86f68d33 0x1cba386c7350e19)) (q (w 0x1cd4399470f8e6a 0x198e39a86628e23 0x1a0237ec7350df9 0x1b8434d46818dc2) (w 0x1a2637086888d37 0x7a364c6e10d91 0xd6c00f43bd877a 0xd5e1ab801e86b7))) (q (q (w 0x7a370c80d003d 0xd3400f47139106 0xd661ac801e869b 0x7a1aec35d003d) (w 0xf0c00f43b7876e 0x1cbe41e801e8787 0x7a399c879003d 0x223c00f473590da)) (q (w 0x1d3e443801e8e7f 0x7a3aec871003d 0x21d400f476590fa 0x1db642a801e8ed7) (w 0x7a3b7c7ab003d 0x741e3401f8f9a 0x1dc640883c6803b 0xf1a009c013078d)))) (q (q (q (w 0x20ac3b840198032 0x146e0ed851a878f 0x1b823b8c1d9145d 0x20a438941cb8396) (w 0xd36407834c8dc3 0x1cba1aec1db06b9 0x20843994713900a 0x1cce40a87348e5f)) (q (w 0x1d3a39ac8370e7d 0x20643ae473f905e 0x1d7641287648e9f 0x1db23b2c81d0ed5) (w 0x1e8c3b7476b9012 0x7e3e2801e8edb 0xd6a142c0150509 0x119c236844f06de))) (q (q (w 0xc7418f87e08edf 0x10cc1b683a68eff 0x6400e888a8f03 0xe9a3c3c8dd0026) (w 0xbaa3c8c43306e2 0x1eae3cd87a38dba 0x1f162ce826d0c71 0x119c23683dd0bf2)) (q (w 0x270c1a247cd9246 0x169442f480d8c1a 0x156442e481190ca 0x1564472482990ca) (w 0x156444e483d9196 0x15644684855912a 0xc943e4486d8a9e 0x1f1431a4871863e))))) (q (q (q (q (w 0x21d621085088f8b 0x190243cc91911d9 0x1104512487d8b46 0x3d44ba48838886) (w 0x2ac42314887895a 0x3d4479c145111f 0x274416b4923895a 0x29ca4bac9b312aa)) (q (w 0x82436946cf8d9e 0x47c53842038406 0x270e26489ca8413 0x272e20584110765) (w 0x18ea4e8c1050e65 0xb9c2ce8a258bf6 0x65c01c808f0122 0x29ce2fc8484945f))) (q (q (w 0x51257dc5c70c89 0x132c27d4afd81e2 0x2bfe152834a8997 0x187c27584511465) (w 0x114c09a80e29603 0x2c0e0828151059a 0x3e407581290ccd 0x4fa582c1450286)) (q (w 0x199a583c11f01d6 0x2c1c582807500e2 0x12a426883b2960b 0x2c144e5850109fe) (w 0x25264a484fa960f 0x2c2624e84c91386 0x47c585c2c905d5 0x2c3e072845e961b)))) (q (q (q (w 0x156c4644b1192aa 0x132427d4b138abe 0x12742654b15893a 0x3ac08e813e8997) (w 0x24ac478845c962f 0x13ec39c873712aa 0x2c6e2f582ea9633 0x1a2c4aa88ff08ba)) (q (w 0x2c76092813f0d1a 0x1b7a58fc6210c71 0x1a1a195c32b047e 0x43c233400b8016) (w 0x2c8626986448dbf 0x2c8e08481110699 0x1214262811b122d 0x13ac3c34b2588fe))) (q (q (w 0x2ca62418b2789da 0xba2595c0e70cc5 0x2040664b2d8bce 0x1ec5734b2f811a) (w 0x2cc6208850095cf 0x2cce03881230285 0x1f5a104c1290411 0x4941754b358712)) (q (w 0x25fe09b897e966f 0x67459083f70291 0x1b6435387950342 0x1a2a0a4c4d30db6) (w 0x179c09e86431256 0x52455482eb0442 0x494258846701ca 0x1aa40ce414989a6)))))) (q (q (q (q (q (w 0x245a59cc79b07ef 0x1cdc36e89179256 0x2cf627e8b3b8e82 0x237a59fc4ab0a01) (w 0x2d062b3856d0c56 0x18a25a1c61515a1 0x4dc4dd4b458ada 0x2d1e16387049377)) (q (w 0x18b25a4c4ed0901 0x2b9c4454b4b8c32 0x24245254b4d965e 0x2d462bc8a4a969f) (w 0x2d4e09a81371115 0x116a5aac2790c81 0x19125abc353069e 0x2cb45aa4b5984f2))) (q (q (w 0x1adc3844b2d84ea 0xe2423f47098832 0x9642c34b5b8c12 0x1b2636483b28b0f) (w 0x2d125aec27505dd 0x95c3184b458ace 0x2d2e18b8b4a96bf 0x512005c00b0205)) (q (w 0x220a5b0c07501f2 0x2d5c22e846306c2 0x2b861c48ae096c7 0x1cb407580e70981) (w 0x39e54986c114e2 0x2d9617385fb0c71 0x159c2c3869f0ead 0x15b42b4863e8b0f)))) (q (q (q (w 0x2d9e30e86428eaf 0x6725b4c2770341 0xe242a04b6b829a 0x13fc1f5863e96db) (w 0x112c36f4b6f89a2 0x2dce1f684fe96e3 0x1f025bac04106ad 0x2dde3f787c196e2)) (q (w 0x4fa5bcc3170689 0x1c43324b7b8cb2 0x7400c872e8ccb 0x9645af4b7d8026) (w 0x2dfe225896696bf 0xde25c0c691027d 0x2dd25c1c3a107be 0x13142404b7583aa))) (q (q (w 0x13443214b858236 0x2e2630e8640970f 0x10942d9838f080d 0xd62212c4ed015a) (w 0xf3c4774b8b803a 0x1d542c24b8d8796 0x1d842d84b8f8dfa 0x2e4e009872e9723)) (q (w 0x2d845998b170da5 0xa5c376869316f2 0xfa44d046d3853a 0x13ec2658b4b171a) (w 0x1c7c3a0878d0a02 0x12ac14e82970da6 0x1b4e10e82f68997 0x1d045cac6ed0691))))) (q (q (q (q (w 0x26825cbc4ab09f6 0x2dbc3148501079e 0x2c5430a84ab0646 0xa5c14e89d29733) (w 0x4c00c874e9737 0x2d325cec8ab003a 0x28245bc4b4d837e 0x25243214a099696)) (q (w 0x2e863768344973f 0x190a5d1c94d0689 0x110422d4ba58f36 0x19cc3738344974f) (w 0x1a3e34781449753 0x28a5d5c6210c75 0x198c5cd4bad8cf6 0xa5c14e8148975f))) (q (q (w 0x2d4c59384808293 0x245e47f89169763 0x2ed61a48bb38dc6 0x191c33f875f0b61) (w 0x81c10085e70146 0x68455482eb009e 0x1a2c35288ff1256 0x23ca027c1250286)) (q (w 0x112c5ad464781f2 0x2ede1c483a48cff 0x2ee620e84290f0d 0x241a5ddc55111a5) (w 0x4f25decaa91442 0x241c3cd86930cb2 0x2f064da8786977f 0x134c265c4cb172d)))) (q (q (q (w 0x2f0e32489d4972f 0x1b741a482211551 0x242453c4bc58dda 0x1b942f58a7992aa) (w 0x8a411283491326 0x25244754bc78c2a 0x2f1e2558bc69293 0x2c325e4c3e909f5)) (q (w 0x29c45828bcb9202 0x2eba582ca930766 0x1b745bc8349161a 0x2ebe475879b0dda) (w 0x232a5e6c5b50a91 0x207c4618649172e 0x1a3c1a44b9790ee 0x2c5c5b08a70979f))) (q (q (w 0xcdc3ed4b179666 0x2cce00c8b748fb7 0x282a5e8c2230691 0xd12505c4b3064a) (w 0x132437e4a6194c2 0x28845864bd389a2 0x240648082ee97ab 0x2f5e26884c91525)) (q (w 0x8245388bcb0285 0x18741638a229797 0xd845e58bd71522 0x2f2e557812906c6) (w 0x2f661b183611609 0x18a407c85811609 0x12ac30a88f31502 0x2c24557812917b2))))))) (q (q (q (q (q (q (w 0x2a061e48b0491e7 0x2f6e2d983850a91 0x2ebe58c80f9175d 0x1a9439d8b730341) (w 0x4940a1868b0ce6 0x12b407a8b1896e7 0x19cc1518aa497bb 0x4945b98143009e)) (q (w 0x231400c8b92809f 0x2e4e3cd864496e7 0x26d25d7c4ab175d 0x2c125efc649066e) (w 0x2c1658a84fb0952 0x14025f0c4ab09f5 0x2f962548be38826 0x5145f3c8e909fd))) (q (q (w 0x12242fe854697d3 0x43c088801e97d7 0xe0c1c58b8a97db 0x114c278847e9717) (w 0xde43f683b50772 0x2edc1ce807b0102 0x1f042a887f70712 0x1fd430384f5086e)) (q (w 0x282a3e0c7f51282 0x19244008bef8c2a 0x1fd43cf87c11282 0xb9c01c818c8f83) (w 0x106438689d297e3 0xb1c2c0858307da 0x6845a2862909fa 0x1aa4484873d05d6)))) (q (q (q (w 0x1e6c3c987990dba 0x2ef447581cf0402 0x1c3609284d30c2a 0x23ac3cd8bc5177d) (w 0x49422584d30fc2 0x2f425f9cb71177f 0x2ef4475879b0dda 0x154446a4bd189a6)) (q (w 0x2f44027806d176e 0x22525e8c4d30b82 0x1edc2654b97972e 0x1e843d687bf0f52) (w 0x2fcc5cb8bd1086e 0x1b4c3e0864909a6 0x7400c873e8997 0x2cd45924bd191b2))) (q (q (w 0x1b8c2d288ff1256 0x1f741528349137a 0x181c22584d30dbe 0x13fc1f58b20964b) (w 0x2f143a0879b160a 0x2274027807500e2 0x134c44288d7105a 0x2fce1528bb4960b)) (q (w 0x2c1609284d3160a 0x1b4c3e084cb164a 0x2c9647f82ea8997 0x12cc3864bf58dc6) (w 0x6740b7813c8e1b 0x5be09286a9178a 0x2f161f585510b61 0x52434f84fd0ec2))))) (q (q (q (q (w 0x1c3446f8835111a 0xa5c19083150e6e 0x5bc3cd8b210692 0x245c34586e3068a) (w 0x232a5fbc4d3024a 0x1b8c1a28bf7064a 0x192409284d3122e 0x4241ac4bf78b82)) (q (w 0x1d845e28b2097f3 0x52434f879b09fa 0xc54190816f052e 0x1a2c39b83450692) (w 0x20b426989170dc6 0x494463888511ae 0x1b8c26989168293 0x524152816f8692))) (q (q (w 0x112c5fb81250896 0x2f7445041498f82 0x19245cb84d30e1a 0x132c0a48b050b82) (w 0x24ca0a4c6d30f82 0xdac1d344cb8896 0x23423b0c42b0e1b 0x2f161c487c18aa2)) (q (w 0x2fde08d83890901 0x2fee1c184ed08fd 0xe925fec07b0749 0x42c5174bff883e) (w 0xde41d14a2f866e 0x4245f64c019362 0x1cd2601c6bf17db 0xa94192873f0c92)))) (q (q (q (w 0x245c3718349068a 0x1214262811b026a 0x1cd2602c60708fe 0x42435f4c0797de) (w 0x300c604c4cb180e 0x302e303844b1376 0xd640ec8a4d078d 0x4242334c0d86ba)) (q (w 0x25e4608cc0d181f 0x26ec6018c051816 0x181c22584cb17f6 0x75c2a388249807) (w 0x10dc1ce83570aa2 0x302e397876d06ba 0x26c421b87b90025 0x245c3454c13874a))) (q (q (w 0x304c0368143182b 0x121426284eb0236 0xe92609cbfb08fe 0x86260bc4370102) (w 0x30662a38541051a 0x306460dc5510f69 0x304c2fe8c170f66 0x1d72605c21d1816)) (q (w 0x305e3978c138aa2 0x55415783330319 0x4c60ec1bf165e 0x10dc008889b0f9e) (w 0x30862a888ce983f 0x88c552c6731549 0x308e5e38aaf0286 0x46c6118c1d0fc1)))))) (q (q (q (q (q (w 0x308400984eb0906 0xec01f836b0022 0x309621b8081074e 0x23143ea8c1d16e5) (w 0xfc01d8c1f184a 0x10dc04083a706d6 0x306c3d94c1d8022 0x2dca60ecc1d1837)) (q (w 0xdac60fc0131842 0x306c21b8081074e 0xe0c60b8c1d08a2 0x2cd260bcc0b0712) (w 0x2c0c24287d50aa2 0x195460b8453026a 0x156c39f4c1789ea 0x2cec27f4c1b8e5e))) (q (q (w 0x11fc24284c50236 0xb9c3ed8012983b 0xfc60e860108a2 0xe8c204841f0082) (w 0x1f6e04083a51362 0x1ece3dd855b0f65 0x2043b047db8fb6 0x30762ad87dc8ec3)) (q (w 0x87460e81bf145d 0x1f545808b72945f 0xe0c3d98761145e 0x1f523edcc1b0fb6) (w 0x19243ed8b03183a 0x1f6e6018607182e 0x1eb400c807b1361 0x10dc1d24a2f9136)))) (q (q (q (w 0x1edc5d74c1780f6 0x305c3d087bf0f52 0x1eca5d7c0450c92 0x28bc5d78c0100f6) (w 0x120422884c509da 0x341c581371376 0x114c6024a2f8c0e 0x181c605800f175f)) (q (w 0x2fbc4504c05945e 0x10a43dc801c9817 0x1b41af83a7086e 0x1a4c4aa814508c6) (w 0x13ac27d87410e72 0x114c09a8483098a 0x120c2288c1e983b 0x4fc27d811b098a))) (q (q (w 0x1c7c4aa86930e72 0x1d841d3835f08c6 0x1efa610c4370102 0x30746038c2117de) (w 0xe0c60584ad01ea 0x181c3248c050712 0x2ebc60d4c05945e 0x255e4ab8462975f)) (q (w 0x10241af8887128d 0x2ebc04083a50746 0x7432e8bd08103 0x1b41af83a70856) (w 0x1a4c4aa814508c6 0x3d427d87410e72 0x13142758947095a 0x306c22981350906))))) (q (q (q (q (w 0x221e2ad8bc48cbb 0x187c1038aa30c05 0x230428d82a508a2 0x221c46288c716e6) (w 0x3c3b083830712 0x1ecc04083830cba 0x28bc3ed8c050caa 0x181c27a81491806)) (q (w 0x26c421d40818da6 0x43c5df4149874a 0x197622b86bf16ee 0xf14249851b0c05) (w 0x1afc278854905be 0x1941d2841d0ba6 0xe2c23f848500b6 0x13d4324865d1812))) (q (q (w 0xe9232ec44b0c0e 0x11fc0a487b387f6 0x1f6e2b9851a8293 0x21c0a483831821) (w 0x221e22589790996 0xe2c242805b0291 0x112c32e8655110e 0x2bc303821d09ea)) (q (w 0x19760438c008293 0x221e1d280350739 0x120422884f1083a 0x19740078139090a) (w 0x1fdc269804e928f 0x28be5cb87f4809f 0xe2403b8551009d 0x2a8e1bc839c809f)))) (q (q (q (w 0x114427883b5083a 0x300402d84850902 0x28bc0278947001a 0x181c10e84f50b82) (w 0x25043fa404f815e 0x1b4c0a4804f160a 0x46c5da404f8102 0x52623f8485098a)) (q (w 0x307a4a0c551112d 0x5242fe84511832 0x10a4007821d0546 0x87432e8887083a) (w 0x250444a4149815e 0x23ac10388d49283 0xd24371892b153e 0x13142a389478546))) (q (q (w 0x300424085fd00ba 0x52400681371376 0x12ac5ec845a8293 0x235443d88cd1046) (w 0x2a045b94a2f8aa2 0x28bc461881f10ee 0x120c21e845308a2 0x50c3328b610236)) (q (w 0x1b9437389550ce6 0x131426884c90692 0x1dc15189471282 0x19240a483890706) (w 0x2e1427f41498c0e 0x1bac339873d0286 0x221c20483490dce 0x1f0232ec21d0cba))))))))) (q (q (q (q (q (q (q (q (w 0x1742a387c18ab6 0x344dd8c010bfa 0xa8c03b80af0cba 0x19cc39e8b06815f) (w 0xd2458486e70dd6 0x207c43b88c7112a 0x2be15180af1186 0x207c43b8b07118d)) (q (w 0x19cc39e87c11186 0xd2458486e70dd6 0xa8c05783891282 0x2040278c030292) (w 0x26f2027c6d30c0e 0x81c4fb408189a6 0x52647f82ee815f 0x18c232ec10908d1))) (q (q (w 0x18544ed47c18622 0x181c02786109283 0x114c1ad404f8da6 0xabc05580c8928f) (w 0x276e2ad88ac855f 0x11341ad83871739 0x229a517c819089e 0x1745ed8a818aa2)) (q (w 0x2e74517841d074a 0x11341b3836f0e9e 0x119c23685f3089e 0x185450587d1021e) (w 0x198a517c04f114a 0x88c5cd8bcb0c8e 0x23ca323c297053a 0x2e1c4fd8b990402)))) (q (q (q (w 0x1bac49589090e7a 0x191c1a486e30dca 0x2f1c504811f0252 0x191e30a84ab1846) (w 0x191c4488a2f13b5 0x22c4454886f102e 0x119a323c04f114a 0x2a02479c63905c6)) (q (w 0x192445286110c0a 0x276c02786d30c8e 0x1fc24edc04f114a 0xff42de4a2f824a) (w 0x2c1614c83489503 0x1d52583cb5710d5 0xb42c283650dee 0x23ba12fc45d04be))) (q (q (w 0x24244aa858106c2 0x1bde5e485008b0b 0xba23aac1250341 0x8341764b738416) (w 0x274c54886630412 0x2e1614f834a96ef 0x2d5a5cbc4f50ca5 0x3e42314b99930a)) (q (w 0xc7c3154baf86c6 0x2f1620d8510977f 0x1c143c94bc789d2 0x1e4c4848ad09793) (w 0x2f661ff83969797 0x18d25edc64d0c69 0x1e643204c038b12 0x16043174c059482))))) (q (q (q (q (w 0x301e2bb852e8c5f 0x14ba56dc05d15b5 0x23f423a4c098b16 0x134c3f34c0b8e6e) (w 0x306e2f284749823 0x2132605cc0b09f5 0x26ba60ec8450ab2 0x13144bf4c1f89a6)) (q (w 0x2adc37883649843 0x308e26788428de3 0x30962c681f30a51 0x15e2a080570a85) (w 0x149a613c5190a51 0x112c2424c298a32 0x30b608287129857 0x30be08881090e25))) (q (q (w 0x30c6302851900ad 0x1192619c3890739 0xdb42324c358896 0x30e621985e0986f) (w 0x30b20b9c1730339 0x11146054c2d8216 0x30f624f84c71877 0x2d7e1918b5f0695)) (q (w 0x30fe30a893d0c81 0x1172620c4330a21 0xba2247c48b091e 0x4b423b4c4383a2) (w 0x274c34c814c988b 0x2c414f819b188f 0x7140a187a90692 0x1832624c7cb1016)))) (q (q (q (w 0xd4462289e393c6 0x156443b4c4b86a6 0xd4c07d89c4989b 0x18544464c4f869e) (w 0x314e47f877298a3 0x315e1758c558c1a 0xb5a62cc5190c05 0x2c943654c5b8582)) (q (w 0x317618e80f318b6 0x1f2a62fcb810da1 0xb0409c815518ba 0x125c24a84830236) (w 0x125c24180db0c0e 0x120a62ec607092a 0x181c24a849701b6 0x119401f846698c3))) (q (q (w 0xdc41c487da98c7 0x18cc136833c98cb 0x7d417386110a5e 0xcf630383890a36) (w 0x1754319c5551109 0xc41d386110a5e 0xcf443d851b05ca 0x22043018c650712)) (q (w 0xcf6178883b0c0e 0x146e2a8852b10ed 0xe644ed850b10e5 0xe2443d851b06e2) (w 0x58419e85ff05ba 0x11fc09c81a302aa 0x125424b84990906 0x31841a6860708de)))))) (q (q (q (q (q (w 0x317442982f11076 0x146e447813e867b 0x2ce2447c0f5095a 0x1f2a62ec90709a6) (w 0x12ac5ab4c6182aa 0x319e591846698cb 0x136c634c91908f5 0x3d4256846298d7)) (q (w 0x119c06a834c98db 0x2462637c49718c6 0x31140968c71899e 0x1902639c35106a6) (w 0x1e0c534c34314d2 0x1c143b486e50f26 0xd541a982c1063e 0x136c5754c758c2a))) (q (q (w 0xd4c1a88131155a 0xd4c1a88c4495d7 0x1a4c07a891098ef 0x5543e58c770e52) (w 0x11ec1fb872898f3 0x31e43f5813109b6 0xfde0a3835306a2 0xfde1fb8c6f10d5)) (q (w 0x21ba5abc4b916ad 0x1dca19ec33d07ee 0x31921fbc60d1432 0x1dcc3064a19930a) (w 0x2d5a63cc76918df 0x21ba5abc7cb130a 0xfc0894c7b9896 0x125c233846501aa)))) (q (q (q (w 0x31fe1b7846c98fb 0x241c3f54c81821a 0x2cdc163832a9907 0xd1412b829b189e) (w 0x1f2c0aa87eb0692 0x1b744aa8b07095a 0x18343be87750dda 0x321643f880b10d6)) (q (w 0x2c8c1a6810d18f9 0x321463ec46701aa 0xc743e54c85892e 0x214c08682c105ae) (w 0x39406a8b23069a 0x1bb418e8344990f 0x322e18883449913 0x323e4ad8c8d8c76))) (q (q (w 0x1df43388c8708cd 0xab411c4c878c1a 0xd3412980830426 0x21ec41d815902b6) (w 0x153c2ae81dd0f96 0x21dc5838523095a 0x16242c889550e86 0x183464787750aee)) (q (w 0x32144428c8710d6 0xd541a78881101e 0x56644684970932 0x18e40adc3111019) (w 0x66a583c4990c9a 0x1fac33d80a3024a 0xeb417c81610d6a 0x51c003887f1016))))) (q (q (q (q (w 0x37c0f782e6990b 0xc740b1885301aa 0x7140e187cb02da 0x32143d484350a16) (w 0xa9414d82a71076 0x322c4c3834504ae 0x1bb4354855910ee 0x221424a860d0efa)) (q (w 0x22340ac8873160e 0x321621a850a82b3 0x56619e81591111 0xd4c30a87691409) (w 0x281618f82c106aa 0x2eb2648c4330a15 0x66c19186b50162 0xd145bc8b5d0286))) (q (q (w 0x1bb436e86930d52 0xeb430689870efa 0x494003887f1016 0x2eb625c8ad68163) (w 0x12e46304c93864a 0x51c0588b990fd6 0x2e6463e886a9733 0xcf44448159092e)) (q (w 0xcf60fa82e682b3 0xfda5ccc3850a81 0x18321fbc35306a2 0xbfc5a34c618efa) (w 0x294a5a3c35506a6 0xd4c160831f0ed2 0x3944e24a5386aa 0x142c2138012938b)))) (q (q (q (w 0x139420d850a98fb 0x2db63048b6c992b 0x154c43d4c978a32 0x326e30488851933) (w 0x4c41a9835118d5 0x74009834c98d7 0x11a264fc421193b 0x3fc16b4ca186da)) (q (w 0x32962ae883a9947 0x11da653c77b0c19 0x18242424ca993c6 0x32b613481f69957) (w 0x259a657c1510f95 0x10b464f49678c12 0x32c61c483a2993f 0x259c06d81ad0271))) (q (q (w 0x112c2a7887b0cfe 0x2a8e4438aa29967 0x32d661c84330b1e 0x32de06a810d0699) (w 0x32e63e583251019 0x31f2523c377148d 0x21cc27381c1192a 0xd34523886b1432)) (q (w 0x220405887eb02a2 0x32e4625886f028e 0x354085834c98fb 0x18c263eccb918fa) (w 0x291c1a64c07980e 0x32dc05887eb02a2 0x31f44298c4f10d6 0x312c43781471972))))))) (q (q (q (q (q (q (w 0x312c659886e948f 0x22340ac8a4710ee 0x139c0e08c9098fb 0x21ac50c8873192b) (w 0x2214625886f18fa 0x56452388770ab2 0x22340a380b10fd6 0x291c54387ca948f)) (q (w 0x2234306877d0dda 0x95c2ac8586948f 0x1d0c1a28523168e 0x261c3be87750dda) (w 0xd541a7880b0c1a 0x21dc13983a98752 0x7740f481ef04a6 0x55c0f4c2e705ee))) (q (q (w 0x182c440880f066e 0x55e06f80d50c4a 0x1ca22c3c6091931 0x1aa40cd47a38f46) (w 0x18344c382770efa 0x7740f788770752 0x49418282e705ee 0x182c0a387eb02ce)) (q (w 0x7a213bc0df01aa 0x220440783450622 0x18343be86ed0c16 0x146450941e98c4a) (w 0x9dc0ae81e88753 0x291c312815902ae 0x1faa0abc0df01aa 0x1b7459b8c89195e)))) (q (q (q (w 0x214c160860d0efa 0x112c63d415782ae 0xbda0aec34d18c6 0xcdc0f4c2e703da) (w 0x255422f80f50f96 0x313c30688530eea 0x1804305834f06a6 0x9dc588877484ef)) (q (w 0x21ac1a783530c1a 0x5ac08d896e84ef 0x17d415f82cb05d6 0x3d43e5833703d2) (w 0x1b744aa845f01ca 0x214c437877d0eea 0xd4c6278c4b0c1a 0x21ac13b860b069e))) (q (q (w 0xd34523815902ba 0x95c195415782ae 0xd14596815d968e 0x24ac636898703d3) (w 0x1dcc37686dd12aa 0x313c306877d0eea 0xd3c43f880b04ef 0x112c6434b118c4a)) (q (w 0x2c4443583f710de 0x55e523815710e6 0x291e34582c11649 0x21bc588c44b18c5) (w 0x1dba592c34d18e6 0x18e41828169196e 0x203c3258c630bf2 0x2c944394c7b869a))))) (q (q (q (q (w 0x165431d4b2598f6 0xe9c1d183f90026 0x1184277834498f7 0xd3c1a980ff063a) (w 0x1b41b88c7a98fb 0x20ec4918c7313b6 0xc3c63e885305e2 0x1f2c0b484ad060a)) (q (w 0x276a63dc34f1102 0xb9c41d8c7303ea 0x31f619b810b05e2 0x321e38a88fd158d) (w 0x87c14a82391075 0x1b451d834903fe 0x1bb436e8693028a 0x117c4dc871f03ba))) (q (q (w 0x26e61a7835301f6 0x1e641a48afb09fd 0x23f452086ed0e6e 0x2b1e56384cf0e52) (w 0x31ec63e89b910a5 0x2224592886b069a 0x4a57dc15902ae 0x31ee28984e907b6)) (q (w 0xd4c07d89b711f5 0x5a419b8853069e 0x14324dbc311060a 0x18840b581c118f6) (w 0x192c440863d0c72 0xc3c31c4c7b936e 0x192c4db8c7b02d2 0x2c944358afb10e6)))) (q (q (q (w 0xd340ab888902b2 0x26de32589a8861f 0x13b40cb81a30905 0x165429580130076) (w 0xb74178883b13b6 0x17fc4408c7310de 0x18044db88730216 0x17ec19b863b0bea)) (q (w 0x1dc4186816b02d2 0x55c4448159061e 0x2754437430d869a 0x120c1ff8484861f) (w 0x2bee30384828ee3 0x2c960928b3b09f5 0x38444087710039 0x1f6a63dc60701b6))) (q (q (w 0x180c31d859512ce 0x36c070860701be 0x24fc0bb40df98f6 0x2b1c442417785ae) (w 0x192c324886b10e6 0x3841a8863908ce 0x37e06f886f01aa 0x24fe3b486cb05ad)) (q (w 0x13c2563c64b0c21 0x21bc241848507fe 0x178263dc7eb18d6 0x22142ca86490862) (w 0xa8c152804f0f52 0xa5442982f11076 0x1bb41a28349063a 0x13b4321801d0f36)))))) (q (q (q (q (q (w 0x120c4378881098a 0x133c50f4c7d90de 0x31ec0a887cb18fa 0xd4c1a88ac710e6) (w 0x2cda50fc0db01c2 0x184c50f4c7b8582 0x31b206fc0df0bde 0x287e1a286e512aa)) (q (w 0x1f2c0b3896f10e6 0x1b420b3c607069e 0x49447d819d0d4e 0x54419b87eb10a6) (w 0x131435f886b02ce 0x38406a81470906 0x181c182831101b6 0x31f652287ca82cf))) (q (q (w 0x1ca464cc3111741 0x21bc1a98351188a 0x56418680df02ce 0x5da06fc1571112) (w 0x59e160832701e6 0x10c0f682251075 0x119c070835b06de 0x1a4c0a1806d101e)) (q (w 0x1a8c0bc8089025a 0xd441a98c450e52 0x214c59186bf10de 0x2234259814702ce) (w 0x290a070c7cb10e6 0x242409680e10e32 0xd441a98c450e46 0x214c59186bf10de)))) (q (q (q (w 0x1f2c43984b302ce 0x22341928147111a 0x32dc63f40e18f96 0x59e06f80e1069a) (w 0x2b5a0bbc12518b9 0x5dc3f54179863e 0x51c070816702a2 0x38643980df111a)) (q (w 0x31920b3cbf50689 0x1fac483879312aa 0x191c085833c82ef 0xbc4192883b0f96) (w 0x1f2a112c311111a 0x8941a68151064a 0x18b415f82c110a6 0xd541a986150ed2))) (q (q (w 0x26fc3c58715111a 0x22344398c650956 0x1c544958c8310d6 0x21ac446887318ca) (w 0xcf61c489b0861b 0x3840ab830d1111 0x321c632430d81be 0x21cc070886b061a)) (q (w 0x38606f888d06a2 0x23aa186c881193d 0xd4c26286151792 0x1422351c2c106aa) (w 0x4b423d47198c9e 0x317663b886e88f7 0x20ec5cac2a51729 0x23ac429879b05e2))))) (q (q (q (q (w 0x11ea63fc4c50d46 0xc3c23dc35306a2 0x31fc442864f0e4a 0xb042f64725898a) (w 0x17b630a835506a6 0x221263fc30d0e31 0xbc441d8c7f172a 0x17b442987290e4a)) (q (w 0xe2462e4b959482 0x21dc30285191832 0x22142aa855b10f6 0x1c941788c7f1076) (w 0x56406f888d172a 0x3860ab888901c2 0x3840abca0510a5 0x120a06fc0df111a))) (q (q (w 0x62070c47f00ce 0x220438c842d0842 0x1c961ee859c82b3 0x26e4502c2f110a5) (w 0x181c22580e0972b 0x1844324863298bb 0x21ac3038b951076 0x26fc2f64b9598ba)) (q (w 0xd3c1a980fb08be 0x21cc4bf81768bdb 0x21ac2aa888502b2 0x181c070845118ba) (w 0x17b442982f11076 0x31744358b95111a 0x67435386da82b3 0x17b60928aa902ef)))) (q (q (q (w 0x26fe54f873717c1 0x17b43f584e710e6 0x1faa5cac207098a 0x21ac22585ed1376) (w 0x13143038207172a 0x4940bb8b368bdb 0x20ec3518a0482ef 0x5660ac81470bda)) (q (w 0xe2c1b6807d0745 0x15344dc887710d6 0x1844324888505e6 0x20ea2f6c8530c0e) (w 0x2e5617888850aaa 0x17b430386110c92 0x56606f8159111a 0x150410b84030b79))) (q (q (w 0xfec00c45ed8a8e 0x20ec03e83a51362 0x17b428c88770ab6 0xe543038881092a) (w 0x17f40704c7f910a 0x1942404c838c0e 0x31fe63f8c830a8e 0x18441ca86070c92)) (q (w 0x181c63f4c838c0e 0x114400c4c7f872a 0x26c4242848107f6 0x1740328607074a) (w 0x327e1ca8881190f 0x1314657c1370911 0x1e4c483863f0fd6 0x18541a984ab14f2)))))))) (q (q (q (q (q (q (q (w 0x29e63278610920f 0x6b42784cb38c0e 0x181c62e8485092a 0x32dc483886a996f) (w 0x168c2d98cb310e6 0x52c2a485fd10ee 0x223463f8c9f0a8e 0x241e1ca86071906)) (q (w 0x1942408cb30bd9 0x17b630383950a8e 0x21ea63fc5890a51 0x56606f8159120e) (w 0x21da483c0650909 0x2a041d24c838ab6 0x2b6c2a08217193f 0x20ec64185190296))) (q (q (w 0x2214302838d05e2 0x221463a8853196f 0x21cc325864f111a 0x7042864cb998e6) (w 0x37c65c86109977 0x32e6302815910de 0xd3c1a980fb08bd 0x17bc2f988f2997b)) (q (w 0xb842944cbf8c22 0x17bc4db8c7c9983 0x184263ec3510c22 0x33162338cc38be6) (w 0x214c2aa82f11075 0x193c446888518ea 0x13146344cc78c96 0x2214219812d0e32)))) (q (q (q (w 0xd44178883b0aaa 0x21aa0abc15706a6 0x31da634cc7d197e 0x4b417586db1482) (w 0x223463488530582 0x21ec4398cc702ae 0x55e0ac886f1972 0x21ba634c36d0a4d)) (q (w 0x55c0ac8c7798e6 0x56626788ea82af 0x222263ec0e505ad 0x5721fbc15707ee) (w 0x202c1a4834516ba 0x32f436e86ed10fe 0x1afc4358a19111e 0xd3c306877512aa))) (q (q (w 0x4fc07283f710de 0x31840ab88890d26 0x25e20aec1571112 0xd9c1ce4cb98896) (w 0x315e2f38c56997b 0x12542768cb90031 0x9da65fc88112fe 0xd3c43f880b1432)) (q (w 0x5a213bc1571112 0x21aa24cc6210932 0x4943f58277197e 0x37c1fb886f02ba) (w 0xd4c1608c7882bb 0x10741d3427786aa 0x31e62a7887a87ef 0x276a65fc5f90c71))))) (q (q (q (q (w 0x30d44374cc79896 0x13b44bf4cc99896 0x21ac62788529997 0x333e26288ea999b) (w 0x33460ab8c4b1111 0x334e24a84e702c9 0x6444285951899 0x18e431d83910c9a)) (q (w 0x5a409b83050902 0x54669849902ca 0x2c1c64d41659102 0x125c00a8cd301c2) (w 0x7a41a4416582ca 0x24ac0b4c87f1016 0x1dd43b986ed0dba 0x7a6627860d0efa))) (q (q (w 0x21ac225858701c1 0x21cc326888503d2 0x7a60b6886f0c4a 0x125e2f785f901c1) (w 0x7a4286817f0c71 0x33444378165092e 0x55c444815d10e6 0x1e64321416581be)) (q (w 0x6740bb86a70bce 0x131427387eb024a 0x574439814702ca 0x25fa0b2ccd110de) (w 0x854571417789ce 0x5dc3f54499872a 0x51c625886f0162 0x21cc0b28889111a)))) (q (q (q (w 0x2c606f815702ba 0x30fa06fc4270a15 0x1a4465341578b4a 0x271a0b2c14302bb) (w 0x17c1ad458781ca 0x284c019839d089e 0x10cc3c0836d186e 0x2acc09f46a7901e)) (q (w 0x2ad2407c34f06a6 0x1f2c3d480f500ee 0xd3c1a981c10386 0x1ea415189869567) (w 0x203c07a87cb038a 0x21ac55987eb024a 0xc4453046a78d4e 0x71404c819518ae))) (q (q (w 0x203c07280f50f96 0x2d5a407c0b1024a 0x203e40787eb0382 0x14ac4078a1310d5) (w 0x1624446858d0aee 0x1a9c41d81ef0a52 0x185449e86428d4f 0x1314326888d101f)) (q (w 0xc3255ac50b0a26 0x10cc55a430d8032 0x3122353c6a7160f 0x4941a28b05168e) (w 0x7040e287eb0f52 0x255422f80f50f96 0x1dd437686930d52 0x2443f83530efa)))))) (q (q (q (q (q (w 0x18345a3c3b1069e 0x21aa583cb0716af 0x1a9c2fe8b07186e 0x21bc5db8c788d4f) (w 0x119a583c4331896 0x31e65918c49889e 0xd3463c8b5710d5 0x10cc55a807d16af)) (q (w 0x1a9c43b8b07006a 0x2c1e3538877194a 0xe9c03e808316ad 0x10cc55a8b07194a) (w 0x21ea353c6a710ee 0xa544c34b078cfe 0x31e600c8c9c96af 0xc324adc95b0695))) (q (q (w 0x31e2186c4211102 0xc440c84c799102 0x3d43e583451937 0x2d1c376895508be) (w 0xd4c306877d0eea 0x14aa5a3c0b1069e 0x27145a34c9d8a32 0x33224e2c34f06a6)) (q (w 0x32964358b4786da 0x13a428549c5938a 0x332627089ce994f 0x1a9c44289c51899) (w 0x27162168ab48d4f 0x31e2666c6a71999 0xd32668c4e109ca 0x318c28681e9020e)))) (q (q (q (w 0x1fac22584e708ce 0xd446228b3710de 0x1b7416084f506a6 0x18343b988fd0efa) (w 0x7a63538853199a 0x6440c7826b0131 0x142c072843508da 0x223418f86a305ae)) (q (w 0x18343be867103d2 0x1a9c42982c10162 0xa9c4c341e9999a 0x7a60f481c50f52) (w 0x49436b8c570e09 0xd4c0e087eb166e 0x11cc437426b86aa 0x126c47e84c509c2))) (q (q (w 0x9dc30686130ee6 0x1134058835306a2 0x9ac4e28ab5061a 0x221435388530582) (w 0x31e20f4cccd03d2 0x24d2135c4e909c6 0x7a43e582c1063a 0x214c306877d0ce2)) (q (w 0x284449341e98d4e 0x17e431a430d8262 0x1a8e1ec83db08ca 0x1a9e30483890a91) (w 0x193c4468c751109 0x27164ea89358c96 0xb0423d812d0f45 0x28444e2886e9423))))) (q (q (q (q (w 0x142426281e91112 0x27160f48889126a 0x1ea417880771075 0x291447b87cb038a) (w 0x265247bc12d06a2 0x23dc435813f01ca 0x4b439486930a26 0xc3e262830f08f6)) (q (w 0xc94191827b188d 0x2de45548755033a 0x139c3f58125068a 0x1aa450d847b10de) (w 0x1e6c3ca86ed0dba 0xc3c325888d11d6 0x2443f880b098a 0x2440c9427b8762))) (q (q (w 0xa9c3e587a9038a 0xd141a48311064a 0x2214325888d0162 0xc3e0f488890c9e) (w 0xc9456b8171027d 0x1a5c051819b029a 0xeb435a823f0cf6 0x24003887f1016)) (q (w 0xc8c53340098762 0x1abc53f820e8147 0x9f40518a910012 0x2aa44898641058e) (w 0x24ac4848673166e 0x1b9437386a511fe 0x202c092830f0dc6 0x193c442800710fe)))) (q (q (q (w 0x2224325888d0c2a 0x704285400783d2 0x66e2258c668013 0xc3e25c886b18ba) (w 0xbbc187812d10dd 0x14642a181ff15ae 0x21ec2d188770c0a 0x2424489864115a2)) (q (w 0x1b8c372892b11fe 0x243e58325068a 0x221430a80070fd6 0x9ec325864f111a) (w 0x7a444489c510a6 0x2714429827b0a12 0x2492003c1e91112 0x153443b427b825a))) (q (q (w 0xc3618687ea861f 0x13141a9835109c6 0x31e4274830c875b 0x13141a98351075a) (w 0xbba186ccd110de 0x19bc23d43b18dba 0xbc441d8207025a 0x3344437830d10a6)) (q (w 0x293c43d8509098a 0xc360f48889000e 0x21bc575826b0fd5 0x9b42cf426b99a2) (w 0x21ac559850a88f7 0x28a457587eb06da 0x20ec64188810a32 0x2214446826b05e2))))))) (q (q (q (q (q (q (w 0x24d44298b9510f6 0xc3432580070c9e 0x3062003c1e91112 0x14642f6826b8712) (w 0x2214178883b1906 0x214c5ca887b0c0a 0x1c437864f126a 0x1e0f48889061a)) (q (w 0x28a465b83991831 0xbcc2aa8c8310f6 0x22244408433110a 0x189410e800703d2) (w 0x17b620d8c78861b 0xc342fb85fd0935 0xc3600385ed0162 0x181443d84330c65))) (q (q (w 0xc3400381e91112 0xc34563888c861b 0x17b2186c1e91112 0x17cc2f6c0b10936) (w 0xc36003830d0bde 0x31e42718c6b0fd5 0xc3466883fb10de 0xeb4429430d800e)) (q (w 0x184444443ad85e2 0x24d4502463383d2 0x20ec0f488890c66 0x17b40034633861a) (w 0x17b631985f30bde 0x31e2337c61514d5 0x21bc2f683fb075a 0xc3441d86330c0e)))) (q (q (q (w 0x109c00381e91112 0x1d8c2e74007800e 0x1c639887283d3 0xeb618f82d4861b) (w 0x14640a58c871831 0x2204178883b009e 0xe24303800710e6 0x1b745c9404f90de)) (q (w 0xbac27f85c70bdb 0x131408d8b3b176a 0x21ac225867f12ce 0x13c42982c11372) (w 0xc34437800710e6 0x18ce22989668b8f 0x181c60c8c870a8d 0xdb4187467b8712))) (q (q (w 0x26e4435844b08ca 0x155441d82f110a6 0xc3443785c710f6 0x171e4a58644861f) (w 0x2c8a34bc5190cf5 0x1ea62258ca11376 0x2c0c15f82250699 0x1c544bf87cb0ed2)) (q (w 0x31942628ad71416 0x1ea443589bf0956 0x276c1038bbd0fd6 0x20ec43d888d0c2a) (w 0x1844178804f0c92 0x1c439835506a6 0x181c237830f110a 0x18542558a52809f))))) (q (q (q (q (w 0x21cc3088649111a 0x181c1878885000e 0x1afa112c04f10a6 0xc7c383867118fa) (w 0x2754324888d0c2a 0x214c160822510d6 0x22141aa8353009e 0xc34437404f861e)) (q (w 0x244066404f809e 0x2672186c431044b 0x31b40b4430f866e 0x1b744aa892b02d3) (w 0x1df43ba87730dda 0x21cc50c834f0c1a 0x26e40278889000e 0x16dc20e85de86ab))) (q (q (w 0xd540cd886a8863 0x131424b849a8337 0x102420e84ff18f2 0xe2c03e89b1074a) (w 0x112c00388730162 0x1cf40cd835510d6 0x2d1c66340b18ef6 0x13c44480b11076)) (q (w 0xd54435800710e6 0x31dc02788890c1a 0x3232058c00710e6 0x314437686130b12) (w 0x214c306877d04ee 0x66e02788890162 0x31e42a784ed160d 0x1f2c5808c8f0b1e)))) (q (q (q (w 0x21dc30a888d1912 0x184c1aa886b0336 0x1fac625886f04ee 0x18343be86dd166e) (w 0x222405888530582 0xdb461a40b1809e 0x21cc50c8ca48337 0x9de0278889000e)) (q (w 0xd3c4358c4f02d1 0x1df436e86ed04ee 0x1dcc495877512aa 0x222400388730c1a) (w 0x312c437819b009e 0x2214626804f1112 0x1e02788890162 0x14ba027c36d0739))) (q (q (w 0x16dc2ed40b183ba 0x9de1c283a482d3 0xb421aac4510905 0x32b429345b7850e) (w 0xe9a3d4c5fd0a56 0x7c429547eb8866 0x19344ce480b8a32 0x23de1dc84f090ff)) (q (w 0xde249ac31f0689 0x252e1ce888707ba 0xbb24dcc0fb1221 0x7439949c5923a) (w 0x281644d80190026 0x12042418395128d 0xa1c2de49478c12 0x286621f8ca89423)))))) (q (q (q (q (w 0xe9c200805f072d 0x122c1d94a53873a 0x18245bf4a6787ae 0x2ace02081f694d7) (w 0x17dc294852704ca 0x19242c4899d0c6a 0x2ad620f8af084cb 0x2bae12983391755)) (q (w 0x40607781010ccd 0x3322578c4ab1529 0x109c00c4b0788a2 0x24741754b238836) (w 0x2d1e47e88ff025a 0x2dfe46c801317a1 0xb7e06b82df04cd 0x299a5c9c6dd0e3d))) (q (q (w 0xb5c315802b0cce 0x27ba5cac2d50c5a 0x25e24f7c615064e 0x156c4164bab8bfa) (w 0x133c4ef4bd18c9e 0x1b74520879b188f 0x276c09682ed0db6 0x7440e78bd11036)) (q (w 0x2f4617888030a3a 0x184430285511045 0x312e178880317a2 0xeb2626c4cf11d9) (w 0x23c21d6c1cd03a2 0x136c4f18475127a 0x314606981ca989f 0x2f3a5d4cba9027d)))) (q (q (q (w 0x31a5e7c0770546 0x4fa0c2c0cb030a 0x49c627415d82ba 0x319621985dc989f) (w 0x11d2571c38915c5 0x1dc0a2497192e2 0x7440e7899298cf 0x31ce62a82e898d7)) (q (w 0x72a63bc1d1039e 0x31e60098019003a 0x73c3258c731061 0x15544164c7383a2) (w 0x1814569882318fb 0x312c308881f0bde 0x20c463982f11006 0x162463e4c8398ee))) (w 0x17c430285291046 0x200c6258611103e 0x20c464182e105e2 0x170cc7318ee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,67),(4,1013431975908991133),(5,1703885830509216145507382959587332),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(28,125355601207437),(39,125908377272518),(43,9187586565073077551201),(64,60479649480735),(76,108313439240333),(77,1067447680156934276),(81,1711436586065731629),(87,56628070391830),(88,129757741613093),(111,123709957972128),(112,1108007568553951367),(115,168797668150216573936684183447023231483908),(128,123615801299355078483943430),(164,27716272150),(165,1121523316177813670),(171,68727597834343),(172,210015110307927),(173,1548409),(174,8120352788),(178,8120352776),(179,4026941462),(180,9445818463005751771311),(183,53329535426582),(185,86441664509200145917911062),(186,29319587378408007435190284),(187,123709487833223),(188,8389361717),(190,11879637126),(194,62870636581021727692275848),(205,15369691349),(229,80273342496803),(243,10773348923201055662084),(244,15680241429891399680048),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(257,17614360195764927671581866039235985412),(260,1787965338231693316),(263,10847144907794660253702),(268,95668787273862),(269,126455515504774),(274,62871706577752443885592712),(277,10921215611965601529864),(287,14794766160564486242338),(303,56494461720635688689786308427396980797),(305,633901471333153051283839123660),(306,9335174030110768922792),(307,102266662445202),(309,9076838540038265700486),(315,127007553347720),(317,20804460597),(319,15237506027234533883918),(322,4564081965550534640428572447301767),(343,72845455265533977341075596),(360,131407076245678),(367,12483715221),(368,139103321890851),(388,8191138083033805144206),(390,72845344589573134576918664),(391,9445872508951535722653),(405,2515281252579394438835855339831324),(409,8633927506343123763357),(412,9335106447525364908189),(414,127008023093384),(422,80273342496835),(426,1108007568822427798),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,1459221259950268420),(444,1026937276964839556),(448,1468229558850871302),(459,1035945575865442438),(468,127008962683044),(470,169333179719715),(472,29058449430),(473,15053020595190753755202),(475,923326993851793540),(478,932334193106534532),(481,986377388634980484),(483,119860593524899),(490,14020088513049064480837),(507,132505044287624),(530,8892371093253319286929),(536,1153054009650970799),(548,14351972260597132320786),(573,1135039063399170237),(576,122060220711062),(579,123709488226454),(583,1531276106215890964),(587,138003609215111),(588,1040457422433755271),(613,118211795656837),(631,2793793),(653,414377899525849108),(670,238718270457413640),(671,18791604246),(706,15385147562958699274317),(707,671102870770851908),(717,1135039063399366860),(718,1080994217999302828),(719,1135039063399170220),(720,1135037413527748780),(728,13503521126143398363182),(731,131407076245681),(733,131957436235982),(734,131957436039342),(735,126456656355462),(739,60479649857616),(758,20871757918),(791,114852565098902885036040252),(793,127008022642835),(803,9298185933376967065641),(812,14295908373),(813,12618969110135271899158),(814,959382182505652371),(815,1031448573777313925),(816,14352044302795457003554),(817,14942159955973048942596),(818,18790817799),(819,15089733908562725355524),(820,20804427814),(821,15385147558008749203476),(822,12987016795678822875185),(823,68725181423645),(824,3547445),(825,3449113),(826,227052506890262),(828,3252489),(829,9187532518028922773672),(831,127008492937429),(832,3350799),(833,3481873),(834,3547409),(836,3350805),(839,21542109192),(840,3514649),(841,3547417),(843,9187532518029124100264),(844,3318043),(845,3350811),(846,29319845686868234897358860),(847,15089914065743839068194),(848,3514653),(849,1153060607123661005),(850,3383583),(851,130857387614374),(852,3547423),(855,3252519),(857,1540278906014556182),(858,14499618255385133416482),(859,14352044320389790793794),(860,21542125588),(861,14499618272979467206722),(862,32988570238984),(863,14430150804),(864,14794766178158820032578),(868,11252991316006586122306),(870,3579091736498750930966),(871,4612100396326377136148),(873,2031657),(874,1108003719927218271),(876,3449143),(878,3547447),(879,117112082702493),(880,80273342496875),(886,3547457),(887,3252551),(888,247610979993596671374374518788),(889,262473514794756239832709087236),(890,3285317),(891,193520556802127),(892,3252585),(894,14942340130748496445506),(895,14647120165776485146642),(896,153935184723973),(897,15052948535398095282194),(898,1878068121400131634),(899,1945622115810689074),(900,277330608654923736974124138512),(902,114362967720069),(903,3318109),(904,3318111),(905,756685010740740136),(907,6936696435076882399379),(908,1121528813467713744),(910,15790975927630359339028),(912,125908376780933),(914,1080994217999245484),(915,188574432346206),(919,1026900988382969956),(920,12950091770787864870978),(921,954843394345042004),(922,1134987379439861884),(926,3514721),(927,1080944183911415920),(929,3416421),(930,3481957),(931,3449191),(932,3481959),(935,963850593599782998),(938,157236471259150),(939,25636462686),(940,2271904730338006202848682145497134),(942,1035908187637710950),(944,13758505093),(945,3481969),(946,1008886589873487968),(948,1860053722890649650),(949,810728206269186100),(950,657604719426961424),(951,117108861206662),(952,1108003719927685270),(955,1697925787183448124),(956,132506520928461),(959,138548934582325),(960,1085493419378909320),(962,963862685744357416),(963,1117012568181407864),(967,8389361693),(968,1085493419378278533),(977,23018749974),(980,8449559153044570308740),(981,25703104534),(985,122609439654024),(992,1711471770639106140),(994,9445872513900076630220),(998,9445872508401713062036),(1005,15436906723),(1013,132506252247176),(1014,711649014467035166),(1029,1040457421158686853),(1030,991292),(1031,8389599326),(1032,1080990366486618164),(1044,1080989266975072308),(1054,1135039062794535033),(1066,1080989269122555988),(1078,131956831363173),(1080,98966516506685),(1082,1153054010859307215),(1084,51682885672982),(1086,25637544058),(1087,1139543212245655740),(1089,2150145892881844370974053398265860),(1091,13960265861),(1093,1116972980930379896),(1095,436895897662758934),(1140,2892057),(1141,25636610142),(1142,1540282755446382614),(1143,114860497212369227316109380),(1144,25636356179),(1145,9445872513898264543413),(1146,1265563178176659478),(1147,1008928925903593630),(1148,1387155418501259314),(1149,169330495422517),(1150,3383639),(1151,3383607),(1152,18857902102),(1153,3556950036),(1154,5704687638),(1155,9076766473646993891463),(1156,3416445),(1157,4612235516962065334364),(1158,7564052382712138514580),(1159,176478126571600),(1160,18791194644),(1161,210014909112423),(1162,2810137),(1163,27716730902),(1164,23019110422),(1165,8302039248048467902494),(1166,1540282755446104086),(1167,53332488618032),(1168,16846069908),(1169,436895897662758920),(1170,20804182038),(1171,170430141210655),(1172,1531274456680013844),(1173,3383679),(1174,3137917),(1175,5839167519),(1176,117112082432133),(1177,117112082702469),(1178,21475860533),(1179,131407076188334),(1180,23690330206),(1181,8744711522236567945300),(1182,3137657),(1183,36875853429412795251048468),(1184,68727060881456),(1185,175925887311889),(1186,140753663434974),(1187,8523395679379461947524),(1188,68725987065948),(1189,1067478470241157318),(1190,21542944862),(1191,3121461),(1192,7932847631706153353351),(1193,2548021),(1194,3416405),(1195,1589821251701473300),(1196,1139543212245663940),(1197,8120664112),(1198,1108012517094514854),(1199,8080520668986331078804),(1200,176478126587984),(1201,2629941),(1202,1878030185027371028),(1203,127008023134358),(1204,210015110414430),(1205,562997787881865245),(1206,25692699239112873404039188),(1207,9076811512392851906710),(1208,14094852763866106617878),(1209,32988906012708),(1210,15384967400829514850324),(1211,2891897),(1212,14295908557),(1213,25636610158),(1214,6863004042621361627236),(1215,122060220391559),(1216,3137857),(1217,3407993),(1218,2793593),(1219,991280),(1220,1026943868463800416),(1221,132506252263560),(1222,68725315600415),(1223,8188182576),(1224,2629943),(1225,3355836454),(1226,14295867540),(1227,140753663434912),(1228,169330495365156),(1229,25636487219),(1230,1153060609002873020),(1231,66526963810384),(1232,2150158270771006118241827568320546),(1233,14020088513050473963612),(1234,968383332164452484),(1235,1108007568553975958),(1236,1153060609606459549),(1237,193520556761168),(1238,563003286044246096),(1239,210014305050718),(1240,13758939272),(1241,3416373),(1242,1153060609002676412),(1243,9335178538108174377117),(1244,153937467056181),(1245,1108003719927292039),(1246,7382745136),(1247,563003286044188710),(1248,3449209),(1249,25636380763),(1250,12618969113984703447062),(1251,544983389372448788),(1252,1080987062784270432),(1253,123314603042287727034376258),(1254,25636356147),(1255,1139532766213980314),(1256,64079746868077093224218708),(1257,14905446625006743552034),(1258,17181909207),(1259,9445818464105330745541),(1260,1126021967331434643),(1261,1026920227353051177),(1262,140754468921532),(1263,1720563080452825110),(1264,2547772),(1265,2809977),(1266,1391681012522254396),(1267,3407932),(1268,1400652473018236948),(1269,32988906012692),(1270,4026966036),(1271,1711436584387518493),(1272,3557007380),(1273,434205),(1274,62125762748454),(1275,3221536790),(1276,1013428127618302111),(1277,208915598639164),(1278,21476286524),(1279,208923115102268),(1280,3121463),(1281,25637412986),(1282,981901280825409620),(1283,4026941478),(1284,8389361723),(1285,68727664812061),(1286,1008928926440472731),(1287,554661822473859659052858130574),(1288,131957436039345),(1289,125909249728676),(1290,9076816018191502762162),(1291,1540284404713799750),(1292,544983389372465174),(1293,3449175),(1294,68725315903519),(1295,436895897663012893),(1296,3137847),(1297,67076517937190),(1298,139104060145843),(1299,1711498158918287452),(1300,76171182126845240645615812),(1301,9335106447525834768546),(1302,3449129),(1303,117658348077079),(1304,125909249663140),(1305,9224371956382669463709),(1306,1139536614974398660),(1307,1139536614974398628),(1308,9335160511064610136211),(1309,20804182054),(1310,12545182136590219640870),(1311,129757741858885),(1312,3514711),(1313,3210102802481169088534),(1314,47834460635165),(1315,18858024982),(1316,175930249445405),(1317,208915598770268),(1318,9335160511064878760114),(1319,17181909223),(1320,1387199398496583700),(1321,1076486769141743812),(1322,53332622934076),(1323,8389042196),(1324,8389304373),(1325,27716395046),(1326,21475762217),(1327,210014908899359),(1328,68727664902204),(1329,563017030878797872),(1330,68723033915430),(1331,123314455468334038047637570),(1332,115466436739913713867169852),(1333,127008023158934),(1334,98966516178965),(1335,567044848352607465658708041748),(1336,14647012050793696116740),(1337,1130538760830238870),(1338,2550390792),(1339,1720442135448969310),(1340,136905708413153),(1341,9076811512392852299974),(1342,1108009218089869510),(1343,153934379532305),(1344,131957436063918),(1345,9076816018191838306482),(1346,68725651447861),(1347,21475860509),(1348,2621617),(1349,1531305793096949828),(1350,70730683680981960566825122),(1351,6641584539998488272936),(1352,14610298719827390726178),(1353,14610298737421724516418),(1354,15385147558010427047996),(1355,131957435981998),(1356,1387155418031472676),(1357,5704687647),(1358,170430141087775),(1359,27716730918),(1360,53332622835750),(1361,1026937277233332422),(1362,2302000),(1363,1139536614974136484),(1364,20804059167),(1365,274853821881965740856030101538),(1366,210015110225951),(1367,2550317064),(1368,2793753),(1369,887308094182588581),(1370,8781650092015765151889),(1371,14351864145614343290884),(1372,1134993975838154805),(1373,12544222866021097381908),(1374,1135032458745356329),(1375,28722905110),(1376,47834259308582),(1377,140752589529248),(1378,47834460635156),(1379,139104933036257),(1380,1585320401457291293),(1381,414377900465373204),(1382,169330495365155),(1383,1153045214363574432),(1384,14020088513050473963580),(1385,9445872513900143747260),(1386,176480005619772),(1387,8389361724),(1388,1080990368634101844),(1389,1108012517093875847),(1390,1153054011731746992),(1391,1013430327111630998),(1392,127008761372838),(1393,127008962699430),(1394,131956697145385),(1395,7674638256169192398983),(1396,127007552766087),(1397,76473266007766068068892829),(1398,131951059410985),(1399,6936718953624775065733),(1400,15385147560759206117436),(1401,1117019159479066665),(1402,1108016365720871110),(1403,1085494518889906311),(1404,1135033560404377661),(1405,1121518367436062870),(1406,153933574111237),(1407,175929444237353),(1408,1139531116677685405),(1409,968373436358566035),(1410,21475221521),(1411,1139534415481462938),(1412,6510305365),(1413,20803928083),(1414,2539539),(1415,1531305792627163204),(1416,14430150789),(1417,136354743590953),(1418,193520556793941),(1419,119996218156275477900443679),(1420,436900847076155412),(1421,20804427798),(1422,50583239385108),(1423,140754468438203),(1424,210014103674911),(1425,1053966022494265479),(1426,53332622934047),(1427,9150589481488032718968),(1428,614092616356500735821922615416),(1429,122406174359337265258348548),(1430,210027525054511),(1431,7674638256169058181253),(1432,1585329197751697485),(1433,70730204155725630730969234),(1434,968383331761438748),(1435,20804157471),(1436,1724930336409993238),(1437,23690199062),(1438,436900847076114454),(1439,1585335794821406800),(1440,208924121587772),(1441,1711436585461653564),(1442,208915598762076),(1443,27716730967),(1444,968387732626989206),(1445,208915598639163),(1446,614081130122138649675026276472),(1447,229256563884124),(1448,1711436585461653596),(1449,9150553421901131186296),(1450,210014908588079),(1451,1450105),(1452,210013029539887),(1453,127008492937426),(1454,170427591024662),(1455,1711543788650594349),(1456,153937332477957),(1457,56494340006368608041272482465790869508),(1458,9445872479811256221844),(1459,25636356155),(1460,10551960975468025602070),(1461,5801467373239612131826832995696658),(1462,130857387704535),(1463,1720568579890094159),(1464,118211795656861),(1465,170431214927919),(1466,108312969494662),(1467,421967749342159459622477478531063248732164),(1468,21475860539),(1469,153945923797014),(1470,8634103167071704154212),(1471,1080983771162443888),(1472,28789882900),(1473,68916594074378699415814276),(1474,175925887344657),(1475,210014908981327),(1476,25636487227),(1477,70730204196258027511496836),(1478,114860497212360430753292365),(1479,2271899778577775274351287710793772),(1480,15053047628335000698926),(1481,2793783),(1482,284377893859581741964303672503540174658025827975970822),(1483,141304157634657),(1484,1108016365720846543),(1485,14905446625006944854050),(1486,981902380337037398),(1487,67076719624284),(1488,3547196),(1489,8188051516),(1490,28992028766),(1491,1531274456948449348),(1492,4026712084),(1493,15235457229),(1494,68725181480989),(1495,1531279404817883141),(1496,74961333834901890245099640),(1497,21542715414),(1498,6308626454),(1499,127008023117960),(1500,1117025213370474616),(1501,1117019159478968361),(1502,68725986607135),(1503,1711436586065690677),(1504,633901773822875873974379053176),(1505,139104932995287),(1506,1153045214564835488),(1507,1153045213557817503),(1508,1724945734069534770),(1509,14130768977492731273276),(1510,9076883578782177681574),(1511,2751627281),(1512,1157562005579407395),(1513,14942340134597927993410),(1514,3137555),(1515,14610298741271156064322),(1516,1035950524204638342),(1517,1139548160853377249),(1518,53332622876701),(1519,9335174030109158318237),(1520,1585335794821480533),(1521,1585320401323008017),(1522,1585320400853245969),(1523,154487894032464),(1524,436900846270316552),(1525,74357461301979076122427542),(1526,959366236432547868),(1527,8389402653),(1528,4624854909797813294788254985568404),(1529,62128715538454),(1530,21542354966),(1531,127008492937239),(1532,64382642513860942950875268),(1533,1108003719927685279),(1534,114362498031751),(1535,113812742217864),(1536,1026937276561686660),(1537,1153060609606951141),(1538,23019339886),(1539,114856402354971225879183420),(1540,1085493418036592804),(1541,3579091739247999860758),(1542,5132058759699407531524040141357188),(1543,117112082702483),(1544,756691605327175720),(1545,8486159873128128094249),(1546,18858360854),(1547,132504439890055),(1548,9076838540037124849798),(1549,1540298698834763798),(1550,1080989266169765928),(1551,1720437186975506463),(1552,118208171401311),(1553,1008898681883779112),(1554,1085493419445756077),(1555,129757876101284),(1556,129757876101316),(1557,1108003720128938134),(1558,6678478045741919027240),(1559,7859128219301800099880),(1560,1121527164602982497),(1561,127008023118020),(1562,14430150852),(1563,15369674962),(1564,1153054011597529264),(1565,3579091739248268337174),(1566,563003285842878486),(1567,8389599342),(1568,1153054010859307168),(1569,20804059171),(1570,188022327492678),(1571,1720563080654151702),(1572,14295400595),(1573,136901345189923),(1574,1540284404713824278),(1575,8120885279),(1576,680125466342883363),(1577,3088695),(1578,2547833),(1579,8255381526),(1580,9224480049372071608498),(1581,169328817643540),(1582,1121518367436087431),(1583,20736819220),(1584,3539065),(1585,14295908485),(1586,1085498367919530160),(1587,153934379515921),(1588,129757741859029),(1589,393251),(1590,1531277205324726301),(1591,3375225),(1592,188572754436118),(1594,68727060586549),(1595,991267),(1596,1053962173398220835),(1597,20804182047),(1598,131948307882019),(1599,1139543212245663908),(1600,14295474309),(1602,123709957603473),(1605,2621629),(1606,175938841034988),(1607,139105000063097),(1608,132506252460192),(1609,8389304349),(1610,1085491219684122781),(1611,130857387729111),(1612,3547325),(1613,720662262378037309),(1614,127008962543780),(1615,1080995315497418888),(1616,125908377288852),(1617,11363577188362316300317),(1619,1013424279260496031),(1621,1040449725517054102),(1623,74357129229057803179778183),(1624,127008023019656),(1625,136905372737751),(1626,633901773564562913995982946480),(1628,14430150861),(1629,1153045214564442269),(1630,117111948681414),(1631,140754468626620),(1632,1062975421308969141),(1633,17181909203),(1634,140754200207508),(1637,118211392823431),(1639,25637412989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692193,get4 s2692193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b41708c4d1035 0x18442f98ca085c3 0x4fc07282e11026 0xbb436d86911482) (w 0x207c0e881cf025a 0x275440b42e19896 0x31dc41842e185c2 0x3282170c2e11897)) (q (w 0x17f45094c4d8896 0x31de306883098e7 0xbc440182a518d5 0x1dcc63b8649105a) (w 0x7440e782e911fe 0x1a5c40f42e185c2 0x181c413861117a2 0x193c63e4bd185e2))) (q (q (w 0x208c30882f11006 0x72a5e8c60717a2 0x6fc21b8b03165e 0x13143d087c312fe) (w 0x288c14a82a3064a 0x2ef44c98a070fc6 0x73c2aa882d0c2a 0x20d4178880303a2)) (q (w 0x72e5e8881b05c2 0xba43d0ca210c81 0x20d40e881cf0c2a 0x208c61885a305c2) (w 0x2f4440d86470396 0x11bc17082f11006 0x13ac2768c788397 0x27d44164647904e)))) (q (q (q (w 0x73c17888030c9e 0x10fc38247c383a2 0x3282413c1d303a2 0x154440f8a1305ca) (w 0x17c42f986051046 0x185441388130c22 0xbc440182e1106a 0x205c09682ed0dae)) (q (w 0x1f0c0e881cf0396 0x7440e78a228f87 0x133c17088350c2a 0x1f0c40d81cb102e) (w 0x12ac49441cb9896 0x1f0e1098bcc85c3 0x26cc0e583ad100d 0x8541c68546875b))) (q (q (w 0xeb436b8c429007 0xf6c1d343ad839e 0x24a61ed8526904f 0x27d61f0826f0b39) (w 0x28ea598c4a91661 0x72c40388ff039e 0x72c5668806979b 0x296e52d86ca959b)) (q (w 0x72c40381cf159a 0x39452d82da97a3 0x17cc31c84670622 0x73c32586110bde) (w 0x204c0e58807039a 0x296e1d6883517a2 0x26cc16a83110c71 0x73c2f782e90dae))))) (q (q (q (q (w 0x72c40381cd03a2 0x2f4630883ad106a 0x1d04621c6dd1475 0x31ae0e58807039e) (w 0x31ac27f85cd1325 0x192441681d1039e 0xeb441a8bd1099e 0xeb66258a5b1036)) (q (w 0x130240dc3fb0a25 0x27f461c4a5b879a 0x1924532883497a3 0x72c40381d1039e) (w 0x7461d6881713aa 0x1214018805b18a1 0x20d61d688170746 0x29961d6819b102d))) (q (q (w 0x112c303883508d1 0xd22234c3ad102e 0x1d0c37185230b96 0x1f8c55486d711fe) (w 0x11a41af83670c8e 0x153441183890cfe 0x7340e78a65103e 0x205c0e8882d03a6)) (q (w 0x2f3436541cd875a 0x734566881283a3 0x315451d41cd83a2 0x73441881cf03a3) (w 0x17820e5c1cb100e 0x2bea0e6c58f085a 0x181402b41cf8896 0x74e303896e80af)))) (q (q (q (w 0x299a1d6c60518b1 0x12d42c244698ace 0xa161df82848b0b 0xaf22e5c64d1969) (w 0x46215dc2bb0482 0x152208ac115001e 0x2e3208cc5450be2 0xfc60042bd896a)) (q (w 0x157446045458746 0x2143de45498aae 0x1f44454647909e 0x12a41d94743909e) (w 0x3c459547e3893a 0x7459940f18396 0x43c49089a8900f 0x205e4fa81969027))) (q (q (w 0x1bc20f2c1e505b1 0x7040b546f18396 0x7e40ca8197001e 0x187c4d440398072) (w 0x7e6324861082d7 0x2b4c40fc5ef0c21 0x20b61ee863c9047 0x20c647f88fd1389)) (q (w 0x11da41ac4350a25 0x23b24b7c4470242 0xba248ac13f122a 0x4b40a049c585f6) (w 0x299e4628b7c94cb 0xcd62c883350c79 0x119c566c11117f1 0xecc251845a95f7)))))) (q (q (q (q (q (w 0x2cae0e586670de2 0x2cce09782c905d9 0x255425a83d508b5 0x136c4ef43d59212) (w 0x168c1494b7d8262 0x206e40d850c971b 0x18325e6c42d0a1d 0xc8c31647778eee)) (q (w 0xb045fa834297f3 0x16c02f848097eb 0x18241c48a7c9897 0x186c26a863e98a3) (w 0x315e62b864098ab 0x268237dc6fb0701 0x31660e584d509b2 0x31ae3c686ed0685))) (q (q (w 0x4a63bc2c311f1 0x18d263cc42f0846 0x11aa63ec7c50b2e 0xf3427d4c838bfa) (w 0x72c5554c8789fe 0x80e0e582029557 0x220a55bc1cb156d 0x72c33348838396)) (q (w 0x29c60e58a708ccf 0x274a331c1cb0cc5 0x72c34f49d38396 0x2a460e58a908d3f) (w 0x1ad2330c1cb0cc1 0x72c11f46b58396 0x2d8e0e58b62847f 0x2e6a4d0c1cb1341)))) (q (q (q (w 0x72c1954b9b8396 0x2c5e0e58b168657 0x2a073c1cb01cd 0x72c104400b8396) (w 0x2dde0e58b768413 0x4025cac1cb1729 0x192444e41018396 0x16ac46841cb9142)) (q (w 0xdbc1d14c898b4e 0x134c4e689ea994b 0x198c358820e9953 0x1cb2656c5350d63) (w 0x1343334cb58d82 0x5c4076819d033e 0x1340cf40ed81fa 0x3bc080814d033a))) (q (q (w 0x1a6c39580ed14b6 0x321c1f583b30d6e 0x1a942b484fb09fe 0x136375873d0dc6) (w 0x3b645283a9114d 0x2682077c66313a5 0x13207ec709053e 0x18746548345000e)) (q (w 0x191447589c30c86 0x3ec4f5404d89a6 0xa7e16885dc82e3 0x13434dcba10f35) (w 0x1e455b8676809b 0xb640f281e10cef 0x79c33186aa8d6f 0x1adc113802503cf))))) (q (q (q (q (w 0x2452113c0fb1532 0x1ade07a86ab825a 0x7400980190ec9 0x10a42ec472b9172) (w 0x199c1d94a5b8b1e 0x10cc2c485e0956f 0x6540d381969953 0x32de0f082d8834f)) (q (w 0x3ec663c0f30f9d 0x9bc13681969993 0x2a360eb8a8c999b 0xb5416b802b03cd) (w 0x79e09389148057 0x2456120824b0675 0x182410a83950a8d 0x13342638a9299a3))) (q (q (w 0x16c613c85b099a7 0xe7a651c31d1945 0xe7e1b7846d0062 0x31a62b9856f18d1) (w 0xdec08c4cd5918a 0x150c034854099af 0x336e2b9857119b3 0x337654986ef0701)) (q (w 0xf041dd854f14cd 0x155c46e43bb878a 0xf161038a3a8783 0x244a66fc2071551) (w 0x338e4958ce18c2a 0x190447584d71555 0x339e2bf89a099cb 0xb6a674c5551095)))) (q (q (q (w 0x4b423c4ceb805e 0x1bee33386fa99db 0x149a677c63b11c1 0x15bc12385291566) (w 0x336c10c4ab38ae6 0x111c3824cdb8a86 0x33c603282188e0b 0x22e432784390bb1)) (q (w 0x15cc2b7857100ae 0x33d60968a1899e7 0xae46798b5711b9 0x33ce1268247056e) (w 0x18e03380630611 0x33de01f80d506b1 0x33e6267812d1769 0x33ee2678c7108f1))) (q (q (w 0x2ada67ec31112b5 0x25f429443e987d2 0x15bc128824d118a 0x8bc679497d8ae6) (w 0x2c6e58d8c4499ff 0x23f43be86dd025a 0xdec4558d018ee6 0x33fc2a181190c12)) (q (w 0x33fe30685730ae2 0x2374302822f0a85 0x33cc2b9857119fe 0xc4418f8cee845f) (w 0x14a2677c56f0aea 0x15cc2b78cf38466 0xeee11788cf0776 0x33fe431854f12f9))))))) (q (q (q (q (q (q (w 0x1a7a66ac54f19a9 0xd0a681c3130636 0x7945bb496392c6 0x47c10588ff1366) (w 0x1b8c37283130636 0xd240b889051326 0x233c14a88810aca 0x231407d82c1045e)) (q (w 0x8cc178852910c6 0x1afa119c5730ade 0x112c301826701ae 0x2fd409688ab0c0e) (w 0x9442ba886319de 0x226c17882950ae6 0x8ce1dd88dd0466 0x10e445c84cf1541))) (q (q (w 0x183c45585d90812 0x154446243bb8c0e 0x2a86425822f119e 0xeee2b785710775) (w 0xd6c677c38b182d 0x22e467c88ab08a6 0xeec30886030c9e 0x14a4559804105ba)) (q (w 0x15d41038aa10a4e 0xa542b9856f1056 0xadc425822f119e 0x91e12682470572) (w 0x80e16182c50405 0x2f5a123c233048d 0x91c1e042b794e2 0x8cc425822f119e)))) (q (q (q (w 0x185c2518628845f 0x91e03489068467 0xae62b9856f0a51 0x336a1ddc555119d) (w 0x275445543c18c0a 0x15d42b786349057 0x15c41e0490791c2 0x9ea126c573049a)) (q (w 0xc7c41583c193c2 0x20ae48382f110c6 0xeee425824d0775 0x8bc2ed88d91056) (w 0x233a415c56f0ae2 0x1eac32249078a9a 0x133c0968c71123a 0x15c46785a51543))) (q (q (w 0x192446c85730ae2 0x336e415864b1172 0x180c12882df08cd 0x336c128c8ab0896) (w 0x20ac30785730aea 0x23641788ce885bf 0x22e402b88cf0c92 0x20ac2b985710c96)) (q (w 0x27ac188863a99b7 0x336c43180fb0582 0xb7c44d856f0aea 0xbac067802a85bf) (w 0x83416083c505ae 0xc7c51d80a315a2 0x1e6c33886dd0c2a 0xae67087931212))))) (q (q (q (q (w 0x15c42a181ff1475 0x14e451140cf8ae6 0x133c6388cfb123a 0x276c511c12d1542) (w 0x238430a82f11096 0x15c402b88cf05be 0x18545114cdb8ae6 0x15c42b98057119e)) (q (w 0x2aaa674c2df11c2 0x33a41284d05893e 0x336c4318a591136 0x238430785750a3a) (w 0x94641582df0ae6 0x226c5ba8c21137d 0x2ef422584530ff6 0x180c51182071156))) (q (q (w 0x15d417882dd1096 0x238430a882b0c1e 0x15c402b88cf05be 0xae42b785730a4e) (w 0x25ca16ec251118a 0xb74431831f0582 0x94446282b903ba 0x241a128c2df11c2)) (q (w 0x193c46c82f1049a 0x93641582511172 0x33c16ec02b119d 0xc7c568878d0dba) (w 0x183c440824d10c6 0x236416f88e10c2a 0x20ac12888b90c9e 0x236417883ba819f)))) (q (q (q (w 0x20ac12888b90c9e 0x8b42a182dc849b 0xae412688631566 0x193c46c80cf118a) (w 0x238430782511172 0x15cc2b8882b05be 0x3ec4ba40cf9102 0x9463328662849b)) (q (w 0x246415cc91d0f55 0x2b4216ec12d11d6 0x133c67642df98d6 0x15d616382e88777) (w 0x183e0678625172d 0x15c43078c651171 0x176c46c822f0ade 0x2364117856f0ae2))) (q (q (w 0x22ac39e89aa8c1f 0x10243068b6d0ef6 0x15c42ab85dd119e 0x212c11785730ade) (w 0x183c470864d1172 0x176c06788dd11b2 0x2364117856f0ae2 0x237407d8cfe8f57)) (q (w 0x39435f889b019e 0x233c3be8693028a 0x1fee2b8857316da 0x220c08086f308bd) (w 0x226c43184a90fc6 0x233c2a78cd512fa 0x2db43dc807300de 0x15cc2b284370ff6)))))) (q (q (q (q (q (w 0x177406788dd1102 0x25542b78571045e 0x134426788ab0eea 0x1cf428084ff0916) (w 0x177430684090ef6 0x15bc2b8864d1172 0x33c46e88d9045e 0x183c3d585db11c2)) (q (w 0x8bc2b7857111b2 0x8be25a86288203 0x29c22b2c69f1395 0x402102ca91040a) (w 0x33c46e884b0abe 0x13fc24f89ca8c1f 0x4ac33347ab89f6 0x185453b47b98242))) (q (q (w 0xc8c15083428ff7 0x154c5b688ce9057 0x33c46e85730ae2 0x1e433c8a908ae3) (w 0x19e625984fa80f3 0x196e02580490cb5 0x10d4287484b825a 0x83c35a86ac9103)) (q (w 0x3ec51f89c68d5b 0x15c463488ab1136 0x1564462897d10c6 0x40430785730ade) (w 0xf52067c0cf11ba 0x4343904101887e 0x15c60ff82ee8adf 0x2f8a2b9c3eb1341)))) (q (q (q (w 0x7f411c460f895e 0x218e32689a88e43 0x136423983f112d1 0x1b0439684be87e3) (w 0x128c30b87768d83 0x22ae2c1862a9137 0x50245cc05505dd 0x2c3433348c580e2)) (q (w 0xf4c1b1884b0766 0x117422f8a65091e 0x23b421f8c4507de 0x184c31f48cf825a) (w 0x193418748d98c76 0x186630c862a861f 0x1bca46ec0270de1 0x11dc0a083ef004e))) (q (q (w 0x117c1e988ed091e 0xbba470c43f08ba 0x1bec62b89078a72 0x78c16d497387de) (w 0xc8c455497d8636 0x26fe219839c9157 0x1da230cc3170c31 0x15ac3b44a3f85fe)) (q (w 0xc6c16d47698ada 0x29c03541df83be 0x1cb437a836494cb 0x2a4a1b2c3d3097e) (w 0x14ba25fc4b50946 0xf4c37846f58b12 0xd0a396c45d08be 0x19344324a778636))))) (q (q (q (q (w 0x17dc2934ab390b6 0x4be0978b0a972f 0x94a585c2070701 0x33c19c4253819e) (w 0xcce06783328673 0x98a514c0cf1451 0x33c5154263819e 0x4e06780129457)) (q (w 0x7200cc0cf0031 0x33c5c5401d819e 0x19ee067867a9717 0x2c8a34bc0cf0d2d) (w 0x33c5754b23819e 0x2f8e0678c7895d7 0x2a32403c0cf100d 0xf2c28040cf819e))) (q (q (w 0x28fe1638a3e951b 0x1672610c0130ed5 0x7439a4c65999a 0x106c591801318d3) (w 0x643ae4c6b884e 0x308263cc013003a 0x14a2610c01d0032 0xb9a2c6c1eb0b1a)) (q (w 0x14bc2ff85770f82 0x7438947c18a56 0xc7c3184ccd8026 0x335602584768c63) (w 0x31a266dc5e705a9 0x274a634c0130032 0x1f1a674c3130636 0x3ec42d4ced864a)))) (q (q (q (w 0x336e66d862c99ff 0x3272683c0fb10c9 0xaac0614d0983de 0x63c0cb81a90672) (w 0xacc12941a9811a 0x343611c8d0b855a 0x233e467812d11c1 0x18dc2f082871455)) (q (w 0x18de2c7842914b6 0x1cb252dc3db0741 0x78c16a472d805e 0x6466641e38636) (w 0x343e14d8986999b 0x321c3dc83e70765 0x133c07c84ff162a 0x23f446743e786a2))) (q (q (w 0x1dcc36e869312aa 0x199a467c77d0eea 0x1902688c0eb01f2 0x13a46104d138b52) (w 0x10842874d1589c6 0x2d541a14d178c9a 0x300c2c48b969a33 0x347654b85429a37)) (q (w 0x1f4a68fc0f50fbd 0xf9c2394d2181ea 0x10fc520873d11da 0x348e1e986c087cf) (w 0x2a9a692c64b0c71 0x16d42a141eb83d6 0x117c55889109a4f 0x10e42894ab1887e)))))))) (q (q (q (q (q (q (q (w 0x2f02695c64d1a53 0x1e1a5e0c61f09d2 0x2f046204d2d89d2 0x239c19b88630c9a) (w 0xd8436048638382 0x34be2748d169783 0x23b2698cd1f1595 0x4b4699c4cf18e2)) (q (w 0x1a4452088e09a6b 0x34de36b86db12aa 0x94a69cc64d1805 0xe342a245978b2e) (w 0x1d9e37687668a8b 0xbaa69dc0550df5 0x4b45c04d3d8dae 0x2ac607a8ab09703))) (q (q (w 0x244269fc06d0281 0x2f245c44d41954a 0xbaa6a1c61d058e 0x3516495899b9336) (w 0x2c326a3c3790741 0x35263338b810db6 0x1334205837d0d99 0x339e2be8ce68d9b)) (q (w 0x18ea6a5c58318b1 0x319617385fb18ca 0x2e046a48055157d 0x11641d986c1148a) (w 0x2afe096836106c6 0x222c0f6809318c9 0x65c0c8804502a2 0x35260e080e51a22)))) (q (q (q (w 0x50a6a6c84b0281 0xd7c3e04d4f954a 0xaac04c47c188b6 0x7041088239032e) (w 0xdc43ff888b0e86 0x2a9c295892f04a6 0xb9c2ff82cb059a 0x8740728d1f066e)) (q (w 0xd2204cc1ef1066 0x131416e4d518536 0x35560368aae9aa7 0x2afa6abc12d10f1) (w 0x1adc55884a509b2 0x22f400388630fbe 0x12944318d30894b 0x129609688bd087e))) (q (q (w 0x1ade2c583690a5d 0x2afe12980cf1a4d 0x11dc26c804b19b9 0x1a34391814111da) (w 0x254c13d4d31887e 0x168c08c495391f6 0x356e2e18bbe9ab3 0x35760f883710a5d)) (q (w 0x28a26afc4270f0d 0x17c42954d618bfa 0xbb41f78d3a9ac7 0x34ee21f847711da) (w 0x26826b2c5a71341 0x144a6b3c4b50946 0x10a42f04d69885a 0x35b609688ec9ad7))))) (q (q (q (q (w 0x35be1bf837d156d 0xd226b8c37b1ab1 0x35644694d73854e 0x117c5e0845c9aeb) (w 0x2f064d989551946 0x117c22e802f06c9 0x26cc4aa8ca305b2 0xb0421f82eb0dae)) (q (w 0x1e8e3d188ec86cb 0x258620b89611ae5 0x1a343918cd50281 0x348c22e4ca38256) (w 0xa644de4cd588be 0x13545e08d3c9a47 0x2f06160843f09b2 0x34f6106837f1485))) (q (q (w 0x31fa1b2c4d506c9 0x79a6bbcd390bee 0x1cb416d41e789b6 0x1cb64d9895512ea) (w 0x16541b48b970c69 0x4b416087a2972f 0xd965e083648f47 0x8dc63f81cd06f1)) (q (w 0x262c443839d046a 0x4b44824bc18866 0x75463f882e9af3 0x4ce0998d3c9af7) (w 0x15040ff837b1485 0x10141844a438a86 0x52a69ec5b90806 0xa341478291141e)))) (q (q (q (w 0xb6a6becd3d0b7a 0x168c02b4d7f8622 0xe142d981189b03 0x3402e8d469b07) (w 0x36162d985de9a8f 0x361e1b881f50a55 0x30726c4c0650a8d 0x15644594ae595ca)) (q (w 0x157441c4c1d9176 0x157c41c4d8b90ba 0x157c4684d8d90ca 0xdc44054d8f908e) (w 0x278e4f188ec9017 0x30626c8cd1d0a8d 0x15544714d93802a 0x278e09689e29b2b))) (q (q (w 0x154c4604d97899e 0xda451a4d99918e 0x361620e8d84946b 0x94a2a2c07d0a89) (w 0x16cc5cc4d9b8b22 0x36762a888b49733 0x26044e64d9f9166 0x368e50383451b43)) (q (w 0x18ea6d2c00d03ed 0x7fc6b84da78c3e 0x36a62ad88b29ae3 0x23026d5c55b1175) (w 0x155445a4dad8aaa 0x1f526d8c8bb1b5f 0x15344234db38ab6 0x206c2718ccc9b6b)))))) (q (q (q (q (q (w 0x36de0e08cbb1586 0x106c6dcc4e90a11 0x36f62a688449b77 0x165a6b2c5a91ac9) (w 0x165431a45978c42 0x370651089ae9b7f 0x33e26e1c0710285 0x2b0c68a4dc5854a)) (q (w 0xf6c3e24d158a1a 0x18e42cb863c9b8f 0x371c31a45978672 0x372614d8ce89b8f) (w 0xda4215809107c5 0x36844f54dcb8b2a 0xb044b182d69b43 0x73632681cc92c7))) (q (q (w 0x35ea6e6c1c113f1 0x193c6204d7b83b6 0x32a63268ca89883 0x1bc21a9c3531105) (w 0x18245f546f1869e 0x1bee1a886fa9107 0x1bca46ec35111b9 0xd4466e434f869e)) (q (w 0x2fae2b38ce68de7 0x172a66ec3511add 0x440d445cb9952 0x2f063268bc08353) (w 0x34ea595c3531655 0xd444b94ce7800e 0x237602588dc92e7 0x293a0d4c1bf0351)))) (q (q (q (w 0x351c0be4d3b8c96 0x35be2aa88ba9a8f 0x2b4e2c48cc115a5 0xe146c18d471b09) (w 0x5ac5ef872b083a 0x1bca5efc6491a76 0x1a2c26a88ff1172 0x244435583ef06c2)) (q (w 0x1aae0968a451562 0x1aac3e98bdf1b55 0x22dc29884571166 0x351e0968d331a76) (w 0x309c30f8369100d 0x16245698b991852 0x201e28c86050c92 0x52c60c80651af9))) (q (q (w 0x14643028385156a 0x52c03281b69afb 0x27641e1838d014e 0x35f4395861f02aa) (w 0x34ec40e8dcb037e 0x36161528d409afb 0x34ec6a388071176 0x367a403c12d1a66)) (q (w 0x1f5a6a3c12d1a66 0x373e46688c10d56 0x1fdc65d84c510f1 0xbbc5c086da9ba3) (w 0x4b46e88b81840e 0x2e046e74dd183ce 0x4b46a3864b1ba2 0x81c69b82ee9a8f))))) (q (q (q (q (w 0x4b469988b5116e 0x36144684dcf8a3a 0x17bc2f88ad31702 0x351c6e7864b0c22) (w 0x201e0968007100e 0x14225c0c649149d 0x201c1794d4789c6 0x2b4c1bd8aa2900f)) (q (w 0x17bc2f88a450c6e 0x10cc6db86110f8e 0x19240968d331086 0x351231bc80508ae) (w 0x24443458a4591fe 0x210c69d88470b4a 0x18dc426812d1a66 0xbcc40381e70fce))) (q (q (w 0x18f43108d9a8c6f 0x1c1a403c3390c72 0xd9436e856d0ad6 0x10fc16087a304f6) (w 0xd960968d33000e 0x2b1434585370291 0x216c69d885f1222 0x18940968d3306ca)) (q (w 0x1c1e2a688b28293 0x52631b82f10291 0x249c51084db135d 0x219c31283648c6f) (w 0x138c69643658292 0x249e2fb863a8f47 0x238a431c62510c5 0xd9446d8625094a)))) (q (q (q (w 0x4b469981e70ffe 0x9429141e78292 0x15ec1b085e90df6 0x2c341758141188a) (w 0x23f43a28ca31a62 0x1c6c4aa86dd0d26 0x1aac66a871f0e2a 0x10fc31281e70a9a)) (q (w 0x4b4699888911b6 0x5246ab84d509b2 0xa1c515899c83cf 0x10cc65485890bb2) (w 0x22f41b288330c9a 0x79c464812d1a66 0x171452241e78292 0x4b44888d410d16))) (q (q (w 0x5260a481e711c6 0x79e213841b0025 0xd121b2c6750d15 0x2f7c6ce44a59b42) (w 0x52a291c4571166 0x210a2bdc38d042e 0x148a33ac8bb1b52 0x148e19b86491046)) (q (w 0x35f2355c0771a9d 0x1ec46d785191b0e 0x1fcc26286750d56 0x22ec4978879054a) (w 0x3484421812d0a46 0x52423782f31a6a 0x19d61b883a28a47 0xe82291c52305ed))))))) (q (q (q (q (q (q (w 0x1c7e0a1871b80da 0x1d1620b890f1ae5 0x2d9431082690071 0x26dc19b816b0c7a) (w 0x3d43e340398c96 0x1f542a887d69047 0xe44118d3b01ea 0xbcc291814901ca)) (q (w 0x192c40f89b68073 0x243e51082ee903f 0x17c456985550fb9 0x34ec30887d70bde) (w 0x207c41180f50c96 0xe417985230292 0x148e2d489bc8073 0x143e0e087a30a1d))) (q (q (w 0x1ffa01cc03905ed 0x212c0a1481f925e 0x1b9c47f88fd0ce6 0x15437d49b78dc6) (w 0x3e40968c4505de 0x2dca522c12f087e 0x217a2f6c5ad0bda 0x34d467f4ac58a9a)) (q (w 0x70468a4ad38292 0x3ec536892f0fd2 0x2b4e569864b0292 0x15a42b58bc90c81) (w 0xbc4569456b8ada 0x34d445e4ad38072 0xa6c34f4bc995a6 0x3ec0a44bdf8542)))) (q (q (q (w 0x151a651cad310ce 0x1e1c6328385045a 0x234c1e485ef0bee 0x205c2a683b30c76) (w 0x222404c88c91a92 0x4b443c84d509b2 0x6440aa886311c6 0x24bc3ff80e50382)) (q (w 0x347c5e4833711b6 0x2b4c0a480391946 0x2662ae872e8073 0x153c42341498e26) (w 0x22d240bc549108a 0x2132431c8430aae 0xf9a569c5530aae 0x299a1f3c4cf0eae))) (q (q (w 0x157c46b47579a8e 0x3196271850c9793 0x2912651c41b194d 0x4b44708a4589b2) (w 0x1df434986dd13c6 0x1dcc47e877512aa 0x153c42f48e18c1a 0x262445a4ca790ba)) (q (w 0x335636e827a9313 0x1df436e8a4513c5 0x278e306877311fa 0x29165158b1f04a5) (w 0x2c7e410854f1049 0x233c495856918ad 0x4b4003860d0ee6 0x24ac4b94d158072))))) (q (q (q (q (w 0x1df43b9837f0dba 0x21e43068a1913c6 0x4b468a80eb01f2 0x4c1ae49738072) (w 0x36624f1c019003a 0x17dc31c486d90da 0x20bc2ac88209a2b 0x21942a9885e9a5b)) (q (w 0x350608d89249a63 0xb6229ec1e10a79 0x317e162812118be 0xc4c18d852313a5) (w 0x23d647a813e8a47 0x224a291cdc90a45 0x41c6244d479a76 0x1a4c3a089aa9893))) (q (q (w 0x23a409f49ab828a 0xf601e846c91d3 0xd226a4c3770cbe 0x1fd26abc3451b92) (w 0xfec0654d7d8ab6 0x7f26c2c0ad0376 0x12344e54d9984d2 0x1c9e3938472891b)) (q (w 0x1e1a6cdc28304a5 0x36762fc861f12f2 0x2844390c2410e41 0x36a64bb84fa9b43) (w 0x197a03fc07f0351 0x1fd20d4c51903e2 0xc844e94db78ab2 0x17e45ed4dc9862a)))) (q (q (q (w 0xb5a6e7c58f12f2 0x335c6804dd18586 0x24ac62b860d0b46 0x4b447f8571025a) (w 0x374e21a83a699af 0x25c26eaccd718dd 0xeee1dd88311ae2 0x1c5a6ebc1070ed5)) (q (w 0x34740a54717820e 0xb6c12a834a9a3b 0x291c48842558636 0x24ac1dd4a47825a) (w 0xeee267812d11fa 0x1a2a5d2c6dd1749 0x376e09f8dd98776 0x219c3028ac710b6))) (q (q (w 0x37766ea812d148e 0x377e18d82a112c5 0x256a6f0cd0b0399 0x17e461b4de3854e) (w 0x6400e83569bcb 0xdce1bb8373078e 0x28ca6e1c12b1b85 0x37a630f8de7889a)) (q (w 0x1dca6f5c12d188d 0xd626f6c60d0776 0xd9c227844d078e 0x119c1c2838d06de) (w 0xd6a6f7c3a5074e 0x113c2a38adb03ae 0x11b401a839b0bfa 0xd63028def08ce)))))) (q (q (q (q (q (w 0xd9c52183fd0e55 0x119c236843d0bfa 0x277c2628de9006a 0x29043cd8b7d0fe6) (w 0x39449286db0dba 0x1f4c160812d0c0a 0x377417a8d3b01e6 0x2a843368cf89487)) (q (w 0x28844ef4b7d899e 0x133c4928c711bbb 0x290e0968a431bdf 0x290c4b98d4705e9) (w 0x2df2521c12d1bde 0x34ec42d83bb0e6e 0x2df45c0886496fb 0x11d2521ca4305ea))) (q (q (w 0x1e925bec4d5088a 0x21326f8c2a5054e 0x3126f9cdf115da 0x245c63740c5814e) (w 0xf641fe801898df 0x2e4634f8b909beb 0x230a6fbc44d08c9 0x247416b4df98a9e)) (q (w 0x1a3434589b311fa 0x37f62a888c89bf7 0x6ea6fdcdfb027d 0x2ac6c281b5141a) (w 0x36163658cb6941b 0x300c68d861f06e5 0x37fe2fc84649a37 0x7ac685816904a5)))) (q (q (q (w 0x5a62c485f70c42 0x346a700c6af0eb5 0xe4c2a5416982d2 0x14221c9c5b9042e) (w 0x34c0894d1b8836 0x381621385089c07 0x33024f4c9e904f5 0x300c4ce82650bee)) (q (w 0x13146fd42658b12 0x33062108db8933b 0xd6a6dcc5ef158d 0x36e431c4dfb878e) (w 0x17cc47982f29b73 0xcd452248f38bde 0x381e6e48344866b 0xd22258c4b10a01))) (q (q (w 0x382e7038e09852e 0x4c448c82b913bd 0xae66ff86388263 0x12c2098c4db0261) (w 0x2b9c38944118822 0x1302258c1bf165e 0x1d43dc44c1996a 0x2bf603a8afc95cf)) (q (w 0x1bca65ac0750e01 0x14e239847500a6 0x11ce215841f1999 0x11c61bd84710e3d) (w 0x1bf41a28d511b91 0x9de20f82768e3f 0x199a208c4110e3d 0x1cfa6a8c0f701d2))))) (q (q (q (q (w 0x37aa6ffc07d0106 0x18343b9892b11fa 0x303e2278c0e9c1b 0x35fa707c01306b5) (w 0x17dc641863b01ca 0x38462a987b49aff 0x384e0ea81db1425 0x2f6a431ce0d10c5)) (q (w 0x205c2c488631bca 0x37960788dc890c7 0x38561d3805f0739 0x385e5bf8dbb0ff9) (w 0x218c6c7886315a5 0x1074214801290c7 0x10cc6dd87569c33 0x1fd23abc64d1b9e))) (q (q (w 0x26242a78757189e 0x3c470347579c1a 0x71464240f1827e 0x1d5e3ab886c9b77) (w 0x17046bd81691a71 0x31cc61b41698c9a 0x1df43388d7e9a73 0x7740f7885b0c1a)) (q (w 0x16241b685270dea 0x1bd670685531176 0x1cfc6bfcb23074d 0x37dc22781f11bfe) (w 0x154c1b68c371a72 0x218c3ab86f502d2 0x33042718c7882d3 0x25146e78c4f0fee)))) (q (q (q (w 0x383445a886d0c9a 0x1f46bf46f582d2 0x37dc22781f10eba 0x1bd41b68c371a72) (w 0x38344318169116a 0x17cc40141699baa 0xf7431d46f58bfa 0x93c12583348eaf)) (q (w 0x218e0968dee9007 0x313e15486610d85 0x306a67dc12d19f5 0x133c0968a2318e2) (w 0x306e416859c9447 0x11fa6bfc31f14c1 0x16cc57a4def8896 0x37fe4968bbe8b67))) (q (q (w 0x381e1638beb0c55 0x2efa102c2010409 0x168c4de4e1b8aee 0x22fc32788e49c3b) (w 0x1e346ad86409c3f 0x258c36586711256 0x388630a82c105ae 0x862711c4e30a15)) (q (w 0x38962a1854100d2 0x36c182817f02c5 0x222a713c6390346 0x10cc0bb8dc71b0e) (w 0x10cc61b8dc69c53 0x38a419d4e2b8c3e 0xd542f8863918fa 0x2c1c713815f02c2))))))))) (q (q (q (q (q (q (q (q (w 0x14340e0861f0772 0x38aa63ec5090866 0x38a644f8e27889a 0x38a44b98c7d115d) (w 0x1d9c2e74c7d8a12 0x169415383490ecf 0x181c45687af114e 0x102452784330c22)) (q (w 0x187c716c6350aee 0x16943b383469c5f 0x1eb444b889d054e 0x10cc30885f31c56) (w 0x15dc7178039149e 0x31f431c86350622 0x70c28484090c3e 0x33f431c40398a1a))) (q (q (w 0x1eb4219889d054e 0xd1e30f897302d2 0xf0a3b3cde31159 0xd546b181d503ea) (w 0x31f60bb84810732 0x371c63e87670f5d 0x70c01c83470866 0x68c0af83110a12)) (q (w 0x14340e081610676 0x187c31c863504da 0x1ebc219876682bf 0x18e4188815f160e) (w 0x70c01c83470c3e 0x1f1201cc5090a1a 0x1d9a0afc61f0772 0x18e4188817f160e)))) (q (q (q (w 0x71c21989730c3e 0xe42868509086a 0x68e127816282c3 0x1eea127c5591149) (w 0x142421984351c22 0x10d40b087af18a2 0x38b20b0c9730a12 0x5fc0e3433b886a)) (q (w 0xcec4578b070c72 0x1424286861f086a 0x5860b089730072 0x5fc19dc435038d) (w 0x142401c850d0936 0x1eb201cc61f0c72 0x184471483111bc6 0x187c31c80390be6))) (q (q (w 0x10cc21a8e27113a 0x1cb201cc1610a12 0x22b20b0c5eb058a 0x70c440417f8abe) (w 0x18d6147833e868f 0xe20d1c01b0345 0x25cc42c472d89c2 0x25cc399476790ae)) (q (w 0x5c40c8b0782d2 0x20fa63ec01b0022 0x15744574cfd8aba 0x378e1c1847e9b8f) (w 0x371e4208dc71149 0x378a708c4e51a35 0x221c1ad4de389ca 0x2f162728bc49c4f))))) (q (q (q (q (w 0x2dfc1ab8b8b137d 0x2dfe00c801d0026 0x38a65ce89731409 0x358c715c5fd08fd) (w 0xd5c61a4d638a56 0x281400c801d078e 0x1d725f1c42f17c6 0x4e2716c6090aa6)) (q (w 0xe92717c48509ce 0x17bc5394e319896 0x13442d3864494e7 0x51401384629c67) (w 0x25543a0869301f2 0x8c09f4e358e72 0xc5c62c40238286 0x8c3334e378646))) (q (q (w 0x1b9c47f8673161a 0x11c5b14e398dc6 0x2d8e5d7813f028a 0x2bd271dc6570c79) (w 0xe142d94af58c0a 0xdcc2324e3d8c12 0x11c01383529c7f 0x4fc0a2846308ba)) (q (w 0xa6414d87089c83 0x18346298b5c9c87 0x1240774c53930e 0xbbc0118143058e) (w 0x2c343498c5305d6 0x3916306877d0dba 0x11fa49ec93d1659 0xb7a723c35906b6)))) (q (q (q (w 0xc7402642df8c2a 0x392e18f804c9c93 0x14ba726c31f0685 0xb5c0ee85e71c36) (w 0xa7a70dc31f05b6 0x27a214fc3b507b2 0x5a444943d98582 0x76c2a349e992e6)) (q (w 0x18241c48e4f83ae 0x5a43b34e519032 0x193c5274e5390b2 0x395e72888249cab) (w 0x1c4c72cc5510e5d 0x39762d18c3e9cb7 0x14a2398c73109bd 0x303272fc1db03aa))) (q (q (w 0x5c008801b0706 0x76c0ea8a36981b 0x303422883c6946f 0x14b2606ca370706) (w 0x14b60ed81d50b12 0x398627584ed078d 0x167c0ed81d51461 0x338c3714a318a52)) (q (w 0x7541218a309cc7 0x255c27c4a3183b6 0x20245f682e692af 0x2c1c2a98e569ccb) (w 0x5c00d80111116 0x442ac888a9caf 0x2082733c0170036 0x17047338e699462)))))) (q (q (q (q (q (w 0x2d3c3ba4e579cae 0x25cc4ea874e969f 0x39ae5098e67902a 0x441788dc50e25) (w 0x371672b80170036 0x39aa736ca431ca1 0x75400b80110036 0x2143b64e6b83b6)) (q (w 0x6c14a82a70472 0x75c0ea80170022 0x39b46e28e509cdf 0x39c632a8a4e9b8b) (w 0x1cbc2a688251cda 0x170417884f51c26 0x6c00880171cae 0x303473084809cdb))) (q (q (w 0x208408d87e5146e 0x1d742a689051536 0x1d3c72888370c0e 0x39b440a8d7914b2) (w 0x4400d82f10ed6 0x28c23f2ce57002e 0x156c41288211b8a 0x6c3f287130aaa)) (q (w 0x1f962e080170022 0x364251bc6051a39 0x9240ed81d70b82 0x61c2894c0d8c0a) (w 0x15343ae4d1d905a 0x5c008801b181a 0xc7c1928e64981b 0x75400b81d90622)))) (q (q (q (w 0x17046068e6883b3 0x192c4798ac6981b 0x37163f2881d181a 0xae631e8c1b0571) (w 0x1dac6e28e6f12c5 0x39415c831105c6 0x90c2e08e6b0f9a 0x192c00b80110036)) (q (w 0x399c3f2881d181a 0x4400d8c0d0c96 0xae63f2881d002e 0x2d0a3e6ca311a59) (w 0xa9c1a547e59212 0x154c570882492c7 0xae444581db03ae 0x75e00b801b0022))) (q (q (w 0x1f32518c61514d1 0x4415c888b0b82 0x222c58380170036 0x5c00d80110572) (w 0xae40eb874e8573 0x75e00d8011002e 0x11fa15cc43513f1 0x152c3ae47cd8c0e)) (q (w 0x128c316454b83fe 0x303604283a294d3 0x306e160831f02cd 0x18a2696ca2914cd) (w 0x168c2a54dc58afa 0xd744de8a9f135e 0x1b8c49581d706b2 0x1314723454b8692))))) (q (q (q (q (w 0x75c152854b1caf 0x75c72b4e618c0e 0x30343b64e578c0e 0x1c4c72b854b054e) (w 0xd641ab86071cc2 0x1834445454b83ae 0x19b43954c0d8a96 0x395e26284e70c8a)) (q (w 0x1fb472b8e2d0911 0xa84722811b024a 0x1bb4495873d0692 0x30343be87730ef6) (w 0xd641e1834d0dc2 0x75c1ad83b7077a 0x198a2a5c54b1116 0x16f2606c0eb01f2))) (q (q (w 0x38b62a38541051a 0x34b62e085591a59 0x38a4514855b0e5d 0x152c1ab835d0b82) (w 0x75c1e183b7077a 0x75c1ad835708ca 0xd6c1ab84649caf 0x258a732c1d71cc3)) (q (w 0x1db407d831f0d1e 0x1cd41d1806d010a 0x1c4c73287331c52 0x152c1ac83571cae) (w 0x75c1db83bd0786 0x1a3c178876a8d1f 0x1d743028e2c8d1f 0x222c5838d2c92c7)))) (q (q (q (w 0x2e741ab835d0d1e 0xedc1de83c30a96 0x181460c468f83ae 0x15544b187869a5b) (w 0x170434787130abe 0xef41ac83c306ba 0x382347c1d7076e 0x1384070496389ca)) (q (w 0x39962f284769caf 0x18aa494c9291451 0xca634f8beb0652 0x2a3abc5f70ead) (w 0x399e003812f04f6 0x2a8a062c07b0189 0x242466d4e69870a 0x12ec4d04cdb9366))) (q (q (w 0x39b625785009cd7 0x1194631836d03f5 0xf6020803c9cdf 0x7ec737836d0f51) (w 0x13ac1aa403d807a 0x1504201847e8083 0x100c24041fb8c12 0x362460c4e6f8802)) (q (w 0x18241c78a7a9b13 0x39ce2d08c3894f7 0x39d606980db0319 0x1bca32ec44f0cb9) (w 0x13841aa46f387de 0x1c6621087189cef 0xdca70dc9091c35 0xe244df4e7989d6))))))) (q (q (q (q (q (q (w 0x39f62ea83a69cf7 0x39fe65085fd0a55 0xa045324e8186da 0xa060538a0f141a) (w 0x283616080f313d5 0x15344654a0f864a 0x3a0e2aa88d494cb 0x12ac15e89770a01)) (q (w 0xe245218858857b 0x2e2c1c180129d0b 0x1dac51c80ce9717 0x334430481eb12ba) (w 0x363469885191016 0x37471340cf9052 0x39bc0fd83fd00ca 0x30c428c814b1c5a))) (q (q (w 0x39a206ec3890c0e 0x150471683b507fa 0x13fc2e6834892bb 0x46c48b8b3b0dc6) (w 0x17f423f8967098a 0x20241c480dd12ba 0x37643386070b82 0x28e62e385cd1379)) (q (w 0x12b402180890d39 0x1f2408a8a6d028e 0x10245c58b01139e 0x35740f883a70b2a) (w 0x4d42a583710106 0x202423f848301c2 0x358a044c8570ece 0x28d41b881f11716)))) (q (q (q (w 0x17f4228845306b6 0x134c3f4808912fe 0x20e442e8a39098a 0x217c40885550a9a) (w 0x1844325885b01ba 0x1d9c06788670c0e 0x34c2044c5c11012 0x217a06ec5c10cfe)) (q (w 0x156c2aa885d0752 0x4641538e1c822b 0xe2404282310f4e 0x28443908a808d3b) (w 0x34c2a580650232 0x1a741d283fb08ce 0x153442f8a6b0712 0x131461a836d10ba))) (q (q (w 0x21724e7c44b0b82 0x34c42f8c4d0a9a 0x31740e78e470cfe 0x30a26aec6071012) (w 0x217c0fb836d04d2 0x156c2aa811510ba 0x4566ae89cf1072 0x273e5568a211539)) (q (w 0x2f2a54ec55510c9 0x2f2e30a88eb10e2 0x5ba6aec5a71acd 0x224432416f8236) (w 0x21a422b87671786 0x13ac5c584848ecf 0x269e2258cb9134e 0x20e642f8a9d1071))))) (q (q (q (q (w 0x216442d816f14d5 0x215c4348a431a76 0x318c3b5416f8ece 0x20244d389bb026a) (w 0x8e24d3c44b0c0e 0x369c10a859d04d2 0x1afc27880d30786 0xa541d183fb06de)) (q (w 0x29ac0b7869d074a 0x153442f8e850cfe 0x219465c88090a3a 0x1b8c1a283111786) (w 0x1fa409284d3122e 0x181c563885b134e 0x1d9c42b82f310d2 0x37dc5c583a282df))) (q (q (w 0x5bc042885d06da 0x245c3718d730f4e 0x269c3f4812509a6 0x32e4563886510b6) (w 0x21a440486071786 0x5be3b382f310ae 0x1fa40b7813110b1 0x246c4a287c48d3b)) (q (w 0x17bc2f98979186e 0x215c434864b0c22 0x1a7634e81990ece 0x21645218a2310bd) (w 0x1a7442d886902de 0x4dc09a8e4682df 0x34089469d928e 0x246e21e86d48ecf)))) (q (q (q (w 0x30824d3c2570689 0x181c22589791bc6 0x1a3c1888e74953b 0x1f4371834507be) (w 0x245c5e5839d110e 0x131428185051362 0x259c23f8c210236 0x25742fe86111bc6)) (q (w 0x181c0b785c10a3a 0x2a766288a9d0712 0x325c1098231193d 0x170454e885d0296) (w 0x2b1254ec2f30712 0x105c5f34ac58712 0x268c5954a7f94fe 0x2f2e26782dc9347))) (q (q (w 0x39ec62883671841 0x329a5f3c44b14f6 0x180a5f3cbe70336 0x34c06b84830926) (w 0x1824225846701af 0x162c61444938a32 0x2edc03681648c07 0x327e22589670236)) (q (w 0x131464f8409133d 0x267e0cd8ca70cfe 0x37453d84e11c7d 0x2f9c4328d311052) (w 0x376225899f10b6 0x30824cfc2950bb9 0x28a25f3c41b18a2 0x327e414836d0a32)))))) (q (q (q (q (q (w 0x5124d6c4d31359 0xa603980b50052 0x358205ac6071bdd 0xf526b0cca106da) (w 0xbac5558def8bd6 0x219a70ec6150c82 0x391e3038e2781ba 0x4946374e75890a)) (q (w 0xe0c5cb8c2098df 0x39ec1ce872d194e 0x394c06784330c9a 0x2e5e312816f10ce) (w 0x134c3e48b010fd1 0x1cf428084ff095a 0x219c729860d0ef6 0x2d8a742c62502de))) (q (q (w 0x3a1e2568ac909a2 0x255439e85cb10b6 0x1dd43bd82950d26 0x2184306895b0efa) (w 0x215c536831110ba 0x1f0c19c87c901ba 0x329c1c48d8b0c12 0x5bc4338e53019e)) (q (w 0x261a3e1c8090c4a 0x122408d8c570b62 0x18940b788671ca6 0x18ec2e886389b17) (w 0x17f45b685f90ba3 0x2f4c3af8d8b1d13 0x13fc25484c509a2 0x22443088530a02)))) (q (q (q (w 0x182442e854f019e 0x394c06e88570712 0x18940b78867194e 0x329c74480ce9d17) (w 0x18940b788671ca6 0x29c402482ee9d13 0x362c07581430eb6 0x13442448b630236)) (q (w 0x214c27d8baf098a 0x1a4c36e8e5310c2 0x24ac3ba89550efa 0x18343bd873d0ee6) (w 0x1d6e312816f10ce 0x151c5d7c1ff153d 0x17dc2e881189b17 0x1d6c27b8d8b175e))) (q (q (w 0x33c0448e8b1d12 0xe24304885d0a9e 0x1cf43b9892b0f86 0x37442b860d0ef6) (w 0x5bc4338ca71ca6 0x20b4551475b8c4a 0x216c5598433172e 0x37404487c30eb6)) (q (w 0x394c6538389019e 0x226312816f10ce 0x10a420e8e851841 0x33c654885b0812) (w 0x394c06e88570112 0x1d6e312816f10ce 0x29b455d85e50c81 0x2c843f48b010f92))))) (q (q (q (q (w 0x1dd43b989551256 0x216c06e88570c1a 0x1d6c2ee85a31952 0x394c06780890b12) (w 0x376312816f10ce 0x315c3e1c11b0901 0x100c4048b8b0b46 0x1d6c2ee80dd1842)) (q (w 0x22472980cf0b12 0x1e54312816f10ce 0x5bc433860d1382 0x1b5432240dd8c4a) (w 0x1dcc4958c570236 0x28d42f885fd0c1a 0x1d6c2ee85a301ba 0x394c06780890b12))) (q (q (w 0x226312816f10ce 0x33e27584ed1841 0x18940b7898710cd 0x1b5609a876a81bb) (w 0x226044829501b9 0x2042016c02d069d 0x2dd206ec5a3192e 0x149c2948135026e)) (q (w 0x116c016845c8eb7 0x2ace26984fe805b 0xe2428c828d0a8d 0x16ee2dd85bd0c12) (w 0x2ad25cbc4d318dd 0xed447b4ab59cde 0xdac04983e291ef 0x12044bf86d486d7)))) (q (q (q (w 0x2ebe26284d30fd2 0xb2637c3951955 0x11aa016c43f098e 0x11ae1b6844f020e) (w 0x329e225838b1ce9 0x2da44e980230cc5 0xd245bc8b0d0646 0x1a2c36e86a9068a)) (q (w 0x23ac48b879b0dc6 0x224434886110a6 0x4dc3f4811b008a 0x391c07084c5194e) (w 0x2c4408a40e18896 0x4346eb411590ca 0x38450587c908ce 0x216c0b786150896))) (q (q (w 0x3864ea81150c9e 0x31740e780d306b1 0x4dc36a4115816a 0x1fa40df88708dab) (w 0x13ea5b4c4fb09a6 0x543b34c5d89a6 0x119467b849a8ecf 0x13842728c20994f)) (q (w 0x3860708e269843 0x112c63181150d7d 0x32ae14785bc822b 0x32720f5c51903d5) (w 0x8c411a85470736 0x19021cdc6050a32 0x9846cd4d8b9256 0x114c09c42618602)))))))) (q (q (q (q (q (q (q (w 0x31621580c49b37 0xf6241ac1c51069 0xf4c3784dd781e6 0x12f2378c45f08ba) (w 0x285225ec4c30756 0xc943e744c388aa 0x14a413682e6942b 0x197c1ab41f383e6)) (q (w 0x1a3c39f426d8a56 0x9b613681f50cbf 0x20ba39fcb4f0c19 0x1144526482f83ae) (w 0x10e0858042949b 0x250e42689430f75 0x197a5a7c4db1379 0x2102713c1050216))) (q (q (w 0x22ba723c83f12e6 0x38da73ac89f12e6 0x4043cc83431a26 0x1ca43918a410dda) (w 0x26fc32f4e858c2a 0x26fe1ac876506ae 0x3a261ac83570745 0x3a2e1b38429074d)) (q (w 0x23f43be86dd0cb5 0x75c6bd465b8ee6 0x340429b82ee83af 0x35ee3be86dd025a) (w 0x18aa746c4530ed5 0x966191834304b2 0x2b561928ad50685 0x6e2560c43f1581)))) (q (q (q (w 0x14b44174e8f82a6 0x2b4e5698d8e8a5b 0x36e2662c64b1989 0x18142a04d8f8c96) (w 0x395e2288e569d23 0xaa15cc1c30571 0x108c5f1402b98ea 0x7ee1c781fa97c7)) (q (w 0x2f9a34ec6090d39 0x15a45c84be7884e 0x28de28c8a369723 0xa7a5bfc3c716fd) (w 0xed4734429f87ba 0x1aae15186aa98eb 0x390a62fc0e918bd 0x257207ec0fd047a))) (q (q (w 0x153c3fa423d8c0a 0x153c465495d8fee 0x157c4724e4391aa 0x3a4e2a988d49cd3) (w 0x1a4c0a088dd1431 0x255422e83d30efa 0x271c21f860d0eea 0x233e00388ce91bb)) (q (w 0x23b400183ef069d 0x1dcc47e8a1911ba 0x3ec43440038c1a 0x3a566ea8ad291bb) (w 0x18c466d85770161 0xc7c484835f08b2 0x116674988e48163 0x3ac0f982bf19cd))))) (q (q (q (q (w 0x167c09680e501f2 0x34242948369119e 0x23f43be86dd03de 0x23942a988df0ee6) (w 0x25cc41e84590a32 0x167c46e88ce8b3f 0x167e4b9860d11be 0x14840b0812b0005)) (q (w 0xb6c16b89c707a6 0x3ec542889b1682 0x1df43388007063e 0x25cc30687751212) (w 0x5720b0ce950b3e 0x12c0a14521825a 0x148407c80eb0df6 0x4b450c88ed07de))) (q (q (w 0x1df4349886d0a62 0x1486306877311fa 0xd4425a88b91655 0x3e407587c107de) (w 0x1df436e843f01ca 0x14743ba890912aa 0x1dcc47e88ed1432 0xa318c1ef0c1a)) (q (w 0x271c22e848f07a6 0x23b46ea8d310c62 0x23f43ba8955087e 0x3a542cf860d0ee6) (w 0x4b4290851d02c2 0xb9c1af85868007 0xc4415f88cd193a 0x2d043b4855303de)))) (q (q (q (w 0x148400188d710c2 0x1dcc4848e9502c2 0x10fc4b9860d0eea 0x5861b486028007) (w 0x226c119825f174d 0x255421f83ab0946 0x97e30687751212 0x23821d5cd7b0c19)) (q (w 0x24ac3208d7b0ad2 0xc8c72243d38ee6 0x161e54a87748a43 0x25cc6ea83ab11a9) (w 0x167e1918b848757 0x185428e800707a5 0x10a1d5c3ab0c1a 0xb42021c1f5011a))) (q (q (w 0x1c6a1e9c5a10482 0x271c0a0860386be 0xdec306877d0d26 0x37e41d946319432) (w 0x5940258d110df6 0xd7c22d84a3096a 0x18c407c80eb08e2 0x2864476835107de)) (q (w 0x1a4c0018433087e 0x23f43ba89550efa 0xeac721860d0ee6 0x147c5d3400392e6) (w 0x2554251823304be 0x8ce30687751212 0x98a001c12d0005 0x3754001425f93ae)))))) (q (q (q (q (q (w 0xd46009865e8007 0x2dfa1d5c15502a2 0x39ec71e8c5106d2 0x122c31644718b82) (w 0x25cc44a451f8c2e 0x2ab238dc8a50c63 0x193c69447c18d36 0x50c0948d10907b)) (q (w 0x164c1f1489b828a 0x4b46054095812a 0x22e61b8852a8b27 0x31217dc2fb05d5) (w 0x108432840c58122 0x1772210c81b0a16 0x1b8c2bb892b10fa 0x185443ec34514c2))) (q (q (w 0x1a6e34d8640919f 0x4b462286f308e9 0x14d46028c448de7 0x3e40a045378a6e) (w 0x964102414180ea 0x81616482c70bce 0x225a46ec42f18f1 0x2f8a470c97302d2)) (q (w 0x271e0e28513159e 0x714695837310d9 0x23844538897186a 0x28662708c8493af) (w 0x71447088a713ae 0x25cc50c88a693af 0x108c46e4a19838a 0x234c6e5886c91bb)))) (q (q (q (w 0x144c2728c790c96 0x34ac50c88dd0a16 0x23764b988a7038a 0x275c21184e50a15) (w 0x7144e3864b11a6 0x192c41a49c791ba 0x271c453816911a6 0x129246ec8dd112e)) (q (w 0x18e4233831101ca 0x31e4262861f0922 0x204c42f881b0a1a 0x225c47088d30c96) (w 0x363a248c8a712e6 0x1a8c2488cc5030e 0x225c47088d30c96 0x36e2248c8a712e6))) (q (q (w 0x192c2488513030e 0x331445388e111a6 0x25cc470889711a6 0x1a8c68e4491914e) (w 0x45435f84e518f2 0x192c3968825186a 0x25341a446a38922 0x234428482a7098a)) (q (w 0x206e325858f07b6 0x12924a6ce1118f1 0x192c28484c501f6 0x225c19b885f0622) (w 0x109c4a646a38d46 0x1244325872d0d46 0x184c40d894c8d47 0x1cb43518d250c7a))))) (q (q (q (q (w 0x124446e87b50c96 0x26d42ca886c8d47 0x206e35188d30c7a 0x131440d83111745) (w 0x205a4e3c6131c0a 0x206c198886d1bc2 0x1a8c4698dbf104a 0x1244396894d138e)) (q (w 0x1a8c4c388d28923 0x124432688d1054e 0xbba248c8dd0f6a 0x81600382eb040a) (w 0xdde0f883771cfd 0x20fa351c3390c75 0x200240dc85102d2 0x9ec63d88b109ce))) (q (q (w 0x253611883a491bb 0x1b6c52084c51bb9 0x30e420183d2938f 0x262c027823704c6) (w 0x17cc4bc8433149e 0x4b44e343d38c22 0x228246ec86911ba 0x20046348cb91536)) (q (w 0x271e27384e109ca 0x1efa4ebc1c50a15 0x1b8c1a482a71b76 0x28661608b3711fe) (w 0x6440c980370a95 0xeac6348041026a 0x23940e0897f01be 0x32cc50c88e4806f)))) (q (q (q (w 0xdc40083ab938e 0x1dfc1888607138e 0x2d455140379966 0x2d61da83830836) (w 0x1042a5c11b02cd 0x20040e080df18d2 0xdc50687e10756 0x271c1608607016a)) (q (w 0x152e2a58354816b 0x14ac5d581711141 0x28661b483a7046a 0xe94229807d0779) (w 0x31a45c58de3110e 0x20dc2a58c6b1432 0x152e16982f30582 0x221c229897f0779))) (q (q (w 0xe0c6f1841b1002 0x152c3bf80370756 0x271c3038837016a 0xe8c1c4813a806f) (w 0x151408b803f0062 0x74c40040b581a6 0x1b743cb899a822f 0x21a209dc74b0e92)) (q (w 0xde42882f1006e 0x108c634844d16f5 0x22840e2850b085e 0xb040b389b90efe) (w 0x22c409682f110d2 0x35cc3df8851006e 0x1b6c34888ff0dc6 0xbc446e886904f6))))))) (q (q (q (q (q (q (w 0x74e42880371162 0x22c417888dd1289 0x239427a8e1f006e 0x31aa01bc85103a6) (w 0x74e01a8467089a 0x74c17283a91579 0x3a0c01b821d05e6 0x49408b41d3806e)) (q (w 0x30dc46541178236 0x184446a85f30aa2 0x13d40e98e1f149e 0x13145da41d3806e) (w 0xe242fe87cd022e 0x45e01b821d0cf6 0x1cd40dd80db0371 0x150c1c680ab051e))) (q (q (w 0x70c3028547146e 0x362469e43ab8a32 0x2b041bd8e2d1d22 0x14646c383ab03fe) (w 0x74c4508037043a 0x131455e81c30c0a 0x1aac43c88010f7e 0xbcc458812d125e)) (q (w 0x8742aa88d5022e 0xa942e081d31142 0x14fc1d24117806e 0x2b0436d837b0d22) (w 0x22c4103812d05de 0x293c659843311aa 0x13d408b88e51c3e 0xde0e988a1006e)))) (q (q (q (w 0x239a08bc44d186d 0x31a0e9c0370006 0x34d445f43ab8522 0x30345cd41d383a6) (w 0x11e023865a8a7f 0x18242758d890911 0x296c293454588a2 0xa8c4fb454b86d2)) (q (w 0x1d262fe84848cb7 0xe923a5c6631c15 0x2b9c0a2477f870e 0x272c7364797827e) (w 0x1eac26684c70766 0x9bc1f085a08f57 0x2424689832887c3 0xd1437186e51256))) (q (q (w 0x12ec19286150766 0xe345fe4329894e 0x237610e82f28f7f 0x266e18b82c702cd) (w 0x40a4dbc12d136d 0x4fc024804b1582 0x4002812d0286 0xbac02a86b28093)) (q (w 0x1a2c47f88fd05de 0xc9411f86870092 0x20ac1a483450536 0x126096899b136e) (w 0x2a443578913041d 0x20ac1a485e70536 0x24ac37582ef05d6 0x2184345869111fe))))) (q (q (q (q (w 0x1e202ac16f1336 0x268a03cc2a70536 0x29c42f38101097e 0x4bc1758e6707de) (w 0x23fc5a389551212 0x1e41a486e30dca 0x4fc0a1899b10a6 0x218402480550046)) (q (w 0xc8c192812d11ba 0x23f458d412f82de 0x1e41a4423f91fe 0x266c097823f0dc6) (w 0x12402a80230286 0xc8c09688dd10c2 0x147c1d9405582de 0x8fc484857d07de))) (q (q (w 0x1b9471c8a61168e 0x59c1a285e70dc6 0x214c430804900aa 0x11da024c12d02de) (w 0x4b421f82dd1d0a 0x169c6b38dc480ab 0x190447583171c6e 0x1e5441583431a26)) (q (w 0x1e630a86e70f12 0x26dc71c84bb0765 0x1f24438834515ae 0x13543f4850d0382) (w 0xb7409884c509b2 0x5bc4298861025a 0x12602488650c9e 0x1b74299879b0c81)))) (q (q (q (w 0x10fc29b82ef1582 0x1d442b1412f825a 0x70428944bf8dfa 0x12465988588a3f) (w 0x2b522bec8390a6f 0x30344e946878972 0x1e266b386288d67 0x30841a289d710e1)) (q (w 0xe9c562885d06d2 0x1e9c21a8085074a 0x19043cd86ed1ae6 0x185454e88110afa) (w 0x12442c853710ca 0x20c1d3404982de 0xf6c297453786e2 0x204632a86108afb))) (q (q (w 0x181c024816f0c4a 0x20c386482b8b82 0x31742698b3a9073 0x12ac08d86d50fd2) (w 0x216c0b780e110ae 0x1cf45f046d58092 0x131432188718f32 0x38436a88570906)) (q (w 0x5bc024885b0c2a 0xe2c3b584530c0e 0x190c43888568dab 0x1b5430a80e1175e) (w 0x1b560b7804910b6 0x11fc4d680cf0fd1 0x26c42048e1908a2 0x215c2558607110e)))))) (q (q (q (w 0x12442d816f01c2 0x18542628b9e819f 0x5bc07088570956 0x38723f4c04910b6) (w 0x1cdc36e88719256 0x14ea4d1c7410e72 0x2aac4d0813b0416 0x6345b487a70826)) (q (w 0xec01f851702aa 0x20e41d3885d1716 0x268c59f84090a6e 0x1f24188832309a2) (w 0x2b5c5048b9f1612 0x120c08d81391416 0x181c42988611012 0x12ac30a800d001e))) (w 0x216c0b780e110ae 0xe2442f837b0092 0x219404180cf0fd2 0x1dc6d51056))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(3,67),(4,1013431975908991133),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,18790662149),(20,10331401704357599756293),(21,68727060881461),(22,56494340003894239488974201212856025164),(26,1121523315104153748),(27,138555177050236),(28,1153060607929073883),(29,9187446938088043257908),(30,117110069330085),(32,1108005919286091926),(33,69218235111852268344901765),(35,207263780380679),(36,136904298627124),(38,53330340913183),(39,125908377272518),(41,6936846558568276579038940627583052),(42,309519165886850785526915022896),(43,1121527164602957921),(49,8191250680721137983623),(60,1039907416101023978130294456368),(63,626448742861052900785783971973),(64,60479649480735),(68,16980017204),(74,8892267504963593543837),(76,8412372896833290051625),(77,1067447680156934276),(81,1711436586065731629),(87,56628070391830),(88,126038965866607537734197269),(90,69823878752904534786498709),(98,7563885733583007129735),(103,616566985277742921694040858676),(107,74357276821027540949966995),(110,8855468597904833110068),(111,123709957972128),(112,118211795648564),(115,20605184100368234123130393486312914948),(118,7896165820435117408342),(119,262463237744553761983627837444),(120,792366253861023406470214107142),(126,2271892346101135253292024943034417),(128,15385147574503235821645),(138,1121518367436087458),(139,15369724117),(140,130857387475110),(151,67077122220117),(152,712735),(153,463918595878305799),(157,24092983318),(160,1261054627659563013),(164,8412471982622296277113),(165,1121523316177813670),(171,68727597834343),(172,210015110307927),(173,1548409),(174,8120352788),(175,1153060608935755995),(176,132506655170765),(178,8120352776),(179,4026941462),(180,139102516093015),(181,1153060607526084765),(183,136901278269492),(184,46733271146546),(185,86441664509200145917911062),(186,29319587378408007435190284),(187,123709487833223),(188,8389361717),(190,11879637126),(191,1080981566433968169),(194,62870636581021727692275848),(205,15369691349),(209,89620802142363),(211,8228094621026117386380),(212,1040457422299537541),(229,9482747966750479745108),(230,1139543211977056432),(231,1121518367436087446),(232,8120606758),(233,138546787311701),(235,16980418723),(236,117108928127037),(239,1387137825308483604),(241,1387164214124494893),(242,11363649242107861958661),(243,123709689569413),(244,15680241429891399680048),(245,1139537714687090857),(249,8449626698792509481108),(251,810742502202318980),(252,139104933036273),(253,1040455773166649551),(254,1026919682631049348),(257,2150190453584401461496005454520324),(258,940931155360002513187522134020),(260,218257487486980),(263,10847144907794660253702),(268,95668787273862),(269,126455515504774),(274,62871706577752443885592712),(275,419242000432821672316582341865980309872646),(277,10921215611965601529864),(279,14020088513050138288205),(281,4612231015561058508885),(286,75264487748622920126726342),(287,227054990180374),(291,1108003719927357575),(294,1878047778421571637),(295,1026938370905743446),(296,14943123743887035875332),(297,102266259734690),(298,1441321209106374676),(300,1711543788650840109),(303,77380550699847784177729733),(304,105016045478050),(305,77380550699847784177729740),(306,9445872513350387933352),(307,102266662445202),(309,9076838540038265700486),(310,594280438199043157025853948038),(315,127007485730952),(317,20804460597),(319,15237506027234533883918),(320,37222724788102937235504225288597864583),(322,557135889458790364289495687303),(335,8892366584155462828206),(343,72845455265533977341075596),(347,262472608284849956897687650308),(348,123709487833233),(349,131953274978448),(350,114860497212376374477234253),(360,131407076245678),(366,8389378135),(367,563012082606768176),(368,12544348973408069525524),(381,170428396429334),(388,8191138083033805144206),(390,72845344589573134576918664),(391,9335137994716411764893),(404,309519165886877803276120047645),(405,307041168527758110209454997532),(409,851279847053607069),(410,9445872508948314439842),(412,1139514621251829917),(413,1013424825929285788),(414,127008023093384),(419,1153045214564442257),(422,80273342496835),(423,32040223973969267557703684),(424,8855419053362740609158),(425,32039670540121858879045636),(426,1108007568822427798),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,154484739457046),(437,1062963875027329157),(441,1031444175731146949),(443,1031441423998812293),(444,1026937276964839556),(448,1468229558850871302),(457,9076838540037728886919),(459,1035945575865442438),(461,1121523316177576073),(463,117111948624005),(468,127008962683044),(469,72240992360238507778736264),(470,9224493560170953719986),(472,29058449430),(473,15053020595190753755202),(475,923326993851793540),(477,227064654078039),(478,932334193106534532),(480,5838962741),(481,986377388634980484),(482,170431214952489),(483,119860593524899),(489,5192920855579152075275765617836201),(490,15385147574503101579341),(492,47832782774292),(496,138554371768461),(499,15829026843632603930645),(500,2150170653798360943369593620054020),(504,14094852772111974023247),(507,132505044287624),(520,7140200496266596183360915615793181),(528,9298276029567159885984),(530,8892371093253319286929),(536,1153054009650970799),(548,14351972260597132320786),(556,1135039062928752761),(564,15053034108739421585474),(565,125908376854675),(568,1085494519159070935),(569,981899629007347752),(573,1135039063399170237),(576,122060220711062),(579,123709488226454),(582,1010193228122421061514877747227),(583,1531276106215890964),(584,1139537164662710374),(585,8523427206779434082451),(587,138003609215111),(588,1040457422433755271),(594,51681073471508),(600,515036255277603405470345863208),(606,12839492374438441811996),(607,2434166483047298137000809954033704),(608,2515281262251981731506388558430236),(609,9076816018189959184531),(613,118211795656837),(631,2793793),(647,633900261816902501809832304760),(653,414377899525849108),(655,1153045213624918173),(656,4612231012260845690902),(657,14905478176595635576885),(662,139103590449315),(667,125908041408645),(670,3726481021160122384392),(671,262468980437398882597411659782),(674,69823804997472680739668127),(676,126459139006505),(677,1031448573240721544),(690,2292174757820739162940200808988716),(693,7181320242),(695,125908376854661),(696,20805115926),(697,2251609936497483573855380341899308),(698,20804231206),(701,1121523316177625223),(702,1031439227391869092),(706,1878069770868924493),(707,13909408032113662918716),(710,1085493419445690537),(713,436900847076171858),(715,9445872502350774812829),(717,1135039063399366860),(718,1080994217999302828),(719,175930249420817),(720,1135037413527748780),(728,13503521126143398363185),(729,9076883578784258318534),(731,131407076245681),(733,1080995317578129614),(734,131957436039342),(735,126456656355462),(739,60479649857616),(741,9335137992516516233392),(744,1139548160853401788),(758,56631157473327),(769,114362497409033),(775,1585335794821341201),(780,208915598770235),(791,114852565098902885036040252),(792,1139536064278200407),(793,127008022642835),(794,16040583354),(795,508963388580601887),(803,1116968032187777040),(812,14295908373),(813,22542538686481),(814,117111143178387),(815,131951194325124),(816,1751958533056086060),(817,1823994134176776196),(818,18790817799),(819,1842008532686258180),(820,20804427814),(821,15385147558008749203476),(822,12987016795678822875185),(823,68725181423645),(824,3547445),(825,3449113),(826,125907370049669),(827,19948751844240868136501252),(828,1585335794821480477),(829,1121523315976626344),(831,127008492937429),(832,3350799),(833,3481873),(834,3547409),(835,68725181382685),(836,3350805),(839,80273342496881),(840,3514649),(841,3547417),(843,1121523316177952936),(844,3318043),(845,8188182588),(846,8523395679379462021252),(847,1842030525603495980),(848,3514653),(849,9335178530957926088861),(850,3383583),(851,130857387614374),(852,3547423),(853,2751643665),(854,262474118076930293647676858374),(855,3252519),(856,252559716987521837668862312452),(857,262468980437398880948345544710),(858,1769972931565568044),(859,132506520756388),(860,21542125588),(861,14499618272979467206722),(862,32988570238984),(863,14430150804),(864,2515281263158786803703400460992540),(868,11252991316006586122306),(870,4169428084752130891798),(871,4612100396326377136148),(873,2031657),(874,1121514516795916340),(876,3449143),(878,3547447),(879,117112082702493),(880,80273342496875),(886,3547457),(887,3252551),(888,841829452995864751357164568580),(889,846783027168961058541601914886),(890,127007754363015),(891,193520556802127),(892,3252585),(893,3763487110841554223108),(894,14942340130748496445506),(895,14647120165776485146642),(896,153935184723973),(897,15052948535398095282194),(898,15385134050510213890067),(899,1026943867926929504),(900,277330608654923736974124138512),(902,114362967720069),(903,3318109),(904,3318111),(905,756685010740740136),(907,7859159740101816459411),(908,1121528813467713743),(909,1139536064413335652),(910,15790975927630359339028),(911,792315781208162599688567537693),(912,564555066070058200467288162436),(914,1080994217999245484),(915,4501501001627026997318),(917,1008926177124515936),(918,1153060607929049303),(919,1026900988382969956),(920,2150173131189928875084353894891550),(921,954843394345042004),(922,1134987379439861884),(926,3514721),(927,68727597793372),(929,9150242661430939549736),(930,62128917282833),(931,3449191),(932,1108010317332922518),(933,792313664112018044867078832132),(935,963850593599782998),(938,157236471259150),(939,1139535514053419196),(940,2271904730338006202848682145497134),(941,8707894651364819853463),(942,1035908187637710950),(944,13758505093),(945,3481969),(946,1008886589873487968),(947,98966516703367),(948,227056332455986),(949,810728206269186100),(950,657604719426961424),(951,117108861206662),(952,1108003719927685270),(955,563017031751532604),(956,132506520928461),(959,114363101937799),(960,1085493419378909320),(962,963862685744357416),(963,1117012568181407864),(964,517249969381982002508503476739809894318124),(967,8389361693),(968,1085493419378278533),(971,15090697708023262289940),(976,20871856238),(977,9150598493085333971064),(980,8449559153044570308740),(981,1010265462141191375150966825026),(985,122609439654024),(988,1842020080779714564),(991,127007552839815),(992,68725315698719),(993,122060220710935),(994,9445872513900076630220),(998,1121518367436062918),(1005,15436906723),(1009,123314344747336099095494722),(1010,1878069771674361916),(1013,132506252247176),(1014,711649014467035166),(1021,1720443784716410974),(1025,1153060609002528949),(1027,9445872508947844579485),(1029,127008962322565),(1030,991292),(1031,8389599326),(1032,1135044011805769952),(1033,1153060607123431581),(1035,126459139391609),(1037,6198664521646495924264),(1039,1116979577060253781),(1041,756690505009790997),(1043,130305886814344),(1044,1080989266975072308),(1045,1121514516795760692),(1046,1153060606586691772),(1047,1966243),(1048,1860038328989302806),(1050,140752589136017),(1052,114362967990405),(1054,1121528813467205777),(1061,1540401502701559815),(1066,1080989269122555988),(1073,6510272565),(1078,131956832239737),(1080,567659615707264246613847332580274100076566),(1082,1153054010859307215),(1084,51682885672982),(1086,8892267489015909793852),(1087,1139543212245655740),(1088,1153045214564450449),(1089,8523395679381877997718),(1091,13960265861),(1093,1116972980930379896),(1095,436895897662758934),(1101,1842126184927215624),(1109,1711436586065633325),(1116,125909249327237),(1122,1261030437128667143),(1127,1085481871217762364),(1132,14094452012774811615326),(1134,1474601),(1136,1139537157682937943),(1140,23689609236),(1141,25636610142),(1142,1540282755446382614),(1143,114860497212369227316109380),(1144,25636356179),(1145,1153060609405395112),(1146,423386198426435604),(1147,123160269267102),(1148,1387155418501259314),(1149,169330495422517),(1150,3383639),(1151,3383607),(1152,18857902102),(1153,3556950036),(1154,5704687638),(1155,1396176914292989974),(1156,3416445),(1157,4612235516962065334364),(1158,7564052382712138514580),(1159,25703006230),(1160,18791194644),(1161,210014909112423),(1162,103915929854108),(1163,27716730902),(1164,23019110422),(1165,1108003715900235859),(1166,1540282755446104086),(1167,53332488618032),(1168,16846069908),(1169,436895897662758920),(1170,20804182038),(1171,139104060465340),(1172,9298240002969432629444),(1173,3383679),(1174,3137917),(1175,5839167519),(1176,117112082432133),(1177,117112082702469),(1178,21475860533),(1179,131407076188334),(1180,23690330206),(1181,8744711522236567945300),(1182,170432422879279),(1183,36875853429412795251048468),(1184,68727060881456),(1185,11806997163453323280444),(1186,140753663434974),(1187,8523395679379461947524),(1188,68725987065948),(1189,1067478470241157318),(1190,114362498228391),(1191,3121461),(1192,7932847631706153353351),(1193,47834460553269),(1194,3416405),(1195,29319919527918515213860884),(1196,1139543212245663940),(1197,8120664112),(1198,1035953269224972318),(1199,8080520668986331078804),(1200,62128917299217),(1201,9076811512392852299911),(1202,1878030185027371028),(1203,127008023134358),(1204,210015110414430),(1205,562997787881865245),(1206,25692699239112873404039188),(1207,188022327394323),(1208,14094852763866106617878),(1209,16979255381),(1210,15384967400829514850324),(1211,2891897),(1212,14295908557),(1213,25636610158),(1214,1387164214124453908),(1215,122060220391559),(1216,3137857),(1217,3407993),(1218,2793593),(1219,991280),(1220,1035953273654157408),(1221,132506252263560),(1222,68725315600415),(1223,8188182576),(1224,2629943),(1225,3355836454),(1226,14295867540),(1227,140753663434912),(1228,169330495365156),(1229,8389091350),(1230,8227639703030947037204),(1231,1085498367919390769),(1232,262470492037476332793191841836),(1234,968383332164452484),(1235,21475237933),(1236,1153060609606459549),(1237,436896997979619336),(1239,210014305050718),(1240,13758939272),(1241,3416373),(1242,1153060609002676412),(1243,21542658055),(1245,1108003719927292039),(1246,7382745136),(1247,729663412976517216),(1248,3449209),(1249,25636380763),(1250,170428396429350),(1252,1080987062784270432),(1253,123314603042287727034376258),(1254,25636356147),(1255,68725315518495),(1256,64079746868077093224218708),(1257,1819512527466643500),(1258,17181909207),(1260,1126021967331434643),(1261,1026920227353051177),(1262,140754468921532),(1263,1720563080452825110),(1264,2547772),(1265,124809201172684),(1266,1391681012522254396),(1267,3407932),(1268,1139533859148005463),(1269,32988906012692),(1270,4026966036),(1271,1711436584387518493),(1272,3557007380),(1273,434205),(1274,131957302001805),(1275,3221536790),(1276,1013428127618302111),(1277,208915598639164),(1278,21476286524),(1279,208923115102268),(1280,3121463),(1281,25637412986),(1282,981901280825409620),(1283,4026941478),(1285,68727664812061),(1286,4026966045),(1287,8389042205),(1288,131957436039345),(1289,125909249728676),(1290,954848891298807869),(1291,1540284404713799750),(1293,3449175),(1294,68725315903519),(1295,436895897663012893),(1296,3137847),(1297,6913007703),(1298,139104060145843),(1299,1711498158918287452),(1300,9298240002969432588484),(1301,1139514621721690274),(1302,3449129),(1303,117658348077079),(1304,14095024016102748201020),(1305,9224371956382669463709),(1306,139103590695117),(1308,62129789739102),(1309,20804182054),(1310,12545182136590219640870),(1311,1860040527677202491),(1312,3514711),(1313,139103724535895),(1314,9445872475962495828130),(1315,5838905364),(1316,175930249445405),(1317,208915598770268),(1318,9335160511064878801074),(1319,17181909223),(1320,1387199398496583700),(1321,1076486769141743812),(1322,53332622934076),(1323,8389042196),(1324,8389304373),(1326,21475762217),(1327,210014908899359),(1328,68727664902204),(1329,563017030878797872),(1330,1135032458745356391),(1331,1026940575633997924),(1332,14020088513048997437500),(1333,127008023158934),(1334,98966516178965),(1335,567044848352607465658708041748),(1336,1787965337157812228),(1337,138003139313814),(1338,2550390792),(1339,175925417607213),(1340,136905708413153),(1341,1040455223410835663),(1342,1108009218089869510),(1343,4169401061502011752465),(1344,131957436063918),(1345,9076816018191838306482),(1346,68725651447861),(1347,21475860509),(1348,2621617),(1349,1531305793096949828),(1350,1585320401323008069),(1351,6641584539998488272936),(1352,1783483730447679532),(1353,14610298737421724516418),(1355,131957435981998),(1356,1387155418031472676),(1357,5704687647),(1359,27716730918),(1360,7382769751),(1361,1026937277233332422),(1362,2302000),(1363,1139536614974136484),(1364,20804059167),(1365,33551491928950896100589612),(1367,2550317064),(1368,47834460618781),(1369,193520556703775),(1370,67103316020917599491768465),(1371,262470492037476332790507159556),(1372,1134993975838154805),(1373,12544222866021097381908),(1375,609139345632452554493869236386),(1376,47834460635174),(1377,140752589529248),(1379,139104933036257),(1380,1585320401457291293),(1381,414377900465373204),(1382,7859209291242790887558),(1383,1153045214363574432),(1384,14020088513050473963580),(1385,131956831748217),(1387,8389361724),(1388,1080990368634101844),(1389,1108012517093875847),(1390,1153054011731746992),(1391,1013430327111630998),(1392,127008761372838),(1393,127008962699430),(1394,131956697530489),(1396,127007552766087),(1397,9335115446478148223133),(1398,131951059410985),(1399,6936718953624775065733),(1400,15385147560759206117436),(1401,1117019159479066665),(1402,1121527164602982598),(1403,1085494518889906311),(1404,1135033560404377661),(1405,7859258840735571787910),(1406,153934379589637),(1407,175929444237353),(1408,1139531116677685405),(1409,968373436358566035),(1410,21475221521),(1411,9334710100518767632471),(1412,6510305365),(1413,12027628455864977121286),(1414,2539539),(1415,1531305792627163204),(1416,14430150789),(1417,136354743590953),(1418,193520556793941),(1419,14647975849154721423391),(1420,436900847076155412),(1422,50583239385108),(1423,126459139350649),(1424,210014103674911),(1425,123709689569415),(1426,53332622934047),(1427,9150589481488032718968),(1428,614092616356500735821922615416),(1429,462804790350093481308189430282135533568004),(1430,210027525054511),(1431,7674638256169058181253),(1432,1585329197751640141),(1433,170430141087763),(1434,968383331761438748),(1435,20804157471),(1436,1724930336409993238),(1437,23690199062),(1438,436900847076114454),(1439,1585335794821406800),(1441,1711436585461653564),(1442,208915598762076),(1444,968387732626989206),(1445,208915598639163),(1446,614081130122138649675026276472),(1447,60478978392095),(1448,1711436585461653596),(1449,9150553421901131186296),(1450,210014908588079),(1451,1450105),(1452,210013029539887),(1453,127008492937426),(1454,170427591024662),(1455,1711543788650594349),(1456,153937332477957),(1457,841883855432596268745663037460),(1458,9445872479811256221844),(1459,25636356155),(1461,5801467373239612131826832995696658),(1462,130857387704535),(1463,1720568579890094159),(1464,118211795656861),(1465,170431214927919),(1466,108312969494662),(1467,51509735027119074660946957828498800644),(1468,21475860539),(1469,153945923797014),(1470,188022595969046),(1471,8302016736099391078512),(1472,139104932995303),(1473,68916594074378699415814276),(1475,210014908981327),(1476,25636487227),(1477,981902929958592674),(1478,7010555477762455486575),(1479,2271899778577775274351287710793772),(1480,33854018585804027250196524),(1481,2793783),(1482,34714098371530974360876913147404806476809793323014),(1483,8120967199),(1484,1108018014988288207),(1485,1819512527466668073),(1486,981902380337037398),(1487,67076719624284),(1488,3547196),(1489,8188051516),(1490,20871856222),(1492,4026712084),(1493,15235457229),(1494,68725181480989),(1496,74961333834901890245099640),(1497,21542715414),(1499,127008023117960),(1500,1117025213370474616),(1501,1117019159478968361),(1502,68725986607135),(1503,1711436586065690677),(1504,76473450439206048376602793),(1505,139104932995287),(1506,1153045214095073440),(1507,1153045213557817503),(1508,131949516382249),(1509,8389402711),(1510,9445818456959444689056),(1511,2751627281),(1512,11807069261185710563388),(1513,14942340134597927993410),(1514,3137555),(1515,14610298741271156064322),(1516,1035950524204638342),(1517,1139548160853377249),(1518,53332622876701),(1519,1842034377115516977),(1520,1585335794821480533),(1522,1585320400853245969),(1523,8523409190181498421300),(1524,436900846270316552),(1525,309519165997544756919495245870),(1526,959366236432547868),(1527,8389402653),(1528,4624854909797813294788254985568404),(1529,62128715538454),(1530,32988905996310),(1531,127008492937239),(1532,1711436586065559597),(1533,1108003719927685279),(1535,113812742217864),(1536,1026937276561686660),(1537,1153060609606951141),(1539,114856402354971225879183420),(1540,1085493418036592804),(1541,3579091739247999860758),(1542,1824004582758588422),(1543,14295670931),(1544,756691605327175720),(1545,8486159873128128094249),(1546,18858360854),(1547,132504439890055),(1548,9076838540037124849798),(1549,8389042198),(1550,1080989269927862368),(1551,1720437186975506463),(1553,1008898681883779112),(1554,1085493419445756077),(1555,129757876101284),(1556,129757876101316),(1557,1108003720128938134),(1558,6678478045741919027240),(1559,7859128219301800099880),(1560,1121527164602982497),(1561,127008023118020),(1562,14430150852),(1563,15369674962),(1564,1153054011597529264),(1565,3579091739248268337174),(1566,563003285842878486),(1567,8389599342),(1568,1121528813467713696),(1569,29058572326),(1570,188022327492678),(1571,1720563080654151702),(1572,14295474323),(1573,122060220211335),(1574,125908511531156),(1575,277330607474187983474303238160),(1576,127008694296791),(1577,8120557590),(1578,210014103625815),(1579,210014841978902),(1580,262472003526792244406432153644),(1581,169328817643540),(1583,47832312872979),(1584,3539065),(1585,14295908485),(1586,1153045214363123871),(1587,153934379515921),(1588,1135026966690889852),(1590,1531277205324726301),(1591,1040449725516660871),(1592,188572754436118),(1593,125908377297060),(1594,1040456872476934351),(1595,1387155418501308469),(1596,1035947774888738918),(1597,20804182047),(1598,139102583545977),(1599,1139543212245663908),(1600,14295474309),(1601,124808865546388),(1602,123709957603473),(1603,193520556818509),(1604,131956831281231),(1605,2621629),(1606,175938841034988),(1607,139105000063097),(1608,132506252460192),(1609,8389304349),(1610,1085491219684122781),(1611,130857387729111),(1612,3547325),(1613,720662262378037309),(1614,127008962543780),(1615,623994323872363677236350361652),(1616,125908377288852),(1617,123708950970527),(1618,117111277027461),(1619,5071152112486908197570549644435590),(1620,1139543212245655728),(1621,131957436039359),(1622,274842637694658682617046548484),(1623,74357129229057803179778183),(1624,127008023019656),(1625,136905372737751),(1626,153935184994309),(1627,11363649242107862130708),(1628,14430150861),(1629,1153045214564442269),(1630,117111948681414),(1631,140754468626620),(1632,1153054010859184287),(1633,17181909203),(1634,1139547610023633044),(1635,954848888547090453),(1636,116558701961237),(1637,118211392823431),(1638,981897982156013608),(1639,25637412989),(1640,1040455773166313607),(1641,119687567288493311217205314),(1642,29058850869),(1643,227064654274647),(1644,1108016365720846471),(1646,262474421489161483201370275844),(1647,170431214854175),(1648,210015110439015),(1649,227057540669543),(1650,7748189990480797316851808225034271),(1652,1819512527668027438),(1653,11363505130768278126597),(1654,756690507694317608),(1655,132505580740743),(1656,95668787273879),(1657,1062975421308870825),(1658,66526292648006),(1659,7342691439533838475398),(1660,6510272560),(1661,6510272582),(1662,954855488100278356),(1663,1008905279020638229),(1664,25300754502),(1665,1842030525804879918),(1666,2535576054278599099717986134999084),(1667,1080962874132307989),(1669,1085469776657326242),(1670,72844643581776435227148424),(1671,8121098287),(1672,1842018981268070406),(1673,210014909112367),(1674,140754468757692),(1675,9335137992517187395744),(1676,1720550987703746607),(1677,140752589668559),(1679,1116978477548609557),(1680,1008892084881104917),(1681,60479448145937),(1682,1139548161390158012),(1683,9076883578784056729766),(1686,9187519004479382159494),(1687,9335137992516180377759),(1688,1080990366486700084),(1689,53332153114646),(1690,6510272597),(1691,770030744659466993303550083092),(1692,15369674916),(1693,139104932913377),(1695,153940821983252),(1696,20804984885),(1697,60479716868155),(1698,227069955784726),(1699,9335174024612069245012),(1700,125909249728645),(1701,20771398479259925756917312190813782062),(1702,103374595819432220255485959),(1703,3221405704),(1704,1842008535035191302),(1705,14966300759),(1706,9194225686),(1707,1819630178902294581),(1708,127006881923183),(1709,114852565098909483380678705),(1710,20771479621279251839931340023090495532),(1711,9150598490336890830968),(1712,9298240002968560173204),(1713,8449608703087040037028),(1714,279808000481105357465559973932),(1715,2535563671855448907461402672087084),(1716,1153054010859167904),(1717,1153054011597365424),(1718,188022797295701),(1719,1080987062784229417),(1720,127001042673703),(1721,21475762193),(1722,9150476864553676038246),(1723,1139543212245655716),(1724,5839167541),(1726,1026907584042704926),(1727,68727664902197),(1728,1121523315975774305),(1729,132506654990502),(1730,15200572009439448866836),(1731,125909249466501),(1732,9076838540037124849815),(1733,27716960366),(1734,1080962877890699316),(1735,139104932864188),(1736,9076879075184429351078),(1737,9076838540037124849811),(1738,1117024657037123625),(1739,66526963753045),(1740,1067478468093321348),(1741,968389928965824646),(1742,9335183041157240832120),(1743,1035953273653952553),(1744,39881687934005673171805183348067860612),(1745,6308724774),(1746,810742502202318983),(1747,139104060399804),(1748,66526963810396),(1749,1080987062650011689),(1750,1035953266204901417),(1751,1035951067181613097),(1752,1080990369439285289),(1753,1026906484531077148),(1754,1035920280856076328),(1755,1026907584580165662),(1757,123709957578897),(1758,1026913081601351720),(1760,170981642264670),(1761,153937466695687),(1763,1117018066276122710),(1764,1819512527667970077),(1765,1139536613564719249),(1766,1013428127618293917),(1767,1139543211977121997),(1768,1387141674538803220),(1769,123708212650120),(1770,15503138903),(1771,47832782774301),(1772,154496886644823),(1773,1040384846075183124),(1775,62125964107796),(1777,1108009217821393103),(1778,32038969464750270773895174),(1779,9224371956382870790301),(1780,9335052420825128099997),(1781,210029672931415),(1782,127001713975383),(1783,15385147574503101538355),(1784,92368641335345),(1785,131952670801969),(1786,1076480171736342663),(1787,14698586308),(1789,65894242622850078675615876),(1790,1117018059967356969),(1791,1724947384947802165),(1792,3006759),(1793,810733704968315012),(1794,140752589668557),(1795,63140865403075485482535979445863735342),(1796,21475221545),(1797,1819630178432000029),(1798,8120967255),(1799,65894242622850079749456006),(1801,15369674915),(1802,13960249479),(1803,77380107905921424382885918),(1804,132505782591621),(1805,126041880920606571743322132),(1808,563012079855247380),(1809,1013430326641557663),(1810,9076870067985174610088),(1811,1080963426908545158),(1812,9335034403677772824780),(1813,1108010317802823878),(1814,9076879075184429613254),(1815,609134509633976664397800685702),(1816,999917328736501895),(1817,210014305001551),(1818,194069977014277),(1821,9335169525961855860924),(1822,1085494519158989007),(1823,1031444175731179726),(1824,841883855432555732500256227348),(1826,544993833457647638),(1827,1139528367697362984),(1828,53329870970909),(1829,68725986730015),(1830,175930249486384),(1831,135255433986211),(1832,15503482966),(1833,1139528365549494324),(1834,136905372786913),(1835,1108009218089869447),(1836,8412372896833289904169),(1837,8412471982622296277095),(1838,16040042617),(1839,15839568035),(1840,959355790870757508),(1841,176480005791847),(1842,1540298698364862486),(1844,1135039055815188521),(1845,20771337599841348607198328976205774877),(1847,131406069620886),(1848,1135044011403043040),(1849,633901471333108010338152218796),(1850,1139547059529613432),(1851,1108009218089869462),(1852,69219231389185426411004063),(1853,1085494518890553540),(1854,1157557611291771016),(1856,125908376912020),(1859,7140250064340820585500926894383124),(1860,729663413110751364),(1861,132505447014536),(1862,7933050310181522538548),(1863,67102393593621030745907342),(1864,1121527164602958022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe0098e191071 0xe0c01f84510075 0x20c4158865019e 0x134c5cf403b8daa) (w 0xee01d82f2807f 0x31ca067c615007d 0x5ba01ec465007a 0x216c01d88591796)) (q (w 0x10fc22d403b8092 0x2fe45c740498956 0x1cdc598802c82df 0x133439188fd12aa) (w 0x6360448868805b 0x133c407445b987e 0x21a407088590dab 0xec433885b0112))) (q (q (w 0x22436a88688e47 0x1e9e01d886710b6 0x17045a880dd10b9 0x176a06ec08910d2) (w 0x219432985db96ae 0x168c525857701ba 0x18343ba8c3f1212 0x215c25587a710b2)) (q (w 0x219c04488690e46 0x26a06ec85b0076 0x12e43bb409b84de 0xe247158b6c84df) (w 0x49429047238c12 0x18646b34521868a 0x9642d685ab1496 0x177430a8c3f0aee)))) (q (q (q (w 0x2a24044843310d2 0x1df43ba86ed1212 0x218407088570c1a 0x219c42f80dd10a6) (w 0x1b7448345dd8076 0x183461f877d1a02 0x2164729812d10d2 0x116a3bbc03b10ce)) (q (w 0x217c3bb85dd0b46 0x1d6222dc03b10ce 0x8ec5a584b50946 0x9f45fb82ee8477) (w 0x23ac1f9823b1722 0x24244958259199e 0x1dd43b986ed0dba 0x215c3068c3f0efa))) (q (q (w 0x18546ea885901c2 0x214c430808910d2 0x14c401d88670b82 0x109c65e408988b6) (w 0xec43be40e181ba 0x38464f423b825a 0xec433818d0c4a 0x3a346f140e18112)) (q (w 0x33445f38e2d0a6e 0x215c00188590c12 0x3634414851901c2 0x22406e803b10ce) (w 0xec43380891a62 0x38fc227876a81c3 0xc42b81a9022e 0xe241c2838d10b2))))) (q (q (q (q (w 0xec4338d8d1052 0x34c4070808901ba 0xee01d88670112 0x1f72044c3c71715) (w 0x95c2b940dd81ea 0x270c5b38c8709fe 0x1cf41a28b2116b2 0x1dcc3bd86ed1256)) (q (w 0x2e72070c9870efa 0x2e720c6c3db07f2 0x14821d8cac318ca 0xf6e306877d0dda) (w 0x116e72b89630031 0x2282290c5191849 0x5a43184537895a 0x113418180e28ae7))) (q (q (w 0x29c53382530e5e 0x20840da80ad0156 0x379c183825281c7 0x2b40d980ab14ce) (w 0x6ce048808f1042 0x119a181cc71188d 0xc1e50d8475087a 0x46c18387950605)) (q (w 0x38c0d981b9098a 0x6fc047808d0316 0x299a181c0910306 0x1cba183c4e309d2) (w 0x17764528137026a 0x6e418388b30606 0x23c0df80e30366 0x60c0c5808d0122)))) (q (q (q (w 0x13b42758a6681c7 0xe4c51188c08367 0x1134227835b14ce 0x229423385f30bfa) (w 0x208418388b30366 0x133c48e81668607 0x3214459439398e2 0x46c18883930c63)) (q (w 0x2ac18181b70bba 0x60c0718301067e 0x23404881bf0316 0x2f605e840681c7) (w 0xe44144828f00d6 0x55409b80190376 0x6fc38b81910e5e 0x6cc05580e3011a))) (q (q (w 0xa545c641838122 0x32a0c5ccf91542 0x22ca142c423050a 0x16c03282850316) (w 0x1c5c39780190356 0x23407181bf0156 0x2f20c5c1550122 0xfe406540bd80be)) (q (w 0xa3c14180bd00d6 0x640c581bb0512 0x1c5c0c8872f02aa 0x38c0468091037e) (w 0x62e0c188a50156 0xa0405d805d0525 0x64405581b1035a 0x299c20183070306)))))) (q (q (q (q (q (w 0x2440df80e312be 0x1c5c39740bb8316 0x38c04681bf0176 0x94c0a981908177) (w 0x38c04788210176 0x33e445240bb837e 0x38e18381b31166 0x33e40c1c50b1165)) (q (w 0x38c0db8137114a 0x2440df8295017e 0x41c39780a70302 0x22ca05fc08d0176) (w 0x29043cd8deb086a 0x22940c286db0dba 0x46c09b805b124a 0xec0c081bf036e))) (q (q (w 0x41c39780a7021e 0x2fe05f808d0176 0x6cc45988631149 0x43c01d80bf060e) (w 0x35b205dc0910176 0x5643ca8a1b098a 0xc1c45989731196 0x6cc45280bb112a)) (q (w 0x188c4ec40bf8122 0x29c53382530e5e 0x23c41080ad0156 0x38e05f808d0122) (w 0x22941428d331165 0x299c397813700b6 0x5540a882530236 0x38c0dc8e8f0376)))) (q (q (q (w 0x24404781bf1042 0x2fc05d8895011a 0x4dc69a88a481c7 0xfe4211806b1166) (w 0xa2414180bd0196 0x1ae41082530c6a 0x3164377820b0701 0x9641778a93188a)) (q (w 0x1b7448483d51436 0x1e6c3c987950dda 0x135420385a30c82 0x22cc30a82dd0846) (w 0x25cc21f8d351196 0xc2408d8137114a 0x1ac12582f900c6 0x11443b88c307ca))) (q (q (w 0x10d469a818280c7 0x34d445980bf037e 0x4dc45280bb112a 0x18c5338155036e) (w 0x2ec44a8091037e 0x18e04780e3017e 0x18c2035c615025d 0x6dc09a88a51a6a)) (q (w 0x6fc031872f02a2 0x2fc04680bb112a 0x1154185849a80c7 0x6bc53382530e5e) (w 0x18c05680ab014e 0x24404680bf01c6 0x2e3a031c821011e 0x19041f989a11a26))))) (q (q (q (q (w 0x170c5c7408d91d6 0x19041a18bbf07e6 0x24ac372878d11d6 0x23e36589b30ce2) (w 0x64a053ca590075 0x225405388cb0672 0x6fc4108107020a 0x63c055815100c6)) (q (w 0x29e0a88063037e 0x2fa4459842f060d 0x30c064806d0812 0x63c072819304c2) (w 0x208405381b7098a 0x29e0a88063037e 0x29c05dc0d3031d 0x29e0a88063037e))) (q (q (w 0x54403181bf0175 0x41c52c88948177 0xce401d88cb031e 0x2ec0da80ab0666) (w 0x54403181bf1042 0x6fc0a88193014e 0x6fc062406380c6 0x133c1f88052814f)) (q (w 0x22c40e988a080a7 0x2ee2a888c68157 0x2f5a05ec10d1261 0x23fc63d40bf8412) (w 0x38e2f58aca8187 0x2e7a097caab1721 0x5662678c0b0bca 0x28ca0c0c1770cbd)))) (q (q (q (w 0x25cc44e418389c6 0x2884475418582d2 0xe1c1ce418b98f6 0x6b6535886c8357) (w 0x9c1e5812907d1 0x14040a284430882 0x2aec6368ac9027e 0x1df434984ad01ea)) (q (w 0x1dec39e877512aa 0x1bdc5b141af8c1a 0x6160c288e48363 0x221a0dbc2c50e09) (w 0x29b466341b98712 0xc40c41bb8076 0xc3e74261902a 0x13844a242818fa2))) (q (q (w 0xa1612e82da8507 0xa3e25584b30f9d 0x225a149cb8b0911 0x321c26042c581f6) (w 0xc0e47088a68603 0x2292183c9e91145 0x12bc682430b8ae6 0x114c3d9847e867f)) (q (w 0x1a3c1cd83890b76 0xe0628c8cd10c0a 0xea41b682e508d9 0xfa61898c76870f) (w 0xeb21f8c4c30039 0x296444e43ad88aa 0x108e30a8a6287f3 0x2efa1bac3750025))))))) (q (q (q (q (q (q (w 0x192c45144418bce 0xdc45f44439486 0x15ce4b988a28987 0x13ea2e1c6151afd) (w 0x1ae41a445dd9272 0x3204624868e8c47 0x10be21785128c63 0x29ec24085fd1b11)) (q (w 0x31ba31ac38f09ca 0xc8c34f46b9826e 0x110622082d68def 0xe244b385fd0479) (w 0x1f3c4b987d08e0b 0x1dae33387aa8e2f 0x8f23bbc55b1149 0x276c01d47a78712))) (q (q (w 0x1f262fe89668f67 0x2f423e0c31f0f81 0x1b943c68bbf0aee 0xc7c30a89b30ce2) (w 0xe942e981188fd3 0x1eca404c07d042a 0x42c4e8480f94b2 0x260447548218f9e)) (q (w 0x1bca415c9351053 0x23fc47e86911a9a 0x1b2c36884b50946 0x4b407d88fb150a) (w 0x25cc0e9831f087e 0xe942e98a808de7 0x34b4146805d1073 0x74a429c5190296)))) (q (q (q (w 0x18ea170c97305c2 0xb9a42bc4091296 0xbca42cc2cd0212 0xe9242dc46d0222) (w 0xe8c42ec1191bea 0xe3403e821510bf 0x43434748618c62 0x2752432c6bf1892)) (q (w 0xc6c6b248678caa 0x1914510892490d3 0x11fc24284c50236 0xe2408c85a311c3) (w 0x15cc449491d8c0a 0x389454b88528ae7 0x24c652785190c0a 0x119a49cc31105bd))) (q (q (w 0x2b6c574494b889a 0x46408d857092bf 0x1f2433d4571890a 0x11fc09a88f68f93) (w 0x276c5f988ba92c7 0x2e04527864b1303 0x1f2408d869708de 0x19ec2fe847f098a)) (q (w 0x268e302838905e2 0x210c59d885709fd 0x293c32583371346 0x1f2408d85f70d2e) (w 0x19ec2fe847f098a 0x215e302838905e2 0x210c41f8bdd0f8d 0x11fc26288571302))))) (q (q (q (q (w 0xe243e485fd0236 0xbc423786970cf6 0x2e04527864b0c0a 0x19b659d866c90af) (w 0x4b45508cf90396 0x26063128973099e 0x197c30f82cd0759 0x28d42bd85b91c52)) (q (w 0x14646188d871262 0x215c2b98b8105e2 0x276a1d6ca4f0c96 0x391c2b983ad1302) (w 0x293c178864b10ae 0x1d8406283b6875b 0x16d41f88252818b 0x100432a852102c2))) (q (q (w 0x18143a78d2d059a 0x15ee28c8d871032 0x30c42bd838d10a5 0x13d45e5884113b6) (w 0xeb40558a4f05e2 0x214c57a457b8076 0x210445687770ec3 0x46c0a881bc90a7)) (q (w 0xa2455482ef0fe2 0x168c2a181ff0516 0x24ac4758641098a 0xd6452e86e311fe) (w 0x229428c89311b0e 0x1f44429838d0ab6 0x22b415286150d0e 0x228c44888411caa)))) (q (q (q (w 0x181452782f11032 0x1b8a144c3ad0156 0xdec1a4812d047e 0x79c4434543854a) (w 0x2a8c6a980de83cf 0x5540f3868f1646 0x26346be41558382 0x5440aa468f854a)) (q (w 0x6d4655811882ab 0x16c02c805d18ea 0x6d60f38c011646 0x21c5f8893900c5) (w 0x30040da8e2706ba 0x7040aa818303ce 0x17dc2ff85fd0d1e 0xbc42a18761047a))) (q (q (w 0x19542bd82890156 0xa9401d83ad149e 0x5561928db280c7 0xb7c44a86870fa9) (w 0x293c178876102aa 0xa9401d83ad0156 0x344c703415580c6 0x23fc495890905d6)) (q (w 0x1c1a186e30dca 0x1f6402a41b58c2a 0xdec0da8325142a 0xb7426a84d902aa) (w 0x2ac00382a500c6 0x15ec144812d075a 0x70c64240638076 0x1aac3fe84c50f76)))))) (q (q (q (q (q (w 0x18c44e8a1d10f2 0x15ec144812d0156 0xec1d68a4f0caa 0x556192896a80c7) (w 0x8c4db8b0d0df5 0x1546b986730db2 0x10d46f887a500f2 0x5543e381c10a16)) (q (w 0x21e43f384c509b2 0x2124426883f143a 0x1c298865500c6 0xeb40558a4f05e2) (w 0xec2bd8289025a 0x18e3b08aa280ab 0x1a2c36e81410409 0x8fc39486e30f06))) (q (q (w 0x1e621f812d188a 0x6fc0a88105031d 0xd7c1ef8ab10fa6 0x221c1ce80630eca) (w 0x10dc3df807906f6 0x287435587f30f62 0x193c44988b71086 0x2ac52782f100aa)) (q (w 0x15ec144812d075a 0x38640dc40558076 0x4d427586550eca 0x1b742b84141826e) (w 0x23ac031879b0ba6 0x130c262865511ee 0x19ec2fe847f0282 0x5063e486050712)))) (q (q (q (w 0x214441f8b3b17c1 0x1a5c23783ad13b6 0x11fc26287c90236 0xe24178867b0bfa) (w 0xa44064418f8c0a 0x3220daca110b7a 0x464678817d0516 0xf7c02d8087036a)) (q (w 0x79c61983a500c6 0x314431a85030a0a 0x11fc0c781411caa 0x19ec1c487c90bfa) (w 0x293c17883ad00aa 0x4e202ac03b0c0a 0x2eac273845b003a 0x1f2433f8c510c6a))) (q (q (w 0x18e302867b0896 0x4f40a0c12d145d 0x168c4b4879b0d26 0x388c036805d0232) (w 0x3941c68019074a 0x141460784670cbe 0x24cc4bc84c50a06 0x21043bb88ac82fb)) (q (w 0x6d66f989f6831f 0x1741d284350282 0x92c2de811903fe 0x6e61c6801502c6) (w 0x1841d285070611 0xe34032805d042e 0x35cc524879c80c3 0xc944a142059be2))))) (q (q (q (q (w 0x1e6c37682050fba 0x81630a84350c82 0x85e30a8d8b0d15 0x85c09e812d031d) (w 0x168c10283a500da 0x43c0dc80610232 0x17dc233849b01ca 0xe1c1c680191c5a)) (q (w 0xbc4031817d12f2 0x15472a8d3b006e 0x18601d8a4f0c0a 0x1840becc0f0cbd) (w 0xec02a89331caa 0x1f541928afe80c3 0x1bb44848b51108a 0x1a6a0c7c79b0f26))) (q (q (w 0x19040c787dd064a 0x39540be418f8c2a 0xbe4194818e82fb 0x94c45488ad0fa2) (w 0x25c09e8271025a 0x39417282e3021e 0x168c2dc821708ce 0x1efc02e82bb0232)) (q (w 0xe141d2806d02fa 0x166c03083e50836 0xdc00389791266 0x39544178d3b070e) (w 0xec178805500c6 0xd4088835a80c3 0x113c2fe860512be 0x106c5918e0e80c7)))) (q (q (q (w 0x113c0318097884e 0x39544178061089a 0xe8a030c0550076 0x37ea031c38d15b6) (w 0x33ec3a7417d8026 0x228a0c7c37b0eca 0x6e608d812d0f92 0x1ec2102cced10a1)) (q (w 0x305c6d54217979e 0x22cc1c68843042e 0x119c1b6835701ca 0x303c2268df71266) (w 0x217210bc2f1103a 0x1f241238c3500b6 0x217a144c6050896 0x1fca032c05b00ca))) (q (q (w 0x7245768309169e 0x100c6c185b9080a 0x37d408780190f7e 0x168c232846706ce) (w 0x18142a381190bfa 0xbc414488a31086 0x6d2032c21700ca 0x26c400c841d04ee)) (q (w 0x1940ff805d074a 0x19610b82f10372 0x34b43b285fd1265 0x19660782f100ca) (w 0x1920dac36f10b5 0x6d46078765071a 0x3764488406585e2 0x4b40728dda8373)))))))) (q (q (q (q (q (q (q (w 0x11346fa85408393 0x85e233846d0bfa 0x5ca0e4c1c913b5 0x13f41a2879b0d52) (w 0x168c59d86e30c8a 0x13143f38119122e 0x19fc4dd82470236 0x6e4420844b0f92)) (q (w 0x43c1d481c90f8e 0x102410b80e505ca 0x21020b9c60505e2 0x2a844ed41b98372) (w 0x4642d182f10372 0x16c02e80e50f92 0x5cc02783a5006a 0x34b201ac06505e2))) (q (q (w 0x6d4607803506ba 0xe340c7403585e2 0x303c0da80350712 0xec178805500c2) (w 0x142428f84f2806b 0x15619287d0809f 0x56202ec01906a1 0x7402e4061825a)) (q (w 0x1960e2842e80bb 0x2ada0acc5a70b8d 0x5ce5b086651662 0xbaa0dac1250285) (w 0x6e62f585e50f42 0x2c343328b6101dd 0x1b743498b791c12 0x3162077c0070dda)))) (q (q (q (w 0x23fc51e41c98976 0x85e346868b12aa 0x30ea0bec01902f9 0x1f42144c4c70942) (w 0x2faa148c8b117de 0x3e459542bb8b4e 0x38244e942df81d6 0x89e113814485f3)) (q (w 0x82433b82991521 0xc4c0a2811f0252 0x79412d813f0692 0x1b8c47d8a99196e) (w 0x1b6c47f89b30d22 0x3ec16080070dae 0xd41698a43114a 0x1cf43f181b084b7))) (q (q (w 0x1bac26889550ce6 0xd244de86e50dce 0x1ac4333827504fa 0x24941748b0d0252) (w 0x1c2988cb703ca 0x290c45280fb0582 0x1ab20d8c03505a6 0x51418d8b2d0442)) (q (w 0xba41a283130692 0x369410c41e58582 0x10042dc814b045a 0x117a110c03505a6) (w 0x19b44c943099726 0x12140ff84c50236 0x17f448e88e108fe 0xb043028389047a))))) (q (q (q (q (w 0xb4c52188910a3a 0xca65c0889d006a 0x191412383951ab1 0x30d463184c506ae) (w 0x20bc302844b022a 0x36646d343519702 0x21443082150472 0x21043d78c810c62)) (q (w 0xd4445682a5054e 0xc4436e82950f36 0xb0450382e91326 0x2e0401a82d31486) (w 0x27aa1c3cc490a3a 0xa1c39043958626 0xe341d281191502 0x3204179865f00fa))) (q (q (w 0xd4169838703fe 0xca428e8c491702 0x134c59d8ab28653 0x27cc3e84387824a) (w 0x7fc2e28992875b 0x1f7459a88e1123a 0xb04302853113e6 0x2e0419483ad0896)) (q (w 0xeb601a82d31486 0xeb41efc9f30f9d 0x351c194c0350652 0x1e6c36e8c7a875b) (w 0x1ae41a887f30803 0x27cc3e988651892 0x192c22188bb0896 0xb4c19483ad149e)))) (q (q (q (w 0xdca194cb81006a 0x6a461a87650926 0x14640fd82f30932 0x192c22188b30896) (w 0x6a601a82d3149e 0x240a1a8c9f30069 0x21940728c6f0236 0x231c1a887d50d7e)) (q (w 0x290c452844b1702 0x2e721a8c03505a6 0xe6c1108df71962 0x290c1d4836d146a) (w 0x7ac28c803505a6 0x6a41a88c3105e6 0x22420d4c03505a6 0xb4c5c08a430b76))) (q (q (w 0x34ec4498c31006a 0xd4619481a9112a 0xe3c1fe894d0295 0x224c1798c3106a2) (w 0x6a444888951a76 0xd41698a430652 0xbb41af83088353 0x10f408d8c9d03fe)) (q (w 0x7ec73782210296 0x6a407d82c1071e 0xb4c17981eb0a32 0x2e0461885bb006a) (w 0x1ab41398d908297 0x89a0f5c53103fe 0x1b6c15389b30d22 0x7ac51d89930dae)))))) (q (q (q (q (q (w 0x2414189811f0252 0x22a44568ddf02e2 0x1464179821d0296 0x290c16080070c0a) (w 0xd407d8b8105a6 0x1b940f2414b8352 0x1b444d9892b0d22 0x96c09481b10d96)) (q (w 0x6a407d8531120a 0xb4c521814b1152 0x2e0438241b1806a 0x46c0d8814b08ae) (w 0x52e0d48035120a 0xfec21d807f0271 0x26c460083a5001e 0x11fc05a82150462))) (q (q (w 0x1e9c2fe8967123a 0x181417984571702 0x110c4f987d30712 0xd452781a905a6) (w 0x325a03fcd3b0296 0xbcc03f880b0702 0x293c69d84431176 0xd41698b810296)) (q (w 0xe6c109883880ff 0xe2434b8c9715c6 0x1fc32a40b5949e 0x30a20d4ca4f0297) (w 0xbcc1cd8a4f1cfa 0x2bd20d8c03505a6 0xfc20f2c3990ba6 0x63c00d8abf059e)))) (q (q (q (w 0x6c40f2895f074a 0xbcc1cd880b0b1a 0x2d40d481611732 0xb4c3028519149e) (w 0x133c47a41a9806a 0x1f4a0d8c291025a 0x6c426181e5941e 0xe2423380e5020e)) (q (w 0x115403f803506f6 0x8c42e983a483d7 0xbcc0f58e910a8e 0x1814527803505a6) (w 0x7ee083894a83d7 0x6a41bc81eb0295 0x52e00e800f149e 0x1bca0f5c45508c9))) (q (q (w 0x88644988a3116e 0x2ac52c8aa11121 0x2242113c03500fe 0x8c4658425b94b2) (w 0x3604113427395c2 0xbcc13982278442 0x7ac01a82d30a62 0x2a8a0a5c01d0296)) (q (w 0x89a0f5ce910ba6 0x14c432a81eb0712 0xd452781a900fe 0x4c1b78df683d7) (w 0x52c1c4838d031e 0x3294744427383d6 0x393c2a382150462 0x52c17981eb04e6))))) (q (q (q (q (w 0x52e302803505a6 0x19520f5c95f1831 0x1814527814b1732 0x13ac09c414b80fe) (w 0x89a139c96708fe 0xd2113c0350a62 0xb3e03f80ab04b6 0x882184c2d311b9)) (q (w 0x2ac01a85311796 0x1fca110c2cf00fe 0x130c39584eb0316 0xb3e262807f006a) (w 0x2814275818b0fdd 0x131403f80351142 0x1a4c69f83a28317 0x13e44ab874106be))) (q (q (w 0x31a42758ab88653 0x62c07d83290956 0x131420483fb059e 0x259c23f8aa30236) (w 0xd430282210712 0x52c2fe81a900fe 0xe9411882f28317 0xb4c20183fb0232)) (q (w 0x18141c4847f006a 0xd5c123891c8353 0x1afc61a8c6301a6 0x76c01a860512ce) (w 0x202432a42cf8bfa 0x293c03f838d05e6 0xd5a194c03505a6 0x1194631849b01aa)))) (q (q (q (w 0x7945e5829081ab 0x1194631835703f6 0x278c194807f006a 0x62c16785fd03b6) (w 0x10744a641db8296 0x22b20f2c3851b06 0xbcc0f288bb1796 0x62c167803505a6)) (q (w 0x39c20edc1db0296 0x76e03f81db0b82 0x76c26188631161 0xd40a5818b059e) (w 0x62e4bc814b80fe 0x15c45885a31541 0x130c0c585fd0896 0x258c4b3405780fe))) (q (q (w 0x1f457083b70bfa 0xe2419e82310106 0x52c30280570156 0xb4c179807f106e) (w 0x8c419e4057806a 0x41c0d841db95c2 0xdec227846701ca 0x8c40418547031e)) (q (w 0x89c1b3806300fe 0x63e302814b03b6 0x63c1d384290ca9 0x1fc0ed822706ce) (w 0x13c20c7ca4f0296 0x20c03e835d026a 0xe2419e896708fe 0x18142fe818b0442))))))) (q (q (q (q (q (q (w 0x52c0c5c3b9076a 0x1e84492418f831e 0x306c01a41b18c2a 0x63c451812d00ae) (w 0x52c0c5814b03b6 0x15e01a82d305e6 0xa5444e864f15b9 0x6c45fa80fb0b46)) (q (w 0xdc18f812d07b2 0x1fa20a5c03500fe 0x224445688fb0c9e 0xdc01a831f0296) (w 0x6c20a5c07f00ae 0x1b8c72686151ab6 0x9ec36b88ff1212 0xdc01a818b825a))) (q (q (w 0x38820c7c07f00ae 0x63c44881db81f6 0xdc01a831f0296 0x16f20a5c07f00ae) (w 0xefc08b81191b42 0x21841c6821500fa 0x1f520c7cc810c62 0x26546b086d70fca)) (q (w 0x38843e880e504f6 0xc7c72a82d3031e 0x1fc02b803713e6 0x1bd432f418f806a) (w 0x320462480e508ce 0x63c45687dd07b2 0x3954179831f13e6 0x15c01b82d30296)))) (q (q (q (w 0x17203fc03500fe 0x32e422581a91caa 0x24720a5c05718a2 0xbcc11e82310bfa) (w 0x300401a82d31caa 0x31440f380b50296 0xd603f838900ae 0x18ba02bc42700b9)) (q (w 0x23a459f407f895e 0x52e18f8e20816b 0x23c372878d04b1 0x12d425189b30ce2) (w 0x185418f800711f6 0x18ac4a78c5a811f 0x6a60748902831f 0xc7c0f2c2f10075))) (q (q (w 0x23ac3cd86ed068a 0xec20fdc037098a 0x1ebc3f881c309d2 0x1bb436e8d7318f6) (w 0x229c2d286450f36 0x1f12110c4c5115a 0x8c661b822792f2 0x225c11ecdc104f5)) (q (w 0x8844b98231113a 0xec2f785f30c0e 0x7ec32582f10c22 0xb420fdc4c5006a) (w 0x8dc0e38add09d2 0x24545ec898b010a 0x18e44cb81870ece 0x163c1bc418788ce))))) (q (q (q (q (w 0x1f45ed8c030fd6 0x2f041ff8397001a 0x17bc2f885f3030e 0xbc401a8bc30c22) (w 0xa5421141878c9e 0xdc2bb85250472 0x1fac178803b030e 0x7ec03e898b00d2)) (q (w 0x1a467985e080d3 0x18442f8843306f2 0x1f43f5800d0c9e 0xa1c49b406983f6) (w 0xda41ee825f0bc2 0x1f43f5898b00d2 0x61c219864f006a 0x37fc31f406983f6))) (q (q (w 0xbc401d84c50c2a 0x15dc0fd8187006e 0x8dc56e8c390b46 0xd40348bd91316) (w 0x1a60fd864f1966 0x88614382411ce5 0x10cc5518263126e 0x97c11b87ea850f)) (q (w 0xb4211bc4330bbe 0x1f43c082370442 0x17cc5ec83ff12f2 0x1a430889d507a6) (w 0x7ec3278035030e 0xe6325803880d3 0x25120c3c31f13cd 0x398c1a241fb8c9e)))) (q (q (q (w 0x114c09a84828443 0x76e18f81da846f 0x235c62d808f13c9 0xc7c30a80fb03b6) (w 0x23fc6a08482811f 0x22b4365843d0c0e 0xb046bc8c5b127e 0x3ec01a88d10a2e)) (q (w 0x1a4047831f0c2a 0x2b4448481868523 0xc7c30a808f0522 0x23e034803703f6) (w 0x34940a0831102cd 0xb044f987171976 0x192c30885ef0c0e 0x23e0f28069011e))) (q (q (w 0x6ec3e7831d07b1 0x130c3f7864b1976 0x13d444e818b0c6e 0xbc401d8035112e) (w 0x6ee18e83c0830f 0x22720c3c1fb030d 0x184432782918056 0xbc401d8ac7006e)) (q (w 0x225c0c388910c0e 0x23e0348035011e 0x61e659882f0229 0xb3e23380e514ad) (w 0x197c607844f0076 0x25a194c08300fa 0x45c61b83a7089e 0x72456b433d86da)))))) (q (q (q (q (q (w 0x231c09688ab1336 0x244c2d688ad0fba 0x15a447586e51212 0xd14371892b0c82) (w 0x2b4446041c98c2a 0x1b9448481c911a2 0x1f520e4c615068a 0x2be419287dd0a9a)) (q (w 0x189400380350392 0x20bc0c38329067a 0x24245ca82dc8393 0x1b5c0748c891366) (w 0x4b413d83d90362 0xc7c30a88d7115a 0x62c45341b18582 0xbc401d81b10056))) (q (q (w 0x3204624865f008a 0x61c00380350392 0x1a40fd8069011e 0x346c4a2805c811f) (w 0x130c32580391c0a 0x1a603484f5011e 0x23e02e8b230efd 0x229a0c3c54d1169)) (q (w 0x15942e3418b8a9a 0x2ad20d8c5a50bda 0x119a0e4cb8b09da 0x1772178c61f194e) (w 0xbf434f85c7091a 0x1bb43548345033a 0x2043cd829b0542 0x6762d284d3183e)))) (q (q (q (w 0xbec195820d01e1 0x2494177829b0542 0x1b743498349068a 0x10c3d242fb8dda) (w 0x35cc3e382f300da 0x1b8c07883710286 0x23fc106820b0d22 0x178c175853b0db6)) (q (w 0xbec3cd86410bce 0x1c4c09d854d108a 0x20ec0ce87e7026a 0x19c08d837b1092) (w 0x21342d2864b1086 0x214401a88470c92 0x19e2008b208087 0x3332078c20b05dd))) (q (q (w 0x2b94213841b022e 0x834359413b909e 0x2a34720419d8416 0x1f1c4118c6d095a) (w 0x303c0fb42f39092 0x28a401985990e26 0xea428c83a70a4e 0x2b94569813b06da)) (q (w 0x31440f342fb909e 0x1344179883e8653 0x38626980e085e7 0x11e427b85c90c51) (w 0x1a2c48488fd1cca 0x11c30643518d1a 0x164a023c035109e 0x10fc2558477005a))))) (q (q (q (q (w 0x1442483250206 0x399431540058256 0x1b8c37288fd1212 0xc7c002402d8696) (w 0x1a241a8813f005a 0x20ec0958c3d1396 0x11c423854d1092 0x12c42685c90b9a)) (q (w 0x211c01a884e800b 0xd443bd837f0c1a 0x4ac00281430d22 0x1f1a000c5c10002) (w 0x30bc083803b13e6 0x1dcc36e8d44800b 0x8145d6402d8efa 0x2ea2023c6250f8e))) (q (q (w 0x23fc438404b824a 0xc8c346868b0946 0x12c4cd813f163a 0x43c1028ba88097) (w 0x18940928c1b0076 0xea081c83f01ca 0x494025434b96e2 0xf6c4278035108e)) (q (w 0x40c07288491076 0x40e087803a8097 0xd463128205063e 0x21421b9c4e50e31) (w 0x112c23380e514ae 0xe0452c883e8703 0x1974389438190a2 0x112c1b384cb1376)))) (q (q (q (w 0x1b745ae89f6870b 0x1904010879b0412 0x268455587130416 0x2c0c191831712fe) (w 0x2c242628bd709a2 0x12ac4a4804715ae 0x212441d8385107e 0xd442386070792)) (q (w 0x20fa1c2c03b0c2a 0x1e6439e8be1022a 0x1f9c27884d311d6 0xee41da84f5100a) (w 0x21441c0838510a2 0x1cf43c286788703 0x43c3e383450dd6 0x211a087c03b06a2))) (q (q (w 0x26521c2c0351446 0xe3e4288381021e 0xe6634886eb1269 0xe3c4ca80e51222) (w 0xe3e1c0884110a2 0x1062058c0b115e1 0x50c59f806f0002 0x23f438586930e6e)) (q (w 0x29c423b86bb0e52 0x3ac66e84cd19a6 0x2b2c61e8c0b01f2 0xf24424883b025a) (w 0x12ac21f8035108e 0x21041c7883f10a2 0x1e145f040018702 0x210417089550e72))))))))) (q (q (q (q (q (q (q (q (w 0xe0618f86ce85c3 0x4dc023cc2d008d 0x12041c88046871f 0xe3c0208ccd09da) (w 0xec30a803f0fce 0x442884ab14b2 0x20a41a240478c0e 0x20a20e7c1cf098a)) (q (w 0xea1c7c34509a6 0x1f9c09b8c2f1836 0xd440e7811b071e 0x11e4288047107e) (w 0xb8441f8399021d 0x394420891101ca 0xba2023c851008e 0x2d2c0ce86151bde))) (q (q (w 0x1bb436e890916be 0x212441d87410e72 0x43e2558035108e 0x2c0c25886ed1511) (w 0xfc31487e70f1a 0x10241e787a50c2a 0x208c0878b3f0c1e 0x2d22087c4ab151e)) (q (w 0x20140208ccd1716 0x146c1e580b4839f 0xfc3f381cf0236 0x12ac303810f0c2a) (w 0x33a01fc8510002 0x243c32040b58956 0xc8c34f8aab0416 0x25242688ad70766)))) (q (q (q (w 0x46c4cd86151612 0x211c424883b039e 0x33e2558607006a 0xfc06780b50fcd) (w 0x64288001107e 0x201fc4ed1999 0xea000c0470d7e 0xe144204047859a)) (q (w 0x8ea067c001016b 0xb4306410f8a72 0x193421985d90b46 0x4b42378a23060e) (w 0x154c2a7889d1276 0x37544b98625112e 0x73e0798254805b 0x8ee04882af0671))) (q (q (w 0xea12ac2d304cd 0xb4c089426785ce 0x42e085803a8227 0xea082c1050075) (w 0xb8c01d41098212 0x446088803a855f 0xea166c2e50075 0xb2c01d41ed83da)) (q (w 0xb86196803a8597 0xea171c32f0075 0x7d401d41ef83de 0xb9616982f483eb) (w 0x7f20fbc2d303ed 0xcdc01d41fd85a6 0xbd64d4803a85cf 0xea183c3330075))))) (q (q (q (q (w 0x2c0c01d432d9456 0xcce499803a865f 0xea19bcb650075 0xb4c3d4438597da) (w 0xe46265803a871f 0xea1cccafb0075 0x5ac01d430f861e 0xe6e409803a82d7)) (q (w 0x33fa1d6cacd0075 0xb4c53643b185a6 0xf061698d06877f 0x290a1e9cd870075) (w 0x291401d43d985a6 0xffe401803a87e3 0x380a19ac3350075 0x303c01d440385a6))) (q (q (w 0x106632e803a880b 0xea136c26d0075 0x389c01d41f383e6 0xf6169803c8847) (w 0xea169c8590075 0x148401d44279042 0xee36f803a885f 0x10d622f85eb1531)) (q (w 0x225a221c027004a 0x22ba22ac89f006a 0x4a4462448d903e 0x126628c88b88927) (w 0x1cc2250c5851341 0x190447584b187e6 0x155445644c78c2a 0x13362a688a48997)))) (q (q (q (w 0x13c6105829b1325 0x2f4c3f18e351661 0x340c33181b109a2 0x4a46ef8ce90626) (w 0x2c2407d8171023e 0x25cc3f841b1920a 0x25cc45344f38fde 0x106c02b44f988aa)) (q (w 0xb2c170826680af 0x606197818085c3 0x2f145678d5f0a25 0x9b42fe8ca089fb) (w 0xe741d3805f075a 0xc5c37b405f8832 0x1c0c2d58d42875b 0x160c24f83b316ee))) (q (q (w 0x1854315862d00fe 0x2424220407f8a2e 0x153c44544419366 0x172281c65f1966) (w 0x2352283cb7f0b82 0xe64178811b1836 0x112c22d8a7d06aa 0xe6662884e1104a)) (q (w 0x312c1c5898b10d9 0xe642f7846701aa 0x1384412811511a6 0x3560cd844b18a2) (w 0x119c0698e310eb9 0x139453d8383073e 0xe0e22584870836 0x141a1ccc31f18b5)))))) (q (q (q (q (q (w 0x112c4bc838301aa 0x6c653801c81ab 0x100c08984870902 0x32e422585ef18c6) (w 0xe7e281872e8707 0x4e473b80890909 0x126a044cde308b6 0x121c0d183c709c2)) (q (w 0x2242f7813906ae 0x121c56f80188273 0x33bc0e341a38716 0x143220dc4330a16) (w 0xcee32885090676 0xcea281c53110d9 0x91418287250c76 0x126c047416382c6))) (q (q (w 0x11f402d841b02c6 0x318c23281390346 0x112c04485ef0c0e 0xd5209cccb90336) (w 0x121c00e84e10706 0x32e400a840501a6 0x222c2a7872e802b 0x66c1c8839e81a7)) (q (w 0x44a0b1c17701aa 0x5409c816318c6 0x1b8c6b940158896 0x1ffc3de8c7b11fe) (w 0x11f46dd850311c6 0x181c0bb8cb90346 0x66c06a80150696 0xe2c0d1805b1316)))) (q (q (q (w 0x66c30380d31972 0x540838c8101aa 0x22464a865e81a7 0x320408380d308b6) (w 0x119c65c844b002a 0x19ac3ba40158896 0x35630a8ce481a7 0xd1209cc86d11a5)) (q (w 0x43c6804163942a 0x10cc0b18dcd1122 0x18343f7877d0dda 0x21ac44c83db187e) (w 0x7045e6410f913a 0x25c429c889682c7 0x24ac41883bb08f2 0x4b4306877311fa))) (q (q (w 0x22420d1c891099e 0x43c44b43059baa 0x17040d18893060a 0x68e448802d1142) (w 0x22442a98cd7112d 0x2272182c60d0ee6 0x176a0d1c3050346 0x43c32086530b46)) (q (w 0x185431285c10c16 0xc1630687731256 0x1864191833f1125 0x24ac435810f0c82) (w 0x292c30a862b0ee6 0x15dc30687751212 0x222087c5c1060a 0x2262fa8601008e))))) (q (q (q (q (w 0x325a06dc0db1219 0xcee42a83059cba 0x1f439981350c65 0x225c0d183891802) (w 0xcfe0d18897060a 0xe9470c845104e5 0xcec007800d0106 0x68c1c48609067e)) (q (w 0x3e44a8cfd112e 0x226400783db0fdd 0x68c44b830510d6 0x30fc0878ad8801f) (w 0x74a007c00f0a62 0x16ec64b410f92e6 0x294209802883a7 0x19f45eb86670552))) (q (q (w 0x112437f87030d86 0x3a040f188a48053 0x39407b81dd16ee 0x16945c489ed05aa) (w 0x281c105886f1152 0x229c1608167023e 0x1b8c49588ff006a 0x2961a286e51366)) (q (w 0x92c60181fd1a19 0x7e440385ef0482 0x7fc05288ad0c92 0x32043a7807d140e) (w 0x224416088191892 0x199c03f88b0814b 0x3dc05288ff1212 0x1b94106820b023e)))) (q (q (q (w 0x27ac3e888410dc6 0x15441a28a0702ce 0x229c43788a9141a 0x1fe45282c1006a) (w 0x296448836d08d9 0x284c0fec5fd08c9 0x22441b680a5059a 0x82e69c8890814b)) (q (w 0xe9c1d1818d0a4d 0x37dc23282350bfa 0x22441b6820b007a 0x1544452403d814a) (w 0x62e01a818a814b 0x12ac1c0831f0161 0xd426588a68163 0x386070860c831b))) (q (q (w 0x82e19384b30cd5 0x30628880c10bbd 0x17f42278d490225 0x8d61b6846508da) (w 0x1de403e83f70031 0x17f4226838f06b6 0x384c232856f1892 0x6aa11ac23506da)) (q (w 0x11920d5c019083a 0x8d420c8e1306b6 0x10a470a424186da 0x17f419941ab8356) (w 0x6ac120427387a6 0x45c11a827306da 0xe2c62583a28357 0x113c226817c846b))))))) (q (q (q (q (q (q (w 0x9064848c0682fb 0x242a139c5a3133d 0x1ffa16ac615099e 0x943dc43058262) (w 0x23f44958970804b 0xcce20b89aa864f 0x1d0a0fec36d03f9 0x9a40fb821d08d6)) (q (w 0x7f450985270066 0x40c23641fd86da 0x2bca0fec36d03fa 0x1a3410588e707b2) (w 0x82e079806d028a 0x1b410583330c8d 0x238c0fe87df01e6 0x4b435e420b8356))) (q (q (w 0xa9c3a182d30622 0x213c323808303de 0x1b4c03681ab11c6 0x66c457420b8416) (w 0x44c02f420b8416 0x7f41b68e130062 0x22f40d5811700ae 0xc61b6846d0416)) (q (w 0xdb4018844f08c9 0xe44084865e8063 0x17a0fec1ab189a 0x384c08b820b80ae) (w 0x1d0420842d386da 0xa2434886930dd6 0x222409689110d9a 0x1f7c1d488d311b6)))) (q (q (q (w 0x22bc0728103059a 0xa260d588e30336 0x213c0d58af311c5 0x152c1fe817c8667) (w 0x9b41c68cd90742 0x17cc0d5836d1c26 0x7bc509426d889e 0x3284641826d0666)) (q (w 0x9b6018836d0512 0x384c136833d1179 0x15c1d3426d8062 0x6ac1b688bd022e) (w 0x370c6a841178062 0xb5447342898f2e 0x1cdc14487aa85ab 0x285c39488fd0d26))) (q (q (w 0xddc650884f087a 0x1f7c235865f021a 0xdec1c682d50966 0x28a4293854b0aee) (w 0x236c444836d0a32 0x239c0d588e30062 0x45c0cd88af04da 0x239c4d98e1a8063)) (q (w 0xdb464180e504da 0x4fc01287aa8513 0xa243468739028a 0x238c47388db1112) (w 0x45c0cd88af0356 0x7745098c8301ca 0x8c3b5402586da 0x2492144c6910e7a))))) (q (q (q (q (w 0x4b462f82890db6 0x1b5c07289648513 0x83421e82ed1942 0xb0409682890266) (w 0x22240d588e3004a 0x45c13688e711b6 0x66c457803111a6 0xc632b8596804b)) (q (w 0x24ac26785a512e1 0x3154260413391fa 0x1cdc5208c870f32 0x169419384751816) (w 0x45a106c6cd099e 0x22bc1ec88d31446 0x45e012826d0336 0x80e10f820305b1))) (q (q (w 0x142a10fc10f1035 0x70421041c38386 0x185452f87e709d2 0x182c30687731256) (w 0x54420821f02d2 0x5a4102880c8513 0xa2416ac0151082 0x4ec1b68e148513)) (q (w 0x5a430582fb15ca 0x2209dc0151082 0xa24666842d1406 0x1dcc4958a5f0fce) (w 0x210410f86150c1a 0x138c6484289802a 0x297c3f381c10512 0x185430687731256)))) (q (q (q (w 0xb5400a8841043e 0x1b5410f413b8276 0x13ea10fc13b1086 0xfa144c4c9093e) (w 0x3843f3403f89d6 0x1df43768a8685ab 0x20ec42480e085b3 0x1c4a070c13b1086)) (q (w 0x1f9c01f897f000a 0x25e435f8c6301c2 0x1610f88410896 0x21342a6819b1089) (w 0x181c01a884703f2 0x210a01fc005109e 0x213c01f8001002a 0x884423403f800a))) (q (q (w 0x386002884f006a 0x4ee00281fb109d 0x142a070c0e1109a 0x31240e0803b012e) (w 0xd44102831f1296 0x25e312880501c2 0x4ec070c0570a11 0x25c01b864b0072)) (q (w 0x38204bc005109e 0x14427864b0072 0x36ec10282208073 0x3864288035108e) (w 0x21440708df11319 0xfc420884d0072 0x25c3f38005109e 0xe6002884f03f6)))))) (q (q (q (q (q (w 0xe4421803f0169 0x210a01cc005109e 0x37dc511823d0416 0xd4423880506da) (w 0xe4262803f1082 0x36f4002884f0b82 0x144278035108e 0x192447981f8812f)) (q (w 0x144278097109a 0x21046a98038800b 0x160028851007e 0x1ec6dd84e3011d) (w 0x12c3d287e7018a 0x210c2e088051ae6 0x17042118625019e 0x37c41a44039820a))) (q (q (w 0x504476403f838a 0x333427284e91082 0x1e946dd8091092a 0xe40cb81911ae6) (w 0xc44102831f007e 0x213c06782211086 0x1441f86250aa6 0x1e5450d879b0dda)) (q (w 0x169451c40398ff6 0x213c3038ac71086 0x43c42088510aa6 0xe6002883f0072) (w 0x210a01fc64904c9 0x2102000ccb30002 0xfc428800105ba 0x21344e0860d109e)))) (q (q (q (w 0x23ac428404b8072 0xb9a04bc04b0f2a 0x23642f3831111f2 0x269c4c340b58c7e) (w 0x1f1c05a8aab018b 0x20ec5648b15190e 0x2d9c2c4873b0dce 0x1df4338804b0f2a)) (q (w 0x25c01f884f0c1a 0x1441f8039109a 0x210c645887e8277 0x12c37380970276) (w 0x213a01cc039109a 0x20fc25580351b52 0x43c0018843000a 0x20fc01a884f1082))) (q (q (w 0x15c0f5404b800a 0x182428c8c5108e2 0x18246c940978712 0xcc2be843a8277) (w 0xe8c23983fd1c32 0x257a0c8c371110e 0x64438980631bea 0x325c30485190276)) (q (w 0x12c09dc0970712 0xb520c8c039108e 0x25c42181910a8a 0x1464427804b0712) (w 0x212401c8847006a 0x151460840399076 0x25c42183890a32 0x10d2025c0390276))))) (q (q (q (q (w 0x149c294835f03ba 0xfc000409781f6 0x135c26e83b28003 0x64632689448277) (w 0x214441d884907b5 0x131426988430322 0x7ae0258ad30072 0x7043e3820504dd)) (q (w 0x10cc42889f90c2a 0x7ee002883f0322 0x12ac15e816f0e7d 0x9cc320416f8c2a) (w 0x1de41494205930e 0x1d6c2fb85f90c3e 0x32342c485ef0bee 0x24240b788510b12))) (q (q (w 0x1df43ba86ed12aa 0x210c26484d10c1a 0x154c0f587e703f6 0x20ec402884915a6) (w 0x131428e8005107e 0x5be02588470072 0x181c241804308fd 0x7ae5ba85288087)) (q (w 0x3860708df11281 0x189432a8625109a 0xe426285fd0086 0x1844000804b108e) (w 0x7ee0b7884f0c0e 0x10c31280e10ca9 0x12c4238039098a 0x181c3088001109a)))) (q (q (q (w 0x210a021c16f109e 0xda43f3808f09a6 0x131411a897f1896 0x19d40198d628097) (w 0xcc413408f86e2 0x149c047852b1716 0x1144025835b06e2 0x40fd804308a6)) (q (w 0x1314402816f109e 0x1417940018072 0xe40018c228067 0x1441f80011082) (w 0x20fc035810e8073 0x213c01a8847000a 0x600088410072 0x101a01cc1f504cd))) (q (q (w 0xf2c72040438516 0x2a2c133404b88c6 0x23e3038ac680d7 0x36d2070c00115c9) (w 0x2f0c067416f806a 0x1df2105c2f703f7 0x333430689b51932 0x2f0c27084e5109e)) (q (w 0x82c42181910c9a 0x190c1d6813a843f 0x9e42c2892b119e 0x30fc3ba8773052a) (w 0x88630a860d130e 0x21241108cb3109d 0x20fc00088451076 0x82c4218433000a)))))))) (q (q (q (q (q (q (w 0xbda10fc21f10a2 0x1f9c27381c11882 0x82e1058843043e 0x5bc42740e181c2) (w 0x442280e102df 0x5ba070c20b109a 0x2134000884515ca 0xd4327828682df)) (q (w 0x87e1dc82868417 0x82e00080050415 0x87c10583b5009d 0xd472380010866) (w 0x20fc001884f0c9e 0x5bc0708841000a 0x23f44958052809f 0x1dd43b982330b0a))) (q (q (w 0x213c30685590a9e 0x10fc0278843019e 0x3844208e47021e 0x20fc00088451092) (w 0x554087404f800a 0x1f1c002883f00a7 0x32cc42140cf809e 0x33c420816f03f6)) (q (w 0x1b45db881681c3 0x18343be8693028a 0x4002883f1046 0x10cc0678841009e) (w 0x2b22000c0e1109e 0x1dec349873d0066 0x1f1c002883f0efa 0x18340008843009e)))) (q (q (q (w 0x213a000c0e1109e 0x2002c0e11306 0x60b7800512aa 0x163c3803518f1) (w 0x1e1a019ccb31191 0x185c534404f89c2 0xa3c29b87e0819f 0x255448488ee81c3)) (q (w 0x4c1ba8c0882ab 0x1eb44b987ae82df 0xd405288a683f7 0x201fc21d007e) (w 0x2052c03f00d2 0xc4403f420b83ca 0x19242f786391806 0x79422b80a51146))) (q (q (w 0x1924308803f0002 0x2e74218825280ff 0x18842c785911a16 0x206431c863d0c3e) (w 0xc4401f80010c92 0x5c61608170814b 0x224401f800103ca 0x2fa01fc0a500fe)) (q (w 0x1fe5d4836106c6 0xd4453803f0995 0x87e0f280a58002 0x6c616084f10361) (w 0x22a40d8803d0999 0x229c03488a310de 0x22b4052821f006a 0x161c306403d807e))))) (q (q (q (q (w 0x137404f819e807f 0x67e354879a814b 0xb8a10fcb390c85 0x2b743568d0b03c6) (w 0x191402885a304fa 0x245c4d98b67139a 0x15742a78dc71256 0xd146d186e30dca)) (q (w 0x182c40c88a90622 0xc0a028c8a50c9a 0x187c5ce854f1732 0x14468a86390bde) (w 0x22946e78945098a 0x22ba028c1ab0c9a 0x56e43f803d02b6 0xd220f1c31d0949))) (q (q (w 0xecc40683ad16aa 0x1bb430a860f0512 0x1cf43b9892b0efa 0x2110c60d0ef6) (w 0x12408741ef83de 0x8ce246889e8093 0x8d645e80351b5d 0x45c46442658abe)) (q (w 0x9ce2ad88c084df 0xa264d9865918b5 0x1caa147c5b50d4d 0x2e2a15ec4ed09d6) (w 0xe2c2258cb905e2 0x3824681834485ab 0xbb66ce863885c7 0x273432083f31721)))) (q (q (q (w 0x2e9449242f18bce 0xbde01a88a685e7 0x1eb217dc92b098d 0xc9e3d787bd0006) (w 0x26d2199c48f09bd 0x1824135433b8c9a 0x2f0c0a4888a84d7 0x7ac4ac41498cbe)) (q (w 0xd7432f81490b12 0x138427283c68293 0x1b9460682f883d7 0x1994191831714de) (w 0x2b5c30a821702aa 0x16840d587330956 0xd34370857707ba 0xd74135875d040e))) (q (q (w 0x52439a80010cbe 0xd5c1218b7506be 0x5242948e588293 0xd74135875d0002) (w 0x384c04c414996ea 0x2661ab800104c2 0x19042d18a890bbd 0x23fc36e86e30f36)) (q (w 0x81c10bc61505de 0x20cc01a864f0eba 0x1d3c09684330132 0x2661ab80010cbe) (w 0x11bc130ce51163d 0xb4412f426b86ae 0x9ac419864f1786 0x39441248379076a)))))) (q (q (q (w 0x10cc00a835708de 0x15dc294426b8cbe 0x167c06a42f98e7e 0x36ec5bc87ed0eda) (w 0x12d4285801f0382 0x1bb449582f90972 0x222c306877d0ee6 0xda4659873503d6)) (q (w 0x1d74399826b03ae 0x197c72880150866 0xd5c5ba834d06ba 0xb442ec401f88de) (w 0x7ae709835683af 0x812135c01f0131 0x222c30687731256 0x10cc30a826b00d2))) (q (w 0x90c31285a10cbe 0x23ca102c36706ae 0x20cc0fc824380d2 0x81441b864d02d2) (w 0xd5c00f874f0cbe 0x40b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(1,123703179010133),(2,981897982155620454),(3,67),(4,1013431975908991133),(5,207993875794555023565875363844),(7,116556622143572),(9,119860593524869),(10,15101255893),(12,119860593524871),(14,119860593524883),(15,8302003215400877211780),(17,18790662149),(18,1135043460908884088),(20,7730872592671565745624687847400505574738253490739368451163509265268883462),(21,68727060881461),(22,139102448984151),(24,626472622134687128960021840029),(25,8892357587952531865700),(26,2040039),(27,138555177050236),(28,8449455560355388366900),(29,117112082505780),(30,139104932773974),(31,4612231004565539422268),(32,1108005919286091926),(33,71939277558301698171461799),(35,12013690932),(36,1531277205459083332),(37,841883855432555732500457570324),(38,53330340913183),(39,74961702855361106359713912),(40,76473450434696401501757526),(41,5839167517),(42,963856090553565245),(43,131956496613585),(46,131956026753228),(47,72543998745044592450879540),(48,6510313559),(49,1108012517094359175),(50,1153045213423575185),(51,60479649521695),(52,16711950505),(53,841856052795360005665344487476),(60,4612163447822349811753),(63,2150185511194969101626606468169748),(64,60479649480735),(68,8302003219251382698036),(70,519972228317351986096842500730718748360748),(71,139104932864215),(74,8892267504963593543837),(75,102770058924568306241937461),(76,557137702478544356417756758141),(77,130302598029444),(81,1711436586065731629),(82,1288072926217846801),(83,923325345322639495),(85,138552828133500),(87,56628070391830),(88,15385615950514420883509),(90,945879286637256293597521363029),(93,1080989262411522089),(94,117112082505861),(95,32040113316021723254153220),(96,633898146676410093217783095433),(97,27716395039),(98,21475827757),(103,1711436583985127484),(105,13909408032111985074196),(106,945823972746265076228264656927),(107,74357276821027540949966995),(109,61964717119177838510112915),(110,1080949679992774677),(111,123709957972128),(112,1135023664799686749),(113,414377898384998420),(115,20605184100368234123130393486312914948),(118,7896165820435117408342),(119,15975443376065713897513),(120,170431214903318),(126,2271892346101135253292024943034417),(128,15385147574503235821645),(129,117108525670452),(130,86321663205428),(132,117107988783156),(133,86321663090740),(135,8322211925),(136,117107988668468),(137,702643465285042229),(138,1121518367436087458),(139,136354811519096),(140,130857387475110),(151,2271904725501417417617634327117868),(152,712735),(153,15237519568273341603862),(156,1117024664420122726),(157,15053020597939398524959),(160,14362591255),(164,64987031578136370444533857),(165,68727060471828),(170,15385147566806989971524),(171,68727597834343),(172,508960090515701839),(173,9335137994716412035158),(174,8120352788),(175,1153060608935755995),(176,132506655170765),(177,77380144799411770892738717),(178,8120352776),(179,4026941462),(180,139102516093015),(181,1153060607525888052),(183,8892362087703264919685),(184,5704745013),(185,479164097896708586432722261472236378857490),(186,29319587378408007435190284),(187,123709487833223),(188,8389361717),(190,117112150016204),(191,1080981566433968169),(192,72543851180072261376835636),(193,9224385467181551575197),(194,1080932088410931287),(195,1035951067181654112),(197,1121513962543554646),(198,1121528262972588073),(199,4612235516959581970452),(200,139104395993310),(205,15369691349),(206,262474421304599456974683562005),(207,3137823),(209,117661972242516),(211,8228094621026117386380),(212,3556950035),(213,16175112405),(214,8855464094307420651641),(215,4464589500730231504925),(216,34156065577780994248294453),(217,8412719718539650654308),(218,18790735880),(219,15385134050510213914643),(220,7382654998),(221,5838905373),(225,1013431975908991121),(228,539806844529100956085009957009),(229,9482747966750479745108),(230,1139543211977056432),(231,1441321209106374685),(232,8120606758),(233,1080990919531618510),(235,77380144848955765042036910),(236,117108928127037),(237,68727060734005),(239,1387137825308483604),(241,51680603512852),(242,16711491636),(243,123709689479301),(244,15680241429891399680048),(245,8449568160791298883716),(246,92919806599220),(247,125905154768936),(249,8449626697142906290228),(250,125905155432500),(251,774711505958502453),(252,139104933036273),(253,1139528367697166352),(254,1031442526463115316),(257,419245490406791950403391823703690264518660),(258,68917073712242064580722820),(260,218257487486980),(261,16710533160),(262,168798831488416402769369662306957402538006),(263,10847144907794660253702),(267,9445818447607084924950),(268,95668787273862),(269,126455515504774),(271,549490833666293782),(272,37783396452457891471310865),(274,62871706577752443885592712),(275,77380587633869427754836178),(277,10921215611965601529864),(279,14020088513050138288205),(280,9445872513900076507346),(281,1117010369560428664),(282,1008872294812745769),(283,1108007568553533587),(285,42041723942457465297727444645611544721),(286,508963389050642485),(287,227054990180374),(288,126038966186406545745215548),(289,9445872513350790553813),(291,1108003719927357575),(294,1878047778421571637),(295,1026938370905743446),(296,14943123743887035875332),(297,102266259734690),(298,102266595065909),(300,1711543788650840109),(301,963886876879142965),(303,77380550699847784177729733),(304,125355265302614),(305,77380550699847784177729740),(306,123152886399017),(307,846774597487591476),(310,1117018615964434484),(311,136353737015396),(313,1035953266204917801),(315,127007485730952),(317,20804460597),(319,15237506027234533883918),(320,8301998720048258031644),(321,1153054010859282647),(322,11363685274753373151252),(323,633901471333117019188083982540),(324,1878118156695207989),(327,1085494518219137190),(328,8855391987227976958005),(329,609133602755144512689226924182),(335,8892366584155462828206),(343,12684795956),(347,262472608284849956897687650308),(348,123709487833233),(349,309519166071417308204323258414),(350,8265145765949974241376),(354,1035944469373296661),(357,12550823988),(358,11074183220),(359,117112082243637),(360,131407076245678),(361,1080989819751538740),(362,9335052418626105172130),(364,25301065757),(366,8389378135),(367,56494725384532895667503592563737272326),(368,842263300809064500),(369,1842148176568950825),(370,2031669),(371,139100905775156),(374,77380587624847383616520312),(376,115456548303268648375926828),(377,67076517961750),(378,1153060609606262836),(379,136903559790678),(380,8449626689443103449180),(381,8376944683358037630180015489957918),(384,479138177808791629520348145696749822427164),(385,1139537163924217958),(386,136350046027863),(387,851275997957562420),(388,434217),(389,1139536064412590180),(390,72845344589573134576918664),(391,9335137994716411568180),(403,9150598488138068394000),(404,1040455223410737285),(405,307041168527758110209454997532),(406,1139514621251829812),(407,968361341596360756),(409,7099685189522523646449876795113492),(410,9445872508947844579380),(411,9445872479810115239988),(412,1139514621251829917),(413,1139543211977056444),(419,1153045214564442257),(421,118211795460148),(422,80273342496835),(423,32040223973969267557703684),(425,32039670540121858879045636),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,154484739457046),(437,1062963875027329157),(441,1121528813467656399),(444,1026937276964839556),(450,959348643239198748),(451,6510215199),(457,53332152909846),(458,32439150198804),(459,1035945575865442438),(460,169333179719700),(461,1153060607123234868),(468,127008962683044),(469,72240992360238507778736264),(470,1842040974185308206),(472,1008859098793811989),(473,15053020595190753755202),(475,923326993851793540),(478,932334193106534532),(479,85767611654165),(480,1080925488924762133),(481,986377388634980484),(482,170431214952489),(489,125909249073204),(490,15385147574503101579341),(492,139103723774005),(493,563016480988872735),(495,116558702215221),(496,138554371768461),(499,15829026843632603930645),(500,169330495414325),(504,9445872472114070831156),(508,1080980467190988853),(511,1153060609002528820),(512,25703129119),(513,702644564997996597),(514,14295392308),(529,1080950232232017972),(530,8892371093253319286929),(531,7822090597270244720668),(535,1085494519158644788),(544,15385147566804842225684),(545,102770058244427991660699653),(554,116556286443604),(556,1135039062928752761),(564,15053034108739421585474),(565,125908376854675),(573,1135039063399170237),(576,122060220711062),(584,1139537164662710374),(585,153934379515911),(587,138003609215111),(588,127008962281605),(592,567611759361745005446402918074190282473516),(594,51681073471508),(600,2251609938311388875172779078991902),(606,12839492374438441811996),(607,2434166483047298137000809954033704),(609,138555176222816),(611,7748189985644835847037650700091422),(631,2793793),(632,62129319591983),(633,1139528367697281054),(636,9335088446873300566118),(638,9445849982156366151800),(647,633900261816902501809832304760),(655,1153045213624918173),(657,14905478176595635576885),(662,139103590449315),(670,3726481021160122384392),(671,262468980437398882597411659782),(676,126459139006505),(693,7181320242),(697,1139533865390080096),(698,20804231206),(706,1878069770868924493),(718,1080994217999302828),(719,175930249420817),(728,13503521126143398363185),(729,9076883578784258318534),(731,131407076245681),(733,1080995317578129614),(735,126456656355462),(737,8389492789),(739,60479649857616),(741,9335137992516516233392),(744,1139548160853401788),(750,60479649857628),(758,56631157473327),(769,114362497409033),(780,208915598770235),(785,3221405716),(792,117108525547633),(795,508963388580601887),(803,1116968032187777040),(813,22542538686481),(815,131951194325124),(816,1751958533056086060),(817,1823994134176776196),(818,18790817799),(819,1842008532686258180),(820,20804427814),(822,4169464113549619372054),(823,68725181423645),(824,3547445),(825,3449113),(826,125907370049669),(827,19948751844240868136501252),(831,127008492937429),(832,3350799),(833,3481873),(834,3547409),(835,68725181382685),(840,3514649),(841,3547417),(844,3318043),(845,8188182588),(846,8523395679379462021252),(848,3514653),(849,9335178530957926088861),(850,3383583),(851,130857387614374),(852,3547423),(853,2751643665),(854,262474118076930293647676858374),(855,3252519),(858,1769972931565568044),(859,132506520756388),(861,14499618272979467206722),(863,14430150804),(864,2515281263158786803703400460992540),(868,11252991316006586122306),(870,4169428084752130891798),(873,2031657),(874,68727597703255),(878,3547447),(880,80273342496875),(886,3547457),(887,3252551),(888,841829452995864751357164568580),(892,3252585),(894,14942340130748496445506),(896,153935184723973),(899,1026943867926929504),(900,277330608654923736974124138512),(902,114362967720069),(903,3318109),(904,3318111),(907,1139528367697264668),(909,1139536064413335652),(910,15790975927630359339028),(911,792315781208162599688567537693),(913,130857387671767),(915,4501501001627026997318),(917,1008926177124515936),(918,1153060607929049303),(919,1026900988382969956),(920,2150173131189928875084353894891550),(921,954843394345042004),(922,1134987379439861884),(926,3514721),(929,9150242661430939549736),(930,62128917282833),(931,3449191),(932,1108010317332922518),(933,792313664112018044867078832132),(935,963850593599782998),(938,157236471259150),(939,1139535514053419196),(940,2271904730338006202848682145497134),(942,1035908187637710950),(945,3481969),(946,1008886589873487968),(948,227056332455986),(951,117108861206662),(952,1108003719927685270),(956,132506520928461),(963,1117012568181407864),(964,517249969381982002508503476739809894318124),(967,8389361693),(968,1085493419378278533),(977,9150598493085333971064),(981,1010265462141191375150966825026),(985,1026874047126208553),(988,1842020080779714564),(992,68725315641375),(993,122060220710935),(998,1121518367436062918),(1005,15436906723),(1009,123314344747336099095494722),(1013,132506252247176),(1014,711649014467035166),(1031,8412278300897062854697),(1032,1135044011805769952),(1045,8389378101),(1046,1153060606586691772),(1050,140752589136017),(1054,1121528813467205777),(1061,1540401502701559815),(1066,1080989269122555988),(1073,6510272565),(1075,1135044011402985687),(1076,2292187139941215088357867507892277),(1078,131956832239737),(1082,1153054010859307215),(1086,8892267489015909793852),(1088,1153045214564450449),(1089,8523395679381877997718),(1091,13960265861),(1093,1116972980930379896),(1095,436895897662758934),(1101,1842126184927215624),(1109,1711436586065633325),(1136,9076766473646993424437),(1141,25636610142),(1144,25636356179),(1149,169330495422517),(1150,3383639),(1151,3383607),(1152,18857902102),(1153,3556950036),(1154,5704687638),(1155,1396176914292989974),(1156,3416445),(1161,210014909112423),(1163,27716730902),(1164,23019110422),(1165,1108003715900235859),(1167,53332488618032),(1168,16846069908),(1169,436895897662758920),(1171,139104060465340),(1172,9298240002969432629444),(1173,3383679),(1174,3137917),(1175,5839167519),(1181,8744711522236567945300),(1182,170432422879279),(1186,140753663434974),(1187,8523395679379461947524),(1188,68725987065948),(1192,7932847631706153353351),(1193,47834460553269),(1194,3416405),(1196,1139543212245663940),(1197,8120664112),(1198,1035953269224972318),(1199,1108012517094457479),(1200,62128917299217),(1204,210015110414430),(1206,25692699239112873404039188),(1207,188022327394323),(1209,16979255381),(1210,15384967400829514850324),(1211,2891897),(1212,14295908557),(1213,25636610158),(1214,1387164214124453908),(1215,122060220391559),(1218,2793593),(1219,991280),(1220,1035953273654157408),(1223,8188182576),(1224,2629943),(1225,3355836454),(1226,14295867540),(1227,140753663434912),(1228,169330495365156),(1229,8389091350),(1230,8227639703030947037204),(1232,262470492037476332793191841836),(1234,968383332164452484),(1239,210014305050718),(1240,13758939272),(1241,3416373),(1242,1153060609002676412),(1245,1108003719927292039),(1246,7382745136),(1247,729663412976517216),(1249,25636380763),(1250,170428396429350),(1252,1080987062784270432),(1253,123314603042287727034376258),(1254,25636356147),(1255,68725315518495),(1257,1819512527466643500),(1258,17181909207),(1262,140754468921532),(1263,1720563080452825110),(1264,2547772),(1266,1391681012522254396),(1267,3407932),(1268,1139533859148005463),(1270,4026966036),(1271,1711436584387518493),(1272,3557007380),(1273,434205),(1274,131957302001805),(1275,3221536790),(1277,208915598639164),(1278,21476286524),(1279,208923115102268),(1280,3121463),(1285,68727664812061),(1287,8389042205),(1288,131957436039345),(1295,436895897663012893),(1297,6913007703),(1298,139104060145843),(1299,1711498158918287452),(1302,3449129),(1304,14095024016102748201020),(1305,9224371956382669463709),(1306,139103590695117),(1308,62129789739102),(1309,20804182054),(1311,1860040527677202491),(1312,3514711),(1315,5838905364),(1317,208915598770268),(1318,9335160511064878801074),(1320,1387199398496583700),(1321,1076486769141743812),(1322,53332622934076),(1324,8389304373),(1326,21475762217),(1327,210014908899359),(1328,68727664902204),(1330,1135032458745356391),(1333,127008023158934),(1335,567044848352607465658708041748),(1336,1787965337157812228),(1337,138003139313814),(1338,2550390792),(1339,175925417607213),(1340,136905708413153),(1343,4169401061502011752465),(1345,9076816018191838306482),(1347,21475860509),(1352,1783483730447679532),(1353,14610298737421724516418),(1356,1387155418031472676),(1357,5704687647),(1359,27716730918),(1360,7382769751),(1361,1026937277233332422),(1362,2302000),(1363,1139536614974136484),(1364,20804059167),(1365,33551491928950896100589612),(1367,2550317064),(1372,1134993975838154805),(1376,47834460635174),(1379,139104933036257),(1387,8389361724),(1388,1080990368634101844),(1393,127008962699430),(1397,9335115446478148223133),(1398,131951059410985),(1399,6936718953624775065733),(1403,1085494518889906311),(1404,1135033560404377661),(1406,153934379589637),(1408,1139531116677685405),(1410,21475221521),(1411,9334710100518767632471),(1412,6510305365),(1413,12027628455864977121286),(1414,2539539),(1415,1531305792627163204),(1416,14430150789),(1417,136354743590953),(1418,193520556793941),(1419,14647975849154721423391),(1420,436900847076155412),(1423,126459139350649),(1424,210014103674911),(1426,53332622934047),(1427,9150589481488032718968),(1428,614092616356500735821922615416),(1430,210027525054511),(1431,7674638256169058181253),(1432,1585329197751640141),(1433,170430141087763),(1435,20804157471),(1437,23690199062),(1438,436900847076114454),(1439,1585335794821406800),(1441,1711436585461653564),(1442,208915598762076),(1445,208915598639163),(1446,614081130122138649675026276472),(1448,1711436585461653596),(1449,9150553421901131186296),(1450,210014908588079),(1451,1450105),(1453,127008492937426),(1456,153937332477957),(1459,25636356155),(1461,5801467373239612131826832995696658),(1462,130857387704535),(1463,1720568579890094159),(1465,170431214927919),(1466,108312969494662),(1468,21475860539),(1469,153945923797014),(1470,188022595969046),(1473,68916594074378699415814276),(1475,210014908981327),(1476,25636487227),(1477,981902929958592674),(1479,2271899778577775274351287710793772),(1480,33854018585804027250196524),(1483,8120967199),(1485,1819512527466668073),(1488,3547196),(1489,8188051516),(1492,4026712084),(1494,68725181480989),(1496,74961333834901890245099640),(1497,21542715414),(1499,127008023117960),(1500,1117025213370474616),(1501,1117019159478968361),(1502,68725986607135),(1505,139104932995287),(1507,1153045213557817503),(1508,131949516382249),(1509,8389402711),(1511,2751627281),(1513,14942340134597927993410),(1514,3137555),(1515,14610298741271156064322),(1516,1035950524204638342),(1518,53332622876701),(1519,1842034377115516977),(1522,1585320400853245969),(1527,8389402653),(1533,1108003719927685279),(1535,113812742217864),(1542,1824004582758588422),(1545,8486159873128128094249),(1546,18858360854),(1549,8389042198),(1550,1080989269927862368),(1555,129757876101284),(1557,1108003720128938134),(1562,14430150852),(1564,1153054011597529264),(1567,8389599342),(1568,1121528813467713696),(1569,29058572326),(1570,188022327492678),(1572,14295474323),(1573,122060220211335),(1574,125908511531156),(1575,277330607474187983474303238160),(1576,127008694296791),(1577,8120557590),(1579,210014841978902),(1580,262472003526792244406432153644),(1581,169328817643540),(1584,3539065),(1585,14295908485),(1587,153934379515921),(1588,1135026966690889852),(1590,1531277205324726301),(1598,139102583545977),(1599,1139543212245663908),(1600,14295474309),(1603,193520556818509),(1604,131956831281231),(1606,175938841034988),(1607,139105000063097),(1609,8389304349),(1610,1085491219684122781),(1611,130857387729111),(1613,720662262378037309),(1617,123708950970527),(1620,1139543212245655728),(1622,274842637694658682617046548484),(1623,74357129229057803179778183),(1625,136905372737751),(1626,153935184994309),(1628,14430150861),(1629,1153045214564442269),(1631,140754468626620),(1632,1153054010859184287),(1633,17181909203),(1634,1139547610023633044),(1636,116558701961237),(1637,118211392823431),(1642,29058850869),(1643,227064654274647),(1647,170431214854175),(1648,210015110439015),(1649,227057540669543),(1653,11363505130768278126597),(1658,66526292648006),(1659,7342691439533838475398),(1660,6510272560),(1664,25300754502),(1665,1842030525804879918),(1671,8121098287),(1672,1842018981268070406),(1675,9335137992517187395744),(1676,1720550987703746607),(1679,1116978477548609557),(1680,1008892084881104917),(1681,60479448145937),(1683,9076883578784056729766),(1687,9335137992516180377759),(1690,6510272597),(1691,770030744659466993303550083092),(1697,60479716868155),(1701,20771398479259925756917312190813782062),(1703,3221405704),(1706,9194225686),(1707,1819630178902294581),(1710,20771479621279251839931340023090495532),(1715,2535563671855448907461402672087084),(1716,1153054010859167904),(1717,1153054011597365424),(1719,1080987062784229417),(1720,127001042673703),(1721,21475762193),(1722,9150476864553676038246),(1723,1139543212245655716),(1724,5839167541),(1729,132506654990502),(1730,15200572009439448866836),(1735,139104932864188),(1738,1117024657037123625),(1739,66526963753045),(1741,968389928965824646),(1743,1035953273653952553),(1747,139104060399804),(1748,66526963810396),(1750,1035953266204901417),(1752,1080990369439285289),(1755,1026907584580165662),(1757,123709957578897),(1761,153937466695687),(1764,1819512527667970077),(1765,1139536613564719249),(1767,1139543211977121997),(1768,1387141674538803220),(1769,123708212650120),(1770,15503138903),(1771,47832782774301),(1775,62125964107796),(1777,1108009217821393103),(1778,32038969464750270773895174),(1780,9335052420825128099997),(1781,210029672931415),(1782,127001713975383),(1787,14698586308),(1790,1117018059967356969),(1792,3006759),(1797,1819630178432000029),(1798,8120967255),(1802,13960249479),(1803,77380107905921424382885918),(1804,132505782591621),(1812,9335034403677772824780),(1815,609134509633976664397800685702),(1817,210014305001551),(1818,194069977014277),(1821,9335169525961855860924),(1822,1085494519158989007),(1826,544993833457647638),(1828,53329870970909),(1829,68725986730015),(1832,15503482966),(1836,8412372896833289904169),(1837,8412471982622296277095),(1839,15839568035),(1840,959355790870757508),(1844,1135039055815188521),(1845,20771337599841348607198328976205774877),(1850,1139547059529613432),(1852,69219231389185426411004063),(1853,1085494518890553540),(1859,7140250064340820585500926894383124),(1861,132505447014536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39404c818f03c9 0x15dc23381d90c2a 0x31fc72f85f30e6a 0xd7432f864f0c22) (w 0x8141ab801f16ea 0x397c48489fe831f 0x1cd430681d90eea 0x20ca0ecc357160e)) (q (w 0x7c3a781d9031e 0x2620c7c20506ae 0xc419810f00d2 0x7c3a7818f0e66) (w 0x9240eb401f86ae 0x2661ab80350cbe 0x2524267880f0415 0x192439a84ab14b2))) (q (q (w 0x1ccc00f87650132 0xf741da865f0852 0x9841ab409986f2 0x75e04c888b031f) (w 0x1d941af89850091 0x2644458733003e 0xb3c0f2404983ae 0x2f0c00087350896)) (q (w 0x20cc01a875d0aa2 0x1cbc1ab865f031e 0x1d72024c74f0092 0x1d9404cc0351446) (w 0x2c7a0c7c049003e 0x1240c7888b1bda 0x12600f876506ae 0x5243a7418f83d6)))) (q (q (q (w 0x1e4c3c583e703ca 0x29bc0aa862901f6 0x18541af85290aee 0x7c3b287330956) (w 0x2dd40248c7f0e6a 0x222a0a4c65f06ba 0x1ccc255814905f2 0x1cd400f8765031e)) (q (w 0xd745ba804918fe 0x14b472d401f8cbe 0x17cc2324049803e 0x197c63e883303f2) (w 0x9844454149803e 0x124412803502ab 0x7c296814908de 0x43c7288c128093))) (q (q (w 0x1cbc00080490e66 0x12639a801f0a5a 0x14b432f8bc302a9 0x52639a846f003e) (w 0x1d7451180690ec9 0x1d3c63e8833006a 0x12639a80490292 0x7c61a40699cc2)) (q (w 0x151c0ff81d08293 0x222c1ac835d0c12 0x1a4714865f1786 0xef41db87350786) (w 0x153c3ae41558092 0x25643978155031f 0x2f0c445835d003e 0xf0c0348e290cbe))))) (q (q (q (q (w 0x1cd402483bd076e 0x1d9471787cc82ab 0x181c0f280010f66 0xf0c714835b06b2) (w 0x1241de83b70e6a 0x5540348733021e 0x15e219805683a3 0x109a024c01b0091)) (q (w 0xc0c27c41d7870a 0x79627382bc83b3 0x172a080c101021d 0x36406b41eb802a) (w 0x3662b4875881af 0xaea102c567171d 0xc7c22042498b52 0xaee30a8d1884d7))) (q (q (w 0x110a060c4390181 0xac400042bd81f2 0xace15980008563 0x215ac2b50001) (w 0xaac00042ad855a 0x21604280008557 0x203ec07d0001 0x84400041ed83da)) (q (w 0x84e10980008423 0x210ac2150001 0x20c00041f183e2 0x8b611680008107) (w 0x862000c2390001 0x8740fb4219843a 0x21e10e808683ef 0x6a210ec0f51d0d)))) (q (q (q (w 0x159c04641a9823e 0x836087820c811b 0x13142448609031d 0x3914195811b16ce) (w 0xd241a280c5165a 0xf0c714835b06b2 0x1cbc02483b7077a 0xd340d781550e6a)) (q (w 0x1df436e86ed0dc2 0x1ccc30687731256 0x3160e8888b00d2 0xd140aac2571c89) (w 0x8e6092818f8692 0x1fb427383590f85 0x18343be86ed0472 0x1b841a681d11116))) (q (q (w 0xf0c71480c50eca 0x1241db8069077a 0x1df4376818f0e6a 0x222c1a686e10c1a) (w 0x7c1ae895903a2 0xe72024c7350cbe 0x7bc295406980ae 0x18340588774818b)) (q (w 0x1241ae801f018a 0x2c40d587328163 0x862058c9bf0cbe 0x2b8c3048541051a) (w 0xd7405885570eba 0x17541ce40b186b2 0x222c29386070c22 0x197c00f835d0162)))))) (q (q (q (q (q (w 0x9a40fb40b186b2 0x2cfa0e8c52b0a4e 0x1194399421992ee 0x1241ad801f0432) (w 0x1a4395839d0812 0xf0c1db8359003e 0x6ac3974219877a 0x862134c65f0aba)) (q (w 0x12210cc46f04c2 0x524399426194b2 0x9a4399414984c2 0xc7c069860c84c3) (w 0x193c661846481a7 0x190a134c01f0cbe 0xf5c16182bb18b2 0xb5c16d825d0c4e))) (q (q (w 0x1bb4338826b1256 0x18343be87750ee6 0x394134888b01a6 0x1b841a6831f08da) (w 0x5243a78049003e 0x7560ea852a81a7 0x1240698bcb0ec9 0x1d3a069c1490e9e)) (q (w 0x1ccc18f814912a6 0x302024c04901a6 0x294c1ce808717b2 0x7c219820b074e) (w 0x197c32780350092 0x222c23780990eca 0x222c024820a810f 0x7c0ea80b08133)))) (q (q (q (w 0x3964043874f06ba 0x222c01a875d0132 0x2660628218810f 0xbc2058cb55189d) (w 0xbac17782c704fa 0x21c30586d28183 0x1241ae801f0132 0x365c3b24099810e)) (q (w 0x2643a780870006 0x2646ea874e81a7 0x21c2a7875d010e 0x190445580c08133) (w 0x26439740c18c2a 0x31406982608133 0x7c1ae80490132 0x10cc5db401f810e))) (q (q (w 0x266552889a8093 0x14a41b485f11651 0x14bc1b88b530a5e 0x236c01a88cc83ab) (w 0x9865358bba8433 0x94a134c4d31649 0x13a135c2b3055a 0x164064404f89ca)) (q (w 0x221c00f4059819a 0x14642dd83fd12be 0x3261c48609192e 0x114c041807d010d) (w 0x2066c4851362 0x85408c42b3852a 0x16c61542cf871a 0x24ac060405b8716))))) (q (q (q (q (w 0x1dd43b986dd1212 0x160c55540c18efa 0x82a16bc4bb094e 0x77400042f18aaa) (w 0xf1454c829503fe 0x1b7433883491476 0x7420eec2c10dda 0x43404341d18bfa)) (q (w 0x3742086c6bf1892 0xfbc23a42f98632 0x15d45cd431988ee 0xdb40e88464867b) (w 0xcfe0d588ba83a3 0xd3645a89890aa6 0x349a1a8ce190e19 0x139443a43558426))) (q (q (w 0x176415682d086af 0x4c00f42d19ad6 0x35a4009c01d0032 0x765ef83b28033) (w 0x8e21acc11f14e1 0x2a402e435b800e 0x16602c80cb0122 0x2a60e281c10f3d)) (q (w 0xd62056c0ad0025 0x1aa1acca9100e6 0x14bc294835f0bfe 0xaca1aec57700d7) (w 0x5c06942b383fe 0x22b2069c01b0022 0xd7c12043638aa6 0xfe306803f0eea)))) (q (q (q (w 0xd72120c5531169 0x34c40a435d8622 0xdd60f8849881a7 0x261a1bbc2150001) (w 0x10341d9889b0166 0x18343be8693000e 0xd6c40043818826 0x197c4d28cae8707)) (q (w 0x42c5778266870b 0x34e0698384871f 0x2c5a165c2cb1505 0x47c09f43918d26) (w 0xe7e0038663181a 0xede14e832312b5 0x7da1dcc33d0691 0xd6c3fe41f786d6))) (q (q (w 0xef60f780008777 0x6c0088017003d 0x22dc1ad87f28023 0x235c1dd40178dda) (w 0x536068814c8037 0x8865bc82210161 0x6fc18680ad0195 0x1902065c2b5015b)) (q (w 0x31fa186c56d0ad2 0xb8c3f143bb924e 0xb0c1ca43c389a2 0x56626881588587) (w 0x171c4de840b0039 0xe5616184a510d2 0xaf20a6c14d0341 0x1b9410489b312aa))))))) (q (q (q (q (q (q (w 0x746ab86230132 0x12743f186fd1526 0x26607d82c30952 0xe520d0c02f069d) (w 0x12a424e809909a2 0x1034627409981f6 0x13442e385ed137a 0x1e6c13a8c42869f)) (q (w 0x13442d78645137a 0xd3e555834e84eb 0x25d416d897d0341 0x2b43de41a19366) (w 0x6844f340ad8c8e 0x12743f189a11a06 0x2b20d0c2c30952 0x2b65dc82950532))) (q (q (w 0x2b21cac5a30d4d 0xd3c2b140ad9602 0x127468189a10ea6 0x170444488db0952) (w 0x5c4189831b0582 0x1ffc0568348869f 0x17b447f84d30dc6 0x1bf43a8856316e6)) (q (w 0x1274160834f04ea 0x170444488db0952 0x103418d8c4e815b 0x16ac2e384a5137a) (w 0x68616181a109a2 0x2ee432380cb0f79 0xd3e480813e8197 0x340c4d089cb02b1)))) (q (q (q (w 0xc4c18d84a9093a 0x1ba427b81e8878b 0xa6c2d48349137a 0xc4431e8577078a) (w 0x195c44488db02e2 0x2b605688e309ea 0x255434882bd0e01 0x1b5c36d86671366)) (q (w 0x4a413a8b730fc6 0xb0448281a1023e 0x235c46883c102e3 0x46c48d41a1800e) (w 0x6c44828a390ad6 0x7a616086070b4a 0x7a413ac8cd0131 0xd400381a1006a))) (q (q (w 0xbb2056c0ad1786 0x2ee420e8da70baa 0x26944f683a50622 0x320462480e50e86) (w 0x2b444f80110d7e 0x46c26282f28343 0x26943098a73092e 0x32043188c49044e)) (q (w 0x44471844b022e 0x13d444f81a10cae 0x7a65e181a1815a 0x445c58bff00b9) (w 0xa9c6e587ac844f 0x131427689bd00ba 0x52214dcb01113a 0x17f40f88483026a))))) (q (q (q (q (w 0xda42ca8a350a5e 0x19d20f8c97f0c0e 0x11fc22981490106 0x7c64bf81f11716) (w 0x19c3f78b010536 0x22742a6889515b2 0x44303803508aa 0x92c2ce86a28537)) (q (w 0x187c5268255048a 0x1f6c1d283fb00ba 0x16c65c819b0716 0xa6c08a810d1892) (w 0x68401a860703d2 0x2ec202ec011015a 0x32e46318b2705aa 0x112c3ef8e490ffe))) (q (q (w 0x153413740ad8022 0x2b444f41a191a6 0x2b602e87df095a 0x1f2c3ec80990fb9) (w 0x1741ef8bc3095a 0x1f6c06b4099815a 0x1dc465c819b0026 0x318c22584030226)) (q (w 0x26406bc44b0d7e 0x17405680350c0e 0x266092816680bb 0x306c41580f7017d) (w 0x236c056c31f13da 0x17447384af1112 0x44e27a8866817f 0x11520b3c2c10131)))) (q (q (q (w 0x44c05f41e98522 0xa243c9411380ba 0x112c08a84c50c86 0x9160088615063e) (w 0x92e43588990159 0x2fc25584af048a 0x1b2c528800084ab 0x46c1d289170bae)) (q (w 0x524615805b048e 0x27c43f08107134a 0x275426280e50582 0x112c08a86bf18c6) (w 0x5c2083c0110c0e 0x170408388a101f6 0xd446a88df111a 0x17405f811304aa))) (q (q (w 0x1ffc5a9826080bb 0x9464088c9009a 0xc7c312889f0fbe 0x1fdc2a887f4817f) (w 0x5c627580128227 0xd9c725811317f6 0x112c08a8c350336 0x44e0088607006a)) (q (w 0x92a04ac09503ed 0x12cc25780bf0226 0x39e205fc05d0956 0x245c6c2411389da) (w 0x2324072811b0582 0x131408b86bf14d6 0x234c33f88d300ba 0x7dc08b8dfc83ef)))))) (q (q (q (q (q (w 0xa34018411780ba 0x238c5898c9715c6 0x234c25687df09ea 0x2fc4738117113e) (w 0x14f2018c01100ba 0x54404341f78c06 0x244053836b0326 0x2c040df87870b1e)) (q (w 0x7dc4b64087886e 0x78420088f1139a 0x369c009409181f6 0x23242d9858902c2) (w 0x2f3c3de84370122 0x182407d804d0622 0x3ec5e740918712 0x6fc11d8012814f))) (q (q (w 0x2c045dc8425010e 0x29c3de40878022 0x234c04887ff010e 0x21c63387bc8123) (w 0x134c37387ff0ce6 0x236c01880910786 0x12b43ef80fb1112 0x239c08b889f11a6)) (q (w 0x172018c05d017e 0x2a42043c0311b2a 0x2c8414b879b0722 0xc6c1898aab0102) (w 0x25435b404d809a 0x2aac05a408186d2 0x24ac4d98b6703be 0x1f8c17186e30dca)))) (q (q (q (w 0x1624040878707ca 0x2ee407d85511192 0x12a402687ff1602 0x1f7c46d8889093a) (w 0x45c44f8031095a 0x21c02e80bf11ce 0x80c050827e8103 0x2aac5cd89a100e2)) (q (w 0x77c65a814518ce 0x26cc339868107d2 0x1b8c37286e70fc6 0x2041e184d117a6) (w 0x222446d805d009a 0x227c07d84a9093a 0x9ca018c031022e 0x13601a88d10336))) (q (q (w 0x115401a887b04e9 0xd402e88d1009a 0x2fc46a8bc30062 0x4a026c031006a) (w 0x445808dcb0392 0x21e2aa889c8103 0x21c2aa819b0175 0x29da043c04d00ba)) (q (w 0x2d9c3228aab053a 0x1b74371879b0786 0x2461038a3b11fe 0x12a424e855511ae) (w 0x13402e8087000e 0x1742a8804c810f 0x22840d588ca812b 0x2fc01880871786))))) (q (q (q (q (w 0xd406b4095812a 0x127404840a18c0e 0x2f0c46f80070952 0xc40268087012a) (w 0x22d2018c05d017e 0x54459404d8922 0x22ec291816680bb 0x44c56387f3116e)) (q (w 0x172043c4c50c0e 0x30d404380151392 0x4401a804d022a 0x21c5638892810f) (w 0x12f43878bc30c0e 0x21e0b680310c4a 0x246262831f0949 0x306a04ac64f0505))) (q (q (w 0x10b428f87ef024a 0xdcc32780950026 0x130a053c2451126 0x45435f80e50122) (w 0x15c28540918022 0x29c04881e8816b 0x21e01880870986 0xd40268bc31add)) (q (w 0x25c18889268123 0x1e4c338895511f6 0x7944d785950f36 0x1fcc58081f1098a) (w 0x2f0c45d86071536 0x2444598035009a 0xd4026854d0022 0xc40438bc31176)))) (q (q (q (w 0x1b2a048c607158e 0x6641cc809785f6 0xec443988b708de 0x33ac33340a78986) (w 0x47423489b312ea 0x2ea426e86e50246 0x1fcc2e184a5068a 0x12d4251831f014e)) (q (w 0x2441d888730986 0x232053c031010e 0x236371857f1256 0x10b428484c51055) (w 0xdcc32780950026 0x235c04b88fa812b 0x11bc0158007063e 0x234204bc199012a))) (q (q (w 0x25401a809703b6 0x26cc14280d4812f 0xb0c37186e51256 0xf043fe85c3068a) (w 0x2ee015831f110a 0xd1416185790119 0x21ec46880fb0b86 0xd430a80970176)) (q (w 0x12d40538095063e 0x21c04884c30946 0x23c44940878062 0x1f3a046c4c30142) (w 0x236050808d141e 0x2461df89f10fa5 0x256048808f0985 0x32cc04bc02b0fb9)))))))) (q (q (q (q (q (q (q (w 0x24404a84b90fae 0x21c01a8031011a 0x2362aa8454810f 0xc445e8015113d) (w 0x9343724095810e 0xa8c1f1834106be 0xc4428987bd0312 0x26d42c7842d00ca)) (q (w 0x193439683570f0e 0x58c68b801280cb 0x28632684e70382 0x26d4198826b0399) (w 0x193439683570f0e 0x2d2032c0650022 0x29e27381c11602 0x1ffc1a480c30dc5))) (q (q (w 0x19447182a5014e 0x21c01888bd012a 0x1ef40e28224816b 0x15c14a82a70c8e) (w 0x1314270804f137a 0xf341eb85ce8177 0x122c26e87630d82 0xa9c1a489bd0dd2)) (q (w 0x22f405d8dbb0f7a 0x2ee0b6888911b6 0x13c10983390ead 0x1c8c08c806916da) (w 0x1694469838918a2 0x29c3ff80bb0b46 0x25403288e30c4a 0x2d40438031117a)))) (q (q (q (w 0x179448940318022 0x2aac39188d2809f 0x25ec16d85a304ba 0x1b8c372892b1366) (w 0x170c1a282c3098a 0xc7c07d8889094a 0x239c04a84b50946 0x227a018c0870062)) (q (w 0x27c407280ff0d7e 0xc604380310fbe 0x1fda032ca9b0ff9 0x155413940699536) (w 0x25626e89a0810f 0x316a05ac5a91ab9 0x2f4c27d40bb93ca 0x1bac3a08d571662))) (q (q (w 0xd4a05fc6910d26 0x118c280802f0796 0x25543a0899908ba 0x3ec34686931366) (w 0x30e0088252805f 0xcb206bc011060d 0x443b740ff8022 0x4560088b8a8227)) (q (w 0x2baa08bc011128d 0x4467b41198022 0x48e00883f0823b 0x1a720a8c0110669) (w 0x4414941638022 0x17e008805e82cf 0xb520c4c0111349 0x4413541938022))))) (q (q (q (q (w 0x4600883848393 0x2554495804f08b9 0x7aa027c68d0d16 0x193439681cd022a) (w 0x77e1c4832883b7 0x1afa0f0c4d31679 0x10240f041e581ca 0xe943fb81e18236)) (q (w 0x62403e89bb1856 0x112c05e810d1892 0x62205ec607006a 0x19dc24082370042) (w 0x51408d8129098a 0x24143a28b190352 0x225c07d8069017e 0x23344f987d7017a))) (q (q (w 0xc41728607006a 0x6cc3fa4069800e 0x66c470819300ce 0x181c225854d12f2) (w 0x46c04040678b4a 0x27cc14d87ce817b 0x1e6a033c2e500ce 0x6c4036830d03ba)) (q (w 0x1c07d804f028a 0x64e6e58226817f 0x2fc03341a9810a 0x172033c0690062) (w 0xd6202ec54d0336 0x24140a282c30252 0x1c16087b109e2 0x1a61d88ddf116e)))) (q (q (q (w 0x2c0403481a90e0d 0x2a6c02787f30122 0x22d402e88930762 0xc4172803500ce) (w 0x13e17286071022 0x17601582c50295 0x130a033c0851ba5 0x13d400a8ac700ba)) (q (w 0xb943038035009e 0xe940f087fc809f 0xe2c03e89bb1856 0x27b418e87dd021a) (w 0xb94303844b03ca 0xf2415b40698062 0x120432f81150042 0x1314020897f046e))) (q (q (w 0x2c6408d8129023e 0x22741e08065120a 0x2214303803100d2 0x13c45d82e511ae) (w 0x18541e080ba8043 0x2b1c261889d063e 0x13c01084f5002a 0xc2417286070062)) (q (w 0x2f0c0bc84c28043 0x5e45e18106809f 0x454036835080cb 0x8dc24081450292) (w 0x1344020802f12fe 0x2c6408d8129098a 0x228446f80fb1206 0x228455c8bc30c0e)))))) (q (q (q (q (q (w 0x13c0328bc302f2 0xb9401080310612 0xf640d08e748043 0xbe01088af11ce) (w 0x23245a18cd50f19 0x22bc18f8625004a 0x296444f40258042 0x96471802f004a)) (q (w 0x39aa017c7a30385 0x13644fd82bb039e 0x24ac484831f09aa 0xbe434886eb0d16) (w 0xc634689b301e6 0x12ec38e86a102f5 0xc7c26a84d91526 0x1960968c1a809f))) (q (q (w 0x13a034c0d912d1 0x1ee453883b30116 0x51426c84d500e6 0x48409580f30062) (w 0x13c01787bc809f 0x19bc09f889f1d16 0x1b421984db0ffe 0x6444738031028a)) (q (w 0x9426284cf117a 0x1f7c079888911b6 0x1ffa017c021115e 0x10cc26284db0012) (w 0x9401784cf117a 0x78a017c021115e 0xc63ef802f01e6 0x348a027c2b51699)))) (q (q (q (w 0x1cc5388a910b5a 0x13e21b804e8123 0x2ee1ec8a2311a5 0x2fe01088af11ce) (w 0x1a4c0db80910279 0x184c52f879b0f26 0xc4418d83130c72 0x1ffc0228127094a)) (q (w 0x20d4287801f0f7a 0x19346e78c811892 0x145c05f88bd0866 0x39d446981ab1192) (w 0x236c44488e707b2 0xbc0128021115e 0xb7445740bf8062 0x2fe05f802f0042))) (q (q (w 0x22ba037c06f0121 0x239a048c0210176 0x8445780911796 0x186c30e8b6a8123) (w 0x49c3718ba30d4a 0x1ffc1888695068a 0x1143d1863914e2 0x222408981910c9a)) (q (w 0x24844ca816d115e 0x1e8c2854045913e 0x1f0447340bb8382 0x265405d87ff008a) (w 0x22bc04888bd0866 0xc401780250042 0x227c07480f701ca 0xbaa012c0bf01f6))))) (q (q (q (q (w 0x6f2017cb431402 0x338c3c140318516 0xd445388ad13de 0x94010803d1162) (w 0x17bc2f98230808b 0x6ec02240918c22 0xd451187d6808b 0x11401087d1004a)) (q (w 0x840dd88a2808b 0xf2022c0450fa6 0xc7401280211bae 0x9402284f50986) (w 0x192c04840bb941e 0x13d426187170123 0x2ec02280250042 0xd404b87d6808b))) (q (q (w 0x11605d8045004a 0x22d204bc03d1161 0x4a05dc03510c6 0xe944d880bf883e) (w 0x31146b9837b0f62 0x23fc6f48a410dc6 0x1fcc26281b90db6 0x18dc11e812d04f6)) (q (w 0x18c403e8a230b4a 0x3a60128021012e 0xe9c23285fd1251 0x1f453280f386da) (w 0x25c05d80e90c62 0x2ee01280450042 0xd464081d104e5 0x2ec01280450aaa)))) (q (q (q (w 0x3a664081d08177 0x1cdc222830109f5 0x1b342678133041a 0x21ac44c804502da) (w 0x43c450803503b2 0x4b40108025012e 0x25c08780bb1126 0x234205dc021004a)) (q (w 0x22ec01a80f79446 0x9405d8021012e 0x2ec04880368177 0x35cc0544091804a) (w 0x23fc26286e30a1a 0x13413d823d0c6e 0x192c022803509ea 0x24444e80bb006e))) (q (q (w 0x840128097021e 0x20c03e801e8123 0x2ee23580f30107 0xd4010802b114d) (w 0x2302079c091004a 0x3cc096802b005e 0x2ec18f80350582 0x24401280450c4a)) (q (w 0xac07480868057 0xae0228025006a 0x8401580651159 0xfe4048402b8122) (w 0xd402e402f8056 0xbc048802b004a 0x2b425781788057 0x9404b88a910de))))))) (q (q (q (q (q (q (w 0xa244f3402f8042 0x228c32786110be6 0x25c18f802b005e 0xbe0108891004a) (w 0x84012825b012d 0x2dea010c02f08ae 0x37ac44986110be6 0x1b743488a410f36)) (q (w 0x4b4012827b0db6 0x26744a2402f8042 0x18e4233831101ca 0x8430885ef0be6) (w 0x11601280370056 0x131465d8cc9148d 0x1fbc520879b13be 0x9ec09886db0dba))) (q (q (w 0x84096802f008a 0xbc0328020805f 0x60c6608018805f 0x35e401040198382) (w 0x218c261402f805e 0xac017864900ca 0x22ca010c0250042 0x20f2012c1ab14f2)) (q (w 0xdf4393402b8382 0x1eda017c4d90b56 0x22dc3fc87d90056 0xe7470a83968057) (w 0x1761048694808b 0x282032c30311a9 0x34bc00940879602 0x2864f488be8123)))) (q (q (q (w 0x13646a804d0fad 0x46c056c1e5027d 0x182c17240bb94d6 0x10ac05f40218042) (w 0x7c03d8058817f 0x13b40b84059965e 0x3a60f3816280f7 0x24840be81830025)) (q (w 0x3ce0e089951946 0x16207dc1ab02fd 0xe240744059817e 0x7a074c4e718a2) (w 0x20c3f58af706de 0x3242298de2820f 0x27f2086c60903a6 0x48619d81cd0622))) (q (q (w 0x131a06cc27d01b1 0x1162093c4b50946 0x6ac62681090192 0xb2a064c0211162) (w 0x4ce061812b8042 0x4b467c81550725 0x154c1d480648293 0x32423781ab11ca)) (q (w 0x39a2064c02103de 0xe8a064c0c90356 0xdb40fe838b00fa 0x5a41b1414b8042) (w 0x7bc28e81ab01da 0x8406481690296 0x182428c806282ab 0x155c468836d03fa))))) (q (q (q (q (w 0x6ac031c0210abe 0x3ec0aa416382aa 0x326064816902c6 0xe8a07dc0210415) (w 0xdb40fe838b00b6 0x9b202dc0210c0e 0x16c064c0210192 0x840f78d7680b7)) (q (w 0x58e51188d482ab 0x5a6010820b0191 0x16c0bcca23012d 0x32401a88d50986) (w 0x33141578d8e82f7 0x29fc3da417f8042 0x17c6fb80bf025a 0x133c51188d106da))) (q (q (w 0xd46d88021006a 0x25c0b481ab02fe 0x16e0bd80c900b6 0x22b202fc02105a5) (w 0x3b2064c1ab0296 0x7bc28e85530296 0xd22064c0210192 0x1c12c8b870442)) (q (w 0x1dd4484877d0dda 0x185430687731256 0x16c36a833e81db 0xeb41a2414b8192) (w 0xb2422387690f56 0x594011884b0016 0x1c16c813f1a1e 0x1df434986dd0dda)))) (q (q (q (w 0x1dcc47e877b0e7a 0x16c010812d0c1a 0x2e0a580c908ae 0x840f783a90699) (w 0x6ac02f400b8016 0x2784554400b8016 0x84005826c8193 0x6ac03188ac8017)) (q (w 0x2c2a031c00b0abe 0x111c599896f0632 0x4b400386ef14e2 0x2a440d58bc88297) (w 0x8c6e183b70296 0x1b740968c531336 0x1dcc47e877d0d26 0x2c031805b0c1a))) (q (q (w 0x8e1e782048017 0x2e010800b04d9 0x2a031c0210695 0x6320a5c0210416) (w 0x2c0cd814b0356 0xee010803a82cb 0x1e6c670805f1175 0x4b410382ef0dba)) (q (w 0x22d20b4c05b1796 0x2c01a816900be 0x5940d5805b1796 0x17dc646400b8296) (w 0x17e2c4805b98fe 0x8401f835d1495 0x52e0c483a4807f 0x5961ba8215003d)))))) (q (q (q (q (q (w 0x24ec63f85f7191d 0x2c28e800f1142 0x5a601081ef0b82 0x1b4280889b0fc5) (w 0x7fc2ef83bd0812 0x2e244e28b6f0b46 0x3b4329832b05fe 0xa5449e8257035e)) (q (w 0xd24186834500be 0x1bb40f785c109ea 0x24ac3be86930dba 0x18343bd873d0ee6) (w 0x17e003802102d2 0x1c69a88990291 0x16d409980128293 0x16c2099cc9702c2))) (q (q (w 0xbfc5c4820716de 0xd241a28b9b067a 0x17a0b4c75f061a 0x13b4069405f8da6) (w 0x17bc2ca810b0026 0xbd471d8cbf066e 0x2c1978b0105ce 0x84c09140d38042)) (q (w 0x225c28c8ae3154e 0x227427a86570aa6 0x7bc005800f1142 0x224444e855f0042) (w 0x169415441238016 0x1b1c44d820f00e6 0x2f4c3f186af14e2 0x2e244e28b6f17ae)))) (q (q (q (w 0x12a419582ff16ce 0x5ee01082570956 0x30344e586c70551 0x134402583811a22) (w 0x4a40bd8da90a02 0x2c340d7893d04ae 0xd2458a818f068a 0x1a4c36e86ed061a)) (q (w 0x24ac3ba89550efa 0x18343bd873d0ee6 0x5a20bfc12302f7 0x2d841cf8349054a) (w 0x24ac39e817f0cca 0x1dec37686dd0d26 0x48c306877d0ee6 0x2c003814900be))) (q (q (w 0x1404264802280bf 0x7a011cb6f09f6 0xb9c1dd40398072 0x227c25588e70b12) (w 0x48e01081ef0016 0x25544848a2700d5 0x104c097406b8042 0x2cfc3208b2d0162)) (q (w 0x1b5c39c87930692 0x2c24268806b0dca 0xc4418b83231292 0x8430a81ef15ae) (w 0x236c005889f0163 0x1ffa097c8e30246 0x31fc2fe826903aa 0x43c47388af0b12))))) (q (q (q (q (w 0x227c0f78123025e 0x48e01088e30016 0x1e343cd80230c51 0x2b5c19180ef0e82) (w 0x1b4c09140238c2a 0x752091c05f000e 0x239c2c48c7f0bfa 0x2c44f81ef0162)) (q (w 0x238c03088af11b6 0x1d402e40618042 0x287c17e80d1029e 0xf2c0ba8923111e) (w 0x1404268870907a2 0x2c24256826909f6 0x2c34128405d979e 0x1bb436e86931c16))) (q (q (w 0x18402e87411c6a 0x12b413487ff11b6 0x1f7c003800b113e 0x2c44f81231a3e) (w 0x38c1b2406180be 0x305409f4075827e 0x1ffc072812509a6 0x239c17380d3066e)) (q (w 0x22bc27a86570956 0x84005889f1a6a 0x840f780d28163 0xd24598801c81a3) (w 0x1ac372873901c7 0x2524188831709a2 0x344473861515ae 0x236c05882690ffe)))) (q (q (q (w 0x13d42e0865703de 0x227c5848d35115e 0x1c7a035c0210016 0x9c5988c6d09de) (w 0x47c09486771c6a 0x2c6256813f028a 0x1bac3a08b310e3d 0x2c605886910d26)) (q (w 0x1d14058840b02b1 0x1ac3ef8d1f095a 0x236c005889f1612 0x1b4c030805f000e) (w 0x25fc665817080bf 0x843bc83d3003e 0x72c4ea817880c3 0x1ae305800b08aa))) (q (q (w 0x49453a8229015d 0x28ca068c2071002 0x7c0fa816f09d6 0x17dc2fe89bb17f6) (w 0x2c070832f00c2 0x35541d340e18042 0x14bc02085d50236 0x7c0fa837102de)) (q (w 0x1842fe89bb17f6 0x13145ee40418042 0x10419782370fc2 0x82c46a820701a2) (w 0x25c3038bc313aa 0x8401a806b021e 0x75c01c406b80be 0xc442ff85fd1376))))))))) (q (q (q (q (q (q (q (q (w 0x3841978ad700c2 0x22443e787ef0c0e 0x18945e58bef177a 0x2c22a80fb040e) (w 0xc3201cc0210c16 0x12ac0118b45125a 0x147401c802381f6 0xe6035805f000e)) (q (w 0x29d4035c22913ed 0x1eea068c207024a 0x2f65e7834f017a 0x2f5c5768c891379) (w 0x4a4104808101ce 0x8410580350236 0x3840358aae81c3 0x3443fe80bd01f2))) (q (q (w 0x235c25684a90fba 0x2c24105820711ca 0x43c04b803511a2 0x1ae010800b113a) (w 0x1bb436e86630771 0x1f7402e87411c6a 0x1d405e811f0252 0x227413487fd11ae)) (q (w 0x8ac133405d8016 0x264c37382bf145a 0x46c0408aed0692 0x84173820b155e) (w 0x1dc0c987ba8103 0x374580808100da 0x9a43fe805d01ca 0x25c105820700d6)))) (q (q (q (w 0x2c44e88e5021e 0x8c010803511a2 0xe4005889d0a3a 0x232011c05f000e) (w 0x82c30580398016 0x84178405d8042 0x2c34719817280d7 0x23fc49586730e7a)) (q (w 0x2c2437186e70dd6 0x1ac10c82a50692 0x84305820b00ba 0x1ae087809680bb) (w 0x8c02f800700b9 0x17601082668047 0x42202fc0210205 0x8415740778042))) (q (q (w 0x23601081108103 0x11a04bc0210599 0x840fa40478042 0x34601082e6817b) (w 0x35a070c02105e9 0x8407f40d78042 0x3e6010832e81cf 0x1eca07fc0210655)) (q (w 0x8418741038042 0x446010816a8213 0xf4a08fc0210735 0x841ff41238042) (w 0x5260108150825f 0x7ca0a7c0210809 0x8421741518042 0x416010810482b3))))) (q (q (q (q (w 0x42a0b4c0210845 0x84044410b8042 0x5ae01082e08113 0x3120b7c0210301) (w 0x840f740c58042 0x5ce01081ec82e3 0xef20bac021071d 0x53405240218042)) (q (w 0x359c09d8699013e 0xc5c58283ad13a6 0x27e25184b50646 0x17fc02380610111) (w 0x1bb40b8805a814b 0x155c2c4860d0efa 0x12d4251873080b7 0x19040b883f3007e))) (q (q (w 0x1c1ed855711d6 0x1dd44848955116e 0x224c30687731256 0x11bc02d88bf0c2a) (w 0x16e011800b1176 0x33d430a85330c81 0x16c2b988a30156 0x224c30687731256)) (q (w 0x4ca02dc00b0046 0x182471e81590a32 0x8c45d805b116a 0x4cc66b88a28267) (w 0x18343b9805b116a 0x264466f405b8046 0xcf41a14133868a 0x131c3cd86ed0dba)))) (q (q (q (w 0x1bf41d983ad0266 0x4ce10385ad0b56 0x3e41bd874900c1 0x17a43f9811b0a76) (w 0x1d1c1748aa905de 0x25ec3cd87950dba 0x12d4251813280c3 0x266c038853e8267)) (q (w 0x49453a8075015e 0x3e40204071840e 0x18409980710fe6 0x2c449800713aa) (w 0x3ec103846f116e 0x2f0c45f8035116a 0x1f4a020c0230c0e 0x2c44980411926))) (q (q (w 0x16c45e8bc3117e 0xb7a020c0231176 0x1b5c69b895507aa 0x1e4177802f06fe) (w 0x81c21f812d0c2a 0x22dc003851d01f6 0x8c4498035116a 0x10403588a30016)) (q (w 0x2c449805b117a 0x55445040418046 0x554473405b8016 0x20c3c8801e80c3) (w 0x4241c180f902ee 0x86a038ccb300c2 0x8408e85bf0062 0xa5402e84810fd6)))))) (q (q (q (q (q (w 0x261c188811b00da 0x3d41a2815d028a 0xe0c3f084e702ee 0x5c435b80a50a62) (w 0x16c659806100e2 0x1a4c495830d02aa 0x18343be87730dda 0x860208cb300c2)) (q (w 0x30c2c5812b18d1 0x38f43048355184e 0x8446a851902b2 0x86020815502e2) (w 0x15a411c8127007d 0x1bb44aa89091256 0x1df43ba8773187e 0x1c005800f0c1a))) (q (q (w 0x67c04f40318046 0x12d42cf834501aa 0x4143a1814a807f 0xc4443e40618216) (w 0x1840b5805d0392 0x5c421986b7014a 0x962038ccb30c2a 0xc403840759212)) (q (w 0x10423781710042 0x27e64987de80e3 0x2c018889f00e2 0x5c40208cb308de) (w 0x32cc36940218042 0x86020802100e3 0x1a2c6b384dd122d 0x6d44cd8201053a)))) (q (q (q (w 0x2960928a751a9e 0x1e4c376807501dd 0x185405284c70f36 0x56a03ac4a3096a) (w 0x5c2016c00b005a 0x68c001803101de 0x1dd448482590ad2 0x183430a877d0dda)) (q (w 0x2c01680ab187e 0x2ba016c0210082 0x16c22a8ca9052a 0x2ac0ad812d12e6) (w 0x40416f405b8016 0xdfc36b8d3712aa 0x2960968ac105de 0x594061810502d5))) (q (q (w 0x22077c1710426 0x27c16e8233098a 0x10cc07d889f115e 0x84016805b0016) (w 0x4b410b40098082 0x1154448864f040e 0x292082c433113e 0x17cc0c14109840e)) (q (w 0x360c2a380050bde 0x1aec3a68560800b 0x7fc17786d70202 0x234c28c8161000a) (w 0xdec26a84d90212 0x4b403c823305ba 0x147446d88af013e 0x240828615000e))))) (q (q (q (q (w 0x84016805b0016 0x2f1c00940058082 0xa8c3f880a90306 0x1b8c36e834919be) (w 0x81c4758a9f0f36 0x50432d87ae80f3 0x131462081c1038a 0x1e6103864f00f2)) (q (w 0x1e402a8bad0fa1 0x1aac015810880ab 0x10fc029892f005e 0xae30a8055025a) (w 0x1f5c26280a91881 0x14c49786ab05ba 0x1de401588a7025a 0x18442f785f10be6))) (q (q (w 0x41400280350c9e 0x8c003800b0a3a 0x104010802d00b6 0x15a426340058012) (w 0x3645544009987e 0x190c61f800907e6 0x1cc15440098c2a 0x274c35a86630d8a)) (q (w 0xc8418a8129127a 0xd1409f8987028a 0x239405387dd01ba 0x1a4c018801b161a) (w 0x1df40b886ed0dba 0x235c003860d0aae 0x11bc0058005113a 0x13146dd40218082)))) (q (q (q (w 0x1b74576879b11d6 0x81c0928aa9015e 0x17fc23d805c8057 0x2f41b881230a5e) (w 0x7040b780df02d2 0x1ff4016c4e702ee 0x1f72015c8e50056 0x3ec472802b1926)) (q (w 0x10401088e3011e 0x860058005113a 0x104010810d11a1 0x1cc40344021800a) (w 0x3ea015c4b50946 0x1474017c02f0212 0xd4468843f11ae 0x43c30a800311c6))) (q (q (w 0x84456800b113a 0x160038041000a 0x5c400285c101a5 0x7fc334845e8043) (w 0xa5433b8001004e 0x4fc1a481450252 0x1ec404280211a42 0x5c4aa8d73161a)) (q (w 0x1dd437686dd0d26 0x182c30686570efa 0x2c44985c1000e 0x86011800502e2) (w 0x84013c0fb1179 0x157c00240218046 0x8c11a80210083 0x8c45f80050042))))))) (q (q (q (q (q (q (w 0x8423780308043 0x86011802702e2 0x1401082350082 0x375412040218046) (w 0x8c00280211146 0x8c1328023004e 0xae43da4021800a 0x261c09282a70fee)) (q (w 0x13444b80f502ba 0x8c00580278aa6 0x11bc0188021000a 0xae43de404d82e2) (w 0x347c23040539ae6 0x36ec07f84b706be 0x1ef4150801d00ce 0x25543718d730692))) (q (q (w 0x26427886d711fe 0x186c26284dd166e 0x2e2448989af0bce 0x169409281b911b6) (w 0x2aa432382b2803b 0x1bb436e8d730692 0x2da00ec01d0f36 0x2e202ac40f07ea)) (q (w 0x154398808b082a 0x15403986f080ab 0x4a415c87bd054e 0x179c2f2861b05d6) (w 0x1a0c5868913135e 0x1ba447f892b12aa 0x1f7c68f86e30dca 0x743ff80a700a6)))) (q (q (q (w 0x7646d846f11ce 0x1bb40e28d730f79 0x194404f879b09fa 0x185431285c11226) (w 0x13444f88d3003a 0x8c003800b0a3a 0x8407d8171000a 0x8400285c1021a)) (q (w 0x2352011c041003b 0x142aa88d3011e 0x1360118021003a 0x132029c4c311cd) (w 0x142e08021021a 0x28c1248788809b 0x245c48485a709ae 0x1b944cd898f0402))) (q (q (w 0x49452e89f70dc6 0x1fda02ac2a50c2a 0x1c3eb8055005a 0x1a1c10c86250b82) (w 0x1554005802308aa 0x7400282a5009a 0x142e0810d0042 0x2c0d1401d8042)) (q (w 0x5c45ab80008047 0x1bb46b981fb010a 0xb6005860d0efa 0x39c1af8b0f00b9) (w 0x229c28c8213018a 0xafc2f385eb1226 0x24ac01681ff05d2 0x1dcc05586dd12aa))))) (q (q (q (q (w 0x1834018877d0eea 0x1400580230006 0xe0b8801d0042 0x8e00580fb113d) (w 0xb6055806b1ce9 0x18543208ce11ae9 0xc6495823f06f6 0x35cc026c347064d)) (q (w 0x189432880310dc6 0x4b416e84c50b82 0xc6457800b005a 0x3bc072804702a1) (w 0x234c69b851902ca 0xc40ff80a505de 0x8cc16e809f09b2 0x147445788db025a))) (q (q (w 0x740168615000e 0x8400180230016 0x104001c0fb000a 0xc617b88ae8047) (w 0xb7435584c50099 0x194402a812d0ffe 0x86431285c1000e 0x2c01685550062)) (q (w 0x7400180230072 0x1ed2020c0050042 0xb7435584c51b76 0x10401a87d7025a) (w 0x155401882a50d0e 0x840018039005a 0x7401180050016 0x1cdc02585008007)))) (q (q (q (w 0x172002c68b0e2a 0x25c1bb400b8216 0x53c233801f0106 0x20045cb88e6803b) (w 0x2ec001895c8043 0x2e5c306877d0d26 0x245c34580ac8047 0x8c3ff812509a6)) (q (w 0x22bc5cb87f08047 0x227c5cb87ee805b 0x3182011c02d0046 0x5e01188bd002e) (w 0x1ec588897f003d 0x8e35f8cb900ee 0x379415480730289 0x198409482090d86))) (q (q (w 0x95c18a8e451522 0xd241a28b2d061a 0x1bb436e86931256 0x5a016c77d0ee6) (w 0x40c01440398046 0x2db444b40298006 0xa451f85150a2e 0x2e245b38b6f0b46)) (q (w 0x4a412b80ff0c3a 0xd14586893d1386 0x1a14495873d031e 0xb437686dd0d26) (w 0x261c3be87730ef6 0x226444f800f0c1a 0x6640038039112a 0xe600180170206)))))) (q (q (q (q (q (w 0x145c1078e010b61 0x2d9c5b78029147e 0x3fc30e89c51712 0x24f44e1812904ae) (w 0x1cf40c78345161a 0x1b7434986851256 0x1dcc3bd802d0dda 0x3b430689870efa)) (q (w 0xe445788a51152 0x5c0cc80070206 0x8c44940298006 0x5e00b80291146) (w 0xa603b808d003d 0x36da01ccb11003d 0x17040d640418006 0x4d401c40478006))) (q (q (w 0x2e5c0238041026e 0x282c3ef4039802e 0xbb401080630c2a 0x40c32381a104ee) (w 0xd141888d730f7a 0x49426989170dc6 0xe401180030ffe 0x8600b85c10cae)) (q (w 0x17040108855113d 0x22ba010c003002e 0xc00b8021049e 0x8460e88bc8043) (w 0x5e00180170b82 0xaac31c86210185 0x40c0bd40218562 0xe600180070047)))) (q (q (q (w 0x27145c481ff0729 0x30fc1f983328083 0x3fc54f8711181a 0x4a402086ad13a6) (w 0xd140c7893d04ae 0x255436e802d0692 0x1df4376835b0eea 0x18343b9892b061a)) (q (w 0x1c4c4854f0aba 0xc00b80391166 0x6fc58080588083 0xe460e404781f2) (w 0xc00b80410b82 0x1060cf87548073 0x12e00181891705 0x1804026cb2702cd))) (q (q (w 0x12c0ba80930bea 0xa7a02ac0f9032e 0x6940e489510422 0xe840ca837902a6) (w 0x20c0c4801f0096 0x13202cc00301f2 0x17d43008a250b1e 0x1640d38882809b)) (q (w 0x8b40b981890096 0x3e4041805500ba 0x84408c40559772 0x18840e4800104e2) (w 0xe841bc858f0c76 0x42c0c4801f0096 0xc04180d1012e 0x3440268054803f))))) (q (q (q (q (w 0x3e45808bb9003e 0xd240598142803f 0x2cec371868b09fe 0xa644c7404b922e) (w 0xa64250404d9342 0x15659f891f0e72 0x226a02ccb53003d 0x2f9428083b30166)) (q (w 0x264c36d86910e7a 0xafc00081ff05d2 0x42c0b5805d0392 0x16e068805902e6) (w 0xfac1f680410c89 0x4941c3804b0e12 0x12c08d801e8083 0x1043ff8b010196))) (q (q (w 0x4a00fc8e311b6 0x163c10d81150086 0x17ec51280010ba2 0x14c40b5805d0392) (w 0x2ee400681730216 0x2c0402c85630106 0x2f5c3ff86f901f2 0x34400f84c509a6)) (q (w 0x115c25584a911ce 0x238c58488db000e 0xd245968cac8003 0x1bb436e892b153e) (w 0x1cdc71a80eb0252 0x177458c804b0e82 0x2aac2b1401f89f6 0x2f5c07e86f9131e)))) (q (q (q (w 0xc8c18b80550826 0x1344584861515ae 0x16c4734041803e 0x1ef400f84d10082) (w 0x1ffc07c8083009e 0x115c471800104d2 0x2c2446488db000e 0x1d52000c003117a)) (q (w 0x11c06387ff013a 0x1e6c01080bf0d52 0x258432187bd0c8e 0x7e08880d10b82) (w 0x3e400881730015 0x7c26284d30ffe 0x27d42f785fb0c26 0x34431e8cbf01c2))) (q (q (w 0xc2e084ab11ce 0x4601080468017 0x29544a4831111ce 0x1bb439e80e2803f) (w 0x2b5c3c6878b062e 0x344008402196a2 0x7c268802111ce 0x9a43a287ff0f7a)) (q (w 0x42e086570016 0x2c2446488db000e 0x2f92000c003117a 0x37244d086631c6a) (w 0x287a005c4ad062a 0x223a008cbdd00fe 0x2c4d0812906c2 0x872005c321062a)))))))) (q (q (q (q (q (w 0x1bac4aa86730e7a 0xaa200fc6e50dce 0x198400586c30162 0xc8400f8349165a) (w 0x24ac5868011062a 0x2f74268800511fe 0x43ef8d1f095a 0x232445e81031612)) (q (w 0x1c00b803911b6 0x21bc01140018006 0x445780171146 0x84c14740018006) (w 0x2e07d8000800b 0xd46cf80030206 0x6001800b0002 0x321c5be83eb0d91))) (q (q (w 0x2cec48c84ff0552 0xe4c025825704f2 0x133c46d8cf91542 0x4706812d000e) (w 0x2005c6d301f6 0xc444ee40119796 0x58c1c9864903f2 0xd407b8035025a)) (q (w 0x2e008800b0002 0x2a82008c18511c5 0x133c0968cf90cda 0x232a005c00b0002) (w 0x5e00188c90616 0x22cc00fc55101f5 0x22f4010c035116a 0xc00580010142)))) (q (q (q (w 0x8fc48380c08047 0x1b74459812d18ae 0x18343b9892b0efa 0x8c00180010016) (w 0xc00580208003 0x60058001117a 0x2010c4bb1a95 0xc00588b30ab2)) (q (w 0x22f401a81868047 0x400588b30046 0x21c3ea40018006 0x4bc0e4400b8006) (w 0x19342a4802383b6 0x14c445288c70002 0x229446380330006 0x229201cc0030002))) (q (q (w 0x1060018001002a 0xb457e84930e95 0x2c343fa800b01ea 0x1bb436e869306b6) (w 0x10444a860d0efa 0xe446080351192 0x231c46188770002 0xc4658003114a)) (q (w 0x1c6c12180248017 0x1934005846f002e 0x231c00084f51196 0xb43ea400b8006) (w 0x155c1ed87f5192a 0x183446388c310ee 0xc452800b0002 0x1b7449e89868073))))) (q (q (q (q (w 0x2e42020c60d0efa 0x13d4020802b1696 0x230c43b83db0072 0x1bb43ba890904b2) (w 0x190447583f30efa 0x430687731256 0xae001800b0c2a 0x18c01cca870fa9)) (q (w 0x1df4376802b112a 0xc00588a50c1a 0x229446380010066 0xb1c5c8402b8006) (w 0xbac26c827d0a72 0x3404320825905de 0x1bb430a812d05ba 0x1dd4484877d0dba))) (q (q (w 0xce30687731256 0x3ca021c00b0056 0x1b8c01c404780be 0x17cc3fa88ff0032) (w 0x944e782ef0bde 0x193c27a80fb040e 0x4b401a88c10002 0x10fc01740198006)) (q (w 0x230c43b8019112a 0x232401a88c10c2a 0x2c463802b0086 0x484009400b8006) (w 0x66376835a8027 0x1dcc495830d0efa 0xe0c64a87e0804b 0x4c400402b8322)))) (q (q (q (w 0xac27384e509c2 0x1df43768007005a 0x43b9892b061a 0x2c2ae860d004a) (w 0x33c18b8b908027 0x10412c8009075e 0x1b7448485851256 0x1df43ba87730dda)) (q (w 0x427a860d187e 0x2630a80070016 0x153c0048015001d 0x4e00580010026) (w 0x242011c64d0045 0x48414081110382 0x13cc326886f005a 0x18343be86ed06b6))) (q (q (w 0x22c400080511152 0x96005855d0026 0x24448814f020d 0x42a7855d114e) (w 0x2600980250016 0x6a009c0290225 0x1df4376886d01d2 0x2445680010c1a)) (w 0x98006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,229),(2,1085494518219137064),(3,67),(4,8121090134),(5,917604),(7,116556622143572),(8,1117024657305632855),(9,1745030),(10,15101255893),(11,136353804157028),(12,238052388454431),(14,8523355144234975920168),(15,16710951013),(16,170159296342097311800888031935626918346781),(17,1139543211977138216),(19,569520428081683032338626125920),(24,117655798071382),(25,68727597826135),(26,2040039),(27,138555177050236),(29,14295908509),(30,139104932773974),(31,435582200996425834289465022575140306911249),(34,1035945575999717572),(35,123709353615517),(36,1085494518890553480),(38,20272958263246860783006024660108541969),(41,138546787582048),(43,15101280465),(46,103366039732372),(48,74961333852893748095025192),(49,14430150813),(50,1035945570361876582),(55,2150190462047361845669521973714953),(56,132506252402729),(58,2535563672762438456116796822200328),(62,9195020328),(64,1548437),(68,1013428127350022302),(74,2150170653798176430888464083681311),(77,130302598029444),(79,1116978477884440661),(81,1711436586065731629),(90,2535581008456939921866618655162412),(100,4026843167),(102,74356870929598174681038888),(106,945823972746265076228264656927),(107,12685000861),(109,61964717119177838510112915),(116,127008694263967),(120,170431214903318),(125,2039848),(135,8322211925),(139,1040453574142902404),(143,140754468642973),(152,712735),(156,1117024664420122726),(164,140754468872366),(171,68727597834343),(175,1153060608935755995),(185,11074052136),(190,117112150016204),(197,1121513962543554646),(200,139104395993310),(206,262474421304599456974683562005),(208,1117019165720248433),(236,1139537163924963430),(239,127008694263941),(243,123709689479301),(271,549490833666293782),(279,14020088513050138288205),(281,1117010369560428664),(287,227054990180374),(300,1711543788650840109),(303,77380550699847784177729733),(305,77380550699847784177729740),(323,633901471333117019188083982540),(342,132503030849576),(359,130857386958888),(360,633898146602645627224366620712),(363,2535576056092209226106957279477789),(366,8389378135),(386,136350046027863),(403,9150598488138068394000),(444,1026937276964839556),(469,72240992360238507778736264),(493,563016480988872735),(496,138554371768461),(600,2251609938311388875172779078991902),(607,2434166483047298137000809954033704),(638,9445849982156366151800),(731,131407076245681),(780,208915598770235),(803,1116968032187777040),(845,8188182588),(873,2031657),(878,3547447),(886,3547457),(929,9150242661430939549736),(967,8389361693),(977,9150598493085333971064),(1046,1153060606586691772),(1088,1153045214564450449),(1109,1711436586065633325),(1141,25636610142),(1151,3383607),(1156,3416445),(1163,27716730902),(1173,3383679),(1186,140753663434974),(1212,14295908557),(1213,25636610158),(1227,140753663434912),(1229,8389091350),(1240,13758939272),(1288,131957436039345),(1304,14095024016102748201020),(1327,210014908899359),(1328,68727664902204),(1347,21475860509),(1361,1026937277233332422),(1364,20804059167),(1365,33551491928950896100589612),(1376,47834460635174),(1387,8389361724),(1404,1135033560404377661),(1417,136354743590953),(1448,1711436585461653596),(1453,127008492937426),(1488,3547196),(1489,8188051516),(1497,21542715414),(1514,3137555),(1564,1153054011597529264),(1567,8389599342),(1573,122060220211335),(1576,127008694296791),(1579,210014841978902),(1580,262472003526792244406432153644),(1610,1085491219684122781),(1613,720662262378037309),(1625,136905372737751),(1631,140754468626620),(1634,1139547610023633044),(1643,227064654274647),(1664,25300754502),(1697,60479716868155),(1715,2535563671855448907461402672087084),(1720,127001042673703),(1721,21475762193),(1741,968389928965824646),(1750,1035953266204901417),(1757,123709957578897),(1767,1139543211977121997),(1770,15503138903),(1803,77380107905921424382885918),(1850,1139547059529613432),(1853,1085494518890553540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692193 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8a00dc03d115d 0x427a805300e2 0x427a80530036 0x51c0ca401b8012) (w 0x1314530821f0622 0xb444a2857707c2 0x18543128287076a 0xc0008433002a)) (q (w 0x33406b80da8047 0x39ec00287431546 0x18240ef83890092 0xc2198061002a) (w 0x18a42c080d4800b 0x1a2c484892b004b 0x326a014c6150d1a 0x14145d1821f028e))) (q (q (w 0x92015c001098a 0x366a012c9090f36 0xb65ad81171896 0x129c2c1827d0129) (w 0x32434d8ba30976 0x22ac06a402f94c2 0x1b8c372892b1212 0xac6dd87bd007e)) (q (w 0x1403088d30046 0x222446d86150866 0x12d4092899b02da 0x2c0008063113e) (w 0x12403680748073 0x13d401c855111a6 0x227c44488db0016 0x6c3ff800100c6)))) (q (q (q (w 0x2f5403740398012 0x5cc02e403d91d6 0xfe001808906f2 0xfc1e48aab0099) (w 0xe9c01e84dd09ae 0x44cd806300da 0x9201ec615024a 0x67455486d70dba)) (q (w 0x36ec3de803d027a 0x234c01180290056 0x1854219800500c2 0x18c44f888911b6) (w 0x1ffc092899b0002 0x2c56b83230622 0xd241118aa8800b 0x245c3cd86e30dba))) (q (q (w 0x12401684c511d6 0x142a888d303be 0x6c00580010072 0x1600487ff024a) (w 0x12011c581045d 0xba002c001192a 0x1854192878f1336 0x1ffc44488db024a)) (q (w 0x129c25840258fbe 0x2b5c34d8ba30976 0x185400084f5064a 0x6643ef888911b6) (w 0x240028025804a 0x4659800b0036 0x22bc00f8030800b 0x16004800b000a))))) (q (q (q (q (w 0x238c01a801f11a1 0x160058009000a 0x335c03240098066 0x315c1778d010a72) (w 0x1df436e846f025a 0x183400487731256 0x26c1d5401b800a 0x3403e87a3038e)) (q (w 0x6444cb8c390bbe 0xab42198dcf0026 0x193473a8149023e 0xa61828004803f) (w 0x2b5c53080211745 0x143ef83251336 0x2c30a888911b6 0xae02380008043))) (q (q (w 0x8fc1778d7112f5 0x1f7a017c8ff1256 0xbc371802b150e 0x14e44bd402b91a6) (w 0x23fc495823f05de 0xc942d6869a8063 0x402387df0042 0xac30a8005025a)) (q (w 0x7c4738029025a 0x6c000800508de 0x14d42998ac08043 0x316436e80f08053) (w 0xa43208d430f36 0xc43c188ab0046 0x2c30a812d0a2e 0xa600282dd087e)))) (q (q (q (w 0xbc3c18023097d 0x136426a802911a6 0x1854010889f05ba 0x4096801f11ce) (w 0x236c002846f0016 0x1200dc01b1112 0x1b4c00d401f8262 0x18e2010c0fb0037)) (q (w 0x2e82011c4670102 0x19042a8879b15f2 0xdc13186150b46 0x17cc01d89790046) (w 0x2c21986110bde 0x6c010864f006a 0x762011c0030002 0x11bc00580370aa2))) (q (q (w 0x8c0108035000a 0x30e2010c01b0002 0x1141ee825f0b6e 0x843128287076a) (w 0xd4002846f0866 0x8c000801b0c9e 0x24008401b8006 0x2600d800511c6)) (q (w 0x385c36e879b14bd 0x20b4309812d05de 0x32fc31c8465040e 0x33140af80fb0102) (w 0xd446880050c96 0xc00d80010012 0x2b5c16b869a8023 0x2214192899b14c2)))))) (q (q (q (q (q (w 0x1854004803511a2 0x14096801b0016 0x2c02387dc8017 0x4401b801f0ffa) (w 0x2e00d80090002 0x234446b88850051 0x22740878009006a 0x16002801b0016)) (q (w 0x3a43be80190fe9 0x13d400a80270c1a 0xc00088c3000a 0x35ca004c0050ab2) (w 0xb432384c51766 0x79c3ff83a5024a 0xe2462880e900ae 0x14000854d11a6))) (q (q (w 0x2c4c00180091192 0x1fd2004c003000a 0x359c5a8813901d2 0xf6c12c8a31062e) (w 0x169c37689091256 0x1dd43b985690b52 0x3c3068c3f0efa 0x1c2e08001002a)) (q (w 0xc00281570c2a 0x71427e400b8012 0x400a889f013e 0x142e086250ca2) (w 0xc01288c8801f 0x35cc00787bc8023 0x186405a400f800a 0x24244bd80a316a2)))) (q (q (q (w 0x185437186e51256 0x3c00ac0050af2 0x236c0088063113e 0x1c004800b1192) (w 0x2e07d80098006 0xc007cdad0009 0x442ad80048023 0x2600480350016)) (q (w 0x22940028559115d 0x140c580030012 0x260018009114a 0x5c005c5590009) (w 0x46305800908de 0x240058dd51181 0xc008800502ae 0x232401a800e8017))) (q (q (w 0x3ec007c0030016 0x46001800b1192 0xff40be8a110039 0xe3416783a51362) (w 0x1f400680050b82 0x2c07d80130342 0x44002855b000a 0x13144408326801b)) (q (w 0x8cc16e8d730382 0x227c029809f002a 0x39d446d88c90ca2 0x11bc2e0800109ea) (w 0x14003800b0012 0x607d8003001a 0x14000855b001d 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h100 h108 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3979,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z941 27),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨(R u100 Z180 100),Z4092,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R Z2218 u108 108),Z3390⟩,⟨Z479,(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩,⟨Z702,(R Z1788 u36 36),Z2770,Z3868⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z995,Z2045,(R u121 Z3138 121)⟩,⟨⟨(R Z322 u5 5),Z4122,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u32 Z1197 32),Z2333,Z3456⟩,⟨(R u12 Z516 12),(R u32 Z1514 32),(R u52 Z2557 52),Z3716⟩,⟨(R (R Z749 u16 16) u31 31),(R (R u100 Z1867 100) u116 116),Z2804,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u57 Z2070 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z396,Z4141,Z396,Z396⟩,(R u57 (R u27 Z1239 27) 57),Z2354,Z3536⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2641 u116 116),Z3764⟩,⟨Z807,(R u101 Z1896 101),Z2859,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R Z2142 u58 58),Z3323⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1325 92),Z2409,Z3613⟩,⟨Z660,Z1729,(R u52 (R Z2668 u36 36) 52),Z3825⟩,⟨Z898,(R u101 Z1941 101),(R Z2911 u116 116),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,Z946,Z2011,(R u121 Z3039 121)⟩,⟨⟨Z247,Z4097,Z247,Z247⟩,(R u85 Z1166 85),Z2222,Z3420⟩,⟨Z495,(R u85 Z1487 85),(R (R Z2482 u108 108) u110 110),Z3689⟩,⟨Z711,(R u100 Z1799 100),Z2790,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4007,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u52 Z1008 52),(R u100 Z2049 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,Z1205,Z2340,Z3467⟩,⟨(R u27 (R u12 Z520 12) 27),Z1520,(R (R Z2589 u116 116) u122 122),Z3724⟩,⟨Z761,(R u37 Z1874 37),(R u63 Z2815 63),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),Z2086,Z3301⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,(R u57 (R u27 Z1251 27) 57),(R u63 Z2385 63),Z3551⟩,⟨Z621,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2645 u116 116),Z3789⟩,⟨(R (R Z829 u76 76) u96 96),Z1905,(R u52 Z2871 52),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R (R Z2167 u108 108) u122 122),Z3328⟩,⟨(R u12 Z462 12),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2417,Z3617⟩,⟨(R Z669 u69 69),(R u100 Z1750 100),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z920,(R u37 Z1960 37),(R u57 Z2927 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,Z2025,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,(R u85 Z1171 85),(R u101 Z2313 101),Z3437⟩,⟨Z505,Z1500,(R Z2486 u108 108),Z3701⟩,⟨(R Z720 u110 110),Z1809,Z2794,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1023 92),Z2053,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z359,Z4131,Z359,Z359⟩,Z1220,Z2344,Z3505⟩,⟨(R u27 Z531 27),Z1536,Z2594,Z3752⟩,⟨Z766,(R u37 Z1882 37),Z2829,Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u121 Z2102 121),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1282 u91 91),(R u63 Z2390 63),Z3569⟩,⟨Z645,(R u37 (R u1 Z1672 1) 37),(R u52 Z2651 52),Z3799⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1909 37),Z2887,Z3951⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4084,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1128,Z2188,Z3339⟩,⟨(R u12 Z470 12),(R u92 Z1435 92),(R Z2432 u127 127),Z3632⟩,⟨Z678,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z925,(R u37 Z1970 37),(R u121 Z2936 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u91 91),(R Z2034 u36 36),(R u57 Z3112 57)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1190 32),(R u101 Z2322 101),Z3447⟩,⟨(R Z511 u76 76),Z1507,(R u121 Z2516 121),Z3710⟩,⟨Z724,(R u100 Z1845 100),Z2798,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1038 u116 116),Z2057,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z379 u16 16),Z4136,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1230 u96 96),Z2348,Z3521⟩,⟨(R (R Z559 u76 76) u91 91),Z1546,Z2613,Z3759⟩,⟨Z774,(R u101 Z1891 101),Z2851,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),Z2135,Z3317⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2399 63),Z3575⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R u52 Z2658 52),Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R Z2906 u116 116),Z3955⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4088,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3353⟩,⟨(R u12 Z474 12),Z1447,(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨(R Z695 u16 16),Z1763,Z2764,Z3861⟩,⟨Z932,(R u101 Z1985 101),(R u121 Z2940 121),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u100 Z183 100),Z4093,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1157 85),(R Z2219 u108 108),Z3395⟩,⟨Z484,(R u85 Z1478 85),Z2469,Z3666⟩,⟨Z705,(R u100 Z1796 100),Z2771,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u52 Z996 52),Z2046,(R u121 Z3150 121)⟩,⟨⟨(R Z323 u5 5),Z4124,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1199 32),Z2335,Z3458⟩,⟨(R u12 Z517 12),(R u32 Z1515 32),(R Z2566 u58 58),Z3718⟩,⟨Z751,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2806,Z3899⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R u85 Z1061 85),(R u57 Z2074 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u57 Z1242 57),Z2355,Z3545⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2642 u116 116),Z3776⟩,⟨Z812,(R u101 Z1898 101),Z2863,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,(R u92 Z1326 92),Z2412,Z3614⟩,⟨(R Z665 u69 69),Z1732,(R u52 (R Z2672 u36 36) 52),Z3829⟩,⟨Z901,(R Z1957 u110 110),(R u57 Z2923 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),Z2019,Z3052⟩,⟨⟨Z262,Z4098,Z262,Z262⟩,(R u85 Z1167 85),(R u37 Z2278 37),Z3432⟩,⟨Z502,(R u85 Z1488 85),(R (R Z2483 u108 108) u110 110),Z3690⟩,⟨Z714,(R u100 Z1800 100),Z2791,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u100 Z2050 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,Z1214,Z2341,Z3495⟩,⟨(R u12 Z521 12),Z1525,(R (R Z2591 u116 116) u122 122),Z3742⟩,⟨Z762,(R u37 Z1875 37),(R u63 Z2823 63),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u121 Z2093 121),Z3302⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,(R u121 Z1268 121),Z2386,Z3563⟩,⟨Z622,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2646,Z3792⟩,⟨Z830,(R u37 Z1906 37),(R u52 Z2872 52),Z3947⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u85 Z1110 85),(R (R Z2168 u110 110) u122 122),Z3331⟩,⟨(R u12 Z463 12),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2421,Z3618⟩,⟨(R Z670 u69 69),(R u100 Z1751 100),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z922,(R u37 Z1961 37),(R u57 Z2928 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z2026,Z3105⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,Z1180,(R u101 Z2316 101),Z3439⟩,⟨(R Z506 u76 76),(R u32 Z1501 32),(R (R Z2487 u108 108) u110 110),Z3706⟩,⟨(R Z721 u110 110),Z1810,Z2795,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1026 92),(R u100 Z2054 100),Z3199⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,Z1221,Z2345,Z3510⟩,⟨(R u27 Z532 27),Z1543,(R u52 Z2600 52),Z3755⟩,⟨Z768,(R u37 (R Z1888 u5 5) 37),Z2838,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u63 Z2392 63),Z3570⟩,⟨Z647,(R u37 (R u1 Z1677 1) 37),(R u52 Z2652 52),Z3800⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z2893,Z3952⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4085,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1129,(R (R Z2191 u44 44) u59 59),Z3340⟩,⟨(R u12 Z471 12),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2434 u127 127),Z3635⟩,⟨Z681,Z1755,(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z2937 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z988 u91 91),(R u100 Z2042 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1191 32),(R Z2325 u110 110),Z3449⟩,⟨Z512,(R u32 Z1511 32),Z2537,Z3712⟩,⟨(R (R Z745 u16 16) u31 31),(R u100 Z1848 100),Z2800,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),Z2061,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z391,Z4137,Z391,Z391⟩,(R Z1233 u96 96),Z2349,Z3522⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1547 u96 96),(R Z2620 u59 59),Z3760⟩,⟨Z775,(R u101 Z1892 101),(R Z2853 u127 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R (R Z2138 u44 44) u58 58),Z3318⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),(R u63 Z2401 63),Z3578⟩,⟨Z654,(R u101 (R u65 Z1703 65) 101),(R u52 Z2660 52),Z3821⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R Z2907 u116 116),Z3956⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4089,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1141 21),(R Z2196 u59 59),Z3384⟩,⟨(R u12 Z475 12),(R u21 Z1452 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3651⟩,⟨(R Z697 u16 16),Z1765,Z2765,Z3863⟩,⟨Z933,(R u101 Z1986 101),(R u121 Z2941 121),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z944 27),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨(R u100 Z186 100),Z4095,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1158 85),(R Z2220 u108 108),Z3399⟩,⟨Z491,(R u85 Z1481 85),Z2471,Z3668⟩,⟨Z708,(R u100 Z1797 100),Z2776,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u52 Z999 52),Z2047,Z3158⟩,⟨⟨(R Z326 u5 5),Z4125,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1200 32),Z2336,Z3460⟩,⟨(R u27 (R u12 Z518 12) 27),(R u32 Z1516 32),Z2586,Z3719⟩,⟨Z752,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u63 Z2811 63),Z3900⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,(R u85 Z1062 85),(R u57 Z2076 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u57 Z1245 57),Z2382,Z3546⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2643 u116 116),Z3780⟩,⟨Z818,(R u101 Z1901 101),(R u52 Z2866 52),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3326⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,(R u92 Z1328 92),Z2413,Z3615⟩,⟨(R Z666 u69 69),(R Z1735 u36 36),Z2700,Z3830⟩,⟨Z903,Z1958,(R u57 Z2924 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),Z2020,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z284,Z4099,Z284,Z284⟩,(R u85 Z1168 85),(R u37 Z2285 37),Z3433⟩,⟨Z503,(R u85 Z1490 85),(R (R Z2484 u108 108) u110 110),Z3694⟩,⟨Z718,(R u100 Z1801 100),Z2792,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1017 92),Z2051,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z335,Z4129,Z335,Z335⟩,Z1215,Z2342,Z3500⟩,⟨(R u27 (R u12 Z522 12) 27),Z1532,(R Z2592 u122 122),Z3746⟩,⟨Z763,(R u37 Z1878 37),(R u63 Z2824 63),Z3907⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),(R u121 Z2096 121),Z3304⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,(R u121 Z1271 121),Z2387,Z3564⟩,⟨(R Z643 u5 5),Z1659,(R u52 Z2648 52),Z3794⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u52 Z2878 52),Z3948⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u85 Z1111 85),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3333⟩,⟨Z465,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2426,Z3619⟩,⟨Z671,(R u100 Z1752 100),(R u37 (R u21 Z2720 21) 37),Z3840⟩,⟨Z923,(R u37 Z1962 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z2027,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,Z1182,(R u101 Z2317 101),Z3445⟩,⟨(R Z508 u76 76),(R u32 Z1503 32),Z2488,Z3707⟩,⟨(R Z722 u110 110),Z1811,Z2796,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1029 92),(R u100 Z2055 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1227,Z2346,Z3517⟩,⟨Z551,Z1544,(R u52 Z2601 52),Z3756⟩,⟨Z771,(R u101 Z1889 101),Z2839,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u121 Z2109 121),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1310 u28 28) u58 58),(R u63 Z2394 63),Z3572⟩,⟨Z648,(R u37 (R u1 Z1678 1) 37),(R u52 Z2654 52),Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z2899,Z3953⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4086,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨(R u12 Z472 12),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2435,Z3637⟩,⟨(R Z693 u16 16),Z1757,(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨Z929,(R u37 Z1973 37),(R u121 Z2938 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u100 Z2043 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,(R u32 Z1193 32),Z2330,Z3452⟩,⟨(R u12 Z513 12),(R u32 Z1512 32),Z2541,Z3713⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2802,Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1052 21),Z2064,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z392,Z4138,Z392,Z392⟩,(R Z1234 u96 96),Z2352,Z3524⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z1550 u96 96),Z2636,Z3762⟩,⟨Z776,(R u101 Z1894 101),(R Z2856 u127 127),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨⟨(R u65 Z447 65),Z4157,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1316 92),(R u63 Z2402 63),Z3579⟩,⟨Z656,(R u101 (R u65 Z1704 65) 101),(R u52 Z2662 52),Z3823⟩,⟨Z883,(R u101 Z1937 101),(R Z2908 u116 116),Z3957⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4090,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1142 21),Z2215,Z3385⟩,⟨Z476,(R u21 Z1455 21),(R (R Z2459 u16 16) u64 64),Z3661⟩,⟨Z698,Z1782,Z2767,Z3864⟩,⟨Z934,(R u101 Z1987 101),(R u121 Z2942 121),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z945 27),Z2009,(R u121 Z3028 121)⟩,⟨⟨(R Z188 u76 76),Z4096,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1159 85),(R Z2221 u108 108),Z3417⟩,⟨Z492,(R u85 Z1482 85),Z2481,Z3670⟩,⟨Z709,(R u100 Z1798 100),Z2777,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u100 Z2048 100),Z3166⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R u32 Z1202 32),Z2339,Z3465⟩,⟨(R u12 Z519 12),Z1519,(R (R Z2588 u116 116) u122 122),Z3722⟩,⟨Z754,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z2814 63),Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u57 Z2080 57),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,(R u57 (R u27 Z1248 27) 57),Z2383,Z3550⟩,⟨Z618,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2644 u116 116),Z3787⟩,⟨(R (R Z824 u76 76) u96 96),(R u101 (R Z1904 u69 69) 101),Z2869,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3327⟩,⟨⟨(R u12 Z460 12),Z4165,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1339 u122 122),Z2415,Z3616⟩,⟨(R Z668 u69 69),(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨Z906,(R u37 Z1959 37),(R u57 Z2925 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,Z2021,(R u92 Z3085 92)⟩,⟨⟨Z287,Z4100,Z287,Z287⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3434⟩,⟨Z504,(R u85 Z1493 85),(R Z2485 u110 110),Z3697⟩,⟨(R Z719 u110 110),Z1808,Z2793,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1020 92),Z2052,(R Z3183 u58 58)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1218,Z2343,Z3501⟩,⟨(R u27 Z528 27),Z1533,(R (R Z2593 u116 116) u122 122),Z3747⟩,⟨Z764,(R u37 Z1879 37),(R u63 Z2826 63),Z3908⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1069 85),(R u121 Z2100 121),Z3307⟩,⟨⟨(R u1 Z408 1),Z4149,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R u63 Z2388 63),Z3566⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1666 1) 37),(R u52 Z2649 52),Z3795⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R Z2883 u64 64),Z3950⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4083,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1112 85),Z2170,Z3337⟩,⟨Z469,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2429 u127 127),Z3620⟩,⟨Z677,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z3841⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2935 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z2031,(R u57 Z3111 57)⟩,⟨⟨(R Z295 u69 69),Z4117,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1187 32),(R u101 Z2320 101),Z3446⟩,⟨(R Z509 u76 76),(R u32 Z1504 32),(R u57 Z2490 57),Z3708⟩,⟨(R Z723 u110 110),Z1817,Z2797,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4014,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1032 92),(R u100 Z2056 100),(R Z3206 u122 122)⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1229 u96 96),Z2347,Z3519⟩,⟨Z556,Z1545,(R u52 Z2604 52),Z3758⟩,⟨Z772,(R u101 Z1890 101),Z2842,Z3912⟩⟩,⟨⟨⟨Z113,Z4039,Z113,Z113⟩,(R u21 Z1078 21),Z2117,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1311 u28 28) u58 58),(R u63 Z2398 63),Z3574⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),(R u52 Z2656 52),Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),Z2905,Z3954⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4087,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1132 21),(R (R Z2194 u44 44) u59 59),Z3351⟩,⟨(R u12 Z473 12),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2437,Z3639⟩,⟨(R Z694 u16 16),Z1758,Z2753,Z3860⟩,⟨Z930,(R u37 Z1974 37),(R u121 Z2939 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R u100 Z2044 100),(R u121 Z3137 121)⟩,⟨⟨Z309,Z4121,Z309,Z309⟩,(R u32 Z1196 32),Z2332,Z3454⟩,⟨(R u27 (R u12 Z515 12) 27),(R u32 Z1513 32),(R u52 Z2553 52),Z3715⟩,⟨(R (R Z748 u16 16) u31 31),(R (R u100 Z1866 100) u108 108),Z2803,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z395,Z4139,Z395,Z395⟩,Z1235,Z2353,Z3525⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2639,Z3763⟩,⟨Z805,(R u101 Z1895 101),(R Z2858 u127 127),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1317 92),Z2404,Z3602⟩,⟨Z657,Z1712,(R u52 Z2665 52),Z3824⟩,⟨Z894,(R u101 Z1938 101),(R Z2910 u116 116),Z3958⟩⟩,⟨⟨⟨Z179,Z4091,Z179,Z179⟩,(R Z1154 u31 31),(R Z2217 u108 108),Z3388⟩,⟨Z478,(R u21 Z1456 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩,⟨Z700,Z1785,Z2768,Z3866⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z2943 121),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
