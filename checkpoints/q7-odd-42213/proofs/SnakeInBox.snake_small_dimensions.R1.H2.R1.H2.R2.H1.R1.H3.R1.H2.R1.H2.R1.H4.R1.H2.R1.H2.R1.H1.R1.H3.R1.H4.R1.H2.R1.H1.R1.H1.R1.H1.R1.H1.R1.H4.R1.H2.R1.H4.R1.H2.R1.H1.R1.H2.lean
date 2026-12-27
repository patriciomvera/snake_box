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
private def s2692193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033262176) (lf 57349) (lf 57349)) (lf 1925295) (lf 1761367) (lf 3440925)) (node (lf 11342520453) (lf 1387141674136125476) (lf 1008928926708973774) (lf 3490135)) (node (lf 2080563219) (lf 55531042086981) (lf 68727060930661) (lf 126453501706256)) (node (lf 123705863954577) (lf 1941709) (lf 17249018103) (lf 16912769148))) (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 1827035) (lf 3326251)) (node (lf 113810124972175) (lf 2031784) (lf 6913040483) (lf 3211625)) (node (lf 18790662164) (lf 12027736546106338197510) (lf 1957999) (lf 125354795368476)) (node (lf 55528894275589) (lf 13893165199) (lf 208915598770236) (lf 116560312827956))) (node (node (lf 13221798021) (lf 16040583343) (lf 15101173917) (lf 3375425)) (node (lf 5570207763) (lf 4094074925) (lf 61029808136231) (lf 3375481)) (node (lf 981886983952629915) (lf 114362498449544) (lf 62129856946225) (lf 125354929586206)) (node (lf 6912598055) (lf 15101206733) (lf 141304157634784) (lf 15301640259))) (node (node (lf 13355835527) (lf 97318390276241) (lf 53332690001951) (lf 3342667)) (node (lf 3557007381) (lf 1135011022429847708) (lf 8121098341) (lf 3408255)) (node (lf 1288046537603203086) (lf 1794255) (lf 679987) (lf 14362001443)) (node (lf 10920688686960707141640) (lf 14430150867) (lf 3358983) (lf 126458065109076)))) (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 1540278906820018198) (lf 3490079)) (node (lf 42333143965709) (lf 12148170917) (lf 23623114846) (lf 3293535)) (node (lf 253975) (lf 15369609413) (lf 68726792429613) (lf 136349106503696)) (node (lf 123156108116112) (lf 6376005711) (lf 8389615675) (lf 116559507521576))) (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14967070931) (lf 3309873)) (node (lf 1187857) (lf 8254890043) (lf 7315693637) (lf 3342701)) (node (lf 1269787) (lf 15503909063) (lf 7449927759) (lf 131951865233436)) (node (lf 125905692598437) (lf 1712209) (lf 16980484285) (lf 126455917625396))) (node (node (lf 1543577607) (lf 3288719377) (lf 16980287645) (lf 3522881)) (node (lf 12013707411) (lf 8389107757) (lf 1108016365720846534) (lf 3506553)) (node (lf 1279038238836817932) (lf 13960249480) (lf 141303419363537) (lf 136350046027806)) (node (lf 127004935774343) (lf 16175079633) (lf 3187075) (lf 876611))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 6376087583) (lf 3277139)) (node (lf 29139004465157) (lf 2621488) (lf 1621361844068073572) (lf 3539327)) (node (lf 122606218076311) (lf 1053962173398220994) (lf 2023635) (lf 15301640227)) (node (lf 11879653541) (lf 14430134419) (lf 3211535) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 131956697071716) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 999917328870719638) (lf 3227943)) (node (lf 918828892453707908) (lf 846776247694688404) (lf 17248821471) (lf 3440993)) (node (lf 712727) (lf 15369543813) (lf 132507057823949) (lf 10940022812)) (node (lf 417827) (lf 7449731143) (lf 16980598971) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 11142328842871013425166) (lf 15101288605) (lf 3506485)) (node (lf 114908697043081) (lf 12819325083) (lf 129757741858980) (lf 3309935)) (node (lf 10404369013426366930962) (lf 118211393151111) (lf 132507192058031) (lf 10940039198)) (node (lf 125906229502117) (lf 53331750395921) (lf 25636585566) (lf 136351522422836))) (node (node (lf 2617434119) (lf 7583703085) (lf 1135030266031145116) (lf 3293509)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 1108016365720617126) (lf 3375485)) (node (lf 88521223397525) (lf 745551) (lf 1153054011731837136) (lf 12080021539)) (node (lf 1384489) (lf 8855446076609906966672) (lf 3293443) (lf 16107724912))) (node (node (lf 1140924421) (lf 3959857203) (lf 105784551419033653416149022) (lf 3424597)) (node (lf 117108525670547) (lf 581699) (lf 909419) (lf 92368640737296)) (node (lf 7010483411371519295630) (lf 5436448781) (lf 1859763) (lf 1925155)) (node (lf 792726454291169416) (lf 186922681647172) (lf 3277077) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 9076798001593970114710) (lf 3195179)) (node (lf 9961593105864873598982) (lf 20804059158) (lf 15101206689) (lf 3391845)) (node (lf 118208171532423) (lf 8412670172895966150788) (lf 139104127590573) (lf 13087506460)) (node (lf 1466531) (lf 14966989007) (lf 208915598884972) (lf 136350717116456))) (node (node (lf 11074117765) (lf 16040468655) (lf 15101239501) (lf 3424567)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1892455) (lf 3391859)) (node (lf 120407194837147) (lf 14027382981) (lf 1080995317913796782) (lf 13087522846)) (node (lf 1368103) (lf 16174948559) (lf 141304224751841) (lf 14362001475))) (node (node (lf 9597689991) (lf 91882494582086001678942224) (lf 53332690034775) (lf 3195211)) (node (lf 1946329107) (lf 103915996946589) (lf 6913040425) (lf 3506557)) (node (lf 10537312397) (lf 1679555) (lf 1153054011597390000) (lf 1335363)) (node (lf 2751782921) (lf 5704933395) (lf 3416479) (lf 16913031292))) (node (node (lf 9731907719) (lf 12148170899) (lf 123710025162911) (lf 3359063)) (node (lf 117110136348821) (lf 1630403) (lf 1958123) (lf 116557896908816)) (node (lf 8191210140627843072142) (lf 15906513101) (lf 16712130775) (lf 16107462768)) (node (lf 1417379) (lf 186922681532436) (lf 3490073) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 15772418144) (lf 155655) (lf 155655)) (lf 1532067) (lf 52232641372183) (lf 3490077)) (node (lf 11342585993) (lf 1387141674136125460) (lf 1008928926708908190) (lf 3539287)) (node (lf 188435) (lf 55531042021381) (lf 68727060930637) (lf 9664552976)) (node (lf 123705863938193) (lf 1679501) (lf 17181909238) (lf 98967321215016))) (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 1794259) (lf 3457327)) (node (lf 113811198713999) (lf 1531963) (lf 15504023779) (lf 3228009)) (node (lf 153933104447496) (lf 14430101703) (lf 7584211047) (lf 126454307012636)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 17249050875) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 16980385949) (lf 3408193)) (node (lf 1812127763) (lf 4094074909) (lf 13208364209366475784230) (lf 3408249)) (node (lf 981886983818403986) (lf 114362498449544) (lf 7584210993) (lf 126454441230366)) (node (lf 6912532487) (lf 16174948557) (lf 141304157569248) (lf 15302418532))) (node (node (lf 11208417415) (lf 132503030833321) (lf 6510338127) (lf 3178833)) (node (lf 5704491029) (lf 12819316910) (lf 7584129065) (lf 3441023)) (node (lf 1288081172555055126) (lf 1925327) (lf 1666398938913718322) (lf 14362632278)) (node (lf 11342766245) (lf 14698586323) (lf 3383707) (lf 14227955796)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1540282755446259734) (lf 3522847)) (node (lf 86321394720901) (lf 12148170901) (lf 193520556818512) (lf 3318163)) (node (lf 5838725143) (lf 13758931077) (lf 110016382146554406048989228) (lf 138548129792016)) (node (lf 1335331) (lf 7449747535) (lf 1007707) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 16913358972) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 14967070875) (lf 3375413)) (node (lf 26939175854089) (lf 12819341499) (lf 7315693605) (lf 3211631)) (node (lf 17044376608787) (lf 14430036103) (lf 7449927727) (lf 136349911810076)) (node (lf 99517145063557) (lf 62128917192783) (lf 1153060609606910140) (lf 12080472116))) (node (node (lf 2617319431) (lf 7583703087) (lf 16980222109) (lf 3547567)) (node (lf 10403111059) (lf 8389107741) (lf 1108016365720846502) (lf 3539321)) (node (lf 1279055281468424212) (lf 630851) (lf 141303419363505) (lf 138549069316126)) (node (lf 127005338427527) (lf 15101206673) (lf 3227907) (lf 1925187))) (node (node (lf 1122313) (lf 1080961229026328744) (lf 6376054863) (lf 3342675)) (node (lf 46732801187861) (lf 21475328048) (lf 1621361844068073512) (lf 86871082516496)) (node (lf 105014032031887) (lf 1679437) (lf 2023603) (lf 15302156388)) (node (lf 97318121808009) (lf 14698569875) (lf 3244303) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 136354743648356) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1108007568553951382) (lf 3309863)) (node (lf 17043571204103) (lf 20804157478) (lf 141302345490641) (lf 3490145)) (node (lf 5838659603) (lf 125908377247941) (lf 132507057823917) (lf 92369446043676)) (node (lf 811043) (lf 7449862223) (lf 16846119099) (lf 11275165736))) (node (node (lf 11074084997) (lf 11879702695) (lf 16980336853) (lf 3522869)) (node (lf 97317584773257) (lf 12550824091) (lf 125909249589412) (lf 3342703)) (node (lf 10404369013426501148690) (lf 127007486173319) (lf 132507191861423) (lf 92369580261406)) (node (lf 125906229436549) (lf 62128917192721) (lf 25636487262) (lf 138550545711156))) (node (node (lf 4764917767) (lf 3288670225) (lf 1135030266031079580) (lf 3227975)) (node (lf 14161240211) (lf 103916399665309) (lf 9076870067985174806694) (lf 3391869)) (node (lf 10805813403) (lf 745539) (lf 1153054011731837104) (lf 12080930868)) (node (lf 22542605918217) (lf 1728595) (lf 3318163) (lf 16643981379))) (node (node (lf 2751537157) (lf 483379) (lf 123710025195735) (lf 3473749)) (node (lf 117110136283283) (lf 680003) (lf 876643) (lf 98965710602256)) (node (lf 8191075032088930599054) (lf 7315497029) (lf 1728691) (lf 1335403)) (node (lf 876591) (lf 186922681647124) (lf 3375385) (lf 14362173526)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1794139) (lf 3244331)) (node (lf 87420906365063) (lf 16711590057) (lf 17248821409) (lf 3408231)) (node (lf 86871553228934) (lf 1630279) (lf 8855504637150434525356) (lf 116558702215196)) (node (lf 1859747) (lf 16040730831) (lf 1711436586065690684) (lf 138549740404776))) (node (node (lf 13221601413) (lf 12819226791) (lf 16980386005) (lf 3506487)) (node (lf 7674638256168252833928) (lf 4094124085) (lf 7449927751) (lf 3506547)) (node (lf 102814874558611) (lf 13356277897) (lf 1080995317913600174) (lf 116558836432926)) (node (lf 3154452519) (lf 14027448465) (lf 141304224686305) (lf 14362894422))) (node (node (lf 10134560903) (lf 97318524493969) (lf 6510338139) (lf 3244363)) (node (lf 3556941843) (lf 139100905971885) (lf 8121098343) (lf 3539325)) (node (lf 12684861581) (lf 1794253) (lf 1007715) (lf 1597603)) (node (lf 26940786647049) (lf 6107619411) (lf 3449251) (lf 117661971955796))) (node (node (lf 11342520455) (lf 12550824083) (lf 123710025097375) (lf 3408215)) (node (lf 117110136283269) (lf 1728707) (lf 1925347) (lf 117657408552976)) (node (lf 8191210140077751713934) (lf 1679557) (lf 16577781975) (lf 16643981347)) (node (lf 1925293) (lf 14295916741) (lf 3522841) (lf 138552827412566))))) (node (node (node (node (node (lf 548871) (lf 131956428636256) (lf 548871) (lf 548871)) (lf 1925307) (lf 1540282755446358086) (lf 3522845)) (node (lf 756683911430455428) (lf 1387137825643986964) (lf 1843297) (lf 3391835)) (node (lf 5838659603) (lf 11953940561512599404548) (lf 68727060930605) (lf 15771762704)) (node (lf 88521290514576) (lf 15906480269) (lf 1024123) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 2056411) (lf 3178801)) (node (lf 783713206245908614) (lf 4094124083) (lf 8634112179769926238370) (lf 3309929)) (node (lf 18790662152) (lf 15503843527) (lf 7584211023) (lf 10469859356)) (node (lf 99517413531813) (lf 16040714383) (lf 17249050861) (lf 123157382692916))) (node (node (lf 1105927) (lf 1450033) (lf 16980287693) (lf 3440961)) (node (lf 10134659219) (lf 8389107765) (lf 127008828350631) (lf 3424633)) (node (lf 981886983952621714) (lf 13289160840) (lf 62129856716849) (lf 15771877406)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 141303889133792) (lf 15435874371))) (node (node (lf 13355901063) (lf 132503030833297) (lf 6510338079) (lf 3162451)) (node (lf 5704425477) (lf 21475328048) (lf 8120999977) (lf 3473791)) (node (lf 1288081172555022350) (lf 1794243) (lf 2056439) (lf 15033172003)) (node (lf 11879653543) (lf 14295916691) (lf 3178761) (lf 15772319828)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 12617996332616565440534) (lf 3309861)) (node (lf 95118293082253) (lf 12685058213) (lf 193520556818512) (lf 3375457)) (node (lf 188423) (lf 15369674949) (lf 110016824881924623630434348) (lf 86871887822876)) (node (lf 303139) (lf 5436465167) (lf 1007675) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 15101288661) (lf 3391797)) (node (lf 44533509398537) (lf 12685107355) (lf 13134568224772871192612) (lf 3244399)) (node (lf 32437673631771) (lf 15503777927) (lf 110620845065368920025317422) (lf 138548935098396)) (node (lf 125906229469349) (lf 53331750412305) (lf 210014909087838) (lf 15772057652))) (node (node (lf 4764803079) (lf 3288703017) (lf 1135030266031145164) (lf 3178821)) (node (lf 12013723795) (lf 33538661785629) (lf 1071983720075411622) (lf 3187075)) (node (lf 1279055281468424204) (lf 745549) (lf 141303419347153) (lf 11274616867)) (node (lf 783718705347707014) (lf 16174948497) (lf 3252619) (lf 1597547))) (node (node (lf 1140924423) (lf 1466419) (lf 6376054815) (lf 3375445)) (node (lf 83418980840616371454885892) (lf 1597507) (lf 1925227) (lf 9663963152)) (node (lf 105014031999119) (lf 5436448837) (lf 2056419) (lf 15435874339)) (node (lf 11342749833) (lf 1744981) (lf 3293455) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 138553766936676) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 1108003719927611542) (lf 3424553)) (node (lf 25840603766799) (lf 20804157462) (lf 141302345490593) (lf 3514795)) (node (lf 5838725143) (lf 125907840311429) (lf 139104396091597) (lf 98966515908636)) (node (lf 1351843) (lf 6375989263) (lf 1135045110511911098) (lf 15771959336))) (node (node (lf 13221568645) (lf 12819243183) (lf 14698586269) (lf 3359031)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 1062975421309026468) (lf 3482023)) (node (lf 87421711769747) (lf 127008023044231) (lf 131407143362735) (lf 98966650126366)) (node (lf 6641602578041397330052) (lf 12396716465226540220432) (lf 210014909087838) (lf 14227767363))) (node (node (lf 4765048839) (lf 7583703081) (lf 1135030265628426396) (lf 3342663)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 7584145509) (lf 3416479)) (node (lf 10537361549) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 548899)) (node (lf 26940786663433) (lf 5839167571) (lf 3326211) (lf 16644595832))) (node (node (lf 2751602697) (lf 417811) (lf 123710025195679) (lf 3490133)) (node (lf 99516339626117) (lf 811075) (lf 1007723) (lf 9664225296)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 1126035161941164210) (lf 1925283)) (node (lf 10994736881380318609442) (lf 1531270608053633044) (lf 3408153) (lf 15772336214)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 6376087635) (lf 3260715)) (node (lf 113809185431687) (lf 1474728) (lf 1153045214564843680) (lf 3457383)) (node (lf 117657878806662) (lf 56630687948871) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 1351717) (lf 14966972615) (lf 208915598884924) (lf 12080144436))) (node (node (lf 11074183301) (lf 11745419407) (lf 15101239453) (lf 3522871)) (node (lf 1204243) (lf 4094124061) (lf 7449927719) (lf 3539315)) (node (lf 102815008776339) (lf 14027382921) (lf 1076488969238724782) (lf 117658348077086)) (node (lf 2751782919) (lf 132506252353743) (lf 141303956250849) (lf 15033172035))) (node (node (lf 11208302727) (lf 132503030849705) (lf 53332690034719) (lf 3260747)) (node (lf 5704425491) (lf 139100905971869) (lf 7584145449) (lf 3359103)) (node (lf 6936696433977169445004) (lf 1925325) (lf 1007699) (lf 14227767331)) (node (lf 3288670245) (lf 5839151123) (lf 3514795) (lf 123159530176596))) (node (node (lf 92918464454789) (lf 837768498751226002) (lf 122610245099679) (lf 3424599)) (node (lf 810733704834072708) (lf 1859779) (lf 2056427) (lf 123154966773776)) (node (lf 88521357631633) (lf 15906480325) (lf 2039929) (lf 16644333688)) (node (lf 1433763) (lf 14295802005) (lf 3244315) (lf 125359358771296))))) (node (node (node (node (node (lf 548883) (lf 136354475212896) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 1540282755446358038) (lf 3359007)) (node (lf 1155085) (lf 1387141674136010772) (lf 193520556818512) (lf 3211615)) (node (lf 2080563207) (lf 14295867589) (lf 68726792429645) (lf 131951059927056)) (node (lf 123156108132496) (lf 1695823) (lf 8389615707) (lf 13087604776))) (node (node (node (lf 1409392645) (lf 16644923512) (lf 1409392645) (lf 1409392645)) (lf 3288719375) (lf 1794203) (lf 3211569)) (node (lf 927837190414786694) (lf 4094124059) (lf 1876069) (lf 3309933)) (node (lf 18790645768) (lf 13893165191) (lf 7584210991) (lf 15771861020)) (node (lf 95119098552453) (lf 8781650092566125265038) (lf 17249050813) (lf 125356405981236))) (node (node (lf 1006706695) (lf 3288719401) (lf 14295867549) (lf 3506497)) (node (lf 10403094675) (lf 4094009373) (lf 131407143297191) (lf 3449251)) (node (lf 1286173) (lf 13960265864) (lf 7583965233) (lf 131951999451166)) (node (lf 127005338443943) (lf 132506252353741) (lf 3162371) (lf 15436636262))) (node (node (lf 13356032135) (lf 132503030800529) (lf 6376087639) (lf 3227987)) (node (lf 5704687637) (lf 2621500) (lf 8121098281) (lf 3506559)) (node (lf 88521357615255) (lf 1925339) (lf 2023651) (lf 15033720928)) (node (lf 11342766217) (lf 14698602707) (lf 3227913) (lf 131955623329876)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 1108007568553951430) (lf 3211559)) (node (lf 112710479126669) (lf 12148056213) (lf 23623114832) (lf 3408225)) (node (lf 5838659591) (lf 14295801989) (lf 139104396091621) (lf 10469269532)) (node (lf 319523) (lf 6375989319) (lf 16980599003) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 138554572243056) (lf 9463472261) (lf 9463472261)) (lf 7449468943) (lf 16980386011) (lf 3424565)) (node (lf 10035389073414974177288) (lf 12819325107) (lf 129757741859012) (lf 3285391)) (node (lf 50029859676187) (lf 127008023109831) (lf 132507192058063) (lf 10603487262)) (node (lf 125905424130181) (lf 62128917192781) (lf 25636585582) (lf 131953475846196))) (node (node (lf 2617368583) (lf 3288702993) (lf 1008926177527169180) (lf 3227973)) (node (lf 14161207443) (lf 68723570810909) (lf 1108012517094375590) (lf 3219847)) (node (lf 1279055281468375052) (lf 647235) (lf 132507057660081) (lf 11275624488)) (node (lf 1035923583015338118) (lf 132506252353681) (lf 3260675) (lf 16107044931))) (node (node (lf 2751537159) (lf 434227) (lf 6375989279) (lf 3391829)) (node (lf 99516339626131) (lf 565315) (lf 893035) (lf 10939924496)) (node (lf 122608365592727) (lf 7315529805) (lf 1859795) (lf 15436374118)) (node (lf 11879653513) (lf 46734814781461) (lf 3522833) (lf 125358687682646)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 1108007568553853078) (lf 3162411)) (node (lf 9961593105863934074886) (lf 170427658059798) (lf 17248821457) (lf 3539297)) (node (lf 118208171532435) (lf 125908377182341) (lf 139104127590605) (lf 10469531676)) (node (lf 1368227) (lf 14027448519) (lf 2072701) (lf 131952670539816))) (node (node (lf 10000375941) (lf 11879702671) (lf 16980336797) (lf 3408183)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 129757741613220) (lf 3359091)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 1080995317913796814) (lf 10603749406)) (node (lf 8412490009117514285188) (lf 15101206735) (lf 141304224751857) (lf 14228676692))) (node (node (lf 79187223900077411688054791) (lf 7583703057) (lf 1826911) (lf 3162443)) (node (lf 1220629) (lf 139100906021021) (lf 8121016421) (lf 3441021)) (node (lf 12684861595) (lf 1695949) (lf 1153054011731607728) (lf 1597475)) (node (lf 3288670247) (lf 6107603027) (lf 3350935) (lf 16912449603))) (node (node (lf 9740061023700435124228) (lf 12550840499) (lf 123710025162959) (lf 3539285)) (node (lf 117108525670533) (lf 1614019) (lf 1941739) (lf 13087408144)) (node (lf 8191210140627843104910) (lf 1712333) (lf 16712130791) (lf 16107044899)) (node (lf 1433773) (lf 1531270608053633044) (lf 3424537) (lf 131955757547606)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 12765696389844703002650) (lf 3309867)) (node (lf 96217938927759) (lf 2031796) (lf 1859683) (lf 3539303)) (node (lf 153933104447496) (lf 56630687883271) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 55528894308389) (lf 16040714439) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 13221666949) (lf 16040452263) (lf 16980385997) (lf 3277117)) (node (lf 1543675923) (lf 8389107771) (lf 6912794663) (lf 3252619)) (node (lf 981871590655615122) (lf 13960265924) (lf 1974385) (lf 123155906297886)) (node (lf 6912548903) (lf 123709085573265) (lf 141304157634800) (lf 15033983072))) (node (node (lf 13355786375) (lf 132503030849681) (lf 6510338135) (lf 3293515)) (node (lf 1946329093) (lf 139100905906333) (lf 8121016361) (lf 3383707)) (node (lf 1302559) (lf 1695939) (lf 1007667) (lf 14228414548)) (node (lf 3288670217) (lf 102157552558725185994768402) (lf 3547567) (lf 125358553464916))) (node (node (lf 9731907717) (lf 1482805) (lf 122609976598687) (lf 3473751)) (node (lf 1237015) (lf 1613893) (lf 1941613) (lf 125353990062096)) (node (lf 123705863954589) (lf 13758931085) (lf 3080313) (lf 16912449571)) (node (lf 1532079) (lf 117112082825364) (lf 3293467) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ce2fb86c70d21 0x101a41ac5850b61 0x15741f8483787aa 0x15742d848398b32) (w 0x5e403283a69077 0x8d411c814508f6 0x1b5434c483d83fe 0x178c33c840a8d33)) (q (w 0x1184092883f8be6 0x9bc073828288c3 0x210e36f86789083 0x17cc422c6df0c69) (w 0x9bc0908295108f 0x20d2425c0e71093 0x1b54369484d88ca 0x1664428c68f109f))) (q (q (w 0x1bc039800890a7 0x29e12180a690ab 0x16ba42bc1110241 0x210c2f948598a46) (w 0x16c42af829490b7 0x1774371863b10bb 0x217e33e86810bb6 0xa52430c561080d)) (q (w 0x219608a886384de 0xfca433c27b05c5 0x1b7c36e486987aa 0x16c4436c6d110d7) (w 0x7b4148486f8b3a 0x4d4077815c90e3 0x11b442f840690e7 0x105a43ac3d5022a)))) (q (q (q (w 0xc8c208c4110ad2 0xc3c1ff441788ee 0xa0a43cc0fb10ef 0x8ec0e7487b81c2) (w 0x178c36e85b290fb 0x1fac28787de90ff 0x1b7c36048818fce 0x1802441c57f0dba)) (q (w 0x190a442c62f0d8e 0x1b3c32c48878daa 0x222e36f868c9113 0x223e246888d8dba) (w 0x1ade2f186b70ac5 0x18aa448c6c70c5d 0x1b543374893908a 0x12ba44bc68f112b))) (q (q (w 0x1b142bf48998a1e 0x222c33c489b8bb6 0x1a3244ec4051117 0xca4267487f90fe) (w 0x1a4e34a8692913f 0x221c31648a18c8e 0x229619484149147 0x19c2453c5850b59)) (q (w 0x18c414248a98d8e 0x104a455c6750bba 0x15742d648ad88f2 0x22c62ee86e6915f) (w 0x19bc2ec868f091d 0x22d644d86909167 0x81a45bc5850b5d 0x6540d281ad101e))))) (q (q (q (q (w 0x22ee19584109173 0x15fa45ec6df0c81 0x23062ec88bf8d86 0x226c32248c38cde) (w 0x1ff2463c2e9118b 0xf241a348c989ae 0x178c32082e89197 0x233e2d788cd8dba)) (q (w 0xa4c468c8450c81 0x230431648d385d2 0x235613782851183 0xa12115c22b0525) (w 0x157c2d748d784de 0x180e2ee860291b3 0x197a46dc8b50919 0x7d41aa861f0d16))) (q (q (w 0x237e079801c91bb 0xfe2470c32b0039 0x52430085db0ce2 0x7d42eb86208293) (w 0x18b436a86c28c03 0x238e41d84048c43 0x20d2472c45f0919 0x16ca473c48b111a)) (q (w 0x111c1b448e98a46 0xdd41a348eb886a 0x1b5431648ed868a 0x1df43ea801c91df) (w 0x9bc45583f48fab 0x23c619584149157 0x16ca45ec8bd0db9 0x22cc1fc48f3919a)))) (q (q (q (w 0x23d634a86749167 0x1b12470c2f911c1 0x23e632288f78d8e 0x15fc1fa88950d85) (w 0x16c247ec3d511f7 0x143c2a848ff8b16 0x240e2af85b09203 0x14f2482c61f03e9)) (q (w 0xdf42a84907873e 0x242e41d84069213 0x1ce639887390039 0x1b5a486c8d105cd) (w 0x167414188919122 0x243e2c280e1059e 0x1b1c36b491184de 0x237e07d88de9227))) (q (q (w 0x18b42ec864305cd 0x9bc48bc283122b 0x38448dc2c31233 0xa4248fc7a3123b) (w 0xddc17083490066 0xda400e8307088a 0x24862b983e307ca 0x9e4491c4250ae9)) (q (w 0xc3c183801d06d2 0x7fc46f892107fe 0x247c14d81cd03ee 0x15dc3fa8197028e) (w 0x247e12a88d291bf 0x1fba490c5b70fee 0x6740cf84ff0962 0x18b436982810b42)))))) (q (q (q (q (q (w 0xb1417386430bb2 0x249613789210ff6 0xbaa493c5850b39 0x1ac1a44929848a) (w 0x1614437492b8752 0x24b632082e690df 0x1b4a497c90d0525 0x24ce1738931910e)) (q (w 0x5c41ce842b0901 0x168c2ba493582f2 0x10342ef86828b47 0xc3425949378c7a) (w 0x24ee2c985749273 0x19e449ec45f0809 0x222435546798bc6 0x238a49fc52d06aa))) (q (q (w 0x176c2ee86e30d02 0x117c14986390c76 0x2506363867c91c7 0x16c420289438dc6) (w 0x117c471855f0ac2 0x1b8c363863891c7 0x25162d882930c73 0x186c4a3c6bf0b95)) (q (w 0x86c28e49498012 0x81a4a5c4af0966 0x1b1c30a42db85b6 0xb5616a82da929b) (w 0xd5400489470cb5 0x214e429848685b7 0x196a428c8510b39 0x19e433649478d7e)))) (q (q (q (w 0x254628b84ae929f 0x15d24a9c5170961 0xa4a4aac27b0b22 0xb7c103495784de) (w 0xac417142d785ae 0x1752158c17902e6 0x9e406a45d58bae 0x25662b082928baf)) (q (w 0xbfc257495b87e2 0x257e34a868092bb 0xc6c47149618c76 0x20d24b2c1b912c7) (w 0x19f633e85db0dc6 0x16624b3c3d5080a 0x163c2ba49698b0a 0x10a6240842912d7))) (q (q (w 0xb9a4b6c5770b05 0x12224b7c4891142 0x24cc2ce489d913a 0x9bc16289169267) (w 0x255a4b9c0e712e3 0x12224bac5e30c6a 0x85c2a8485190a2 0x95417449778aae)) (q (w 0x15444bb851e92f3 0x8cc0f281cc92ef 0x25f6498859a92f7 0xa5a4bfc2c505d6) (w 0x14142cd496192c2 0x118608584609303 0x17ea4c1c5410b35 0x138c3f345fb8bbe))))) (q (q (q (q (w 0x261e0718714930b 0xfe4454c8a90dad 0x12cc27f82ff0b32 0x15741f949898962) (w 0x177436b86750b3a 0x18be31786310bb6 0x19d62e685cb0011 0x15842ed867107e5)) (q (w 0x18bc2ce82830dae 0x140425787ee8c5f 0x253c1f9498b89fe 0x15841f9494f87aa) (w 0x2636316866f050a 0x263e1f884a90b31 0x1e2a4c5c98b0fed 0xa5a4c8c8e312f2))) (q (q (w 0x1d409249938abe 0x117c232873c932b 0x18d4338895a932f 0x1b4436b85e30bb6) (w 0x266e1f3893a9333 0xea44cec4ff0aa9 0x1b5c4cfc48f0b32 0x19c42ec85db0d1e)) (q (w 0x1b444cf46718cde 0xdcc2cc499f8d1a 0x268612282e886e7 0xfe24cfc641133e) (w 0x177c31e49a381ae 0x26960e382068c7b 0x18ca46bc0e711ad 0x25240fa45df8bbe)))) (q (q (q (w 0x252627f85988c67 0x7d24d3c9730f05 0x196c1aa49a98c36 0xb6416982069357) (w 0x26b649885a085b3 0x1b4c1f8855d0b39 0x25524d7c5d90cde 0x39c142495587d2)) (q (w 0x26ce084884a9363 0xa4a4c3c0e7130d 0x178c31a86dd1206 0x26de246868d136b) (w 0xba24dcc26d11a5 0x146425849bb8c8a 0x26fe0848298937b 0x39c4ab8847024d))) (q (q (w 0x270e42381249383 0x22542fa49c58532 0x17242e38008938f 0x27264d9874a8b8f) (w 0x272e2ec866f07e5 0xa624e6c4e31029 0x177634085dd0c76 0xc6c4e7c1110812)) (q (w 0xca43fd83d50372 0x215c42d840893a3 0x16b24e9c3d50222 0x24f2340c6811162) (w 0x258420448b187aa 0x258622f8966927b 0x259e1f989c70241 0x26c24b0c31b12c1))))))) (q (q (q (q (q (q (w 0x267a4eac18d0322 0x12142e18293108a 0x25cc14d87a2933f 0x275e19489d112c2) (w 0x17643fb864312f1 0x15841f9866f0ce2 0x40c42a46718abe 0x267a4ecc121024e)) (q (w 0x1e2c11986710b0a 0x6e40cb89d7039a 0x25b44b084c700ce 0xb9a338c32913a2) (w 0xa6c0e6499f8596 0x1b4c49349d7832e 0x190c4eec5d913b7 0xfc24f0c2e713bf))) (q (q (w 0x262c1eb89e385fe 0x13fc1b7855506aa 0x262e1d487f30f72 0xe544c589930b31) (w 0x1a4402b8489091e 0x178c2ed85e10c6a 0x43409285f30bee 0x172c32f88550012)) (q (w 0x186c30f85cd0ba6 0x276c16482bf03ea 0x1d843dc866f0da6 0x43409240578fe6) (w 0x172c42a8009072b 0xafc0fa861b0b9a 0x17d432182e70592 0x71c3c580570bb2)))) (q (q (q (w 0x3944eb82230466 0x25cc3d1867101ba 0x25843dc87610fe6 0x131c03381b90636) (w 0x15e4e88329098a 0x8c2e485e500ed 0x17640fa898d0c2e 0xaec16082570496)) (q (w 0x24bc4698637021a 0x249414989c11096 0x1d843f987f704de 0x13140dc831b129e) (w 0x17da119c0e70b6e 0x174e32284c78d8e 0x6e418d88e30f45 0x17de22f889c8bc3))) (q (q (w 0x1a3c1748545091d 0x16bc33785d90c86 0x6e4149855f07e6 0x16dc19489650fee) (w 0x1b7431a80e300ae 0x186e31a81b912b2 0x1da30fc19d03c1 0x17342f285cb13b2)) (q (w 0xd5432b865b0b92 0x118c22d83af0766 0x12242478049004a 0x1a34090812707f2) (w 0x186c2f185f30cda 0x1fcc3b087b901c6 0x16dc19489650fee 0x1d430f45c980ae))))) (q (q (q (q (w 0x5f40a886fb0522 0x3fc39e817902f6 0x18d430a8299137e 0x9b42f185db0852) (w 0x8ec3208645064a 0x264412a8921047a 0xb7414d878b039a 0x25943fb85c90e3a)) (q (w 0xc6c2db82330bc2 0x6e40cb84850aee 0xca402b84c500ce 0x5460cb897a80af) (w 0x160a119c8870cdd 0x1f6a02bc57700ae 0x6e418d88e30652 0x1ac092405780ae))) (q (q (w 0x172646f871c8853 0x203a2e5c3a90691 0x138c41145cd89c6 0x178647187f48bb7) (w 0x172230ac5450919 0xc942f088eb12c6 0x6e418d82f90652 0x15e02b84c500ce)) (q (w 0x13162048561052d 0x10222e4c3170965 0x174c09245e18ac2 0x117c244461b85d6) (w 0x178c31a82968cb7 0x18d622b84128bc7 0xa0c337c55f0b39 0x176431686d30ce3)))) (q (q (q (w 0x18b6122899c8bb3 0x117c205888b0919 0x1b4e22f878a8d8f 0x196a36ec2cb13c1) (w 0x18c433848558d1a 0x228424746718db2 0x1d1a445c2e9110f 0x26143ef489d89c6)) (q (w 0x237e06381729143 0x1662471c9150501 0xf8420948eb8a02 0xad41598574922b) (w 0xd544448686856b 0x222612982ea8d0f 0xa62490c8930505 0x482468c2e911a2))) (q (q (w 0xdf42584925908e 0x38c4e9494f8966 0x258e1f083fe92c3 0x18ba4b2c46d0b61) (w 0x22a42ce462f859e 0x26fa4bdc8691153 0xfca4c2c1091386 0x16b2454c5851152)) (q (w 0x4bc46e498b8a46 0x128c267412f825a 0x11dc207498d8aee 0xf9c239840e9323) (w 0x26761f484149327 0x23724e0c39f0a75 0x20d24e1c5290a56 0x1ad434e49d188da)))))) (q (q (q (q (q (w 0x24c04a86328d3b 0x58c0b2812d0256 0x256280859a8127 0x4b62ce89130d89) (w 0xada362c8430d81 0x143c2d542b7826e 0x1f9c29187e09227 0x276602f84ce93af)) (q (w 0x224edc3c90aad 0x15ec26745d58baa 0x20424f3c4a313cb 0x2e24f4c4e709ca) (w 0x7fc17049eb8136 0x27be196834693db 0x27c6373895f0819 0x27ce12a82530e0d))) (q (q (w 0x101a324c64b0c91 0x250e23689651286 0x22a24fac0a1074d 0x12ba454c0e307aa) (w 0x20724fbc5110612 0x128c26449f989ba 0x182e325860a93f7 0x27f640f82cb0e45)) (q (w 0xc141aa89470c9d 0x233646689d08c9f 0xe601c8219036d 0xe2053c3a5014d) (w 0x66413e4039832a 0x9f627e85948433 0x14da29ec4f90a79 0xbe419b453789f2)))) (q (q (q (w 0x14e627c8538866f 0xc62252c2fd0949 0x65c0e6431985ee 0x73e0cb81ce839b) (w 0x146a29dc4f90a75 0x13dc28e451b89ee 0x147e27b851e8a3b 0x6d20dbc195036d)) (q (w 0x65c43e41b5832a 0x21f627c89068b2b 0x2702483c5790b05 0x13bc286494789f2) (w 0x142e277850a8a1b 0xf7a0e2c18f0389 0xbbc18243df85e6 0xc861788320860b))) (q (q (w 0x68a296c4f10a59 0x3ac31741a3831a 0x270627889c28c5f 0x2211bc2371079) (w 0x173c00445d18ba2 0x173e30b81f48013 0x7d230bc61903e9 0x188c11841f58c3a)) (q (w 0x186632b83548463 0xd5230ec65906a9 0x197c1aa46238cba 0xd5633083548caf) (w 0xf7a32cc66707bd 0x19ac1ef465d8cd2 0xf7e33283de8cbf 0x158a20fc685083d))))) (q (q (q (q (w 0x1af42b146618d72 0x158e35d85628ccb 0x107a303c6df0c0d 0x1b54330441f8daa) (w 0x8c635a82308cc3 0x18222fcc6950bf1 0x192c30246098d2a 0x17be32585ee8c0b)) (q (w 0x18622e7c6cd0b9d 0x1b341ef46198d9a 0x185e367861687bf 0x179a30ec6cf0c39) (w 0x1afc30845e78d7e 0x192e35f86528c23 0x1962329c6bf0d45 0x1abc00446598d7e))) (q (q (w 0x7d635781f48013 0x17b2311c6af0c45 0x1a2c2ff45ed8d16 0x194634586508bff) (w 0x1742333c68b0d11 0x1a2c32b45d18d16 0xd7e1af801c8caf 0x7217dc2fb0039)) (q (w 0x1d5c00e42f785ee 0x19ae3e6801c8cd3 0x72176c2ed0039 0xbf400e42f985f2) (w 0xd661ac801c85fb 0x721b2c3650039 0x1f0c00e46858f0e 0x1a2e3db801c8d13)))) (q (q (q (w 0x7234ac7d90039 0x1eec00e46a38fa2 0x1ad63e3801c8d5f 0x7235cc7bf0039) (w 0x1bdc00e46bb8f3e 0x7638c801c8d7b 0xda200dc01b06d1 0x441b446bf8eb6)) (q (w 0x5e00b83688023 0x12921b4c7750d7d 0x62c33444a58336 0x19a63b9866a8317) (w 0xbf2176c75905d9 0x1d3c34242fd8336 0x1a163b586888cd7 0x1a52344c75f0d15))) (q (q (w 0x1de4351468b8f02 0x1a8e3b186ae8d2b 0x1ae2357c76f0d69 0x1d4c35d46b58ece) (w 0x1aee37786bc8d73 0x8da00ec7110039 0xb1439642378026 0xc341a446bd8586)) (q (w 0x6c3ea46bf8792 0x1b364138011002e 0x1b3e1e483110691 0xa5236ac5d90c85) (w 0xa0a36fc6e90c7a 0x23e417346218c42 0x148c3d446ef8afe 0x13843d346f78f5e)))))))) (q (q (q (q (q (q (q (w 0x138441747118f5e 0x13843f34719902a 0x138440d47578fbe 0xb2c38a475b89ae) (w 0x217c41b4773858a 0x1e7e29085ae8f0f 0xb6e1ec83d705b5 0xfe23dbc0e31165)) (q (w 0x1efe09387bb938e 0x40c33a47c381c6 0x1f3622d88fe8f8f 0x1f461d583af06a9) (w 0x12223ecc0ef0d11 0x954175445d88ba 0x22ce08b80d4907b 0x4d413c88f987d2))) (q (q (w 0x4342ea48ff81de 0x49c09280e501ba 0x40c06e81209387 0x1cc03785d493ff) (w 0x123a4e1c9ff1386 0x28064e189ff8fa2 0x1f34501c88d0911 0x9d414a4a0588b6)) (q (w 0xfd2504c103140f 0x138c4094a0b81ae 0x116c2444a0d89ce 0x3740808120941f) (w 0x146e1c0851a8203 0x2254435883b07e5 0x20ee244868f0d1a 0x18fa508c5610529)))) (q (q (q (w 0x17c2168c2d103ea 0x11942d940098012 0x3cc07d82ec8c7f 0x285619383409427) (w 0x285e23f847d0d99 0x3642e84a198826 0x286e2af829281b3 0x2876045807f0175)) (q (w 0x123a4f5c07913d5 0x41c09243af875e 0x4343e3410780de 0x287e19487228f8f) (w 0x22ea510c1090529 0x182c0b148bb8232 0x21ac42e4a238dd2 0x1a5c346863d10bb))) (q (q (w 0x252513c48b144b 0x13d42cc4a298b0a 0x23c608c88f09457 0x1042516c2730cc1) (w 0x16242ce4a2f88fe 0x28744f587d48b13 0x28ce42789689463 0x1f5251ac50112d1)) (q (w 0x16ba51bc1170232 0xbbc1f84a398452 0x286c51c4a3b85e6 0x18643314a1b844a) (w 0xca420743b5876a 0x82c28646198af6 0x198e11282988a1b 0x1682515c4ef1455))))) (q (q (q (q (w 0xafc2c44a3d8412 0x2600480ec8b13 0x28fe03980e5024d 0xfcc1fc830105b5) (w 0x17ec3654a419476 0x279619489e49487 0x13bc28686010d51 0x1aa62c685b08a1b)) (q (w 0x1322522c22702c9 0xe2c2d64a478652 0x12321c5c463091a 0x10417b438d871a) (w 0x292e15f82e69493 0x1a121cac06f0729 0x2936008801b002e 0x229251ec20b1479))) (q (q (w 0x17e40904a4f87c2 0x29260ca8a4894a3 0x294e07f84570821 0x16ba52ac4630b61) (w 0xdec2294a578b1a 0x4643424a5987fe 0x297600d82f894b7 0x297e1b6836f1071)) (q (w 0x298632b86a70a15 0x1a12359c6b30a59 0x4043194a638022 0x17ec5258a3f020e) (w 0x40612682470c92 0x162452f838911b9 0x1b6c247848908ba 0x91c08086770d2e)))) (q (q (q (w 0x13fc2ac4101849a 0x11760e882a0820f 0x1a5c319c64905d1 0xdbc46e4a5f8912) (w 0xb241c58599091e 0x2412532ca0f0b0a 0x1a8a533c247049a 0x1fd400d8011002e)) (q (w 0x28c60be8a3094d3 0x24c62c489311495 0xb9a535ca030b61 0x1ba42d84a6d8c92) (w 0x29c61eb83f094df 0x29ce263864505cd 0x25a2e9c5d3024d 0x174453345e98bd2))) (q (q (w 0x2176422885c94eb 0x29e61748a778c82 0x16d42f686b10a59 0x6fc0dd855f012e) (w 0x5944df8295009e 0x17cc303884510d6 0x1efa027c109024a 0xf8430c409781ca)) (q (w 0x29ee19483468bdb 0x29f61dc83c30d99 0x29fe4df86391099 0x297a540c4210905) (w 0x16aa080c4650202 0x16dc4834a5f8b22 0xba40ea89be9507 0x263a542c6490c7a)))))) (q (q (q (q (q (w 0x15844c7c895109e 0x76417488d30c86 0x20d2543c58503be 0x211c5044a039406) (w 0xd5433a89c31513 0x282453a49c39356 0x192431e8a4b05d2 0x1d2a53ac8350dd2)) (q (w 0x40440a4a8b88ca 0x1f043b4880d0b6e 0x2a362e982e88203 0x1c9a547c58510a1) (w 0x5c5244a9185ba 0x2a560eb82e89527 0xb9a499c2cb1265 0x116c32b497d92fa))) (q (q (w 0x18e45044a9788c6 0x211e42382989533 0x2a6e231845b1355 0x1f1c33a8a890249) (w 0x163413989449513 0xc045448a9b1352 0x2a264e2810d0606 0x2a7618183011385)) (q (w 0x166407285071385 0x2a742c287bf1332 0x1efe50289c5021a 0x13424ccc36b1385) (w 0x29d24e1c52f064a 0x59253ac83b01ca 0x131c3038691071a 0xe3608481250be6)))) (q (q (q (w 0x26ea303c0e31075 0x49402784c704a6 0x298a027c109071a 0x16ca1c6c80f002e) (w 0x17e408f46918dd2 0xec42474a638c76 0x2a86419848c953f 0x3ec00e4aa3824e)) (q (w 0x4643864aa581f2 0x214a553c0f9154a 0xcac52e48538b0a 0x18b42cc4a5d8646) (w 0x1b84324884f05d2 0x120c2d883a30dd2 0x10d452e840f08ae 0x21e407c83ff06f6))) (q (q (w 0x1c34398874507c2 0x120c207462d8b0a 0x1ce41ab835b07d2 0xcfc03c807f0632) (w 0x13643a1832914f6 0x16dc1e6874b0c5a 0x22743a08579090a 0x1b743a5462d8e82)) (q (w 0x1bac316889d0b6e 0xe40ae462d8e82 0x192454a40398522 0x119453f88350dd2) (w 0x40608087de8e1b 0x2a5600d801705ed 0x208c00d80170d29 0xc1c21a8a949553))))) (q (q (q (q (w 0x1cb441580f907fe 0x2a561f088790f02 0x13c54286970911 0x95453c4a8588ca) (w 0x4242328a851557 0x18b622e862d150b 0x1904556c8450529 0x2ac607982f8955f)) (q (w 0x21e2559c46510b9 0xc2c1a44ab587c2 0x206a55cc3c5156f 0x2af61948abb89b2) (w 0x2afe191847f081d 0x1054215830714b9 0x45c06a83ff122a 0x2ad41f0827901e6))) (q (q (w 0x2b0e03c83469583 0xeec1a34ac58656 0x112c0088323158f 0xc641a24ac980fe) (w 0x1a5c2474acb91da 0xc1c1b482f6959b 0x11f408b8aa707fe 0x2ad40af840f082a)) (q (w 0x2a92553c3e1157e 0x10d41b44aa581e6 0x2b02567c01d05f2 0x2b4600c88ff0e4e) (w 0x2a941ff8307159d 0xf8455f8ab5154e 0x1a2a553c57915a2 0x95416586950b6e)))) (q (q (q (w 0x217432082e905ce 0x105422b80ff022e 0x1a2a568c579081e 0xd742294ad38dba) (w 0x35456089150856 0x6413c80f3022e 0x51c55a848515a6 0x15e41f088f1154e)) (q (w 0x6644b5836895ab 0x168a4b5c2fd05f2 0x6413c8ac109f6 0x2b4456a844512d6) (w 0x2ad455f88f1154e 0x1dba553c57907c2 0xbdc26c8197099e 0x1aec17e83cd067e))) (q (q (w 0x1c140084ac18d0a 0x2b561a388ed079a 0x1ac092885d0be5 0x115c23e80ff15aa) (w 0x2b5655f840f082a 0x2b5e1e6807f068d 0x133c264823f0399 0x2b6e26c870095b3)) (q (w 0x15bc56b86ff15b2 0x2b060e88ac115aa 0x1a1456ac4d90d5d 0x97c16c815c95af) (w 0x2b760be8a1d0272 0x3c3f2871b0022 0x136440c4adf879a 0x26ee26389ba95c3))))))) (q (q (q (q (q (q (w 0x2a1c4e2812503ae 0x2b8c56e872c95c7 0x4423e841301fe 0xfc185800f15c2) (w 0xf3403f83490076 0x1c8456e838c95cb 0xec56f8ae5101e 0x1fc1a4830b007e)) (q (w 0x1bfa56ec00f079a 0x2b7656e8adb95b6 0x2b7e0088ae10719 0xf3403f83490616) (w 0x2b5c56e83e715b6 0xc2e56083290646 0x105439084d9143d 0xc2c1f4811711fe))) (q (q (w 0x1a52185c4850b86 0x289a56bc68509c6 0x103c20a845701fe 0xa445488010944f) (w 0xfc513857307ce 0xd141d483bb0082 0x289e03f834711da 0x1bfe38384e30dfd)) (q (w 0x1fc55c4a27944e 0x2ae627187289523 0x2ae421b85db1591 0x1c8421b838c8bb7) (w 0xc8c37f8a910bb6 0x1c822edcad7144e 0x16dc2ed88ff1572 0xc2e55385790616)))) (q (q (q (w 0x1be400b807911d9 0xf341a345db8fca 0x1c0c53a4a2780f2 0x289c376870b0dea) (w 0x1bfa381c0450b6e 0x176c3818acb00f2 0x10441f3845708fe 0x2c195811911e2)) (q (w 0xfa456845db8af2 0x15e4560800d0e07 0x1b743f54a758bb6 0xf0c382801a9573) (w 0x1ac17f8349079a 0x17ec44a812707f2 0x11f424486970d1e 0xfa408b841308ae))) (q (q (w 0x104c1f38ade8e0b 0x48424480ff08ae 0x19dc44a85fb0d1e 0x2a441a482ff07f2) (w 0x1c2a560c3cd00fe 0x1c145698ac10dba 0xca41918ab901c6 0x176c2bc85b714ea)) (q (w 0x1c0e3818ad68e0b 0x228253ac89707f1 0xd141d482ff0f6e 0x1c0e381807f068e) (w 0xf1400d85cd1551 0xfe403582ff0692 0x1a3c2fd8895024e 0x228407184890d2e))))) (q (q (q (q (w 0x45c209845708fa 0x2af22e6cad707d2 0x26e42ba47b789c6 0x9541f3858f037e) (w 0x20441c6880b094a 0xc8c19487b7101e 0xc8c2e6800d1522 0x1c142e186ff0e06)) (q (w 0x18b455385db0616 0xc2e22e8579090a 0x17361a388ed07a1 0xd1c21083b90905) (w 0x10d400d45db881e 0x1d02316c7231032 0x18b40df84d914fe 0xca41918acf152a))) (q (q (w 0x2141ff83070bb6 0x15e40e88485154a 0x18b655a83e10152 0xcac20a805b0bb5) (w 0x15e4242862d0dff 0x12942ba462d87c2 0x114c1948367084a 0x3cc1ff83070bb6)) (q (w 0x12140428ad304f2 0x51c55a83e10af2 0x12142db862d0dfe 0xf84054857903a2) (w 0x18b61cc83468bb7 0x12922e6c40f0b9a 0x9e42d186ff89f6 0x1734194832312d6)))) (q (q (q (w 0xf842228ab5010a 0x105402d85cc8b47 0x176c2e185a30656 0x15e40e8848507c2) (w 0x21456545a38152 0xd1c01a833e8b9b 0xf9c24183b9006b 0x3408d84150822)) (q (w 0x119402745db8b9a 0x4043a0404f8e86 0x1d426c804e8203 0xc6419f404f8652) (w 0x120c1ab83b90e07 0x16c20a841107ce 0x13c2ed800b1596 0x744242853f0202))) (q (q (w 0x1d02027c0a90af2 0x168c0278a85113a 0x29e2027c30b08ba 0x103c20a845701fe) (w 0x168e26c87e08203 0x15bc1f38ad915bd 0x340e882530202 0x173401a83b90786)) (q (w 0x1f7a080c0a903a2 0x6fc40f45a38b46 0x190443589b5106a 0x133c2edc25305d2) (w 0x10442b7805d08ae 0x2c08c88f11596 0x2a741f841018202 0x13643e288170eda)))))) (q (q (q (q (q (w 0x1f044cc838c8e0b 0xf9c382880d0ed2 0x3fc20983d307d2 0x131c0928395147e) (w 0xba43218645112a 0x168c22b846308b6 0xc8c03a82530bb6 0x15e42db81010652)) (q (w 0x494529848c8203 0x191432384c70d26 0x173401a83a905d2 0x138c55d438d83a2) (w 0x15bc02e84cf0b9b 0xe3400588f11596 0xe3612980750152 0x191c26386931401))) (q (q (w 0x1f7c1748a050c8a 0x20343b487c11022 0x20421c6c253071a 0x20343b487c11402) (w 0x191c26386930b9a 0x168c1748a050c8a 0x404129838d0652 0x15e4185804f154e)) (q (w 0x1194479404f88ba 0xc2e0df88d08203 0xffa1c6c8450531 0xae42d045a381e6) (w 0x176e07189ca8b9b 0x160a382c05b0681 0x13e22e8579009e 0xbea13ec42504f9)))) (q (q (q (w 0x22342d647b787d2 0x1614291888d8912 0x228627187f6913b 0x29a426c83250fe1) (w 0xd241a38307086a 0x1ac03a86fb079a 0x26662c289330e3a 0x22324dcc4d90fe1)) (q (w 0x28429683a708ae 0x29a41c383250a5e 0xf343558447086a 0x91c12686fb0c2e) (w 0x1c743f9876104a6 0x24c429f85851266 0x1aae3f784d90fe2 0x12ac46e81bb03c1))) (q (q (w 0x249c2cc82c90a0e 0x213c4a687cd14aa 0x1904321864510d6 0x266449886ab05d2) (w 0x16143f987b90ec2 0x13c386873d0fde 0x2a2404b85d083c3 0x91c12681d714ce)) (q (w 0x29940dd87be812f 0x213c3498a55124e 0x1904321864710d6 0x40c086809705d2) (w 0x16145718a871262 0x1f6c0f088a0812f 0x1fcc3dc8761012e 0x25e02787ef0ff6))))) (q (q (q (q (w 0x1fbc2c185771371 0x13c22e80970b6e 0x78602787ef1142 0x14ea255c1090e79) (w 0x92417446ab8736 0x1efe51d87b48e1b 0x142c18286510d4d 0x83e1f9820f0056)) (q (w 0x225428383011071 0x704149450b909e 0x1f1c0e182968ca3 0x1a9e48289a90ba2) (w 0xbe05c802f016d 0x28ea450c4850b81 0x3941fc49999186 0xb142cd49b98606))) (q (q (w 0x31400882f89403 0x1941ff8439085a 0x11541ad845094a7 0x6de18681b688a3) (w 0x11ec22ac3b70939 0x2a1633086e094cb 0x2a1e370884f0129 0xdc1c181590121)) (q (w 0xde05a80b9042a 0x12da1c1c39d066d 0x1744ec4a8989fe 0x2a4628884b693b3) (w 0x12243468843080d 0x1e3c2708796952b 0x2a9e22b88ba953b 0x6da55cc55d1529)))) (q (q (q (w 0x193418241b7861e 0x6c425843058b8e 0x15c265464d8a26 0x128c25840578992) (w 0x2af625184ae9577 0x19aa560c3e10829 0x3cc3354ac981de 0x128c02b4acf81f6)) (q (w 0xca419f4ad18aee 0x2b5e1e4855895a7 0x2a52564c0f51591 0xbaa1edc45907b6) (w 0x16ba51ec2c9147a 0x105a56dc5851106 0x10e400b83b70e0a 0x1c16195842d07fa))) (q (q (w 0xfca56ec3c90939 0x6441494adf883a 0x2b8e088840895c3 0x58448285ff0261) (w 0x1bd417480ab049e 0x1c5c3aa8183024a 0x17fe362857e8263 0xbcc17886c595c6)) (q (w 0x2b9e27087c095cb 0xbbc17980e711f5 0x2ba62c287d691f7 0x15fc575c8450d81) (w 0x15d2577c29515db 0x9bc1414af18946 0x2bd626e87ce95e7 0x38c3ddc7bb0241))))))))) (q (q (q (q (q (q (q (q (w 0x21342328a2295ef 0x2be642f840c9447 0x217a57dc0e307f1 0xbcc2fb4afd88be) (w 0x260c2d74aff85e2 0x190c37086d105ca 0x9bc16286610d6e 0x260e2c282f505e6)) (q (w 0x4544e8846d13e1 0x2b8a4e8c2f305e2 0x1b024f8c2f305e2 0x15fa33cc57f0cf2) (w 0x2c0e35b8b018d82 0xb9a582c84d0e6d 0xb9a583c6490586 0xae43774b098572))) (q (q (w 0x2c3607f84129617 0xbcc2c286b71259 0x24b6162826f05ea 0xb2430b80ab0bd1) (w 0x292c331812502c2 0x18f42fd860b05ce 0x15fc46386cb0c92 0x143e48755069e)) (q (w 0x6cc14840058212 0xd3e19284c88157 0x17a617982f10cf1 0x28b233cc6cb0afd) (w 0x28b617a82f30552 0x128c523c57b148d 0x2c464cc87b4961f 0x2c4e00d801105d9)))) (q (q (q (w 0xc341ff4b15877a 0x2c66364857e962f 0x2b6258dc5ff0811 0x86c0da4b1d8946) (w 0x2c8609a8716963f 0x2c52452c57b1149 0x135c3e04b15878e 0x2c8c45287c49647)) (q (w 0x2c9619483449647 0x229406581690235 0xf8426b87c50bda 0x1c0e01a8702964f) (w 0x2ca606380f705d9 0x1c5c595c2cb0ddd 0xa442b885c8965b 0xbb43df81b302ae))) (q (q (w 0x1cdc3618135112a 0x2cb409480050afe 0x31c07a82ec82af 0x16820abcb2d02ae) (w 0xc5c0ce8a899512 0x177c42782ed0502 0x1cdc36586c3026a 0x23ec3da80050afe)) (q (w 0x55c3ce826f058a 0x1ee20abc129165a 0x55c3e08ae5164e 0x1b0c44a87bf0fae) (w 0x138428641578afe 0xb9c2568a2d0412 0x1b2c36186490d32 0xbbc3aa857f118e))))) (q (q (q (q (w 0x88c1a5c34b05ea 0x6940d682070f82 0x69614882a1033a 0x1f2c3ac82dd0276) (w 0x34406385970afa 0x1b2c30581608277 0xd2c2bf88c7044e 0xa840ce81ad0f82)) (q (w 0x50408482ad0522 0x31c2be81290e6e 0xae40d2414181a2 0x15f43e5875905ce) (w 0x165c2bf86cb0c92 0x696251893882c3 0x582113c30d096d 0x109c09d8141027a))) (q (q (w 0x34406381570b2e 0x2c1c590873681a3 0x15fc365863d1442 0x346068879d04de) (w 0x4ee14881ab0541 0x286c516820905a1 0x21ac57d88c705ce 0x1b04324863d112a)) (q (w 0x23ec2bf86cb0d86 0x165c17787c90eaa 0x58622487168283 0x188209dca130275) (w 0x9bc2bf82c301c2 0xab409d879d0697 0x109c0a381430566 0xbb40a087b50afa)))) (q (q (q (w 0x1ed40b0815701a2 0x2ab2068c1570282 0x1e7409dc5f304de 0xffc06b8a130242) (w 0x3fc19784a5062e 0xad423f8413081e 0x11140a1813f0022 0x1ee42bc83e10892)) (q (w 0x1ef417687cb15fe 0xddc00841418876 0x51e1a48345072e 0xb0c1fb823305cd) (w 0x3ae17782f301d6 0x7840358311028d 0xa6c3c287c315fe 0x1f2c38b80eb0f3a))) (q (q (w 0x6cc0f040eb85de 0xa6c148878515fe 0x22c20a3c2dd01ea 0x1e120abc66d1086) (w 0x6e40e9824503e2 0x49c035895705d2 0x674324863d0bf6 0x39c1fa88ab0cee)) (q (w 0x1e740e9c2ef05e6 0x1ed417680eb028e 0x109c06887d30282 0x274c20b87b881d7) (w 0x44532816701c6 0x110c38b813f087e 0x1ed407587bd0b72 0x109c3e582f10282)))))) (q (q (q (q (q (w 0x3ae17680d10fa6 0xbc42fb8abf0f71 0x1f2c225801105e6 0x15ac2b984430f7a) (w 0x3ac15981450286 0x1ee2075c2ed084e 0x210c4f88141920e 0xe7420a41438cda)) (q (w 0x15e420941458826 0x59e5128488828f 0x51400d42ad8212 0x15e406580d30f96) (w 0x122444b8afa8567 0x112c3de87b50e2e 0x18d4177843f088a 0x32c06985790566))) (q (q (w 0xa0c442814a8567 0x1c5c4b087b48297 0x2bfc3de84430876 0xace15987b905e2) (w 0x288215ac5b90b05 0x225457d44a584de 0x1c5a286c2e70c86 0xacc07545f792c2)) (q (w 0x3ae06887d3084e 0x9bc16780e10295 0xace1bd83fe8297 0x1e12310c3e114b1) (w 0xc3c02181ab03b2 0x1d6452c80d305f6 0x4442fd812500d6 0x1a0c302814d010e)))) (q (q (q (w 0x1ee417882f315c6 0x52c3ce8a130c42 0x21e38b87d70252 0x444043866f1279) (w 0xbcc571867b109e 0x284c31087b905e2 0x1f5c38b814b0f3a 0x1c5c3eb82cb0252)) (q (w 0xbb45948876810f 0x34e21380eb010e 0x1ac18785cb091d 0x210c2fd868d024a) (w 0x1ee40888ae30d06 0xbcc17880d307c2 0x288a069c7bd05da 0xb144f0414b8212))) (q (q (w 0x4d40a58736829b 0x109c094808701a6 0x21e3de80eb0fae 0x28ea069caaf05cd) (w 0x1cdc42686e1112a 0x25c07a80aa8297 0xa6c16587850e2e 0x1c5a055c2b90fae)) (q (w 0xbb409a81d98596 0x9b4137879d0156 0xbcc2c286b70b3a 0x1b6433687d705ea) (w 0x1ed43de8a3b11ea 0x28ec336886b160a 0x172e3da87d70f7a 0x23b2302c25305d1))))) (q (q (q (q (w 0x172c3e946218652 0x172e075808701a2 0x1ed42e581571475 0x21e17887bd010e) (w 0x20d20abc7cb1629 0xbcc22b8585150a 0x1c5a2e5c26f05ea 0x12740a9866f8dba)) (q (w 0x44420641538b7a 0x1d564f887b8881b 0x1e14319c2550c65 0x20d43ce86e90536) (w 0x10323acc4570b96 0x504206c2f305e2 0x1d643e785bd0cfa 0x9bc2b1467d88ae))) (q (q (w 0x158e2c282f505e6 0x1f3a3acc15702a5 0xa6c3c287590c66 0x158c3ce86830cfa) (w 0xca43aa463392be 0x1f042bb84a315b2 0x1f3c26e84e30f8a 0x19f414d87590f0a)) (q (w 0x109c07587d70c66 0x21e06887d3010e 0x21c068c92d0f39 0x104a043c0eb0fae) (w 0x5a075c40f00ca 0x1f2c0a983c7077a 0x4641988410878f 0x110c21f813f002e)))) (q (q (q (w 0xa6c3ce46338026 0x3aa3aac1d30cfb 0x2bd23acc57907c2 0x1d543c285830b6e) (w 0x1d563ac87b50af2 0x39c1fa88f50ac5 0x52a2b1c2ef05e6 0x1f3c1e387bd1176)) (q (w 0xf9c3ac87b509ba 0xa6c3c2857901d6 0x1d543eb85630f3a 0x18ea0a5c7590f6a) (w 0x26fc0b1c1630c12 0x1a3424443c78212 0x11e43de8563936a 0x6fc22b83c70e6e))) (q (q (w 0x58e0b18a20878f 0xf1c3c285cb0cf9 0xd120a5c14b0252 0x1ed4195830d00f6) (w 0xa7426a81d30f82 0x15e42c185b70f9e 0x13743c243c78f3a 0x16dc2e5c29b0f9e)) (q (w 0x1f5c1e385790b06 0x14ea0a5c0870296 0x133c26481cb0746 0x23b41cc8016878f) (w 0x138c3c2807b068e 0x10ac1e384a30f82 0x1f3c19a85790f96 0x15e42b780ea878f))))))) (q (q (q (q (q (q (w 0x133c03184108cfb 0x16dc1e3c3c70cfa 0x15e42c183350af2 0xcd42bc83c68cfb) (w 0xe641f38016878f 0xd1c47684150822 0x1d5602e80630af2 0x1062442c3350f96)) (q (w 0x16b439b84570232 0xbcc4c786e1109a 0x16f42c145ad8b0a 0x5a4241484d8af2) (w 0x15e43ac84150856 0x5a42d687b482d3 0x1484297884d0f7a 0x2634268856f0f82))) (q (q (w 0x1f5c1e38885099e 0x5a619a85790cfa 0x1f121e3c50f0961 0x52e043814b02d2) (w 0x1f020b4c0630829 0x1aac1a345ad89c6 0x276426481cb0cfb 0x1e142d684a3131a)) (q (w 0x1f3c2bb832d0536 0x1f3c4c1879d110b 0x1ef42dc85bd0fae 0x1ee4043858315fe) (w 0x12c244bc5770296 0x110c2fb48ab851a 0xa6c3c245f785e2 0x2be2458c79d09ba)))) (q (q (q (w 0xf24088815308ae 0xa6c3c284dd0f9e 0x34606882f305e2 0x54e2fb843b0f69) (w 0x17de31d895f13e1 0x1ef406881530fad 0x52c3dc88970f8a 0x225e18684ae81a3)) (q (w 0x52c47acaff0f71 0x117c41a40d181a2 0x3442f487d28297 0x22ec23287368bd3) (w 0x1b24349848908ae 0x17a43dc80870afe 0xcfa2f4c0d10fa6 0x157c577493d860e))) (q (q (w 0x288e4cc87d2931f 0xbd4179826f1605 0x2ab657281e094b3 0x1e72577c47f1175) (w 0x20d247dc7b511f6 0x2b943e94af988ae 0x11e409f4b0381a2 0x109c319413f8856)) (q (w 0x110c3e58013027e 0x17a43de8b030f72 0x11e445d413f810e 0x1ee400287370857) (w 0x1f4c3eb812915ca 0x3442f487bd027e 0x148c56d4005810e 0x3462fc8b18810f))))) (q (q (q (q (w 0x10f43df4129824a 0x161444185b0827f 0x55e00b81568bd3 0xb9c3868a2d0261) (w 0x60c39b86f50212 0xfd4071871702fe 0x19242fd860b112a 0x1f2417986cb0d86)) (q (w 0x15fc1a982ef000e 0x231a003c43b0f6a 0x9140834131848a 0x1c5c16582eb0b42) (w 0x192444a884f027e 0x1f5c2bf86cb0d86 0x1e24d8499000e 0xbaa083c0171625))) (q (q (w 0x143c52f4353918a 0xef43e581568933 0x18ce2168b1082af 0x76237ac37702ad) (w 0x2254427859d027e 0x15fc3eb86c30b0a 0x2be43eb413f8b76 0x225443587bf0876)) (q (w 0x12742bf86c30d82 0x1c31986f5027e 0x41e3e58106800f 0x2c5a09fc21f0a39) (w 0x128c25941d987ca 0x1c1436287b88c67 0xbcc3e582f11426 0x10e42b7894a8d8b)))) (q (q (q (w 0xc343628b170876 0x1c3e589990f6a 0x1e00387cf15ce 0x11dc08346c591f6) (w 0x10f436246f588e6 0x9bc161887a8d8b 0x1b2c2ef86c50e2e 0x1e003879d0afe)) (q (w 0x1b1608a893710c9 0x1c162bd832909a1 0x16f43eb89830f9d 0xb244c047bf8b72) (w 0x1f5c220866e8f93 0x19be00387d30b72 0x1c5c071814307ed 0x19bc21c84410f6a))) (q (q (w 0x1c3e982ef05e6 0x19be08888628287 0x6fc3c2829b0f3a 0x1ee43e285230986) (w 0xbd417885790aee 0x1c4b687d290cb 0x18f434d8864918b 0xbcc2c286650cc2)) (q (w 0x2192332c26f05ea 0x160c2bc87b90bee 0xa522fbc0070fa6 0x17dc34f863d0222) (w 0x160c2bc87b904de 0x1f4c45880070fa6 0x17de46287c5000e 0x11d434dc6c50e6d)))))) (q (q (q (q (q (w 0x1b1622b82f305e2 0x1b14083847b0d35 0x1ee422b82f305e2 0x18f414c469b8dea) (w 0x4442ee840c8d8b 0x1e7414d8785037e 0x115c37a87b90d36 0xb2c0bf8716881b)) (q (w 0x1f5c4e889e10e6e 0x54e42687b902a6 0x12722eec92d0fad 0x25b43e2840d02a6) (w 0x1f4c0a185f70f9e 0x87428e4153800e 0x22141928b1c881b 0x1f3c14d87850b5a))) (q (q (w 0x1e742e587c50aee 0x1f4c0a985bd0f7e 0xfac49145f7800e 0xc4417682790d37) (w 0x252c2fb8107110a 0x1e142d687cb0946 0x1f142bb87cf0536 0x16f43df879d0b96)) (q (w 0x1f4c0a985b90286 0xca456c4143800e 0x50c24b858282a7 0x2bd22d6c0070fa6) (w 0x1f4c2bb87c50792 0x172e2d68143000e 0x41c332842f0fad 0x50c14d83b70f3a)))) (q (q (q (w 0x1f4c2d685cb0f0a 0x161431745ad800e 0x1ed438b879d0bef 0x10b4218829b0fae) (w 0x16b43e78157085e 0x1f4c2e587850286 0x1e0a183c1000e 0x19fc31e869d10c9)) (q (w 0x5042c189f10d06 0x1c57f87bc8283 0x55e16282808287 0x14fc00385970b85) (w 0x1d5456c41418282 0x1e1402784a3131a 0x1c3de87cb0536 0x13e3dc83290af2))) (q (q (w 0x15142d6c63d0d21 0x289453c8295091a 0x17b4452845701fe 0x9bc0e987b507c2) (w 0x1c3de804f0f3a 0x22922e5c1430f72 0x1d54267462f87d2 0x1996194857915b2)) (q (w 0x23cc51285470919 0x103c20a845701fe 0xf8400387bd0a46 0xa6c3ce81d30f6a) (w 0x1f1426e87850af2 0x19fe0a187b90b96 0x19fc1918433020d 0x1e740e987b5088a))))) (q (q (q (q (w 0x1f1426e87850536 0x1f5c0a187b90b96 0x223c2d941078282 0x74e25186648283) (w 0xf8458b88f11425 0x9b405582ec8b97 0x22ec38b86b711fe 0x115c4f089330cda)) (q (w 0x172c3da85631476 0x7840df8a7f0e6e 0x1e143e287d70b0a 0x160c14d804f0b6e) (w 0x1c3de82f505e6 0x15e420081070f9e 0x160c2db85dc809f 0x1e742bc81070f9e))) (q (q (w 0x50c3dc404f809e 0x2ae511804f809e 0x41e29983b90aad 0x50e0558ab50f69) (w 0x2acc0278b010fa5 0x35445980ff0e6e 0x284c0a182ed04f2 0xf8400387bd000a)) (q (w 0x5a002c0ab0f6a 0x72415989c30842 0x135c3e2857b0bda 0x1f4c3e581ad0f82) (w 0x2ab20a1c3e1009e 0x1f4c0a18785162e 0xf8400387bd009e 0x50e00280ab0f6a)))) (q (q (q (w 0x6c40db832b0689 0x2ac3da8785155a 0x1c3de804f0fa6 0x6b459142f5800a) (w 0x49c07f806b05ea 0x1f4c0a180d70242 0x2ac3da83e1009e 0x123a0a1c6cb0bf6)) (q (w 0x1ec1a382f58752 0x1400387bd0656 0x3aa2e5c6c90d26 0x24e4244856708ae) (w 0x50c2e58785155a 0x1c3de804f0fa6 0x1405587b507c2 0x1f4c2bf86c90d26))) (q (q (w 0x1c3de88f5009e 0x2ba45838160800b 0x1b2c52c80ab0f6a 0x1f4c002879d0afe) (w 0x24ac2474005809e 0x1a4c58b80d7024e 0x1b2418683e10bf6 0x15fc3da87b90d96)) (q (w 0x1c3de899915ca 0x1f3c573804f0fa6 0x1602787d3000a 0xee4003c30d067d) (w 0x67425b404f8646 0x50e29985528157 0xd020b0c325068d 0xf9c20945cb8732)))))))) (q (q (q (q (q (q (q (w 0x19fe2b784ae8bbb 0x12ba348c2390a79 0x1bd62b784b3163e 0x12ca38bc3c90691) (w 0x120a39bc4a3035e 0xb14173435b86b6 0x1d5607388568907 0x1a223dec861052d)) (q (w 0x1f9400b80110036 0x104c19a87b68f7f 0x14ea3dbc57b0822 0xf5458d47c58472) (w 0xe7c02f833690cb 0x293a442c33f0692 0x1040da48b18af6 0x23161dd89f49167))) (q (q (w 0x175a446c5851119 0x237a2ebc3e501e6 0xf0400b48df818a 0x218414a48f5876e) (w 0x23ee42188450222 0x39c39484490fcd 0x44554492381c2 0xa2c10c492b9046)) (q (w 0x18f433b42198192 0x69c13081f08517 0x138c3bb407d80fa 0x117c48541a78b7a) (w 0x18f44af86e9125b 0x78408882970c76 0x6440c781a70eca 0x69e14d874d094e)))) (q (q (q (w 0x160c2bb84d90ed9 0x24de14d874d034e 0x55a4c0c45f106d 0x4820abc18d0322) (w 0x17e4093499994e6 0x1d41298a8c9387 0x15fc521812693a3 0x27d6068812093e3)) (q (w 0x279a509c3c90aa9 0x22bc20349e78652 0x6440c788d2915f 0x28b657682929447) (w 0x1dea51dc191031e 0x6440c785b9145a 0x290e26e8776945b 0x15942bb89130eda))) (q (q (w 0x1d3449b85830ed2 0x28ec3bd8a2d0536 0x1db42878a42949f 0x1da42b385770962) (w 0xa6c3a689370b06 0x28ec3bd8a4f051a 0x26043b2428d945a 0x2c5a146c111051a)) (q (w 0xa343ae85830ad2 0x17e44af812101ae 0x63c08882970c76 0xa3649b87690322) (w 0xa3614689070ec1 0xa3449bca3b0ef5 0x26061f08b16851b 0x19723bdc57f0ef5))))) (q (q (q (q (w 0x95451146238c46 0x16dc3bb829b0e9a 0xa4c42286c10ef6 0xa361468191031e) (w 0x160c0d381d30ed1 0x69e14d85790ee2 0xa6c3a685bd1485 0x15e40d3876d0b06)) (q (w 0x23fc50e818a834f 0x1c3c45d817d079a 0x94c16584570dda 0x24bc3978945048a) (w 0x1ddc2c28a7f11a6 0x1d340c8818f09ba 0x1d94146877f0536 0x18e42d7418b834e))) (q (q (w 0x63c2c282930cbb 0x1484146877f0322 0x25c0c5876d15a2 0xa6c3a681a70eca) (w 0x1dda04bc401051a 0xa6c3a685bd123e 0x19820c5c191031e 0x64e0c9819107aa)) (q (w 0x1da449c828f162d 0x15a42bb876d09b2 0x64c3ae85830ace 0x1d34146877f0b0a) (w 0x44414b86370536 0x6440c780970ec2 0x63c4a2418b8316 0xa343bf85850322)))) (q (q (q (w 0x1d9404b876108be 0x1d4204bc9370316 0x55e477809702ae 0x62e0e4832d099d) (w 0x63c0ab863715c1 0x64e1bc84ae82af 0x69e04b89d50ea1 0x63c0d389750c55)) (q (w 0x1c3a0d3c0970ea2 0x23bc14082c30892 0x6440c782930c6e 0x1d7404b8751031a) (w 0x25e0ab877f034e 0x14f20abc92915ad 0x6362a985590736 0x4fa0c7caed12ad))) (q (q (w 0xf840a3413f870a 0x15e2bb8056828f 0x2bc20c8c5791159 0xd8411b41a78aee) (w 0x13342b384d0846f 0x137c272880a851b 0x1e64041870886f3 0x1e6403d87d4870b)) (q (w 0x1346062899c899b 0x36604b80df01b1 0xa1206fc01b1525 0x25c18241a18342) (w 0x1bb62db8582860b 0x1c3e48985650b05 0x210c3de472f8b6e 0x414204474d908a)))))) (q (q (q (q (q (w 0x216c41b475187ba 0xa94149475d8242 0x1d964078a4c8ec3 0x2ac23b4c105080d) (w 0xc141f8476d81f6 0x44c13a8296860b 0x22541b983f08ee3 0x4b42bf4373909e)) (q (w 0x9bc55782e4825b 0x16c02f84108eef 0x15ec19489928ef7 0x1ef64c785ae8eff) (w 0x237232ac6550641 0x216e04b846708d6 0x22b636d864905c9 0x4ba049c0970125))) (q (q (w 0x25c4e0412f812e 0x171e04b85c6923f 0x175216dc09705b5 0x25c33a45d5812e) (w 0x174604b85d08ceb 0x1802482c0971209 0x25c4d44601812e 0x173e04b85ce9253)) (q (w 0x7d230bc0970c2d 0x25c52041f5812e 0x237604b88dc926f 0xb424bac09714cd) (w 0x25c00442d1812e 0x1f1e04b87c68013 0x19aa04bc0970d4d 0x16dc3f346a781e2)))) (q (q (q (w 0xc3c1a2498f8fd6 0x174430981c49327 0x12224cec4bd0c27 0x6943f849a98d26) (w 0x174448249c18fde 0xed412788dc93ab 0x288e232896e849f 0x1ba2516c0e7122d)) (q (w 0x8442aa4a3b94da 0x171c2f24a418436 0x6840cf85c780ee 0x174430645e5850a) (w 0x76c01181a38346 0x8e07389b10bca 0x1ad20edc1110eb9 0x200c00d8011002e))) (q (q (w 0x14541e185508bcb 0x1d762ea83548c1b 0x290e1e4850f0ab1 0xd02142c19f0509) (w 0xc1c159803106ee 0x39c070871a949b 0x26960cb89a4949f 0xa0414180290345)) (q (w 0x72419a84ce8053 0x8a429641a38af6 0x13ec27b8896866b 0x225e18d828c8a5b) (w 0x13e426580670991 0x192c1904a5989f6 0x135c3b24a5f9356 0xd761b3836306ba))))) (q (q (q (q (w 0x255a1b1c4df104d 0x6fc4df4367837e 0x29ce2c2885894cf 0x2a3627b84fd0b55) (w 0x16bc41a8469123d 0x141628288dc9527 0x1c9a554c4dd0f29 0x4442054aad81c2)) (q (w 0x19562ea8654955f 0x2ac641584490e4d 0x12ba559c0570bc9 0x13dc0fd84b11166) (w 0x29640e648b389f6 0x18c0e64a598996 0x16f41e7855095c3 0x13dc27c80571006))) (q (q (w 0x4c44134ae589f6 0x7ec134826b15ca 0x1841584ae58402 0x31c17c406180ca) (w 0x44453c4ae7807e 0x2bf42054ae988be 0xe243ae4aed88be 0x203c45c84b08713)) (q (w 0x13ec27b82050402 0x22e60f28ae4840b 0x444508ca1115c5 0x1b0442186cb0c7a) (w 0x15ec18d87f515e3 0x13e445c84cb051a 0x132a45cc57f09f6 0x22e4413857703ca)))) (q (q (q (w 0x79657284fb09f2 0x22e616182c51561 0x13ec27b81e90961 0x2b9604183489563) (w 0x79440c8ab106b9 0x2ac645182e486bb 0x23bc04bc1a1012d 0xb0408181c1108a)) (q (w 0x234c32086430576 0x13b41748a2d1096 0x79440c82450f96 0x1eb440780e704de) (w 0x13dc0f4829b0962 0x122440141e989f6 0xf840a3819108ae 0x42434987f50e8a))) (q (q (w 0x1ddc32380ff0222 0x9143d688b905ca 0x209c0f487e50536 0x117c4db41e986ba) (w 0x15441d483cf1006 0xd762bc85810fea 0x79440c84d9101d 0x13e41ae44ed8f2a)) (q (w 0xcac513435d89ee 0x2ba43fa83e905f6 0x160c2ba85bd1006 0x22cc020828906ba) (w 0x6fc27684af0962 0x13ec27b877509fa 0x1e540f28819048a 0x8040fd826b04d2))))))) (q (q (q (q (q (q (w 0x19d454d404183d2 0x2064020836283f7 0x1060f4879503ca 0x5a20f2c5870b31) (w 0x13dc258416980ce 0x137440c41e989f6 0x9ae2bb8a5884d3 0x117c1aec9070fe9)) (q (w 0x15c40c85230b66 0x1042a9882309f6 0xd721b1c4f709f2 0x1f9439380e310ae) (w 0xd8c401843b0886 0x1904322886b098e 0x20ac54682b905ce 0x80427c826a86c7))) (q (q (w 0x2434337420189f6 0x1eb4162835d04d7 0x9a21aec3630536 0xd74134c7950402) (w 0x13e402085531046 0x135440c435d89ee 0x218436f85b286c7 0x13b622f811115fa)) (q (w 0x13e402b88190a46 0x200c2db882309f6 0x782393c35d0b72 0xa6c144879503d2) (w 0xf842ba85b91006 0x13ec27e87270fea 0x245a3bac35d0b02 0x22e41368449155a)))) (q (q (q (w 0x1c9c3fa83e10aea 0x1eb42c084fb09fa 0x2aa23bac35d0eea 0x20642db88230536) (w 0x13e42dc880300ae 0x8a45cc35d09f6 0x177c174812704ae 0xfcc33b86490bf6)) (q (w 0x20ec22b841307a6 0x3fc081810d0582 0x39c137884b122e 0x208c3e588b90f5a) (w 0x1dd43f285810b6e 0x1fd41ae85b91006 0x2fc01447278e4e 0x9bc1b38283052a))) (q (q (w 0x255c3e480950386 0x177c31e8585058a 0x29cc370884f0dd2 0x132c0dc89568053) (w 0x251205fc4fb09f2 0x2bf457688610982 0x1dd608884ed08be 0x161414d879503c2)) (q (w 0x15c40c87271056 0x1eb23e4c4fb09f2 0x20ac25387c9029a 0x2a9c2b147c98e4e) (w 0x29fc1f487451492 0x15d43ba81bf0fea 0x13f414d82890f2a 0x20ac2c2835d0b02))))) (q (q (q (q (w 0x13e402b88190e4e 0x7a427b84fb095e 0x238a27ec7c9101e 0x13f43d682c504de) (w 0x1f2440781e9033a 0xd8a27ec7271056 0x16f4411829b0402 0x8061ae84fd1006)) (q (w 0x2fc1b1c0291031 0xb1404a86db0c7a 0x16043e582010f5a 0x208c393882b0b0a) (w 0xd7427e88030b7a 0x208c14d8268817f 0xd7427e88030b7a 0x78c26583628403))) (q (q (w 0x7a410087ad1166 0x16f441180bf101e 0x20ac2c084fd1006 0x13ec27c835d0e4e) (w 0x218436f40bf8f96 0x44441a885f03d3 0x67e0cf82808403 0x2aba04ac8ad0129)) (q (w 0x9cc149426988be 0x2fc2cb88a086bb 0xd8c509880286c7 0x208c02084f709f2) (w 0x10427b84f90aa6 0x1a4c24743639046 0x13f62bf83a90d92 0x13e42dd88030aaa)))) (q (q (q (w 0x209c411804109ee 0xd8c2a9882b017e 0x10427b84f91046 0xd8e30087d08083) (w 0x158e49481bd0ce9 0x209c3ca84e70081 0x43c2ea4581817e 0x9441724105820a)) (q (w 0x291c40c46df8592 0x209c27d84f909b6 0x179c49444f9817e 0x12c262407780ee) (w 0x183a262c111009a 0x23f22f3c1c50c2e 0x1fd43f280e712ba 0x8143d684f90a5a))) (q (q (w 0x13ec27b84e1101e 0x2fc41380410b02 0x2fe1ea83728083 0x2372102c1b90531) (w 0x229a27bc70d075a 0xe4623584050722 0x166a096c5870259 0x15414c44f98a12)) (q (w 0x14b6260829889f7 0x16061c786550f7a 0xcfa27cc2c909f1 0xaa435b460f8792) (w 0x13d427986b68e1b 0x1ade28784b689e7 0x6d2089c113140d 0x6fc19047278a32)))))) (q (q (q (q (q (w 0x81e02082068e8b 0xb6216bc04105ad 0x1044a542d98082 0x1eb602089768f2b) (w 0x4216ac04105a9 0x10400b40118082 0x6e020801a802f 0x29723e4c04114a5)) (q (w 0x10433247cb8082 0x74e02081d28ccb 0x37a3f2c04111e9 0x1044d240df8082) (w 0x1fd61b6848e8083 0x1ae2386c2730e19 0x6c34548038022 0xedc3f28011101f))) (q (q (w 0x5c35748198782 0x200a411c0110036 0x12c2401c01b002e 0xa42289c1a90a26) (w 0x12dc2b884ff0b9a 0x6c33545cd8966 0xb142d048278022 0xa062af82808b43)) (q (w 0x203e0088017101d 0x20ae15d82c11209 0x1e92450c2cb0e25 0xa042ce48ad81ce) (w 0x22ce07387ae8503 0x18ca45cc0e70f4d 0x98c10348e3835a 0x8e416a48f584ba)))) (q (q (q (w 0xf0c30685ab0ab2 0x161c20f45158a2a 0x156600b8826883f 0x21a2306c24b118d) (w 0x23f63618827912a 0x243606e80e50ba9 0x132a4a2c5270b5d 0x38c395494b928e)) (q (w 0x25de071871e92bb 0x26f24d2c6930cb5 0x14c426549b78352 0x281e21886cc937b) (w 0xf541fa89c710ad 0x284e4ae8966938f 0x289e22f8afd106d 0x209c31b4a538222))) (q (q (w 0x296602a8654904f 0x271a528c11114a1 0x1ac09149c781c6 0x2a364dd885694bb) (w 0x16341398a8514ad 0x2a9e46c8294950b 0xc641a14aa990d6 0x14162818504955b)) (q (w 0x2abe21884410035 0x17324ddc9bb0249 0xba22e6c3f105fe 0x1ac4e24af58496) (w 0xf542218a1295f3 0x284e0888831100e 0x12da503c441140d 0x26f257fc5110612))))) (q (q (q (q (w 0x200a581c2070082 0xcda582c42f087e 0x2c1e1a28349072e 0x2802588c5210519) (w 0xc4425b45418a82 0x15bc3ca4b13835e 0x2c662fa8122962b 0x296258dc5670965)) (q (w 0x102441b8297071e 0x44441b4a5987aa 0xc7c18e875c963b 0x2c8618d8b10963f) (w 0x2e2591c25705d1 0x2c4440e4b278142 0xa544e586369623 0x23ca4e5c26f07aa))) (q (q (w 0x10fc3664b298492 0x4444254b2d885e 0x6541e38778965f 0xe8c1d282b09663) (w 0x24d44c643a58a6a 0x14ec11f82410486 0x148402b4935874a 0xc94297828c9667)) (q (w 0x2c02e8aac966b 0x2cde2978556955b 0x1c9e25787270965 0x2ce618881b30965) (w 0x2a7259dc063099d 0x13843fe49e993d2 0x13943c14a9d900a 0x139c3c14b3d8f4e)))) (q (q (q (w 0x139c40d4b3f8f5e 0xc4439b4b418f22 0x17fe2ff88368e6f 0x17fa5a1c94b099d) (w 0x2d1622f85ff8222 0x2d1e40884db1015 0x2cda4a8c30912a1 0x14bc1a74b378772)) (q (w 0x2d2626c87fe869f 0x14cc2a84b4b8ffa 0x2d3e45e8902969b 0x6d25a8c92f05ce) (w 0x6e45904b538016 0x2d5627187fc9643 0x202a5abc4e31009 0x13743ff4b5989ba))) (q (q (w 0x1c825aec80516b7 0x13543c84b5f89c6 0x2d8e037812496c3 0x2c125b2c25515d1) (w 0x92c4154b6794ca 0x2d3e5a7891696d3 0x2ac61378ab10505 0x2b72598c19b1661)) (q (w 0x16ec5214add8b7a 0xb6e17982da9487 0x193a179c2f10ca9 0xbc452f42ef85de) (w 0xc9f 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,125908377272518),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,419242000432821672316582341865980309872646),(20,563012082741035061),(23,7674638256168252850309),(26,13960265861),(27,7674566192526900969608),(28,4624854909797813294788254985568404),(32,1040433780048076967),(39,1085493418707820751),(43,1121527164602957921),(48,8191250680721137983623),(59,2150079032935904588249800676261892),(62,779215655408902277),(67,68727597834343),(73,47522051017481405818504279895360806916),(74,4612235519711112560688),(75,28320028682343657189770625020210788924644844011538),(83,131401304367238),(85,129757741613093),(95,15385147574503235821645),(104,2302073),(105,4026941462),(108,1823994134915096582),(111,981897982156251301),(117,1108007568553951367),(128,60479649480735),(130,1842020080779714564),(131,1153054009650970799),(137,20804460563),(148,8120352776),(150,68727597654076),(151,2150128559605231334346751075393563),(152,1450105),(157,18858024982),(159,138554573168781),(160,60479649857616),(161,9445818463005751771311),(162,1108003719927685270),(163,1121518367436087446),(164,3136252753249948565516),(165,210015110307927),(166,1024053),(168,11879637126),(169,9076838540038265700486),(171,11807069261185710563388),(176,127007553347720),(177,423365854844108822),(179,6510329878),(180,1108003719927357575),(197,1108012517094137991),(198,9445818463007295275182),(199,8120606758),(200,9187491976835109216406),(201,1031448573509214404),(207,11363649245956354228265),(208,11363649242107861958661),(209,1040455773166313607),(210,127008962683044),(211,9224493560170953719986),(218,810742502202318980),(219,959375034069352613),(226,10847144907794660253702),(230,95668787273862),(231,126455515504774),(233,1121523316177952936),(236,125908376780947),(237,51682885672980),(240,1026920227353051177),(242,208915598770267),(244,1725066680080195606),(250,1806001728584532012),(253,262472608284849956897687650308),(256,8389378135),(258,20805115926),(259,102266259734690),(263,6896296596757286185488083166208061),(268,12483715221),(275,129757741752484),(277,170427658133519),(280,15680227885003563122702),(281,2793793),(283,557135889458790364289495687303),(295,18611342099260499994968268333337944110),(308,188022998622278),(309,5838962741),(318,16913490106),(320,14020912673427993042980),(322,11363649242107862130708),(325,2793783),(326,130857387475110),(342,6510329887),(344,8191138083033805144206),(345,117112082899092),(346,139104933036257),(347,75564874335441879278280861),(360,307041168527758110209454997532),(362,1139514621721690274),(363,1139514621251829917),(364,851279847053607069),(365,32039670540121858879045636),(374,80273342496835),(375,32040223973969267557703684),(377,3763487110841554223108),(378,23624032353),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(386,6896266878942124295345860362944516),(389,56628070391830),(396,1026937276964839556),(400,1468229558850871302),(410,13503521126143398363185),(411,1035945575865442438),(421,8120606749),(423,1108018014988288207),(425,8120664112),(426,15053020595190753755202),(428,923326993851793540),(429,1008928925903593630),(430,20804231206),(431,932334193106534532),(433,2292174757820739162940200808988716),(434,986377388634980484),(435,170431214952489),(436,119860593524899),(441,15385147574503101579341),(444,126459139006505),(449,1035950524204638342),(450,1116968032187777040),(452,2150170653798360943369593620054020),(453,1720568579890094159),(454,27716272150),(456,14094852772111974023247),(458,18790817799),(466,8818584112557280452758),(471,193521630584909),(474,277330608654923736974124138512),(483,1139543212245663908),(493,53332421566486),(495,14351972260597132320786),(518,1135039063399170237),(520,122060220711062),(523,123709488226454),(527,15385147559110341443610),(532,18791604246),(533,123709487833223),(552,138553499222172),(554,1153045214564835488),(558,2031657),(560,436896997308620808),(577,21475860533),(588,9445872508951535780027),(594,20804182047),(597,117658348077079),(610,1540401502701559815),(611,3449113),(614,9150242661430939549736),(616,1108003719121903763),(630,7382769751),(633,227056332455986),(635,53171270007002193434237173107114999825),(636,1711436586065633325),(637,170429067214855),(638,14026743905),(642,2535581007852476998544656895000622),(645,1878069770868924493),(646,46733808074781),(649,1085493419445690537),(650,77380587633869975966884002),(653,131957302001836),(654,1135039063399170220),(655,1135037413527748780),(662,1396176914292989974),(667,131957436235982),(668,131957436235950),(669,131957436039342),(670,131407076245678),(672,114852565098909483380678705),(684,981897982156013608),(689,2150098843603384418182525842767876),(704,63476924645317069064000992882771148804),(708,25502392379),(714,126456656355462),(720,208915598770229),(721,959382182505652371),(726,20871757918),(739,19948751844240868136501252),(740,1031448573777313925),(741,1004416529646256264),(742,7708157517832030452650801141293138),(743,1751958533056086060),(744,1823994134176776196),(745,21542109192),(746,1842008532686258180),(747,959366236768223379),(748,1878069768117198868),(749,229253879316509),(750,1108007568822427798),(751,3547445),(752,1540278906014556182),(753,227052506890262),(754,1008926177124515936),(755,262474118076930293647676858374),(756,8389599326),(758,127008492937429),(759,3547409),(763,68725181423645),(764,3514649),(765,3547417),(767,66526762426453),(768,1842030525603495980),(769,3514653),(770,21475172369),(771,53332622876701),(772,3514655),(773,3547423),(774,8121098287),(775,132506252263620),(776,3252519),(777,252559716987521837668862312452),(778,12987016795678822875185),(779,1769972931565568044),(780,127008492937426),(781,32988570238984),(782,14499618272979467206722),(783,10921215611965601529864),(784,127008023093384),(785,2150158273189152981948456065581074),(790,122609439654024),(791,127008022642835),(793,127008962543780),(794,1108003719927218271),(796,3137847),(798,3547447),(799,210014103674911),(804,3547457),(805,3252551),(806,1085493419445756077),(807,32040297760945562395926534),(808,170431214927919),(809,3252585),(811,14942340130748496445506),(812,14647120165776485146642),(813,23623114839),(814,20871856238),(815,15052948535398095282194),(816,1878068121400131634),(817,170427591024662),(818,1121523315976626344),(819,3318111),(820,80273342496875),(821,756685010740740136),(823,20804460597),(824,1927609364018274324),(826,1787965337157812228),(828,3539065),(830,1080995315497418888),(831,129757741736132),(832,188574432346206),(834,1026900988382969956),(835,12950091770787864870978),(836,954843394345042004),(837,1134987379439861884),(840,131407076245681),(841,3514721),(842,1080944183911415920),(844,3416421),(845,1108009767845380243),(846,3481959),(849,963850593599782998),(851,64381498707634834069553192),(852,25636356155),(853,131957436063918),(855,1035908187637710950),(857,15053047628335000698926),(858,1008886589873487968),(859,1139543212245418148),(860,810728206269186100),(861,657604719426961424),(862,138548934582325),(863,1085493419378909320),(866,29058449430),(867,436896997980028950),(870,1117012568181407864),(871,1085493419378278533),(873,963862685744357416),(874,1445724203889631252),(878,1024029),(879,175930249977901),(886,139104933036273),(887,991292),(890,8449559153044570308740),(891,1080990366486618164),(895,15436906723),(897,1026937277233332422),(898,130857387614374),(902,1860040527677202491),(903,9445872513350387933372),(904,1080989266975072308),(907,132506252247176),(908,1135039062794535033),(915,76473007717332334281031812),(919,1139547611097505980),(923,127008962322565),(924,711649014467035166),(930,12027628455864977121286),(934,1860038328989302806),(936,188022327394323),(938,153937467056181),(939,1080989269122555988),(940,1121518367436087431),(941,131956831363173),(942,262470492037476332790507159556),(944,170428396429350),(946,1026940575633997924),(948,1540282755446358035),(950,7859209291242790887558),(952,170430141087763),(953,98966516506685),(954,67077122302039),(955,32988905996310),(957,122060220211335),(959,127008694296791),(963,51682885672982),(970,9298240002969432588484),(975,25637544058),(982,77380550699847784177729740),(987,8523395679379461947524),(989,46733807763476),(990,210014841978902),(991,981901280825409620),(993,46733807820808),(994,131957436039345),(995,218257487486980),(996,557137400726875964603970633879),(997,8043748802220791185540),(998,25636380763),(1000,123314603042287727034376258),(1002,1116972980930379896),(1004,64079746868077093224218708),(1010,123709689569415),(1018,193520556679237),(1025,981897982156111924),(1031,1135026966690889852),(1036,1135030815786934396),(1041,1035947774888738918),(1043,170979897286676),(1045,1819512527668027438),(1049,2892057),(1050,25636610142),(1051,1540282755446382614),(1052,14021056788619290386500),(1053,53332622876692),(1054,175929444237353),(1055,1265563178176659478),(1056,169330495422517),(1057,3383639),(1058,3383607),(1059,18857902102),(1060,3556950036),(1061,5704687638),(1062,136905372737751),(1063,3416445),(1064,563017030140936252),(1065,563009333559541840),(1066,27649646679),(1067,18791194644),(1068,210014909112423),(1069,262472003526792244406432153644),(1070,27716730902),(1071,23019110422),(1072,1540282755446104086),(1073,20804182038),(1074,544983389372465174),(1075,105015374364819),(1076,186922815889428),(1077,3383679),(1078,3137917),(1079,8389378108),(1080,6936791021115222950025),(1081,56826191963905616159858828),(1082,5839167519),(1083,117112082432133),(1084,117112082702469),(1085,1387141674136125469),(1086,131407076188334),(1087,23690330206),(1088,8744711522236567945300),(1089,3137657),(1090,1076486769141743812),(1091,21542740048),(1092,175925887311889),(1093,6510215216),(1094,68726859505758),(1095,210562987049040),(1096,3121461),(1097,2548021),(1098,3416405),(1099,130857387212871),(1100,1139543212245663940),(1101,3448953),(1102,563012082741289054),(1103,1108012517094514854),(1104,756690507694317608),(1105,2629941),(1106,127008023134358),(1107,210015110414430),(1108,562997787881865245),(1109,1062975421308969141),(1110,1008905279020638229),(1111,14094852763866106617878),(1112,127008023158934),(1113,1080962874132307989),(1114,2891897),(1115,25636610158),(1116,1026919677798555669),(1117,122060220391559),(1118,3137857),(1119,3407993),(1120,2531449),(1121,2793593),(1122,8781650092015765151889),(1123,991280),(1124,1026943868463800416),(1125,132506252263560),(1126,68725315600415),(1127,8188182576),(1128,3221536790),(1129,3355836454),(1130,66524010545172),(1131,169330495365156),(1132,25636487219),(1133,66526963810384),(1134,262470492037476332793191841836),(1135,8191075032088595030158),(1136,968383332164452484),(1137,1040457421158785193),(1138,193520556761168),(1139,68725987065936),(1140,210014305050718),(1141,1711436586065731685),(1142,13758939272),(1143,3416373),(1144,1108003719927292039),(1145,7382745136),(1146,1085469776657326242),(1147,3449209),(1148,7932901679850289528979),(1149,27716730967),(1150,207263781003284),(1151,968373436358566035),(1152,9445872508952140095696),(1153,25636356147),(1154,1819512527466643500),(1155,17181909207),(1156,9445818464105330745541),(1157,1720563080452825110),(1158,1842018981268070406),(1159,68723033915421),(1160,8389042205),(1161,9445872513900143747260),(1162,1108007568553975958),(1163,32988906012692),(1164,4026966036),(1165,3557007380),(1166,434205),(1167,33551491928950896100589612),(1168,1400652473018236948),(1169,1139542654636695573),(1170,20871036948),(1171,25502392380),(1172,1783483730447679532),(1173,1080983771162443888),(1174,1720563080654151702),(1175,4026941478),(1176,1024059),(1177,8389607453),(1178,41377089738915545639144968062143553686),(1179,841831266974903526344485814276),(1180,125909249728676),(1181,9076816018191502762162),(1182,117111948681414),(1183,2271904730338006202848682145497134),(1184,3449175),(1185,549486988798189590),(1186,210014909112367),(1187,131957435981998),(1188,208923115102330),(1189,74357793383910846921818278),(1190,3449129),(1191,125909249663140),(1192,139103590695117),(1193,1139536614974398628),(1194,9335160511064610136211),(1195,20804182054),(1196,20804427814),(1197,1531394303313084454),(1198,1116978477548609557),(1199,3514711),(1200,47834460635165),(1201,118211795779732),(1202,210014908899359),(1203,46734747287572),(1204,25502392428),(1205,5132058759699407531524040141357188),(1206,17181909223),(1207,6510329916),(1208,8389042196),(1209,8389304373),(1210,1819512527466668073),(1211,1008892084881104917),(1212,21475762217),(1213,4612235505416387657748),(1214,68727664902204),(1215,563017030878797872),(1216,125908511531156),(1217,68727060586549),(1218,2550390792),(1219,98966516178965),(1220,69219341839917903522734100),(1221,1720442135448969310),(1222,1121523316177813670),(1223,9482747966750479745108),(1224,9076811512392852299974),(1225,117111277027461),(1226,153934379532305),(1227,117658348167263),(1228,4026712084),(1229,9076816018191838306482),(1230,274842637694658682617046548484),(1231,21475860509),(1232,2621617),(1233,186926976639044),(1234,28790497367),(1235,810740300292726824),(1236,28790497374),(1237,14610298737421724516418),(1238,176480005750844),(1239,1878069769795043388),(1240,1387155418031472676),(1241,5704687647),(1242,27716730918),(1243,1139536614974136489),(1244,186923755413509),(1245,3221405704),(1246,9076883578784056729766),(1247,20804059167),(1248,7896165820435117408342),(1249,28789866504),(1250,2550317064),(1251,47834460618781),(1252,1134993975838154805),(1253,391859900382363668),(1254,1135032458745356329),(1255,47834259308582),(1256,2751627281),(1257,47834460635156),(1258,262463237744553761983627837444),(1259,1080990368634101844),(1260,1108012517093875847),(1261,1153054011731746992),(1262,27985420348),(1263,21542969404),(1264,1024060),(1265,186930197864530),(1266,127008761372838),(1267,127008962699430),(1268,131956697530489),(1269,7674638256169192398983),(1270,1135011021691650204),(1271,127007552766087),(1272,8120336392),(1273,131951059410985),(1274,8120352788),(1275,132506520928461),(1276,1117019159479066665),(1277,1108016365720871110),(1278,1135033560404377661),(1279,123323420617485105863802946),(1280,1711436586065690677),(1281,8389402718),(1282,794715),(1283,1117016416471720056),(1284,2539539),(1285,1531305792627163204),(1286,136354743590953),(1287,23623114843),(1288,1540401502702059542),(1289,9150143572890872373333),(1290,936862535100989575),(1291,9150589481488032718968),(1292,614092616356500735821922615416),(1293,210027525054511),(1294,7674638256169058181253),(1295,968383331761438748),(1296,20804157471),(1297,6510051359),(1298,23690199062),(1299,53332153114646),(1300,1711436585461653564),(1301,25502392427),(1302,46733271146546),(1303,968387732626989206),(1304,614081130122138649675026276472),(1305,27985420396),(1306,208915598811237),(1307,9150553421901131186296),(1308,210014908588079),(1309,3137596),(1310,208928685137965),(1311,153937332477957),(1312,1085498366040055973),(1313,1139543212245655728),(1314,10551960975468025602070),(1315,130857387704535),(1316,108312969494662),(1317,21475860539),(1318,959382183109771397),(1319,116558701961237),(1320,28790415380),(1321,6510272597),(1322,210014908981327),(1323,25636487227),(1324,56830784619348350871507127334152060932),(1325,68916704534140921744228452),(1326,153940821983252),(1328,2271899778577775274351287710793772),(1329,170975534678024),(1330,1153045213557817503),(1331,170431214854175),(1332,981902380337037398),(1333,8188076126),(1334,3547196),(1335,28992028766),(1336,186923084324932),(1337,210015110439015),(1338,194069507112980),(1339,21542715414),(1340,6308626454),(1341,127008023117960),(1342,1117025213370474616),(1343,68725986607135),(1344,123160269275294),(1345,139104932995287),(1346,60479716868155),(1347,14130768977492731273276),(1348,14020556928097073471548),(1349,1134993975838253151),(1350,5838864404),(1351,68725987065916),(1352,1085493418036592804),(1353,7748189990480797316851808225034271),(1354,436900846740586518),(1355,14942340134597927993410),(1356,3137555),(1357,14610298741271156064322),(1358,1080989269927862368),(1359,193520556679185),(1360,154487894032464),(1361,436900846270316552),(1362,959366236432547868),(1363,210027525554198),(1364,227069955784726),(1365,62128715538454),(1366,68916594074382001776156807),(1367,123708883837075),(1368,32988905996308),(1369,616566079173800146065191190732),(1370,118211795656837),(1371,114362967720069),(1372,553996086789464086),(1373,129757876101284),(1374,129757876101316),(1375,1108003719927685279),(1376,1108003720128938134),(1377,114362498031751),(1378,118211459817607),(1379,113812742217864),(1380,6678478045741919027240),(1381,1026937276561686660),(1382,28991823952),(1383,7859128219301800099880),(1384,1121527164602982497),(1385,127008023118020),(1386,8486159873128128094249),(1387,1153054011597529264),(1388,9076838540037124849798),(1389,8389599342),(1390,1121528813467713696),(1391,1531276106215890964),(1392,95668787273879),(1393,188022327492678),(1394,114362364010641),(1395,7342691439533838475398),(1396,6510272560),(1397,3088695),(1398,53332152991766),(1399,118211392823431),(1400,25300754502),(1401,169328817643540),(1402,21475762223),(1403,46733807820822),(1404,9194225686),(1405,186922681532445),(1406,188572754436118),(1407,132506520756388),(1408,3375225),(1409,609139345632452554493869236386),(1410,1139534414608760884),(1411,1035945575193837702),(1412,2621629),(1413,1548409),(1414,1108007568553951255),(1415,130857387729111),(1416,9150476864553676038246),(1417,129757741392005),(1418,9298240002968425955524),(1419,125908377288852),(1420,228699895136264),(1421,135805055565988),(1422,188022797295701),(1423,2150190460839210870385628521054212),(1424,127001042673703),(1425,21475762193),(1426,127008023019656),(1427,62871780364728738858016904),(1428,60479448145937),(1429,8389599261),(1430,1139547060267761784),(1431,5839167541),(1432,139103590178928),(1433,1121523315975774305),(1434,132506654990502),(1435,1153054011261837488),(1436,125909249466501),(1437,9076838540037124710535),(1438,1026919682362253364),(1439,1080962877890699316),(1440,1080990365681393766),(1441,9076879075184429351078),(1442,66526963753045),(1443,1080990369707925604),(1444,1035951066376306729),(1445,1035953273653952553),(1446,9445818463005819134127),(1447,1445707161459400724),(1448,6308724774),(1449,810742502202318983),(1450,1026943867926872105),(1451,1080987062650011689),(1452,1035953266204901417),(1453,1035951067181613097),(1454,1080990369439285289),(1455,1026906484531077148),(1456,1035920280856076328),(1457,153934379532295),(1458,62128917241897),(1459,77380587521246447157895220),(1460,14905478176593420918833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692193,get4 s2692193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7a282c4ef0a09 0xb6c182465585e2 0x29660028a58860b 0x25b2178c2f10b01) (w 0x2ab40a845818b72 0x143c455891294bf 0x2cd452f8b369157 0x112c2f283b9064a)) (q (w 0x297e2db8581086e 0x119c42284fb0c9d 0x76c1c783010be6 0x4444b089c710ae) (w 0x1c7c52f8b5683b7 0x12e41f687fd03b6 0x44451385811002 0x163c18480de89f7))) (q (q (w 0x22ac1a78abd1576 0x128c2bb85b70a1e 0x2b64031893481bf 0x15dc19288c5131a) (w 0x10dc2f249358946 0x1604225817d126a 0x271e12a8a8c926b 0x160427d80df100a)) (q (w 0x2d2a06fc111144e 0x1c8a27dc111144e 0x76e40b880b03b6 0x6fc14c8a510c75) (w 0x13ec22181db14a3 0x209c14c41db8222 0x44451387ff037e 0x29444e3881a89f7)))) (q (q (q (w 0x160c2b285671156 0x37c0ed84fb0b72 0x16dc4b640df8222 0x37e06f829c83b7) (w 0x1454455831b0e05 0x1c4c2b2856712c2 0x1e341e484430b06 0xfb42db8111144e)) (q (w 0x211455444fb8e9e 0x1e4429188570be6 0x444513878d0b02 0xa7406f84fb0f2e) (w 0x13ee08889ca81bf 0x274c2f984bf0719 0x1e942c087a910ae 0xe360888a2709f6))) (q (q (w 0xe3225fc1ad078d 0x284a06fc0df0536 0xe360888a270b2e 0xedc00840df81be) (w 0x178c2f944fb8782 0x178e5a782e68a2b 0x2d22299c533040d 0x271e1f687fd14be)) (q (w 0x72e19681cb1319 0x272e4028b550f19 0xb742db870f138d 0x26ee03a89ba8e1f) (w 0x26ec37e893516b5 0x95439f84571396 0x1c3c40288750f0e 0x294c4bb878d0222))))) (q (q (q (q (w 0x1c3e06f8401053a 0xa8249ac3110689 0x1ac1a1470f8e1e 0x221c59149c7824a) (w 0x38c38948878766 0x1c8426c87229397 0x110c4e5858101c6 0xa624e9c70f01be)) (q (w 0x13743944a138c72 0x1c8c2b285671156 0x38c2dc85810b06 0x1c3c06f84431396) (w 0x250a2b2c9d3053a 0x1594150410b8216 0x131c26281248acb 0x190432288451086))) (q (q (w 0xa6402a82f28e1f 0xf54072811115c6 0x16b432848ab8226 0x13543d445ad8a56) (w 0x37c52988ac8ca3 0x1cd40bf8b669287 0x37c073898710ea 0x159414d89430b72)) (q (w 0x944125860081bf 0x37e06f838c8acb 0x19ac1c6c4e50d09 0x1e3c26b87909287) (w 0x137c3ff437986f2 0x137c3cb49d38f1a 0x139c4104a5189b6 0x22ae23588aa94bf)))) (q (q (q (w 0x2a363d384d70f51 0x19ba464c8c90ffd 0x22ac2ff4aad8c7a 0x1b0442186cb0c7a) (w 0x135c3b745ff8afe 0x23f42bf48ab8ed6 0x21ac1784b1f81be 0x1b2c360831f0c7a)) (q (w 0x1e1c2bf88650bfe 0x44458f80dd01ca 0x4417e40df81be 0x2d1a178c0170036) (w 0x13843b545ff8eb6 0x136c3d4475b8ef2 0x20fc0904b1f8f5e 0x2cde2c087dc907f))) (q (q (w 0x2d1e21984450ab1 0x49c2fd869711c9 0x2d26419812091cb 0x2d3e1738b6905d1) (w 0x1efa5aac4e30e81 0x10125b3c42f087e 0x111436646818d02 0x8d41034b698866)) (q (w 0x2db645a848896d7 0x2dbe21d84430e35 0x24125b8c4e10e81 0x2bc25b9c2bd058e) (w 0x1ef42bf8521112e 0x2114102811110d6 0xf2c1a448978222 0x2dde44b8b0096eb)))))) (q (q (q (q (q (w 0x9a43a68b21115d 0x2de607886b884d3 0x215a4a5c94b1319 0x9a209dc1110276) (w 0x117c088884310d6 0x29be31e8a6e84d3 0x1e9409082690be5 0x4ec3d88577056a)) (q (w 0x2ac25bdcb770222 0xbda5bec2c104a2 0xc4c1b480170036 0x43c5b14313862e) (w 0xc5e088892c821f 0x24b62bf82690d81 0x3845b1c4490e3d 0x2dec14f858116ff))) (q (q (w 0x13b430a8ae896f7 0x18e44854b8188be 0x2e0e22f886315fa 0xa7a5bdc11116f6) (w 0x2e0c5bd80df166e 0x1a345c04b7b8222 0x2e062c087a504d2 0xa7c5c081db0f5d)) (q (w 0x11144014b7b96f6 0xf743b44b818866 0x95412b86f08ed3 0x2e144f98796970b) (w 0x2c0642e8b00970f 0xdd61ba839b002d 0x2c5a359c6010d65 0x2e26287830d0cfe)))) (q (q (q (w 0x2652074c0e90341 0x15b44894b8b8222 0x2e3e1dc8346971b 0x2e4621984450bc9) (w 0x26dc47a8143040d 0x50e287856d0b22 0x3f247ac6110d59 0x24843374b93818a)) (q (w 0x2e561b482fa9243 0xba25cbcb7305cd 0x7a44854247848e 0x81a08ac11510be) (w 0xc9c1a241e984be 0x456236811484bf 0x5f450e89eb0cd5 0x101c029864e90bf))) (q (q (w 0xeec2ac4053880a 0x15bc25a4405878a 0xc6c20189c69217 0xb9c57a8b728807) (w 0xeec0b049c78cae 0x195c41582e682c3 0x2bd61dd8b2693d7 0xc5a593c30d0685)) (q (w 0x15fc360886b1086 0x2e6e00882fa9733 0x2e760ca819b1271 0x2e7e21d8b9913a5) (w 0xcfa5d0c0d916e5 0x425d1c34900be 0x23225d2c3b90786 0x2e5a5d3cb990876))))) (q (q (q (q (w 0x2d8a06cc12101b2 0x1adc0d687a50696 0x2e6426d8805061a 0x2e5e0f683488697) (w 0x2e7c5d3843b0695 0xd2c21d87fe8697 0x62a1a5cb771732 0x7c20c5c56f0ad2)) (q (w 0x4445c14b99851e 0x9642e786249707 0x2e9e0888aec973f 0x117c0888ab90ee9) (w 0xbac451819e8eeb 0xf84207419f8586 0x1b5e44d86d69147 0x214244dc52f13f5))) (q (q (w 0x14442294851859e 0x2c5c2b783e3095e 0x14f45204ab9861a 0x2ea60fb83570786) (w 0x10940a381a7066d 0x32422983610842 0x17c17c83e5018a 0x144419f83490102)) (q (w 0x16f455c830d0a9a 0x108420940c9973a 0xe5c1e1801b066e 0x4c06283450692) (w 0x15bc0d680fd03da 0x2af425784b70ace 0x2ae418680c91626 0xa3c14e40c98b7a)))) (q (q (q (w 0x16f455c830d096e 0x14142cd40c98192 0x6ec2b1442584e6 0x2ae629088f28ac7) (w 0x2eae40485bd105d 0x21ac36d85410b5d 0xa0c558862b0bbe 0x67a558c58504de)) (q (w 0x19c0e6419f84aa 0x1f825d6c4cb0992 0x13843f74baf89b6 0x2ece27387f69763) (w 0x15d2171c24105c5 0x1e8a2bac1990336 0x1a225dac7a101be 0x1d8c5dbc34b01be))) (q (q (w 0x2ee600c800f002a 0x1fe25ddc4e50f11 0xc8c2074bbd89ca 0x1e2c5de87ee977f) (w 0x207426a882c977b 0x2efa5e0c5ff1026 0xd417d4bbf88ee 0x115623b84549787)) (q (w 0x24ac17b87cb0c1d 0x24ae00b801b0022 0x2f1653480df0f7d 0x12cc58d856f081d) (w 0x15ec26d86ae978f 0x105423c811a9793 0x118c29285b29797 0x49c01283f8979b))))))) (q (q (q (q (q (q (w 0x225434b85fb01ca 0x840904bcf8d1e 0xafc42d4021824a 0x842ea4bd18592) (w 0x191442284c71412 0x12449b4bd38c82 0x2f564dc8121024e 0x226a4fdc57713f5)) (q (w 0xb6a5ebc57b064a 0xfe41f98049004a 0xed2024c121024e 0x198a5ecc2490496) (w 0x2bae463857f15d6 0x494139804b13a9 0x2bac14a82990042 0x1b2c31e8a090bf6))) (q (q (w 0x220c50d4bdb8afe 0x15ac2b9840e9107 0xbe417d840e97bb 0x2562c2809497bf) (w 0x288a5f0c2c31445 0xb141724be3858a 0x2486137892097cb 0x2f9e06f834b0fb9)) (q (w 0x133a5f4c1e10f15 0xca45f5c1970336 0x2ed25f6c7630af6 0x25b25f7c7a30696) (w 0x2fb43b74bf18b7a 0x2fd626c868497e7 0x148456d4bf78cd6 0x1a1e343847097f3)))) (q (q (q (w 0x2fee0cd81950961 0x3c00c832312d5 0x6544a9496b802a 0xf9c1b449538336) (w 0x25ae4a9832312d6 0x66c0ca850f0969 0x11f423f8368896b 0x66c0ca894e97fb)) (q (w 0x6540fc84b10a3a 0x29d4243494f8336 0x2edc26d8bf294eb 0x5400c800f0faa) (w 0x3c27087d497e7 0x1daa5ffc0150032 0x14fc5ff8c01929e 0x28cc3614bf397e6))) (q (q (w 0x37c48386a29467 0x2d943354bff8ebe 0x5400c800f0536 0x2dec5f64b6597e6) (w 0x300c5b28bec9807 0x30162e1896c96cb 0x1a1426a876f1806 0x14fc14d8485173a)) (q (w 0x64007801517e6 0x25ac5fe84109807 0x1dac07f873112a6 0x1abc26a884b1366) (w 0x1a8c5f687810af2 0x300c3af8b2f12e6 0x3c00c829b0d72 0x253a398cbf3002a))))) (q (q (q (q (w 0x138c3b7876b16ca 0x64398866b09ba 0x1cc629f8015001e 0x2d0a4a5c5771295) (w 0x7f40cd81970a7e 0x135435749538aee 0x54007801912a6 0x10ec4a9c53f1802)) (q (w 0x16e45ff87310ece 0x54007801912a6 0x1d6a398c7310ece 0x213c514475b929e) (w 0x253e12b82ea8ecf 0x65c26d89e50edd 0x3c39887d50336 0x1d6a0cbc0150032))) (q (q (w 0x3c39887d50a7e 0x1f545db80150032 0x5400c800f0e62 0x66c0cb86a28337) (w 0x65e00c800f002a 0x1aba0cdc579081d 0xd12269c1b909a6 0xb1406947318106)) (q (w 0x1e543b2475b84de 0x23a429084d292a7 0xbe417e88f3136a 0xba4320886b032e) (w 0x23a622b8bde89a7 0x15e40cb825509a6 0x15e40cb88e892d7 0x95c39886ba91d3)))) (q (q (q (w 0x25ac33588e909a6 0x65c17c82f70af2 0x134c2bf87d489a7 0x16cc30a85e48e63) (w 0x1062474c45708f2 0x42439c88e91792 0xba41288bdb01fe 0x1b24324886b0d26)) (q (w 0x19a439886cb0d82 0xd7c17c836505da 0x1f540cb82fb06b2 0x3942e844d389a6) (w 0x8fc29d473181ba 0x254a474c4cf0992 0x1a124a9c53f09c2 0x2f144b5c79509c6))) (q (q (w 0x134c17b82fd0a7e 0x65c1b2835906be 0x14fc2cb896a96cb 0x65c17b835905fa) (w 0x67c393876492d7 0x1a2c224801d04de 0xbdc17e8b6512d6 0xd641af81d104fe)) (q (w 0xf420cfc19706ca 0x1c9e19f83450106 0xd7c17c82f70a7e 0x67c335819706b2) (w 0x25ac21e80fc92d7 0x9fc17d82f707fe 0x174c4a7496b832e 0x20c35d80e7058a)))))) (q (q (q (q (q (w 0x2f14345834500d6 0x67c335896b0d12 0xd9426982f905ee 0x67e0cb835906be) (w 0x67e0cf829b0d71 0x174e357857711d1 0x67c3ea8bb712a5 0x134c53482f705fa)) (q (w 0x65c1ac835f06ca 0x1aee2bb8ad8833f 0x139c26e85d30d99 0xbf429f819f0cd6) (w 0xd641af82f906ca 0x11dc075419f832e 0x253e23980ea8ba7 0x64e19f81930f29))) (q (q (w 0x14089866f0011 0x25ae192870292a7 0xa06477884f0501 0x7dc108821b0319) (w 0x2c5c18686f4831b 0x2ede23e85dc96cb 0x15ec26483a3081d 0xe7c1d184109793)) (q (w 0x2cee59d8ad897e7 0x26462bd832f1321 0x5725fec51f15ad 0xa1a5ffc0c50196) (w 0x168a600c0e1059e 0x11cc2ee45a387ca 0x183e194860e9807 0x12ca603c54d0691)))) (q (q (q (w 0x30261868b170ade 0x302e13780e1122d 0x123a606c4dd103d 0xd8422948b5916a) (w 0x117c5474c0f86ae 0x304604186f2951f 0x105403181e70109 0x15dc146856f0f46)) (q (w 0x148437b805716f6 0x18fc08b87349827 0x1ae43d183e5114a 0x1e0c3d4807b16f6) (w 0x1ec460984e309aa 0x14fc320886b09c2 0x1c3d38b230152 0x1b1a609c035068e))) (q (q (w 0x11143e587a30222 0x1b1e18d87530866 0x30561948b7b0f45 0xc341a480810d8d) (w 0x137426a87830f4e 0xecc6098c150f52 0xe5c22283d08d8f 0x13b43d14c138a7e)) (q (w 0x3143938399028e 0x1ec35c81d9088a 0xc341a286f70102 0x13543d887830f4e) (w 0x14fc3d48b1f09ba 0xe641e84727890a 0x2dec3d184450bda 0x121429f8c130e4e))))) (q (q (q (q (w 0x42054c6c70152 0x10cc363c7cb0646 0x1ec42bc840f0e4f 0xf8422285ed163e) (w 0xd223e5c53f0ea6 0x1e9c18680a91822 0x1ea426e84d50f06 0x1bca608c325072e)) (q (w 0x1e9c00380a90776 0x2e0460887a909aa 0x2a63e587a316f6 0x227c35c89550081) (w 0x1cdc0d1857b136e 0x1c4459f8b1f0946 0x18c0678bc28083 0x23a45f98bc90736))) (q (q (w 0x15e456884a3131a 0xe6c4b540638652 0x33e26488e906ae 0x1904246854705d1) (w 0x115c07f885d144a 0x33c2b7840f114a 0x14fc3a9832900c6 0x23ca031c7b10af2)) (q (w 0x2c4a2a3c1410a8e 0x3ac08b84d30b4a 0x2f1a3e5cbb50826 0x254418881af0d8e) (w 0x15bc1f383e905f6 0x119439a87cb1176 0x1e0c3d3854708ae 0x1ea437b84dd09aa)))) (q (q (q (w 0x160c2dc87a500c6 0x2ed402087b10af2 0x2c7a031c53f0ea6 0x1ea22a3c53f0bda) (w 0x138c26e87a7034a 0x7dc0e7807c8f97 0x121405483d10a3a 0x1e9203ec00b0a7e)) (q (w 0x1e9c589807d0f92 0x17b455f87a909aa 0x1d4c0a3840f0236 0xddc005800d0af2) (w 0xf8418780810692 0xd1421086c680fb 0x2041a4837700fa 0x200a03ec753061e))) (q (q (w 0x2a6210839906ee 0xe0426a82270f4d 0xca436381ed0f52 0x1084054833f0692) (w 0x95c55c43d18ea6 0x20c0f386f3051a 0x2a41a347c98652 0x1ea419487c98f92)) (q (w 0xf4418687a709aa 0x13543d343d188ae 0x17b406287a91302 0x1d4c3ac814717be) (w 0x86c55e489f8af2 0x1e9c3d481b5061a 0x1e0c27184dd0f96 0x200a1e8c89f07a2)))))))) (q (q (q (q (q (q (q (w 0x1dcc4f047cb885a 0x255626e87ae913f 0x161441a8773150d 0x2a0c03187ae950f) (w 0x2ae63d983ed176a 0x25563d489550f05 0x2c4e3d484dd0f05 0xf842bc8abf1701)) (q (w 0x30543e485ec9703 0x2a0c3d784d50f52 0x1e945c0873508ca 0xa743d98579056a) (w 0xd123e4cab90f42 0x1e9c18684330d8e 0x2c8c37987c90106 0x424232885d0c82))) (q (q (w 0x1ebc3d28b810e6a 0x15e45418445056a 0xa743d087b30ea6 0x10ec3d947c99572) (w 0x1ea255ccab90f42 0x1f243d18b7b0eea 0x1f2655c87a50f66 0x1edc08c811717bd)) (q (w 0x2e0600580fc9573 0x200a5dac20905cd 0x15e41f08439177e 0x67c15c8bfe9787) (w 0x1ec32082e706fe 0x2174543833f006a 0x115c249849511da 0x2294207880301fe)))) (q (q (q (w 0x33c2b78583177e 0x15e43e4853f094e 0x2a1e3bf8bc30652 0x2c3c0e381e70cf9) (w 0x14fc54387a7131a 0x194233ec29d0652 0xecc55046518652 0x23ac1824995932a)) (q (w 0x2a1e139856291d7 0x229a550c45f0401 0xc1c40148a78a42 0xf844c8860f0efe) (w 0x1f2e21c87ca9787 0x2f0e5e18a8d009e 0x2af25e3c4391005 0x2a419f4bdf8a22))) (q (q (w 0x123a608c5ed0652 0x1ac4f84b499692 0x304e27e834913e3 0x3056186898101ae) (w 0x3fc53d806b0251 0x236a60bc3e1114a 0x17b422b8c170752 0x2f1a46dcc15151a)) (q (w 0x2c7c2a3899108e6 0x236c3d28bc30f5e 0x9142aa454787c2 0x2fbc1dc804091b7) (w 0x2f1e27e87a49787 0xd4a5e1cbc3160a 0x1ebc21882570ee6 0xddc1db83c91006))))) (q (q (q (q (w 0x1ecc5e383cb0de6 0x1dfc4014bc39786 0xedc4014bc7876e 0xc342518794982f) (w 0x11944734c198e22 0x305e1bb8c1691cf 0x1e843b9898712f5 0x161460b842d0862)) (q (w 0x25ee5e187b10f92 0x1ec44bd89070f45 0x25ee3d284971786 0x1c40578027024d) (w 0x2be2bc88a2804f 0xea422f888f0295 0x2f0c3d887c912f6 0x2c5c1868b14911f))) (q (q (w 0xe5c057844c9147 0xdca60bc37706c2 0xa5448f8c1b8ac2 0x162460ec5850b5e) (w 0x35c4b187a1147a 0x17ec427886b0242 0x1a3c34686490c7a 0xea43ce848f0d2e)) (q (w 0x1ea407f83390836 0x1774211840f0652 0x1e8c60b88030af2 0x165c4bd8485111e) (w 0x2a45e187b10f92 0xecc24540a986ee 0x108e2a387b08837 0x25ee20a888f8af2)))) (q (q (q (w 0x2c12580c1091601 0x1041e4833f0646 0x165c3e487b117de 0x1f2445a87b0960b) (w 0x118c5ea4bc38b2e 0xcd44634c1f8912 0x2fbc20c80ff0f7a 0x30862cb87c90f62)) (q (w 0x200c040837b0685 0xf9c0c5834f0d72 0x2cf4020856f07d2 0x2fbc54683290af6) (w 0x62e2cb87c90f62 0x1ab433a804b0531 0x3fc61080dd024a 0x115c231841917aa))) (q (q (w 0x1eac3ce84891372 0x1b2c2fd863d17de 0x1b0443586c3112a 0x1ec42bf86c90d26) (w 0x2a40c585970f92 0x15ec3d384d700c6 0x2fbc2a387a10652 0x165c3e487b1151a)) (q (w 0x62e1bd870280c7 0x18c3d283c9160a 0x2a3419480410a8e 0x165c3e487b117de) (w 0x1e941d48bc280c7 0x2fbc03180411486 0xdee2cb87c90f62 0x261c1f9855d0b5d)))))) (q (q (q (q (q (w 0x1b0444a886b086e 0x151c3d0857f0d86 0x143c1bd85550a42 0x1ec45f7804100c6) (w 0x10422a3c5970f92 0x14843de86ad81fe 0x200c1d187530d8e 0x143c1bd85550a8e)) (q (w 0x1ec40318bef0082 0x23dc37185970f92 0x165c3e487b10afe 0x3fc31a85b28a8f) (w 0x15fc360886b0f7a 0x151c4a885670ade 0x143c1bd85550a42 0x1ec45f7804100c6))) (q (q (w 0x200a020c5970f92 0x1ec2031c47d08fe 0xdee2cb87c9118e 0x200a2a3c1170d71) (w 0x18d63a986c7171e 0x106020824506f5 0x1bda015c02b05dd 0xcfa1bdc521161e)) (q (w 0x23de222830d0d8e 0xca4251823f099d 0x14de29b853b0af6 0x2312546c4651601) (w 0xd5c1ad4b0197e6 0x104445d854686b7 0x2c1622b84650e6a 0xfc259ec0a90939)))) (q (q (q (w 0x188a5c7c0e505b6 0x2372060c41d0182 0xc9c593441d94ae 0xcac4bd462380f6) (w 0x842e8497b87c2 0x28241648a45120a 0x182c17382e91496 0x1ba432085f30c7a)) (q (w 0x1eac3ce883510ba 0x3fc02280410f66 0x115c4bd81190e6a 0x182e1f0888f01d6) (w 0x165c483867d0b85 0xf42447c7c90f5e 0x223c3d78b1300fa 0xf4607b8b7880fb))) (q (q (w 0x15545ff821f0a3d 0x20c0f783a3030e 0xae40a28abf081e 0x278440186c70c6a) (w 0xc3c05484350d72 0x1c541e882b307fe 0x13643c1860b1266 0x15e41f087530f4e)) (q (w 0x16f43e485850b2e 0x61e3d4890700fa 0x114c5c984210bb9 0x3241a483810062) (w 0xc3430583d10152 0x1f242cb85791302 0x31417c40a98b7a 0x3260578759028e))))) (q (q (q (q (w 0x241c03e80a9030d 0x2a41fe8c108153 0x200c21a889e830f 0x7be3e480af065e) (w 0x14bc14681b914fd 0x108439a8803073a 0x61c15981ef00c6 0x1f42de87a50152)) (q (w 0x1f61f087c9120e 0x23e2054c1190a8d 0x5f43b9413d827a 0x61e24484650e6a) (w 0x2e020f7c4650911 0x1f4211421f8026 0xe762c2885080fb 0x26da1e8c2410a75))) (q (q (w 0xcec31944238946 0x128c0f381ed099e 0x84c5b5433b8aee 0xfa408d42138556) (w 0x151e070871c8557 0x15a4193876d162d 0x24ea305c583000e 0xb2c38d463587d6)) (q (w 0x12c410e82908f07 0x172417b421d8362 0x67c34a45c98966 0x17262e481b30d2b) (w 0x1de2401ca330afd 0x3d40214779832e 0x223e23688f290a3 0x23ce07780f50d29)))) (q (q (q (w 0x24ee3c480df0f15 0x1fe2189c313095d 0x87a4bdc7e901be 0x26de1f183ff086a) (w 0x1b9c172894517a1 0x19ec4af8649017e 0xd12373c5850d06 0xd22519c2f905ee)) (q (w 0x49a522c3070786 0x65c5984b1381c2 0x2c9e5c783f8832f 0x166a598c3e90d71) (w 0x82e16482e50416 0x2dae21684390d99 0x277e16589df05c9 0x5da4e7c3d5139d))) (q (q (w 0x12d43bc4b79826e 0x29465288b40896b 0x2e425a0c43b16cd 0x9ec09e4b678876) (w 0x2e062bb84c8827b 0xa24a7c3e7129d 0x65c0a140299306 0x260e1978bc88287)) (q (w 0x2f1a55cc57b1571 0xe6460b4b8f8782 0x1ace27886b29723 0x24aa4a5c4a31295) (w 0xd5c4b5492b86d2 0x26ee12989ba92d7 0x7ce12781f317b1 0x1d02067c577019d))))))) (q (q (q (q (q (q (w 0x2052127c74309ae 0x20ba5e1c81f09ae 0x136c40f4bc789ce 0x2f5607387b29793) (w 0x2aa5eccb7714a1 0xbfc2d0828109fe 0x20ba055c2c5109e 0x9b452c42819792)) (q (w 0x35c07280dd043a 0xc2447e851d0222 0x18f40d688e30962 0x136c36088430d96) (w 0x1c6414084a3105e 0x2f5447e471981be 0x1c6606f857f0e32 0x27d2471cbd912e6))) (q (q (w 0x13409248fd8222 0x23f407280dd05e6 0x4444328837071e 0x1b2c2fd85ff0972) (w 0x23f62bf86c11086 0x22541ea80d70b99 0x6b42bf86c3109e 0xf545bb8b1f07e6)) (q (w 0x1c642bf86c3112a 0x173647e88e317b2 0xfc41f98a2b0055 0x1c661848bde8057) (w 0x4b40f2820f14e1 0x213c44a83d5069a 0x2f6a096c57f0d86 0x26bc361420f8592)))) (q (q (q (w 0x6cc0458850869b 0xae05f802a90a3 0x219441b89e30805 0x17ec2e683c907aa) (w 0x210c36188950d96 0x29c2201c57f0d82 0x22540f2812d0952 0x4b62bf86c3109e)) (q (w 0x1eb20f2c1110805 0x4434a44039212 0x1dfc184892a8953 0x173629f860f17ae) (w 0x167241bc1f713d9 0x37c3ef45878b0e 0x2432432c7ef0b3b 0x238e0938125021a))) (q (q (w 0x12ca43dc2cf10f5 0xa9414a48fd8622 0x1e54199889a854b 0xe041f182fb002e) (w 0xcce25183ff0b46 0x13fc435879f0aa9 0x1e7e173897d0c82 0x28ec2d7489b8b0a)) (q (w 0x1cc0728b189213 0xbce32782f3017e 0x213c05f820b11b9 0x2b8c341867b0c92) (w 0x6ec0df81bd05e6 0x80414c846b08ce 0x48a0ddc11107aa 0x158a091c07301ca))))) (q (q (q (q (w 0x9d4139855f0416 0x37c1a587e0837b 0xa540de829885e7 0x84c0bb41bd800a) (w 0x158e46f813502ba 0x193e3cd834b0f11 0x1faa33dc1e7068d 0x1d2c40784391366)) (q (w 0x11ce23c847308ee 0xdac1a384310d8d 0x1c2c4f583cb0106 0x95c125846f08d2) (w 0x190437482e90b66 0x20a451088450c7a 0x1f5e13787810fae 0x278e2208431101d))) (q (q (w 0x291c194856f0335 0x1f5c2908523103e 0x2134417827f053a 0x278c35e47d788e6) (w 0x177407f80d293c7 0x10e451687ea8bbb 0xfa403d835e93d7 0x1b1c5df8035068e)) (q (w 0x177440c89eb101e 0x9fc14e826f0f02 0xfa445d835e8bbb 0x2efc1db874b006a) (w 0x1af44f187d70646 0x11cc2bc87810bba 0x6460c8874a88e7 0x1a7431e86e5154d)))) (q (q (q (w 0x11cc3d945dd8d3e 0x1faa239c79b0536 0x34c3aa86bd087a 0x44414d87b304de) (w 0x17e43cd84730ff6 0xa6c3d9866f0c76 0x11ce3cd84730ff6 0x203a34ec1ed1271)) (q (w 0x148446c469f8872 0x2114435828d052a 0xba446886410372 0x10b421c880f064a) (w 0x3034088847304aa 0x4240c846e588e6 0x10b434f419181fe 0xf8426e881f1322))) (q (q (w 0x1a7e23986e50ff6 0x2054305842d101d 0xf2440f843909b2 0x1a7c4178bab12da) (w 0x74414e84850f02 0x115c53c460b88e6 0xca42b7819b0322 0x64623981d10cca)) (q (w 0x1a2c0bc80cb02ed 0x132c196809f0482 0x6042bb84cf1296 0x2cec1d240cb8946) (w 0x273c18d88e91702 0x128c59c80cb0372 0x182c3f5847303a2 0xcfa065c1810aee)))))) (q (q (q (q (q (w 0x32c4e642418316 0x1e1c3a5870b08ae 0x1fec08888751376 0x137440f8191053a) (w 0x14fc30587eb03a2 0xd1a065c47304aa 0x18ec18d85f90852 0x6fc0888299139e)) (q (w 0x21341e4881f0ff6 0x32c4178bab12da 0x182c3f58473090a 0x64622086c68197) (w 0x11360b984210899 0x11ce06581e51061 0x11ce2398a531011 0x2342305c73112e9))) (q (q (w 0xc9c1a3469f84a6 0x122422c89fe8dcb 0x1d561968ac288b3 0x34a3c3c1d10539) (w 0x1c3a3ebc2bf04e6 0x273c076470f8222 0x494090804b009a 0x600080030222)) (q (w 0xa6414a80550bc1 0x42f988451086 0x92c16581f50be2 0x1c3c36f82e905ce) (w 0x712000c1110fae 0x92c494861110b2 0xa5436f82e90abe 0x211443586470532)))) (q (q (q (w 0x1f5c3d585f30bf2 0x92c03b40038f92 0x2fc475404b84ae 0xa544a9838f0abe) (w 0x23ec44a884f0226 0xba43208643108a 0x4943eb879d0096 0x400180210242)) (q (w 0xb2c08887870f56 0x2842026c7c90592 0xba202ac8451086 0x13402a86410096) (w 0xc01081250fae 0x4443c387ab0002 0xd52001c7c90592 0x213c281838f0b0e))) (q (q (w 0x2f4c4be88fb00aa 0xb9c2af86410c86 0x1eac000800301a6 0x608887c90f3a) (w 0xf5410086e70811 0x5fc44f40038222 0x45422b8735167a 0x1ebc2de87c90402)) (q (w 0x1a9427540018002 0x9940f4404b8cae 0x442687a2809b 0x2412076c95500ef) (w 0x2abc3b941138e62 0x1e9c18884d305ce 0xd24328832b0646 0x1bcc1e58083068e))))) (q (q (q (q (w 0x16bc37486491646 0x161433e86f701da 0x43d180770f5e 0x2041a440018f92) (w 0x170c2c140778622 0x43e4859701db 0x2ada08ac53f0af2 0x119451241e98102)) (q (w 0x3fc054873503de 0x29aa054c0010f4a 0x2a420981ef88ae 0x1f2400087a50b0a) (w 0xcac35c83e90af2 0x16145828a6a8153 0x1f2400087a50152 0x239c03187348153))) (q (q (w 0xea45d283e7081e 0x1f242bc803511da 0x7ba031c0010f4a 0x43d287c90b0a) (w 0x18f44358c1c83df 0x7d634b868f0d1a 0x23742ee81c10985 0x61c37983b1123e)) (q (w 0xfc250813902ba 0xd243d386c70076 0x123c1d4807703d2 0xae4164846303ea) (w 0x24c45358a050e2a 0x3fc08d893313c2 0x1e743d587530826 0x1614005800d0af2)))) (q (q (q (w 0x1e943e4807d0f42 0xca43d4831b0002 0x1ebc040806303de 0x7a201dc0a9022a) (w 0xea01fc011174a 0x18c191803f07ce 0x2a404081150f5e 0xfe2328a6a8077)) (q (w 0xfa01dc03b0539 0xcc49c40638b0a 0x1f2203ec56f0dea 0x1e9401d87a31542) (w 0xf541f840018002 0x2a602087b28077 0x8432a411595b6 0x117c2f441878816))) (q (q (w 0x1e9402087b303d3 0x1e9a0f7c0010f62 0x1ecc29f8a3506f6 0x4c42a941f58082) (w 0x7d43d785c104cb 0x213c290896909fe 0x1e8c2bf86c315b6 0x1ec402087b303de)) (q (w 0x42410741ef8002 0x13fc4b441f585ce 0x1041e487b30aaa 0x1b0c324884f1342) (w 0x1ec40f7857f0d96 0x148408a40418002 0x10600087b10082 0x4560f783c11279))))))))) (q (q (q (q (q (q (q (q (w 0x83e08886c50d95 0x2a42cb81151831 0x2a602080010f62 0x23a403b8b31177d) (w 0x1e8c2bd81a3171e 0x128c05487a103ca 0x43d88b3f0e22 0x10458f804103de)) (q (w 0x1e8203bc0010f62 0xc943d181e50f96 0x7bc00087b10652 0x1ec40208b1f00ee) (w 0xda436340018002 0x1de07187288083 0x1b22054c5bb1201 0xe5c53441159352))) (q (q (w 0x10fc2178a6883df 0x1b2c32481f486d3 0x19c1a241f58afe 0x253c2e9801686f7) (w 0x154e251864c8a07 0x1d922cec34b0b39 0x1a1223ac47508f6 0x1d922e9c119022e)) (q (w 0x34a2f0c47f08fa 0x34e57e845f10c2 0x5ca058c0b1074d 0x5f42f081550ba6) (w 0x55604f808b011e 0x10f440a8aa10ff9 0x8dc05c45d38892 0x17c0584237877e)))) (q (q (q (w 0x5542e987ee8163 0x1fbc09e8a5a82ab 0x4de09b81731542 0x4dc2f08aa10fdd) (w 0x112421e88150ffa 0x2343b58155040e 0x10d43b280a10116 0x4de0ac808f02fa)) (q (w 0x1b8c4a084571639 0x1ff406f88150296 0x1fbc09b87df08ea 0xada09ec08f0bc2) (w 0x1a142c9827b02b6 0x27c04d8765040e 0x23c046876b0142 0x289c3fe41558116))) (q (q (w 0x46402d87ef046e 0x81c07f87650d0a 0x2de40bc8139026a 0x5f43b5815502ee) (w 0x1f7c045808f011a 0x1fba0aac13d026e 0x1a43fe811914a6 0x2c405c8397077e)) (q (w 0x81c171823b046a 0x70419040698ed6 0x26ac571885b0c96 0xdcc4a0820b0532) (w 0x1b8c324863d109e 0x14842d786e90dc2 0x8041df8467074e 0x294c40a87fd0b0a))))) (q (q (q (q (w 0x4643f780df07aa 0xa8c03082b101fe 0x20341c3806903fe 0x1ff2022c0450f82) (w 0x4dc3ef8a530862 0x4643f7808f0eca 0x1143b2813902e6 0x4dc3ef808f02fa)) (q (w 0x1160468155027a 0x22e40ad829b0071 0x204c0458685019a 0x1fbc52987fd03ca) (w 0xf2c572878e80c3 0x16143e0880d0376 0x294c3fe80df102a 0x184413829504e6))) (q (q (w 0x5cc07f81170fde 0x1a1405e88df026a 0xc643ef817d008a 0x4f4045808f026e) (w 0xabc0ac80d4808b 0x1d94103868507d6 0x28404f809b02d6 0x22c0aa804502da)) (q (w 0x1163b5808d011e 0x10dc030c9731029 0x3c43ef80ef0002 0x2034c0a10eca) (w 0x112c40a408b92e6 0x1f7c034808b8116 0x1fba034c0f101de 0x1b4447c886b0296)))) (q (q (q (w 0x20543fe892710ce 0x57415c82d7155e 0x1dac050809f00d2 0x1a609a804502fa) (w 0x2dc1bb83990ec9 0x1dac0ae82130842 0x113406f87ee8137 0x5f40b984750bc2)) (q (w 0x3bc3ef808b0fbe 0x1a40b9809b01e2 0x1a609a804502fa 0x1ff2045c3bf155d) (w 0xae405b808b01a6 0x45c5ff85630fde 0x1a407f816d02de 0x1a6022817d0ed6))) (q (q (w 0x5da045c2b901a5 0x1ff455780a108f6 0x3fc08b87ef0116 0x22e034813502fa) (w 0xae404dc45710dd 0x27c16b881502ea 0x1dac0be813502e2 0x182045c0690116)) (q (w 0x2843b287df0896 0x5c4210800101e2 0x2ffc439815d02ea 0x5f409a80690116) (w 0x9d45434045808a 0x117c1c8805280c3 0x1fec23987ea80a7 0x22e4dc893680d3)))))) (q (q (q (q (q (w 0x2a6a04fc0f710ed 0x224c25240b18f8e 0x259a05ec26f10f6 0x247c35940d58ac2) (w 0x2a542ae8a6a826f 0x10ac34a413d88be 0x70450d82308297 0x20d20aac22b0a56)) (q (w 0x2c5a0acc4a50c72 0xc9c19f415b962a 0x5ae45885fe82bb 0x941b6810d0711) (w 0x123c09383d907ae 0xfcc57d84890242 0x225436585fb01c6 0x15fc36486930d86))) (q (q (w 0x3460688b1282db 0xe9a0b7c3290069 0x1d8a0bac32308ee 0x1c6a0bbc75f03ca) (w 0xd7a0bcc71d03ca 0x39c3f041bb8062 0x84e17987f083ff 0x1fba115cbe70fd9)) (q (w 0x18b420742318b3a 0xcec194853707d2 0x128c0d18577033e 0xa3c1998abc8347) (w 0x15dc0d2830d1672 0x18d400d42358946 0x69e1f581a6846f 0x25fa151c9730fcd)))) (q (q (q (w 0xc5400842af8b0a 0x2dec2dc87ec856f 0xb8e065880885af 0x1222179c0df0fd9) (w 0x15bc59d431590fe 0xcbc23b89910822 0xcce16486008643 0xca4452856f019d)) (q (w 0x1c6c06f871c8713 0xe5e27187ee8723 0x21dfc329019d 0x15bc45243d783c2) (w 0x1104218801087b3 0x280427f8156889b 0x23bc2ef86430db6 0x1d2a0abc2c50b0a))) (q (q (w 0x25cc1eb446188c2 0x1c6c07a87d888eb 0x158e45e883488f7 0x164e1a385490d55) (w 0x263435d823f00ba 0xddc19f459d8946 0x3cc14845d3860e 0xdd41a345e184f2)) (q (w 0x16cc31c886286eb 0x103c20a845701fe 0xca414685210b67 0xbcc3ee45e98aee) (w 0x2eb44a3859c85e7 0x17c64b684a30aee 0x1414a80610531 0x6c2698bc480c3))))) (q (q (q (q (w 0x10fc21d8011002e 0x184615c809489a7 0x27ba316c45f10a5 0x3fc102463593b2) (w 0x1992102c415051a 0x45c1ad43d987b2 0x112438e4639881e 0x78455588048c9b)) (q (w 0x10040ed896d0b72 0x115c1ec80ff03a6 0xa6c332856f081e 0x1e32328c5770652) (w 0x25b42dc865102ce 0x103c22b83d901fe 0xca414d86650ade 0x289430a46518aee))) (q (q (w 0x13b4574898f0c2b 0x165c06f845f0222 0x163c13c81a68cab 0x72c29a8bc50d2a) (w 0x2b4459c85f112a2 0xbcc0ed829b0946 0x69e4b685b90ca2 0xbcc0d3865503c1)) (q (w 0xa6c2dc86511276 0x8dc10341a792da 0x170c2a987190a62 0x1a8c35d8279073e) (w 0x128c59c87630aee 0x72c196859c8397 0x2a843c581e115a2 0x1a44b6829b090a)))) (q (q (q (w 0x27ea0e5c001034e 0x1fdc1cb82f38b3a 0x4d40bd43978f16 0x26fc14c873d01fe) (w 0x132c0dc823d0476 0x20d42d784570a42 0x25e4320884510d6 0x128c2f88b3905f2)) (q (w 0xe5c19684e30fde 0x9542c289df0e3a 0x1fb43c58bf10fee 0x15dc4b6829b0ec6) (w 0x190211dc1a700d2 0xbe21cbc11100aa 0xba2265c44d155e 0xe5e12a831b072e))) (q (q (w 0x1c0a27dc4fb0069 0x13ec0cf87e50882 0x23345aa41398272 0x4d409c419f84aa) (w 0x5c41e8828c826b 0x16c02c805d12d6 0x4e627d8acb0fca 0x21401c86110089)) (q (w 0x2b2c09c88f305fa 0x5fc09a843109f6 0xbcc0678571033e 0x8ec034829b072e) (w 0x69c4b685c30396 0x2d7a01cc2550002 0x277c39040458596 0xa6c1798045012a))))))) (q (q (q (q (q (q (w 0x40d3806912da 0x1092022c03904aa 0x21ac4278295128a 0xb943208643108a) (w 0xa04ac585000a 0x25416587830e4a 0x119c23580450636 0x1412a80390402)) (q (w 0x8ec08881a700d2 0x25aa001c0010396 0x90201cc32505e6 0x2584394404585e6) (w 0xe4022831b0996 0x26ec38383cb0eaa 0x44414d80030fce 0x170c3bc81cb0476))) (q (q (w 0xe00081a712da 0xe209ac2cb1151 0x10c42ac4039876e 0x4d438984410072) (w 0xa6c2e180030f12 0x8ec0d3806912da 0x1c0a001c0010396 0x48c0de403985e6)) (q (w 0x190436885f30c7a 0x44457180550d06 0xc6c022413987aa 0x26ec37e83cd0272) (w 0x16f43ee88010f1a 0x1a44b6829b0006 0x72c11d8111034e 0x48c03040038002)))) (q (q (q (w 0x1ad45d2816e808b 0x46408b847d0b86 0x152431e820480c3 0xd6c41a80390dd2) (w 0x18417184570b86 0xca4332856f081e 0x59a030c3d90aee 0x103c22b83d901fe)) (q (w 0xca414d86650ade 0x90c05b41238aee 0x2da0b3c7c50a76 0xa345708151047a) (w 0xdfc02d808502ce 0x13ec56983470072 0x1dfc1908493092a 0x103c091806117e2))) (q (q (w 0x199419483d90ade 0x25b414d81a70006 0x12aa001c0010aee 0x2e1c46840398222) (w 0x10e4216801680c3 0x10b400d41238006 0x10e45f881230d2a 0x48e000800310f2)) (q (w 0x1e3c39082cb1079 0x1b84324884f146a 0x28c0e641518dd2 0x2422051c28d074e) (w 0x16bc0a887290596 0x28c29081518b0a 0xa6c0428491087a 0x160411a80cb12da))))) (q (q (q (q (w 0xedc1a38bf10ef2 0x10f40a840a3864a 0x28c02e828d0a42 0x48c1db8325068e) (w 0x160411a80cb10f2 0xa6c0018bf10ef2 0x1f945cd40a38002 0x42091c3c1076e)) (q (w 0xbec35d8439064a 0xf8c1f281230c6a 0x2fc43bc80a30ade 0xc000829b0aee) (w 0xb8c23087fa8147 0x4422285c28247 0xa6c17d86bb064a 0xf941f1856f12da))) (q (q (w 0x27641a241518ef2 0x15245594167865a 0x445ca416f8786 0x48c4cb888c82e3) (w 0x1fc0c480a70562 0x1a8a03fc52100d6 0x14c403f868b1542 0x1c7a03fc11d00ae)) (q (w 0x47617180a78dba 0xd240b8844700fe 0xc940ed848102de 0x59c35d81510636) (w 0xf8c1f083e507f6 0x15dc4b6829b0ade 0x1ad45d386a280ff 0x54618d85a30247)))) (q (q (q (w 0x2bb2091c31b0245 0x47414d8be901fe 0x10cc21a84270bae 0xc1c18681230036) (w 0xc94194832d02a2 0x54603f88790636 0x5be21984350239 0x6c60786ed16ad)) (q (w 0x1e3418687fd02de 0x168c18385770536 0x178452081b6833f 0xae41dc852f034f) (w 0xa6c4b689e10b86 0x67c22485a305c6 0x168c183816f0036 0x8242a286b2833f))) (q (q (w 0x2d44111863f0d52 0x734374848b11a2 0xa3431e8a250372 0x6c1c383a3040a) (w 0x45c22b84210e66 0x1e2c1ec85ed01fe 0x15dc14d84b903c2 0x168c18683070026)) (q (w 0x6f6450879a836f 0x6dc0e5c26910a9 0x67e0a8807f033e 0x108414683751649) (w 0xf642f6816900b6 0xbcc0f0878b0cd6 0x15dc43c896d0536 0x67c0a8807f0396)))))) (q (q (q (q (q (w 0x5a600080030146 0x1fb40dc811100c1 0xee41cd85ed051a 0xddc00b83990776) (w 0x1cfc0c483a480c3 0x14842e1888f0892 0xf641468b350fda 0x16c02e801704a6)) (q (w 0x1d541a383070dfa 0x5bc3c68061067e 0x5440cf81690d6a 0x25b414d807f10f2) (w 0xe05180030002 0x1c7202ec2550129 0x85404840618596 0x12a203fc0b9016a))) (q (q (w 0x44409e4091802e 0x2abc2188090812b 0x6c04840a38882 0x2d629281408123) (w 0x28fc1ca83af0eb9 0x157432e8294827b 0x28fc4ea41518ac2 0x292c1238a09072a)) (q (w 0x14324863d0bf6 0x2254422895a82d3 0x5c20b7c5f50be6 0x1b7438e4171802e) (w 0x14120cfc7fb0313 0x39418241b78a4a 0x91c48241e181ba 0x92c2a2841c840b)))) (q (q (q (w 0x123c1748bcd04a2 0x190c0028a0f075e 0x49a10ac6e10d1e 0x92449440238046) (w 0x40c08687c70b8e 0x48417482bb024e 0x26c414281a1041a 0x23bc2fc86411082)) (q (w 0x1431b863b108a 0x2dec3f780e704de 0x307a106c00304fe 0x191c44a84c70d26) (w 0x89417486430c8a 0xa4c504810d0c26 0x12e414281a110c6 0x1fbc073826f000a))) (q (q (w 0x686001827f16f6 0xb0450d81d50bcd 0xb9c15d82e9024e 0x7320eac26f0526) (w 0x14d44c681e316a6 0x78e001827f073e 0x10dc112c44b0121 0x8ee14583f4846b)) (q (w 0x115c07f861511a5 0x16cc20784150372 0xca4067856f0bd2 0x1f6c253826f0aee) (w 0x1f9c001827f16f6 0xaec48b424383b6 0x90e2248242848f 0xa2e21984450121))))) (q (q (q (q (w 0x234a158c91d0e39 0x16cc2f481b90a86 0x12e448e8729143e 0xac41f0826f0aee) (w 0x9fc5bd81db0486 0x247438d42b18006 0x90e00182430562 0x18f425242b1966e)) (q (w 0x24745b142e58dd2 0x90c158896d0b72 0x260c14542438006 0xb5c3fe83e10946) (w 0xc13f896d0b72 0x247400142b183b6 0xbcc224872085e7 0x10cc5928a6885e7))) (q (q (w 0xc344a8833b03c6 0xc13f8b7b034a 0x2b4414e84230946 0xc13f82b105e6) (w 0x2dec29b87da8563 0x2b44001827f03b6 0xac43ef85810fba 0x19ec4c642f38486)) (q (w 0x2b44179832f0736 0x1f7c2c087dd053a 0x2dec12182b10fb6 0x8ea121c00304fe) (w 0x18cc0dc829705fe 0x78c4c683d301fe 0x9bc197898317e6 0x108c251824301ce)))) (q (q (q (w 0x14dc001827f053a 0x2d0a0f1c1db15a2 0x12e40dc85e70446 0x23bc2fc80228447) (w 0x234c31b863b04ae 0x40c086822312ae 0x2df4516884b0576 0x7440f187f30fee)) (q (w 0x142bb84a3053a 0x76c13f8b7b04de 0x8e121800301ce 0x21ac2fc864303a9) (w 0x684315863111de 0x12e4425820d021a 0x8c3f9824301ce 0x686001827f16f6))) (q (q (w 0x8c1f681db0711 0xc42580ff0342 0xe6411a40238486 0x17a420781e7068e) (w 0xfb40ed83bf0ade 0x1c7c1948577053a 0x90c13f82d7123a 0x1604011800312da)) (q (w 0x1cdc0d18b0e8343 0xb5c402829d0342 0x76c011896d0b02 0x164a011c00304fe) (w 0x2c3c4f3833b038e 0x6864b6832903a6 0x25b40d1c0230b85 0x25b46038abc83a7)))))))) (q (q (q (q (q (q (w 0xc13f829d0676 0xce42a489fa83ab 0x78e13d823683b7 0xd1c09180191606) (w 0x144c0ea81db0c6a 0xd3c14e833b0e6e 0x25b40d081d30e32 0xc13f85770946)) (q (w 0x4740e5819e83a7 0x20fa0e5c023086a 0x67e0cf811108be 0x72a0eac9110e3d) (w 0x15241a341db8652 0x76c5c084cf03ce 0x25b4001827f053a 0x74c18c81a30aee))) (q (q (w 0x68e00d800d12da 0x15dc1ff82190d35 0x2cbc3f641db87d6 0x13b43ed420d8fba) (w 0xc011806912e6 0x88e4b987da8433 0x8de4f281e71649 0x8661068b330431)) (q (w 0xc13f829d046e 0x6c0f181a303b6 0x152438141a38aee 0xca410c41db9702) (w 0x74c01185c303b6 0x170a0edc00312da 0x4720f1c0230a92 0xf8c04f81e300ae)))) (q (q (q (w 0x204008830f0692 0x8c194832d0246 0x9fc14e81a312da 0x28ca08ec1db0006) (w 0x133c0e481e71326 0xa740ed811d17d6 0x15dc001827f0346 0x48e31a8ad8823b)) (q (w 0x25b408e834f0b85 0x46a08ec0230aee 0x68e452840f08fa 0x8c03482230005) (w 0x78e13f878683b7 0x1a40018aa10419 0x1cfa0edc1db0046 0xb8c2f2847d02b2))) (q (q (w 0x83622b80230006 0x1efc23e81590e75 0x115c01180030fd6 0x17ec52e834482b3) (w 0x121c53a869705fe 0xe64106815901ce 0x1c0c07f84570752 0x76c19488a5081e)) (q (w 0x15bc0e980030aee 0x79c14e4159823a 0xe8c1cc828d068e 0xca4207800304fe) (w 0x108417841d38aee 0x15dc194840f03a6 0x72c17841db8ade 0x56608e815903b6))))) (q (q (q (q (w 0xc9459a83b90cf5 0x201455087f68397 0xc13f829d0396 0x5660ac811d03b6) (w 0x8c0ac853f1809 0xb8c5c187fa82b3 0xc08e81db02b2 0xca40cf411d8046)) (q (w 0x35c2e984470636 0x47401182e30566 0x1fec29084ec82b3 0x5642b783e100ae) (w 0x229202bc02305c6 0x27941ac856f0c72 0x18840f3808100f6 0x15dc02b80690652))) (q (q (w 0xa740118781023a 0x2b4a02bc00304fe 0x218a08ec30706ee 0x15a0acc5850cba) (w 0x276a02bc003029a 0x148412287e70b7a 0x24840ac877701ce 0x8c06582c50222)) (q (w 0x16f40ab419f8006 0x67c3ed87f71082 0x15c0658003058a 0x15040ac41578046) (w 0x213c3208be50b0a 0x4443378637108a 0x8c02b80cb0006 0x1f6c0738ab082b3)))) (q (q (q (w 0xc162815702b2 0x55e01180570196 0x228c31b87670e41 0x1c7406b866f0872) (w 0xb145f8843d1562 0x8c02b80cb123a 0x10f439440238006 0x2fc448e802302b3)) (q (w 0x8e001805702ae 0xf840e98bf10121 0x47602b877f023a 0x33c0f3856f0bd1) (w 0xc13f8bf1053a 0x13ec0d0811d1596 0x8c19480570efe 0x8e1e080908007))) (q (q (w 0x2bca02bc2c51561 0x4762cd80cf9122 0x47206dc0db1091 0x28d208ec0e1059e) (w 0xa6c00041578da2 0x68612282ae833f 0x21f411c81f717f9 0x72e1e487030f5a)) (q (w 0x74e1f481170825 0xe420edc9730195 0x160c2bc891d0886 0x76e0cf81db0b72) (w 0xb8c5b782c304d5 0xa6c00081110eb6 0xa43f341e7890a 0xad406585830b7a)))))) (q (q (q (q (q (w 0x1f6c2bc829b0002 0xc0ed87e103ce 0xa6c0a6800083b7 0x79c21d82e283cf) (w 0x1b920edc48503b6 0x2bfa0f3c0910fca 0x7de1e18309172e 0x1fc2106c4d50ffd)) (q (w 0xd8c0a0421989aa 0x2c020a0c5230b5a 0x14e2111c6c708fe 0xc52017c02f0472) (w 0x36211bc52308ca 0x94415282d10386 0xb9c43182990496 0x192431e85fb05d2))) (q (q (w 0x1ac42886f08477 0x4945918713053a 0x17e432080d90622 0x18ec42281c30382) (w 0x157c2ad82950986 0x1e3c11d86e90b5e 0x45c33585dd09aa 0x1e4c3c282370e66)) (q (w 0x1e3403280ff0636 0x16dc3cb85230b72 0x1963cd80030f22 0x3662bc83e1177d) (w 0x2841f4802f05f5 0x1b1c23f8abf118a 0xbe202874f0ab2 0x106a11bc2e50c7d)))) (q (q (q (w 0x70414c423b944a 0x7040e181128487 0x2bec3fa80488227 0x70e3c987131396) (w 0x94602785ed06f1 0x22ec20881170cd5 0x26044f4426b956a 0xa3608b841084f7)) (q (w 0x1e2214bc77f09f5 0x4520e1c4630386 0x3dc353411588ca 0x2934268866a81ef) (w 0x9ea14dc3e10566 0x1f943c6427b8a7e 0x16c3998341151a 0x172c2ac429d91e2))) (q (q (w 0xa74335829b0062 0xf84207896309a2 0xff413d429b9582 0xf8420784210536) (w 0x9ec2bd8a5084f7 0x18f4554427b8a7e 0x278214dc6cb0d82 0x214ec597037a)) (q (w 0x6f416280f981f2 0x25c43cd42a58b2e 0xabe1f082b301ae 0x1e6c15789730f11) (w 0x18f433188d0855f 0x16bc00f86e90f8e 0x237448f866b0382 0x23fc16482bf1176))))) (q (q (q (q (w 0x281422b8a9b08c6 0x1e14501829d13c2 0xc3c8836b0f26 0x1cca158c0010b0a) (w 0xac43cd806380c6 0x1222157c79b055e 0x191c34982b18da6 0x1e4216bc2a505ce)) (q (w 0x61a172c0030eea 0x1a342fd88430ed2 0xf6c3c984890d2e 0xc3c8836b0222) (w 0x61e15786d30f16 0xabe2fc86470905 0xac2055c0ab135d 0x1e2c43488950d1e))) (q (q (w 0xbce564829c8563 0xcc417943058232 0x2edc2ac847f0822 0x161401f8733060a) (w 0x61c3cd89730002 0x26c0a342f38af2 0xb9c23285628137 0x2b3c3ad8000860b)) (q (w 0x3fc18287330232 0xbcc3c482a50136 0xb5c3c4409b8f36 0x1e6c04d80d70562) (w 0x161460d82928137 0x213c51e85890226 0x1a5c34786490c7a 0xc3c887930f0a)))) (q (q (w 0x217c32489a0854b 0x166439986db11fe 0xdbc3788585007e 0xa942478a9f0752) (w 0x28ba152c9a71396 0x1d3c5db85590d8e 0x1eec1b68b488563 0xfc39982b101fe)) (q (w 0x61c2bc82a50b0a 0x284c2d7403f8f36 0xb24300891f0382 0x280c23189e106aa) (w 0x3fc3eb8585140a 0x1e443c987850562 0xfc03185790006 0xfe3cd81870f12))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,2040039),(2,67),(3,125908377272518),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,18790662149),(17,1080987620258488526),(19,10331401704357599756293),(20,68727060881461),(21,567654133250253927688188317675075574317134),(23,2743318368711237723819623905636292868787191848),(26,13960265861),(27,7674566192526900969608),(28,14362591255),(29,186922815889476),(31,76171514082660824755478568),(32,981902930092851399),(34,93702081674243331087212566),(36,102769025321353052179496980),(37,2434166483047298137000809954033704),(38,1085469776657268881),(39,1085493418707820751),(41,63477573692331231921579323170702901324),(42,227054990180374),(43,68727060471828),(46,37783101232484671511928854),(48,963856090553565245),(50,636376443757952732354340421672),(52,138552828133500),(59,1080949679992774677),(62,69218862436280206116585609),(63,515044717463179285298995593348),(67,68727597834343),(69,102762605831897403118223366),(72,131956026753228),(73,47522051017481405818504279895360806916),(74,794711),(75,28320028682343657189770625020210788924644844011538),(77,9298280501825806016552),(79,117112082505861),(81,131956496515229),(83,123155772317792),(84,9335137999664482885840),(85,15385615950513615372341),(87,1121518367436087494),(88,32040113316021723254153220),(90,508960090515701839),(94,68723033759773),(95,15385147574503235821645),(96,2150170652589545835751205056823317),(100,75263823593770421912248452),(101,138555177050236),(103,209460992057364),(104,66524010487816),(105,53332152909846),(106,46732666912788),(108,1121520016703529167),(109,3556950035),(111,16979255381),(116,11363649242107862032389),(117,1108007568553951367),(118,1135044011805769952),(123,7859069666459330330664),(124,117108525670452),(128,60479649480735),(130,1842020080779714564),(131,1153054009650970799),(133,67076048437279),(135,153937466695687),(137,262474421304599456974683562005),(138,25300836383),(142,563017030878797853),(145,9076838540037796184232),(148,8120352776),(150,4612231015561058508885),(151,2150128559605231334346751075393563),(152,1450105),(154,68725315903517),(155,2271904725501417417617634327117868),(156,4612163447822349811753),(157,5838905364),(158,479164097896708586432722261472236378857490),(159,138554573168781),(160,18777495630924891794138450633437888556),(161,77380587638373577205080233),(162,1108003719927685270),(163,1121518367436087446),(164,3136252753249948565516),(165,8855450583504914628740),(166,1024053),(168,7382654998),(169,9076838540038265700486),(170,15681453008141989330991),(171,226507784855653),(172,1080987619922149404),(173,76171182104318444939280532),(174,114363102429319),(176,127007485730952),(177,423365854844108822),(179,1108012517094359175),(180,15975443376065713897513),(181,8855464094307420651641),(182,4464589500730231504925),(183,154487088513062),(184,981900731069595794),(186,8781663607213365256334),(187,1013427578130948217),(188,8301998720048258031644),(195,9298280522168046198824),(196,117658214178902),(197,1026937277233283269),(198,1153054011194450085),(199,8120606758),(200,8302016736098920972445),(201,9298240002969432539332),(203,16980418723),(205,1121518367436062918),(207,16711491636),(208,97315168550965),(209,609136322875132133751886332038),(210,127008962683044),(211,4888650038321727040508299102716051),(218,810742502202318980),(219,309519166071417308204323258414),(221,7637681711578803675270),(222,1134999475543580712),(225,7140250064344731597018164752015400),(226,10847144907794660253702),(229,633901471333117019188083982540),(230,95668787273862),(231,126455515504774),(233,1108007568553533587),(234,1008892086827352117),(236,125908376780947),(237,16711950505),(240,6896281738756178232941160849121286),(241,434217),(242,123703179010133),(243,8855450585157201887367),(244,68727597703255),(247,8043744301370278731862),(249,2271892346101135253292024943034417),(250,563016480988872735),(251,132506520756393),(253,262472608284849956897687650308),(255,1035944469373296661),(256,8389378135),(258,14906410421716085211177),(259,102266259734690),(261,1711543788650840109),(262,1035951067181654112),(263,25300754470),(265,1139537163924217958),(266,228706002747489),(268,1035945569623515222),(270,8449626698792509481108),(271,98966516703367),(273,539806844529100956085009957009),(274,1139542661751488669),(275,129757741752484),(277,1139533865389334624),(280,1139536064412590180),(281,2793793),(282,139104328728733),(283,60479649521695),(285,508960090515226641),(288,125358554349766),(289,170431214903318),(291,32439150198804),(295,1035953269224972318),(296,72845971954541166582890617),(303,113812607926407),(306,1153054011731837049),(308,227064654078039),(309,549710365064717916016917864488),(317,64987622009066811726635048),(318,16913490106),(320,1135039062928752761),(322,11363649242107862130708),(325,139104328786126),(326,999917328065093779),(331,1040455223410737285),(333,25300942870),(334,92369446740008),(337,1080980467190988853),(341,968389928965824646),(342,6510329887),(343,18858614837),(345,117112082899092),(346,139104933036257),(347,1031444175261311109),(360,307041168527758110209454997532),(362,1139514621721690274),(364,851279847053607069),(365,32039670540121858879045636),(369,138555176222816),(370,1121488672702259240),(374,80273342496835),(375,32040223973969267557703684),(376,124809201172684),(378,23624032353),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(389,56628070391830),(393,8707894651365021622478),(394,7382769758),(395,210029672931415),(396,1026937276964839556),(409,15089999660526044921902),(410,13503521126143398363185),(411,1035945575865442438),(421,139102516093015),(422,1697925784700223548),(425,8120664112),(426,15053020595190753755202),(428,923326993851793540),(429,123160269267102),(430,20804231206),(431,932334193106534532),(434,986377388634980484),(435,170431214952489),(436,1139534415145844822),(441,15385147574503101579341),(444,126459139391609),(445,107763347816583),(449,1035950524204638342),(450,1116968032187777040),(453,1720568579890094159),(454,8412372896833290051625),(456,1139528367697264668),(458,18790817799),(462,563003286043926557),(471,193521630584909),(474,277330608654923736974124138512),(483,1139543212245663908),(491,1026874047126208553),(495,14351972260597132320786),(513,77380550699847784177729733),(518,1135039063399170237),(520,122060220711062),(523,123709488226454),(527,15385147559110341443610),(532,18791604246),(533,123709487833223),(550,123708883837061),(552,138553499222172),(554,1153045214095073440),(556,123323420617485105863778370),(558,2031657),(569,138546787311701),(570,8412278300897062854697),(573,7822234720708013490204),(577,21475860533),(588,9445872508951535780027),(594,20804182047),(602,139103590449315),(607,9335137994716478873769),(610,1540401502701559815),(611,3449113),(614,9150242661430939549736),(617,1139534415414280305),(633,227056332455986),(635,53171270007002193434237173107114999825),(636,1711436586065633325),(637,123709689479301),(638,14026743905),(641,9076811512392852275335),(645,1878069770868924493),(646,46733808074781),(650,154484739457046),(653,131957302001836),(654,1135039063399170220),(655,1135037413527748780),(662,1396176914292989974),(665,8892407117650882560162),(667,1080995317578129614),(670,131407076245678),(675,963856087936049173),(681,1085494519158710445),(684,981897982156013608),(690,1842034377115516977),(698,137455463973027),(707,208915598630972),(708,25502392379),(714,126456656355462),(720,208915598770229),(721,117111143178387),(729,9076766473646993424437),(739,19948751844240868136501252),(740,594280438199043157025853948038),(742,1085494519159070935),(743,1751958533056086060),(744,1823994134176776196),(746,1842008532686258180),(748,1878069768117198868),(749,229253879316509),(751,3547445),(752,959370086870974611),(753,51681073471508),(754,1008926177124515936),(755,262474118076930293647676858374),(758,127008492937429),(759,3547409),(763,68725181423645),(764,3514649),(765,3547417),(767,131956832239737),(769,3514653),(770,21475172369),(771,53332622876701),(772,3514655),(773,262468980437398882597411659782),(774,8121098287),(775,1085494518890553540),(779,1769972931565568044),(780,127008492937426),(781,32988570238984),(782,14499618272979467206722),(783,10921215611965601529864),(785,8449568166842706763911),(790,563009333559484496),(791,127008022642835),(794,1108012517094457479),(798,3547447),(804,3547457),(805,3252551),(806,1139528367763800092),(807,6198664521646495924264),(809,3252585),(812,14647120165776485146642),(813,23623114839),(815,15052948535398095282194),(816,1878068121400131634),(819,3318111),(820,80273342496875),(821,756685010740740136),(823,20804460597),(824,1927609364018274324),(826,1787965337157812228),(828,3539065),(831,129757741736132),(832,4501501001627026997318),(834,1026900988382969956),(835,2150173131189928875084353894891550),(836,954843394345042004),(837,1134987379439861884),(840,131407076245681),(841,3514721),(842,131951194325124),(844,3416421),(845,1108009767845380243),(846,1031448573777354889),(847,22542538686481),(849,963850593599782998),(852,25636356155),(854,122060220710935),(855,1035908187637710950),(857,33854018585804027250196524),(858,1008886589873487968),(859,1139543212245418148),(862,138548934582325),(863,1085493419378909320),(867,981902929958592674),(870,1117012568181407864),(871,1085493419378278533),(874,1445724203889631252),(875,3121273),(878,1024029),(886,139104933036273),(887,991292),(890,8449559153044570308740),(895,15436906723),(897,1026937277233332422),(898,130857387614374),(902,1860040527677202491),(907,132506252247176),(908,132506655170765),(915,9335020892328597971106),(919,1139547611097505980),(920,1824004582758588422),(924,711649014467035166),(930,12027628455864977121286),(934,1860038328989302806),(936,188022327394323),(939,1080989269122555988),(940,1121518367436087431),(941,8389042198),(944,170428396429350),(950,7859209291242790887558),(952,170430141087763),(954,6913007703),(956,1966243),(957,122060220211335),(959,127008694296791),(961,954848891298807869),(970,9298240002969432588484),(975,8892267489015909793852),(982,77380550699847784177729740),(987,8523395679379461947524),(990,210014841978902),(993,46733807820808),(995,218257487486980),(998,25636380763),(1000,123314603042287727034376258),(1002,1116972980930379896),(1003,8389091350),(1025,8389599340),(1031,1135026966690889852),(1041,1035947774888738918),(1043,170979897286676),(1045,1819512527668027438),(1049,2892057),(1050,25636610142),(1051,138551150108828),(1052,14021056788619290386500),(1053,53332622876692),(1054,175929444237353),(1057,3383639),(1058,3383607),(1059,18857902102),(1060,3556950036),(1061,5704687638),(1062,136905372737751),(1063,3416445),(1067,18791194644),(1068,210014909112423),(1069,262472003526792244406432153644),(1070,27716730902),(1071,515036255277603405470345863208),(1073,20804182038),(1074,1139536064413335652),(1077,3383679),(1078,3137917),(1080,6936791021115222950025),(1082,5839167519),(1083,117112082432133),(1084,117112082702469),(1088,8744711522236567945300),(1089,170432422879279),(1090,1076486769141743812),(1091,7584096273),(1092,175925887311889),(1093,6510215216),(1098,3416405),(1099,227064654274647),(1100,1139543212245663940),(1101,1085481871217762364),(1102,563012082741289054),(1105,9298240002968560173204),(1107,210022760947806),(1109,126459139350649),(1110,1008905279020638229),(1111,14094852763866106617878),(1112,127008023158934),(1113,1080962874132307989),(1114,8120967248),(1115,25636610158),(1117,122060220391559),(1119,3407993),(1120,2531449),(1121,2793593),(1122,8781650092015765151889),(1123,991280),(1124,1035953273654157408),(1125,132506252263560),(1127,8188182576),(1129,3355836454),(1130,66524010545172),(1131,169330495365156),(1133,1085498367919390769),(1134,262470492037476332793191841836),(1136,968383332164452484),(1137,1842126184927215624),(1138,436896997979619336),(1143,3416373),(1144,1108003719927292039),(1145,1080963426908545158),(1146,3006759),(1147,76473007681313984837451938),(1150,125909249327237),(1151,968373436358566035),(1153,25636356147),(1154,1819512527466643500),(1155,17181909207),(1157,1062975420302393508),(1158,1842018981268070406),(1159,68723033915421),(1160,8389042205),(1161,9445872513900143747260),(1162,1108007568553975958),(1163,32988906012692),(1164,4026966036),(1165,3557007380),(1166,434205),(1167,33551491928950896100589612),(1169,1139542654636695573),(1170,20871036948),(1171,25502392380),(1172,1783483730447679532),(1173,8302016736099391078512),(1174,127001713975383),(1175,4026941478),(1178,125907370049669),(1180,125909249728676),(1181,1139528367697362984),(1183,2271904730338006202848682145497134),(1184,3449175),(1185,8412471982622296277113),(1188,208923115102330),(1190,3449129),(1192,139103590695117),(1195,20804182054),(1196,20804427814),(1198,1116978477548609557),(1199,3514711),(1201,118211795779732),(1202,210014908899359),(1204,25502392428),(1207,6510329916),(1209,8389304373),(1210,1819512527466668073),(1211,1008892084881104917),(1212,21475762217),(1213,1139547059529613432),(1214,68727664902204),(1216,125908511531156),(1218,2550390792),(1219,98966516178965),(1220,69219341839917903522734100),(1221,1720442135448969310),(1223,9482747966750479745108),(1224,1040455223410835663),(1226,4169401061502011752465),(1228,4026712084),(1229,9076816018191838306482),(1230,274842637694658682617046548484),(1231,21475860509),(1232,2621617),(1233,186926976639044),(1234,28790497367),(1238,176480005750844),(1240,1387155418031472676),(1241,5704687647),(1242,27716730918),(1243,986405429537308807),(1245,2751643665),(1246,9076883578784056729766),(1247,20804059167),(1248,7896165820435117408342),(1249,28789866504),(1250,2550317064),(1251,792315781208162599688567537693),(1252,1134993975838154805),(1253,756690505009790997),(1255,47834460635174),(1256,2751627281),(1257,1035951070872805472),(1259,1080990368634101844),(1262,27985420348),(1263,8389001245),(1264,1024060),(1267,127008962699430),(1268,131956697530489),(1272,9194905620),(1273,131951059410985),(1274,8120352788),(1275,132506520928461),(1276,1117019159479066665),(1278,1135033560404377661),(1281,8389402718),(1282,794715),(1283,1117016416471720056),(1284,2539539),(1285,1531305792627163204),(1286,136354743590953),(1287,23623114843),(1290,936862535100989575),(1291,9150589481488032718968),(1292,614092616356500735821922615416),(1293,210027525054511),(1294,7674638256169058181253),(1296,20804157471),(1297,6510051359),(1298,23690199062),(1300,1711436585461653564),(1301,25502392427),(1302,46733271146546),(1304,614081130122138649675026276472),(1305,729663413110751364),(1306,208915598811237),(1307,9150553421901131186296),(1308,210014908588079),(1311,153937332477957),(1312,1085498366040055973),(1313,1139543212245655728),(1314,132505447014536),(1315,130857387704535),(1316,108312969494662),(1317,21475860539),(1319,116558701961237),(1320,131956831748217),(1321,6510272597),(1322,210014908981327),(1323,25636487227),(1327,131949516382249),(1328,2271899778577775274351287710793772),(1329,170975534678024),(1330,1153045213557817503),(1331,170431214854175),(1332,981902380337037398),(1334,3547196),(1335,20871856222),(1337,210015110439015),(1339,21542715414),(1341,127008023117960),(1342,1117025213370474616),(1343,68725986607135),(1344,123160269275294),(1345,139104932995287),(1346,60479716868155),(1348,14020556928097073471548),(1349,1134993975838253151),(1350,8120967199),(1351,68725987008572),(1352,1085493418036592804),(1353,7748189990480797316851808225034271),(1355,14942340134597927993410),(1356,3137555),(1357,14610298741271156064322),(1358,1080989269927862368),(1359,193520556679185),(1360,8389402711),(1361,436900846270316552),(1362,959366236432547868),(1366,29058850869),(1370,118211795656837),(1371,114362967720069),(1372,8523395679379462021252),(1373,129757876101284),(1375,1108003719927685279),(1376,1108003720128938134),(1378,118211459817607),(1379,113812742217864),(1381,1026937276561686660),(1382,28991823952),(1383,7859128219301800099880),(1386,8486159873128128094249),(1387,1153054011597529264),(1389,8389599342),(1390,1121528813467713696),(1391,1531276106215890964),(1395,7342691439533838475398),(1396,6510272560),(1397,8120557590),(1399,118211392823431),(1400,25300754502),(1402,7637744768021773295752),(1403,46733807820822),(1404,9194225686),(1405,186922681532445),(1407,132506520756388),(1411,1035945575193837702),(1412,2621629),(1413,1548409),(1414,1108007568553951255),(1415,130857387729111),(1416,9150476864553676038246),(1418,9298240002968425955524),(1419,125908377288852),(1421,135805055565988),(1422,188022797295701),(1424,127001042673703),(1425,21475762193),(1427,102762605759835960655773702),(1428,60479448145937),(1429,8389599261),(1430,1139547060267761784),(1431,5839167541),(1434,132506654990502),(1436,125909249466501),(1440,139103322095700),(1442,66526963753045),(1443,1139527817538895912),(1445,1035953273653952553),(1446,9445818463005819134127),(1447,1819630178902294581),(1452,1035953266204901417),(1453,1035951067181613097),(1454,1080990369439285289),(1456,1035920280856076328),(1458,8449568151446926557316),(1459,139102516789344),(1460,1139547059462455416),(1461,1117016416941883512),(1462,8120967262),(1464,1026907584580165662),(1465,1819512527667970077),(1466,123708212650120),(1467,15503138903),(1469,139103724535895),(1470,62125964107796),(1471,9335061424717995352085),(1474,92368641335345),(1476,1139543212245557396),(1477,153937466695697),(1478,9445872508951536099516),(1480,9298280532616561696975),(1481,810733704968315012),(1484,6678514081137148731528),(1486,15369674915),(1487,277330607474187983474303238160),(1488,32038969464750270773895174),(1489,13960249479),(1490,132505782591621),(1492,1085493967792218277),(1495,1035944470648856660),(1496,1026938370905743446),(1497,1080981566433968169),(1498,21475237933),(1499,1108005919286091926),(1500,139102583545977),(1501,954855488100278356),(1502,1117018066276122710),(1503,1108009217821393103),(1504,136355549855972),(1505,1135033565236396153),(1506,9335034403677772824780),(1507,1135039055815188521),(1509,609134509633976664397800685702),(1510,210014305001551),(1511,23690125317),(1512,309517049860838085356178350126),(1515,1085494519158989007),(1517,544993833457647638),(1518,122060220711091),(1520,53329870970909),(1521,68725986730015),(1523,1139533859148005463),(1526,15503482966),(1530,8412372896833289904169),(1531,8412471982622296277095),(1532,16040042617),(1533,15839568035),(1536,1387177408263913501),(1537,1108009218089869462),(1540,125908376912020),(1541,4026966045),(1543,138553499181212),(1545,107760260489236),(1546,1031442526463008865),(1551,871612556682229075378531115028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e210847f0ab1 0x19ac36380cd0d35 0x1d3c0a38759015e 0xae40d340cd8af2) (w 0x16c4f080010cd6 0x2e441d1834717c6 0x15643638733028a 0x1e5c066842100c6)) (q (w 0xc3c3c786ff09aa 0xfc1f089631302 0x1e443cd874f0af2 0x26c0c384850006) (w 0x26e13c8000807f 0xfc066c2e50f15 0x51e260820e828b 0x1544290829b0afd))) (q (q (w 0x1dd411585bb0792 0x1f9c44081110802 0x165c3f084db09ae 0x20c3cb7701be) (w 0x9fc07e41a78522 0x3d607a800081fb 0x2077c0ef0001 0x3ec00040f381e6)) (q (w 0x83e147800081f7 0x20d5c1ab0001 0xa24000427990e2 0x9de13b80008513) (w 0x2147c2d30001 0x6c400041ad835a 0x6ce0d980008363 0x6d2148c27f053d)))) (q (q (q (w 0xb7400041b584fe 0xa7e16c80008537 0x2152c2d50001 0x21e400042b191fe) (w 0xb56567800085a7 0x1bd216bcaa50001 0x2ad400042d984fe 0xb963b6800085bb)) (q (w 0x261a179c27f1159 0x9fc459430584fe 0xcb659c80008643 0x2dea197c4bf0001) (w 0x9fc5c9433184fe 0xcee2d180008673 0x21a7c5c90001 0x9fc4db421d843a))) (q (q (w 0xdd6479800086c7 0x1f210fc27f043d 0x1784000407d84fe 0xe2623d800086ff) (w 0x213fc27f16c9 0x9ac00043978aa6 0x65cc800084d7 0xe8e3f480030fc1)) (q (w 0x23721d2c4a311f9 0xe4c34343a78a16 0xefe2c285af106a 0xf0621a84470121) (w 0x1fba1e8c4dd0fed 0x92c46943d389aa 0x2f3c1d7424b8382 0xaec2e88141152e))))) (q (q (q (q (w 0x40c0868b7d1056 0x212c50280e7145a 0xe8c06f87f08283 0xf6e36a883c87b3) (w 0x69a011c3b70045 0xfae2cf819d0572 0xa3e13b828f034d 0x281a0a5c2b10295)) (q (w 0x15bc58b43fb88aa 0xd2402f82e5069e 0x242a172c33b067e 0x3ec02183ff027e) (w 0x10e19d87d50366 0x41a09fc2bf0665 0x9e415285a704ba 0x1df41a384cd0136))) (q (q (w 0x8ec1c241078f32 0xf5c083882d068e 0x24c2e341078212 0x47c0b282cd008e) (w 0x182414280e90506 0x18ec09588ef0bf2 0x38425281630c6e 0xffc187810704de)) (q (w 0x42422986c70732 0x20943a4835b1502 0x115c1f0877d0fa6 0x204c39584850842) (w 0x285a023c7f91302 0x1fe41f080470566 0x1f54195833e808f 0x20c448880f305ba)))) (q (q (q (w 0xff43fc844506ee 0x17cc4228a668127 0x16c458811f103a 0x4243be835f099a) (w 0x298c25240e980d6 0x1ac01880e901e6 0x1d241cc83410212 0x24c50b86cd0d8e)) (q (w 0x1fe43be80d707fa 0x1cac02380938842 0x24ac29f8090808f 0x300c020841481d3) (w 0x1065df85030236 0x1d0439080bd1029 0x2f4418410789ae 0x2f6083872b0e92))) (q (q (w 0x5942da822f025d 0x142428380c102c6 0xfac25640c18b0a 0x1982083c84f0d32) (w 0x2a4a060c5850182 0x304139812b8b0a 0x18f430486e9124a 0x3fc1c384010c76)) (q (w 0x14242508825082e 0x11a420f40c18a0e 0x9cc0e0812f11ba 0x30414a89bf0ac2) (w 0xfb408385090a0e 0x2f45ee8387000a 0xf8407f83ff05fe 0x1cac41286c708ee)))))) (q (q (q (q (q (w 0x260440984a1087a 0x10ec4188585018a 0x36420b81170e92 0x6421c842d0036) (w 0x17d421488ca8183 0x105c07f86c70182 0x6421c842d0036 0x152c44d8bc28183)) (q (w 0x20dc24e80a502ea 0x20c13c82b9030a 0x3045ee80131196 0xf844c88117017a) (w 0x1b1c06c83b708ee 0x105c0628981087a 0x10e400c842d0036 0x30423b82510876))) (q (q (w 0x4e21c842d0036 0x4c40f89fd13c1 0x6c4c8843d0876 0x4e1f08439085a) (w 0x2f02052c5ff1039 0x264406289810026 0xf8400d80d9082e 0x64a009c439085a)) (q (w 0x20b426a8813061a 0xd043bd81ba817b 0xf841868b170183 0x3061fe80c0820f) (w 0x1de408385ff0179 0x2efc2b38107014a 0x1b1c06c84771322 0xf843bc80910046)))) (q (q (q (w 0x4c21c842d0876 0x46c02d8346817b 0x105c05e83c90026 0x21dc1af40d98646) (w 0x30619183e10182 0x11dc06c842b1156 0xf844c880130792 0x3043be80bd009e)) (q (w 0xf2400980d90856 0x3a423b80bd109a 0x1b1a009c42d0872 0xb9a05ec42f087e) (w 0x64401a40c18f06 0x10ac15886890862 0x51c57840d98ebe 0xf2406080d90fb6))) (q (q (w 0x15fc39d86cb0c92 0x1ed43f181f515b6 0x13043f040c18fce 0x1d34134840b115e) (w 0x15fc360884310d6 0x3663ed845f0222 0x302083cb770fb5 0x15fc365863d0cde)) (q (w 0x3643ee81070fc2 0x1f6c0c387eb0a7e 0x136c44b87e081b3 0x41e2bf86c10fb6) (w 0x36608380d90fcd 0x16bc2e0852104c9 0x165c29f857d0182 0x15fc360886b0b0a))))) (q (q (q (q (w 0x30427f88028183 0x15cc04d80408183 0x2fe458740418ad6 0x18ba08dc757020f) (w 0x2b2c03d8689022e 0x41c3f080d90652 0x68a097c0d90fc2 0x2041a38ba507ce)) (q (w 0x4bc08d800d0016 0x1f8406c83290af6 0x1cea006c7df1776 0x1ed43f1800d03ea) (w 0x3606c87e1020e 0x275c32484830181 0x12e42bf8adb0d96 0x37c239400d801a))) (q (q (w 0x41e29b8b0e8183 0x96404c83b1004d 0x18942f58a9b0baa 0x9e1ef86590cbe) (w 0xffc01e821b0369 0x159c2b48b1b095e 0xb0c32687fa8133 0x2214520411b858a)) (q (w 0x22243fb86fb079a 0xa1c4778643107a 0x4be3c5819d036a 0xbac2ef81dd050d) (w 0x17642d086430db6 0x12dc27f85a50ff6 0x51e3ed811b061a 0x35c0a3803d025d)))) (q (q (q (w 0x2642c1878b0006 0x4be3ed830d0236 0x30240058033160d 0xc34001812f04fe) (w 0xc9c003412f8fb6 0xe0400b88a30772 0x160c25786a30b4a 0x15a42b783e30366)) (q (w 0xc3419d8b171812 0x26b417340078fb6 0x13fc2d287fb00c2 0x83c58d84b70b06) (w 0x1f6c186800701f2 0x46c06785a0800f 0x160c27f85a50ff6 0x1f6c1868b1b096e))) (q (q (w 0xd8c1bb81ee80c3 0x7b45838349068a 0xc34067c12f0006 0x18606b80610fb6) (w 0xc3403080cf1811 0x1fba030c0070fb6 0x6b425b40cf89b2 0x51e5d28348825f)) (q (w 0x2aa0b1c0030431 0xf443f840ab858a 0xddc22941658006 0x61616785d882eb) (w 0x274a0c9c3bb1429 0x143c18941a3916a 0xe720ddc45305e2 0x160c418872b08be))))))) (q (q (q (q (q (q (w 0x7b411341dd8a9a 0x1843fc41dd83ba 0x75440441ef87da 0x7561e481ef03ba) (w 0x75445a80d10e3d 0xce4208869d0ace 0x10cc58b8031010a 0xee40dd83e30842)) (q (w 0xea41bb83c9079a 0xc341a2833f00d6 0x2c5c06b88d481a3 0x1c640ce845307c6) (w 0xd2c6078337034a 0x75624280d10802 0x13c22284330375 0x30542a38c12809f))) (q (q (w 0x8aa0eac30d03aa 0x230460041dd8876 0x303c19b81a5033a 0x77406888090e3e) (w 0x2cc2ab41dd83aa 0x35c4f840b3893a 0x1afc5ce82f903b2 0x2c5a10cc0d103ba)) (q (w 0xc34040803100fa 0x77435f821900fb 0x161427f811c83bb 0x24542b384af0433) (w 0x229c2aa421b861a 0x7ac0da422788ae 0x21ac11382110457 0xe040ce8c010c56)))) (q (q (q (w 0x86c210845315fe 0x260419e807d0672 0x34438f804f1012 0x8460ea81dd0026) (w 0x86e4c080c50435 0x12da08ec5850239 0x86c1b2803d0432 0x8441a481750842)) (q (w 0x4c02788090e3e 0x2e740ea81dd1302 0x47439541d5861a 0x13fc2a689071062) (w 0xc401e8349096e 0x1caa0eec981061a 0x32441882119222 0x3264c08b9d03ba))) (q (q (w 0x2bfc5d481f70369 0x5d457f83490066 0x13c064842108a6 0x34418680130652) (w 0x13fc2d0403383aa 0x7ac2ef85550db6 0xe7c52081b51802 0x2c1c19b833d00fa)) (q (w 0x1cac01980d1061a 0x13e0ea8831033a 0xc945b58a8f100d 0x34441882cf009e) (w 0xcc0ea87f90e56 0x29041158554809f 0x29f401e839f160e 0x2e242878b690662))))) (q (q (q (q (w 0x344186804f0866 0xf601981d50ff2 0x1d22027c4ff0341 0x16140b986e112ca) (w 0xb3c070849b0bb2 0x32402785568193 0x2c5c17c8339018e 0x1f41d08c0f073e)) (q (w 0xcdc418856f067a 0x24e425b8b070706 0x1fe401e81a50d6e 0x3441868b9d0e56) (w 0x160a01ec03303aa 0xc340ed85bd0132 0x143c2db8550809f 0xcf41cf804f181e))) (q (q (w 0xf40018b07066e 0xce18680d10066 0x1ec4fb86bf08a5 0x2c5c5c4827f0ade) (w 0xcc005821f06c6 0xee4311400b861a 0xf940b882d905f6 0x572019c30d173a)) (q (w 0x21201ec0170772 0xcfc49c83cd03da 0x3c417c82fd068a 0xf45ce8033162e) (w 0xc340058447086a 0xcc03e81468067 0x2e186800b086a 0x5c401e832d06bd)))) (q (q (q (w 0x111c58b84350ade 0x2c19d8b9d01f2 0xf240dd4033861a 0xbe41ac835f067e) (w 0xc34005833b173a 0xf0c5d140338066 0x15bc169403d807a 0xf4019404f865a)) (q (w 0xce005804f061a 0x2c5c01ec20f096d 0xcc1f1830d0016 0x2661d481a280fb) (w 0x7bc418862d100d 0x10b403e84ff0132 0x128c5d183a90866 0x13c1b2856701d6))) (q (q (w 0x2c210833b173a 0x1f601983e3061a 0x201c247883310ad 0x153401e409983de) (w 0x153c000403d8b06 0x17c033807d025e 0xd945d18567007a 0x2c5c19d8b9d009e)) (q (w 0xc34005803307c6 0x7bc472880680bf 0x17ec56689d280cf 0x35c2168067024e) (w 0x108407584a30752 0x2c5c5d18567007a 0xd1403d806b07c6 0x13c019836500be)))))) (q (q (q (q (q (w 0xc34005833b173a 0xcac3bd8344807b 0xf41078938809f 0x2c01983e3162e) (w 0xce4278a888017 0xa9201ec52111b5 0x76202fc5a7169a 0x1e40c9406781e2)) (q (w 0x31e25189f880fb 0x2c52064c3b311c9 0xb141ed40d18892 0x35c26684491062) (w 0x15bc0338b17013e 0x1e52033c00b105a 0xc3403384470892 0x111c06840678016))) (q (q (w 0xc3403380f9162e 0xcc44fc40678016 0x49c2fa81851062 0xe1204fc0e100d6) (w 0x384035809f0192 0x2c41680670e56 0xae4088861a813f 0x6b412b84cd06fe)) (q (w 0x20b43cc83850102 0x27c22e806b0016 0x2da44878830813f 0x9bc04984110646) (w 0xc3419d80c50ff2 0x1fe44c080670e56 0x11c3bd4093813e 0x260401880930d2a)))) (q (q (q (w 0x19c005809f0ff2 0xc407e82e4808f 0x8c033830d173a 0x11c403800b085a) (w 0x10e421d815a8063 0x201c005830d0062 0x270c3384031808e 0x20c416780e100d6)) (q (w 0xcec033872b0876 0x11c403830d0062 0xb7407986948063 0x10a023c00b1302) (w 0xd0421d8b6b064e 0xc34005842d0046 0x8c17240438062 0x19e1868b9d085a))) (q (q (w 0x407d837b0fa9 0x103410b81a706fe 0x1f52000c3810a3a 0x69c1bf80fb04be) (w 0x4049c5a916d2 0x6b409789390ae2 0x6018800b061a 0xb9419583a90131)) (q (w 0x35c07d87d5068a 0x24c20681a706fe 0xc4005830d173a 0x2e2a049c3810086) (w 0x123c38486970bf6 0x43cc83a90776 0x27e2021c043100e 0x1fe40218343064a))))) (q (q (q (q (w 0x83c28e898116d2 0x20b418680930362 0x43cc80310016 0xa2449c40438702) (w 0x31c25740938ae2 0x20b418680930086 0x600087990016 0xd22021c45f1139)) (q (w 0xc34403842d0046 0xd12049c0310016 0x10c3fc80998646 0xc343ca84a3103a) (w 0x20c40498031105a 0x844223800b0782 0x2da2021c8310002 0x10c018830d0132))) (q (q (w 0x20743ba80928063 0x401887f90662 0x30432740318086 0xd2c0de86ee8127) (w 0x26621e80130f16 0x2643c681e90125 0x27e16289268127 0x111c03186c704d5)) (q (w 0x27c049878b0e9e 0x2a34399409f886a 0x2643c6809f018b 0x1b2c324899e813f) (w 0x27c5958712818f 0x18c128409f8dae 0xc8c13d8797088a 0x1e2c04f879b168e)))) (q (q (q (w 0x2643c680c50126 0x2afc219809080c7 0x15e41f086ed088a 0x1c4a049c0630f32) (w 0x26607b82d517c2 0x26426a8b170f1d 0x1bb400987970f1a 0x15e41f080030f22)) (q (w 0x24c39980630f32 0xc3403e8b468133 0x1354080878f170a 0x4c3cb878d0a46) (w 0x1ccc00187910dda 0x1e642bc80990126 0x4c3c6407d80c6 0x18c3cc807d007e))) (q (q (w 0x278421e81bc807f 0x10ec065407d8b2e 0x18c3cc807d0127 0x1e3401f80cc80fb) (w 0xfe031879900fa 0x48a031cbb5118d 0x128c3bf85cd0046 0xd5203ec3290af6)) (q (w 0x16ba04cc46908de 0x103a01ec8c7007a 0x1962bc841300ca 0x1e3204fca490961) (w 0xc2439981e708ca 0x115c02788bb0ef6 0x31601f81c2809f 0x19fa064c1b3034d)))))))) (q (q (q (q (q (q (q (w 0x115c57d806505fe 0x148c10a8315112a 0x1e442c187970b4a 0x1e6400185791506) (w 0x1c4c3c2879302da 0x114449d87890b2e 0xbba032c03f090a 0xfc41f9836d01ca)) (q (w 0xfe41b68048819b 0x2c9c1d886f08093 0xa54122805110be 0xfbc15882e90526) (w 0x3342b0804901ce 0x12243c583a908c6 0x1a4c32d848f141e 0x192431e85fb112a))) (q (q (w 0x1b2c36186c90e66 0x129c3c9857f022a 0x146032803f0f12 0x13c399817d005d) (w 0x221c18a86f108ca 0x15e4032844b086e 0x24ec54187970a46 0xc3c88145007e)) (q (w 0x69a017c0510f32 0x250458e404f9346 0xc3c8898b0dc6 0x1e340f287990b0a) (w 0xfc3c480c1005e 0x2254427802a80a3 0x2162015c0c107aa 0x1614253802b0dc2)))) (q (q (q (w 0x119c00187910182 0x7943cc805108d6 0xbc3c6803f0f12 0x2b740bf829c80a3) (w 0x42c100873308ae 0x1e642c280510f2e 0x1e2406083d503ca 0x146017878d007e)) (q (w 0xbc3c6884d0541 0x2942032c0510f16 0x1e34028878b00fa 0x1e417d40cd805e) (w 0x2efc27d834707d2 0x6f421880a30322 0x213c59189270de2 0x16bc37486e10c92))) (q (q (w 0x1e642bc8583092e 0x1943cb8523019a 0x1e443a785970b0a 0x1e34028878b00fa) (w 0x15e415a4065805e 0x1f44fa879880fb 0x272c2ac841701fe 0x1e6c221843f085e)) (q (w 0x1e2c01f878900ca 0xbe017878d00a2 0xc5b0405193d2 0x336541814480cb) (w 0x110c3c640d18542 0x4fc04c40e581a2 0x142c435889b0b62 0x1b0c36082450452))))) (q (q (q (q (w 0x16142bf88c715b6 0x26442687988133 0xbc3c787850f26 0x1e341e4803f0f12) (w 0x266072879b01a2 0x11e40bf8add0541 0x3443c680990e66 0x1e62028c0510133)) (q (w 0x1e3c028806580ca 0x14604c8797005e 0xbc3c789e900c9 0x16f40e540658f2e) (w 0x1104017803f0006 0x1e240f287991276 0x194028878b007e 0x210c43580528133))) (q (q (w 0x1b0c360812d0a16 0x1e642bf84e109ae 0xf5404c878d028a 0x1443c5893b0182) (w 0x1e24017878f0f26 0x4d40604051807e 0x1c4c01f878900a7 0x21343c6409980a2)) (q (w 0x2643c58065019a 0x1ac53d8378819b 0x15fc36585fb024e 0xbc01f87891396) (w 0xf2404c878b00a2 0x1222017c0cd0f32 0x1b242fd8693018a 0xbc3c680510d96)))) (q (q (q (w 0xbe06687990afe 0xfe06688bf0f31 0xbe01f8895005d 0x19201fc42f09a5) (w 0xc411402f805e 0x213440940518d9a 0x26628d85aa80cb 0x31644a884f1071)) (q (w 0x33600882b71521 0x34637c80df0df5 0x13945de800307b1 0x39643281d109b2) (w 0xe442b085db0c85 0xae414d892f05ce 0x137439787f681d7 0x3c62be800307b2))) (q (q (w 0x16dc258856d0b55 0xef402f40f78a1e 0x1d8c28780f706d2 0x1fc2072c1e301ca) (w 0x14ca067c003019e 0x17c0c680a90932 0xda40f180e5077a 0x1d8c067850f0876)) (q (w 0xba054c0030b6e 0x3c2054c0a903b6 0xf5c005800701d6 0x78c0df80a90fda) (w 0xba003c0030fe2 0x151c48b40a9833e 0x11240cf826f0236 0x25a067c007005e)))))) (q (q (q (q (q (w 0x18f42ef886b02aa 0x9bc33b866d0ce6 0x212c08681030116 0x112c21b8a69070e) (w 0xb0c15d82c10e3a 0x1fc43dc87f301ce 0x67c06787db0006 0x29a2045c007005e)) (q (w 0x15b42c7814313ee 0xae404587ef1226 0x22e003802f0b6e 0xbc0cf826f1459) (w 0x22c06787db000e 0xd5c1b0844e800f 0xc0418180b08117 0x1c1e840979332))) (q (q (w 0x2c601780030fe2 0x92c0a040cf833e 0x1841e940e584de 0x1fb43dc87f301ca) (w 0x33c00187f103b6 0x1e00387f70162 0x1fe2030c34d0afd 0x1bea058c0071616)) (q (w 0x290a067c02f0c0a 0x1b2c32480cf009a 0x50c24c87630afe 0x2c42dd891306d2) (w 0x178a026c0070ff2 0x28e417440b18586 0x283c1aa86ef027e 0x1b2c3248585153e)))) (q (q (q (w 0x1b2434986c110d6 0x6b401740cf8afe 0x201c0018b5a81d7 0x204a07bc4e701e3) (w 0x11f42f240318062 0x111439340f988fe 0x16bc1c986b281f7 0x218a080c55f1206)) (q (w 0xc3f8410b94de 0x1c240f286f8822b 0x2b7c238411b8df6 0x4b62bd81528247) (w 0x1a5454189430fa9 0x143c04f8898825f 0x27e17e8695025e 0x262432187310409))) (q (q (w 0x3141ca82c9057e 0x1a244f0858502de 0x13fc1be851f0016 0x1abc0df82ed0cd2) (w 0xbc34a82fd025a 0x292417f809f0d16 0x2fd204fc2f703f2 0x1abc017809f0962)) (q (w 0x27e52482fd025a 0xbc0bb8b9d0719 0x26842ab40c585ee 0x190437485af0a42) (w 0x161414c88450c7a 0x16f435781bf025b 0xf24062877d0006 0xbc34a86a30222))))) (q (q (q (q (w 0x2fb445540c585ee 0x4d617b8401025f 0x16f4541853d0805 0xc641ab81350efa) (w 0xbdc2008bed03fa 0x4d634a83c90026 0x1f5440184ff0961 0x65c426868b0283)) (q (w 0x292417e8695026a 0x14f42a8413585ee 0x5165ce82f68287 0xf20a3c1350189) (w 0x1f542bf86c110d6 0xf242c2814703b6 0x7e42cb851f0d2a 0x1e0201ec30705ee))) (q (q (w 0xf617b803d0876 0x74170811d034d 0x10f41fe868b09fe 0xbf434a83c717f6) (w 0x80c0cc81f91492 0x31201ec03d05ee 0x7943be80c103b6 0x4d4351803d0d12)) (q (w 0x7f40a1403d85ee 0x31617b80030d2a 0x280c22f84750151 0x3142db868b12e6) (w 0xf0c344803d0d6a 0xc641be83570d2a 0x47609782f6818b 0xea09ac0c50faa)))) (q (q (q (w 0x1f5434482ff1186 0x9f201dc135018a 0x15e41f085750406 0x4743be8a8305ee) (w 0x1a8c01d82f70d2a 0xc3ba86ae8077 0xec01e86b5018b 0x1f5449688aa823b)) (q (w 0x1ad417b803b023a 0x4760a2803b807a 0x26940cf809f0d45 0x26242cc80e70db2) (w 0x1a242c284b109fe 0xf1c345803d0d6a 0x1a5417e8a490076 0xf1c345811d0282))) (q (q (w 0x1a5417e8a490076 0xec25a8bf68077 0x10ec04a86b4807b 0x4bc3ea409f8d46) (w 0xf43b78003023b 0xec25a809f0802 0x3045f68ad4807b 0x1a14017803d0d12)) (q (w 0xf6345803b096a 0x12d434a8a830239 0x27e34584010076 0x1abc3ba81db0d69) (w 0x1a8c5dc877d0006 0xf6345803d013e 0x2d9a04fc89907ad 0xf41af868b012a))))))) (q (q (q (q (q (q (w 0x3f622480fc823b 0x1ac22b83a91545 0x208c51985ed067e 0xbc197868509ae) (w 0xbf44b180d7013e 0xd641b2835f05f2 0x1a5401e8a830faa 0x1a2c01d843b0d6a)) (q (w 0x258a04fc11d0d46 0x474351809f01fa 0x63a04fc68b0076 0xbf42bd84cf0372) (w 0x1a5454187d505f2 0x1a2c1b2809f178a 0x3f601e835f06b2 0x3f408ec4d70d5d))) (q (q (w 0xbf401d88990d0a 0x2f1434a8a830faa 0xd7c1ac8365013e 0x66a07ec68b007a) (w 0xbc1eb86b51796 0xbec17c8579033e 0xd643458365178a 0x1a24060803d06be)) (q (w 0x8a09ac0fd013e 0x6401e40238792 0x50616b8388807b 0x3e20a1c21307b1) (w 0x2fc06040f988f2 0x5165ce88f6817f 0x29820a3c4f1127d 0x149c0db415389de)))) (q (q (q (w 0x2ce1e780b282ab 0xba02fc5a900bd 0x98c017415b84c2 0x5be133802e82bb) (w 0xba0b8c25d005d 0x20c017417384b6 0x1ee03d802e8107 0xba0bac1ab005d)) (q (w 0x7240174177838e 0x6360d4802e830b 0xba0c7c1af005d 0x7c401740818102) (w 0x64e0e881cc805f 0x307a042c1d10109 0x40c06d419781c6 0x10642bd811c81b7))) (q (q (w 0xb4407f86a908ae 0xb9c0318a1b17b6 0x2f1417d82f905d2 0xf41ac835f06ca) (w 0x5b407e868b0d0a 0x18f4324866905da 0x15fc360886b0d96 0x4d43ea809f0d12)) (q (w 0x3f61048bda80c7 0x42408ec2e905ce 0x11e417c86ac8333 0x1b2c32481990e72) (w 0xbb409a87d50afe 0x2f1403186b50cd2 0xd6404f835f06ca 0x192408e868b007a))))) (q (q (q (q (w 0xbb4334857f0d96 0xbf444c81350faa 0x18e34586950076 0x12ca04fc023067d) (w 0x2ac361413581d6 0xbf401d81350afe 0x2c34440ab80c6 0x64a055c6950156)) (q (w 0x279c2bd84c9047e 0xbf405584df0d5e 0x153419f40ab85f2 0x1f5425785790b06) (w 0x1a5401d82fd0156 0x13f419f40ab85f2 0xbe401d809f0bca 0x27e1af836506b2))) (q (q (w 0x1a54272800b0d09 0x1004097809e8327 0xb144f08062813f 0x64c344412f80c6) (w 0x6560ca84b28327 0xcfc04283830165 0xf240548349110a 0x16f4001812f0076)) (q (w 0x100406286b50d2a 0x4bc05440858faa 0x65405540b38faa 0x21435182fd0076) (w 0xc35780b317ea 0x220c48240858faa 0x7421e86890e62 0x49c15f82cb0592)))) (q (q (q (w 0x192431e85fb05ce 0xbb42bf88c70d96 0x43404280630cd2 0x4d404f401d938a) (w 0x183c35781bf00c7 0xbf401d8695003a 0x2e7a00ec085025e 0x1c5c34a409f9472)) (q (w 0x7600e806b0076 0xa64139822d0201 0x15f422e40ab852a 0xbf401d8063010a) (w 0x1ad2031c085025e 0x1a8c04281e5168a 0x2ddc35140b380c6 0x135c357808500c6))) (q (q (w 0x13e40554063810a 0x1a12055c5850b5e 0x2cc0c9406380c6 0xbf40978063026a) (w 0x29ea01dc0850076 0x159c50c40638792 0x28dc25b84b10612 0x205a042c4b70622)) (q (w 0xab2059c8250006 0x5c410340c588ca 0x16405b410182ba 0xd401d40598176) (w 0x128c29b839b0c6a 0xd6194857b161e 0x2b0205bc245005d 0x2aa02dc32b00b6)))))) (q (q (q (q (q (w 0x1b0431e884f10d6 0x2a2055c6cb0d86 0x67401740bb89ba 0xd9c4d882450372) (w 0x18f42ef82e912ae 0x101a0aec26f0c92 0x25d20b8c409071e 0x2c402419386ba)) (q (w 0x1ffc46484db032b 0x3c00a803c8337 0x6765d28ab6807b 0x26f20cfc00b1785) (w 0x10bc07441a182ee 0x2e341e340e9887e 0xf4075805f0347 0x4401d403d8b2e))) (q (q (w 0x882008c01b002e 0x5e0c6808d02b6 0x19d200dc56506a9 0x140cc408d8206) (w 0x23c04e8090831b 0x1baa02cc0590172 0x72047c18302fe 0x7600c800f002a)) (q (w 0x23200bc519002d 0x642046c92900e2 0xf2c04183470862 0x15c4027401d803a) (w 0x13e25b84b105fe 0x6e405b409d89fe 0x2e626d87f6816f 0x18436182ff0065)))) (q (q (q (w 0x136c3ff40338afe 0x27615c809c80c3 0x231a0c8c18f0749 0xeb41aa88e3015a) (w 0x15fc36585fb000a 0x6343a541998762 0x6ae13b899a8353 0x174439881030241)) (q (w 0xb241a941ad800a 0x64c17441af849a 0x6d60c687468363 0xba0dbc4330021) (w 0x5401d41bb81d6 0x1cfa007c019001e 0x563248801031a 0x27a00cc8210369))) (q (q (w 0x16ba067ca4b019e 0x91a0dac4f509e2 0x118c05a41bd84e2 0x70e2908704816b) (w 0x2420e3c8470241 0x24600786c7158e 0x72621b847f0449 0x63c2098117025d)) (q (w 0x145c4a884b70ade 0x63e45d85790612 0xfa409780811269 0x22ec0c786c7081e) (w 0x8dc39d84370392 0x1f9c26a87df13ae 0x3c2bc80030746 0x207426a8030831f))))) (q (q (q (q (w 0x72623e80108063 0x10dc22582230021 0x110c3ff41cd801e 0x75600987fc83a3) (w 0x1c7a00bc2df002d 0xe8a0ecc3051236 0x157442c41db89ba 0x79e4d9874683bb)) (q (w 0x420f5c9b30e85 0x12220f6c447086a 0x1a5c5a783af152e 0x7be2fc85fb0c8e) (w 0x123c016836d05b5 0x1a5c46b83f307f2 0x17d42fd88ef112a 0x3c103402d81ce))) (q (q (w 0x7de007829e83e3 0xd7a0fcc00f0549 0x3c36341fd801e 0x81600787b68407) (w 0x2ae2103c00f15cd 0x3c05e420f801e 0x84600782e4817b 0x238202fc00f00bd)) (q (w 0x3c07d4215801e 0x3e007810081f7 0x225443581dd07e5 0x902080c5f50be6) (w 0xca414b40bd817a 0x19041d884f683bb 0x1194512885d0916 0x7f657781fc842f)))) (q (q (q (w 0x5141018399015d 0x2be22284330516 0x10440e9801f0429 0x3fc08684570b8e) (w 0x221c41d80db024e 0x39c0f581ef1096 0x247439184490fc2 0xa442bc8003102e)) (q (w 0x3ec2d940db800a 0x3ee291857907c2 0x1c6a0a2c0ff0399 0xa4407d891d031e) (w 0x6d40ae86e881f7 0x40409380e500d6 0x242072c00501ce 0x57604180918896))) (q (q (w 0x36e06d80e501f5 0x2be26a80af03a9 0x49c0de810d0119 0x9bc37e824b1096) (w 0xbcc5be8801000a 0x4040ec843702ba 0x1ffc05787dd05e6 0x3b4148800301b6)) (q (w 0x15a046c2910af2 0x2dd2014c02903fe 0xa417140578106 0x2342428013056a) (w 0xa614885790006 0x246416184490e51 0x2360a6882f1246 0x80c00f836b03f5))))))))) (q (q (q (q (q (q (q (q (w 0x22ec0e984110d2a 0x4340818457176e 0x79c425883b01fe 0x15e404687e70642) (w 0x201414888210f9e 0xa8c171401f8052 0x7c2428013056a 0x78c14885790052)) (q (w 0x2a0c0a682e2803f 0x1cb435e8c0a8053 0x534046ca8303da 0x2be2bc83e1157e) (w 0x162c04182170e15 0xb0415d810b068e 0x288c08483b90646 0x20a4545874b011a))) (q (q (w 0x53405780051506 0x80c035819c811b 0x74c2088127025e 0x118c5db802d1176) (w 0x20ec07f810d08ae 0x1fac41480e71092 0x1fac4e48a830af2 0xa40468a83029a)) (q (w 0x7e148801f03c6 0x20c4198803112f5 0x1b6a014c01f0ff2 0x10c4098a29155a) (w 0x7c3fc82c50b2e 0x10e4b987e8805b 0xa64168029005a 0xb622f843d100d)))) (q (q (q (w 0xb143388603029d 0x2be088875a811b 0x25ea06dc9dd0be9 0x22404640e58876) (w 0x119c038810506aa 0x384157812708d6 0x1fc0508b6a8113 0xc3c04487090302)) (q (w 0x4843f48717148a 0xf2423687490bee 0x20c4157812700d6 0xa422f880701ca) (w 0x1cac07087d3104a 0x25ea014c01f0ff2 0xb63fc8831005a 0x117c403843d0085))) (q (q (w 0x7c3fc8029005a 0xa407080b08053 0x5bc518402d8e56 0x24a42958b288087) (w 0x10a03fc0710cea 0x11244bd4043879a 0xb6016801f1062 0xa400f82010ff1)) (q (w 0x1b403f4029805a 0x1b611e817a805b 0x4203fc0070ff5 0x1ec01d40898776) (w 0x53403f40818102 0x48200fc01f0052 0x2bc171408d96fe 0x1ba418b87dd011a))))) (q (q (q (q (w 0x18ec31e85f912be 0x7c08880290cde 0x24e0498028811b 0x24c2218a4f0275) (w 0x7c04680290196 0xa4057801e8053 0xa4597801e8053 0x14a418e8680803f)) (q (w 0x2e8c19b402988d6 0x1f1c2fe408d867e 0x2be109881e8127 0x6da058cbe71011) (w 0x74439140e1888a 0x115c24440e7903e 0x15f414840ed8bda 0xf14044401f803e))) (q (q (w 0x3ee0cf82808113 0x287401d807900b1 0x1e623f81c880b3 0x2eca080c4fb041d) (w 0x22402c41058016 0x2bbc146803a80b3 0x384187820308fe 0x3861f083ff0866)) (q (w 0x11e43bf83290201 0xd41f48bbe8203 0x51a085c57b020e 0x1114070412f845a) (w 0x3cc01a828081c3 0x7c3fd800b1302 0x4ee00f81aa806b 0x3f4069414783e2)))) (q (q (q (w 0x2ba069c11115d2 0x2c41784db034a 0x7c07580350802 0xd40058bc6806b) (w 0xcac03d8344806b 0x1ee00f830d008e 0x2c4e0834b0171 0xd2c03d80eb094e)) (q (w 0x59a05cc01f006a 0xc34023857b0946 0x7c27384df1036 0x53605c800b01fb) (w 0xd2c0a681050171 0x7c0544035806a 0xcac02d83448173 0x7c2bc830d008e))) (q (q (w 0x7c01a8000808f 0xd202dc047006b 0x1fa082c01f0152 0xb8c02d814d8eea) (w 0x53e01a8003103e 0x22408889950e01 0x206c18682110866 0x7c001845f0eea)) (q (w 0x2c21d800316ba 0xd402d807f020a 0xa3c0f84035829e 0x19e00f806680b7) (w 0x416005807b0fed 0x129c26d807b1381 0x1ee00f810501d6 0x82c52a80cf05d1)))))) (q (q (q (q (q (w 0x213c3658649000a 0x15fc360886b0d86 0x7a40ca40cf8b0a 0xb9a082c07b006a) (w 0xf742798459027e 0x84262800904ea 0x31c090860d0252 0x17ec31e8649000a)) (q (w 0x210c36486930d96 0x7c088857f0d82 0x41403d83ed006a 0x3ac0d2819a8013) (w 0x19a004c009003e 0x7c00080090016 0x2c07e87f68013 0x1d1203dc00909ce))) (q (q (w 0xf743b8875102e2 0x444002864b0cea 0x24a40058a5e818f 0x8408781af018e) (w 0x18f40888aeb0fae 0x1b0442186cb0bf6 0x2403d80350afe 0x861b781528013)) (q (w 0x600f80090001 0x7f40f64009808e 0x2023c01f0562 0x59203dc01f0152) (w 0x4004807b0016 0x29cc03388048013 0x6fc14c863d0dd2 0x31e01a8aa10222)))) (q (q (q (w 0xc06380670ffd 0x2c01a8aa10002 0x13a000c07b0012 0x2e5848009803e) (w 0x2744b440358a1e 0xd1a019c01f0066 0x61401d4067842a 0x2c344fa407b8322)) (q (w 0x69c06b8b6d08ae 0x159c2b8856f1616 0x1f6c00687eb078e 0x27600f80eb0002) (w 0x295c29082f50aad 0x5b406785c105a2 0xd412288830412 0x121417481b505ce))) (q (q (w 0x18f432480eb0a7e 0x21ac36188950d96 0x15fc36486930d82 0xd6002801f013a) (w 0x1452987e301a5 0x14c40a38010813b 0xcd2063cb0f0e32 0xaa452b81bf0716)) (q (w 0xba417389750326 0xd2069c6b1036a 0xd6000809d08ba 0x2bd401b823900b5) (w 0x80c04488c50142 0x8d4225801702fa 0x7c04180eb086e 0x22c0838bae802f))))) (q (q (q (q (w 0x2db437c8457002e 0x1fac3f38485110e 0x4546873b001a 0x43ed87e709ce) (w 0x1f443148258806f 0x1240cc890d0e62 0x4345b6848f08c6 0x47417388830412)) (q (w 0x19240da82e9141e 0x225436585fb0c7a 0x1a4c360886b0d86 0xdc02dc57f0d92) (w 0xba412a80d28113 0x2241ca8a3f035a 0x18f42fd886b0d26 0x1b2c36086c90c92))) (q (q (w 0x27401a80370afe 0x8201ac001000a 0xe2c244848f08b6 0xde064803a8043) (w 0x22544278949009d 0xec409b404f803e 0x123c2d78a1b013e 0x18dc34786e105d2)) (q (w 0x2814231804f0c86 0xae415f82c91406 0x7c2c280eb13c2 0x22641280010fd2) (w 0x15bc06280850e91 0x20c43fc850f078e 0x1fa407580890182 0x21600f882d0002)))) (q (q (q (w 0x1b6c37480210b31 0x278416481690d2e 0x117404240218b0a 0x24a042c035000a) (w 0xa9c061813300e6 0x5243e18af70a1a 0x118c1da837106da 0x28140628489091e)) (q (w 0x35428a407393a2 0x285c00b40898242 0xebc00d408b8896 0x190c347801b85d2) (w 0xae415f8463009e 0x20c42c289e11406 0x221c3a487090116 0x14fc0758825018a))) (q (q (w 0x1fa45028a530ff2 0x271a027c01f0002 0x941d78afb0466 0x40c08685c7179e) (w 0x271a045c121024e 0x17ec3238697075e 0x2d2045c08b0bf2 0x2574443808b0756)) (q (w 0x1fa4502804f0e56 0xd400288250002 0x72201ac45d010a 0xcb401d88bb15de) (w 0x532027c01f13ee 0x41d1898f120e 0x77c18540858afa 0x6fc3a58109130a))))))) (q (q (q (q (q (q (w 0x3fc57c83488127 0x33425b8bb70a9a 0x2afc01d81b30622 0x7c027856f11e2) (w 0x1cb422b8606813b 0x24c04e82b103a6 0x241c054881f037e 0x30403f85791506)) (q (w 0xd400f8003010a 0x23c40a08036810b 0x13c15c85710ade 0x1cec2bc82b113c2) (w 0x1b7453f87db0e36 0xe8c05c81bf1542 0xde00f857d0002 0x84515886d0369))) (q (q (w 0x129c01b80218172 0xde0428035000a 0x27440e381450e0d 0x18f42e881b0810b) (w 0x1cc34b8bcf0c92 0x214081810d0e52 0x3143a388210112 0x69a039c0010fce)) (q (w 0x1914136894d0c3e 0x7344f982e911a6 0xa6c05489c501fe 0x2443834085803e) (w 0x10dc042806b00ea 0x1d1c03980d700ee 0x1fc05481bf018a 0x43f3882f0182)))) (q (q (q (w 0x8400f80031036 0xdc00087e7094e 0x76a010c035000a 0x2a42be80378002) (w 0x7c05d4073803e 0x28245e6813c80eb 0x211443584c70d26 0x281432086450c8e)) (q (w 0x1d4059825505d2 0x7c2be80a900e6 0x1d6060807e80e7 0x8401a800500e5) (w 0xd600f81a68043 0x26a039c01f01e5 0x7c0d9407f803e 0x24600f829a810b))) (q (q (w 0x7e2049c01f03ed 0x7c158409b803e 0x28600f82d0813f 0xb72054c01f07ad) (w 0x7c19640b5803e 0x30e00f821c8177 0x3ba064c01f072d 0x7c1ba40cd803e)) (q (w 0x35600f80f481a7 0xa3a020c01f0081 0x7c02f40ef803e 0x3ce00f814a80bf) (w 0x3aa07ac01f0269 0x7c0ba40eb803e 0xf600f803c81fb 0x10200fc01f0375))))) (q (q (q (q (w 0x13e2b8807f009e 0x1b2c32480eb0015 0x1f742bf86c3112a 0x8426f80010a1e) (w 0x137c07580328017 0x15fc361884f112a 0x201400588090fba 0x31a005c0210002)) (q (w 0x15ec5eb80c90946 0x84402800b0ffe 0x31c44b87ec818f 0x15fc360800b0ffe) (w 0x1bc305400b8042 0x2614044830b0fae 0x272037c1bf0212 0x241c037873f013e))) (q (q (w 0x200400087dd000a 0xc3ff80b9037e 0x842bc8a831012 0x201c5418809014e) (w 0x1be01088050016 0x209c44a837303c1 0xa64014831f0c6e 0xf5408885850272)) (q (w 0x1425380b9037e 0x1f7400187ff1002 0x1d43f680010042 0x1f74005880700de) (w 0xf2005c0210002 0x1fac2dd8b41077a 0x17c596403d8002 0x3ac41885bb0346)))) (q (q (q (w 0x204367803a80df 0x110c0d4809f0856 0x22642683c900de 0x81c2ca806d039d) (w 0xd42088717003e 0xae407f806b048a 0xb9c4fa8127118e 0x1cb423c842b01c6)) (q (w 0x2bfc02784b90352 0xf24037808901d6 0x3a2036c03d109a 0x1b42dd81a300be) (w 0x19242fd886b036a 0x1bc2bf86cb0d82 0x1b6075884d0792 0x68c07483bd00bd))) (q (q (w 0x2a02fc0eb0b76 0x4ec407406d80da 0x68455d81f10a22 0x128c0648bd70af6) (w 0x17c075806d103e 0x213c019405f8016 0x342bf86c3112a 0x133403340338002)) (q (w 0x1e7a033c0d5019a 0x3bc01a800f0572 0xf2457f804f00ce 0xcc426858501d6) (w 0x13e00580eb00be 0x13c036c6dd0e55 0x3ac005884d0066 0x213422e404f80be)))))) (q (q (q (q (q (w 0x132027c00b009e 0x3aa02fc001030e 0x13c406c803302d2 0x1924361884f0416) (w 0x2b6c2bf85850d96 0x2c000805f00d2 0x914185405f809e 0x37c01e83a31486)) (q (w 0x4034804d0222 0x36c05f8bd0807b 0x7a026c5850bea 0x35c03580ef001e) (w 0x7040268121024a 0x80408880eb0372 0x225405f81e0803f 0xa6418f8637104e))) (q (q (w 0x7c026c111139e 0x1b44128585094e 0x43f4820108d6 0x7c406680ee803f) (w 0x1be075817700f6 0x3240378b35140d 0x1fe4036801f103a 0x17c01e80050172)) (q (w 0x4b200fc00b009e 0x1f6c2de81bf0222 0x2261e487e90746 0x14204ec1bf0099) (w 0x13a2028cb350862 0x18dc05f861d0d42 0x1c6402881b90532 0x119c235809d103a)))) (q (q (q (w 0x1fe403681110402 0x161400284a7104a 0xf4000801f0112 0x146005804f00be) (w 0x23c2188a650021 0xba453382530e7a 0x26d437486410c7a 0x1bea008c1bf106a)) (q (w 0x5fc0c180390d3e 0x16f4008845715ba 0xaa008c189037e 0xa4100863708ce) (w 0x4408883d50532 0x2b72008c585037e 0x8043918457011e 0x44402988751376))) (q (q (w 0x159c4fb80110fe2 0x14400185bd0b06 0xf400084a70112 0x7c005804f00be) (w 0x2b6c27883be8023 0xe4c09789be803f 0x16142d88adb003e 0x189c0388258803f)) (q (w 0x220c48286170ba2 0x49c16382bd021a 0x1dc1738121118e 0x282441784430e52) (w 0x192431e85fb0066 0x15fc26f86cb01d6 0x443f38821000a 0x28a01cc00b0002))))) (q (q (q (q (w 0x2b1401d83e9177e 0x27cc0c183cb143a 0xf6084830b048a 0x12dc2b8840d0069) (w 0x34c04283110176 0x13e21580f30882 0x1ca201ec03d0e8e 0x2e4417803d0dba)) (q (w 0xe4416857900fa 0x206a01cc0110016 0x4400580390216 0xa404e80b88073) (w 0xf5441084a70053 0x79441680031036 0x43f380c10b0a 0x2c00880390fee))) (q (q (w 0x3e400b400b800a 0x2c29f80210896 0x6e44ac83f48023 0x9142e3802f004a) (w 0x4841748127021a 0x1bf4041801112ee 0x5444a8b231412 0x1b0c324863d0bf6)) (q (w 0x1f74002857f0d96 0x8400580eb0002 0x5e05c88068023 0x2a008c0210022) (w 0x3c4008802589ce 0x202400580110042 0x5c07580330042 0x3c401280118042)))) (q (q (q (w 0x46010800b0022 0x443f68b7700c1 0x8400b80210016 0x46005802101ee) (w 0x5e07f841701d1 0x39c3f080e313ea 0x401cc4db103e 0xcc008800b0042)) (q (w 0x2bd401f402181d6 0xe1438482450302 0xfda01ecb2305d2 0x15c00e82ff12ba) (w 0x22543208b230e12 0x157c5108637108a 0x148c084815110b2 0x26fc1c280b6807f))) (q (q (w 0x192431e8b2305d2 0xa5201fc03f0dd2 0x21ac42c855f002e 0x1d2401e8641108a) (w 0x1c2200bc831007e 0xfec32481831646 0x21642df806d0dd2 0x5c2c285970a7e)) (q (w 0x401087e9103a 0x4405c80eb0016 0x44005853f0216 0x207a010c025002f) (w 0x2c26e881d00fa 0x860108011002e 0x8201ec2e31061 0x2c29f80110216)))))))) (q (q (q (q (q (q (w 0x11a40aa85988043 0x1f5c467885d109e 0x4244bc86410c86 0x1d0a01fc2550b0a) (w 0x14391803f009e 0x13744ef85970a7e 0x5c00582550042 0x2c29f810b0022)) (q (w 0x406c40178022 0x3ac098802e8043 0x192459180d10106 0xfe000857f0d96) (w 0x26c17f8a0b0069 0x1fc4251817701ea 0x9b42af856110b2 0x21ac01f81b90526))) (q (q (w 0x1b04034863d112a 0x15fc01986cb0d86 0x2c000802103ca 0x8607580170022) (w 0xce00080b90fd1 0xfe034807512f5 0x16142d78a731621 0x13e43580550636)) (q (w 0x1104049851d0011 0x46c017817302b6 0x19043368b23070a 0x14fc2cb80eb009e) (w 0x401f811100da 0x1fc06140098ff2 0x128c03d806f01ae 0x13414c881d104e)))) (q (q (q (w 0x1b423580090372 0x1fe441281110402 0xfc2c28005094e 0x840198001002e) (w 0x2605c800b0022 0x4543fc4011804a 0x18dc2fa80448043 0x11ac02e82c90056)) (q (w 0x129c088820108ce 0x161426e80210166 0x4401b8001007e 0x600580170012) (w 0x19b43468049091d 0x412740098be6 0x15fc364869301da 0x3143a4400b951a))) (q (q (w 0x2a3439e400b8016 0x2a3439d40118ff2 0x2e008800b0fd2 0x2c40380150cf1) (w 0x2d445d803a8017 0x5605a80468023 0x47407f88b101f5 0x192443581b5019e)) (q (w 0x2a42bf86cb0d82 0x1e400840178002 0x46070844500e6 0x1c40934017802e) (w 0x1f1c3128ba104b2 0x2f6c49485cf021a 0x286c0da8209057a 0x17ec43582e905ce))))) (q (q (q (q (w 0x1b2c36086490c7a 0x5e0028016804b 0x4439586dd1061 0x2c00b8015802a) (w 0x40548026802f 0x128452387e0804f 0x1484013870d093e 0x163452b86a90716)) (q (w 0x1f3408682090142 0x4741738a091106 0x17ec2f7886b0d26 0x1b2401286490c7a) (w 0x15fc46386cb0d82 0x1f7c3f187e9001a 0x2a40af8005002e 0xcd200bc0010016))) (q (q (w 0x1c3425081c511ea 0x295c354838b004e 0x824050858d0ec2 0x282444187cd021a) (w 0x21ac349811d05ce 0x192431e85fb0bde 0x1b2c36086c9004a 0x1fcc067857f118e)) (q (w 0x2a400b87f90fde 0x4005815f000a 0x1f740088808802f 0xe4c26b86b28023) (w 0x44525883515b6 0x231c17388830412 0x18f4360886b0c92 0x43fe857f0d96)))) (q (q (q (w 0x2c00b88070fda 0x4605a803a8017 0x5aa00bc00116e1 0x42013c0010a7e) (w 0x9c00b8119022e 0x2a02008c00b151a 0xe1401885ed02c2 0x190459187090152)) (q (w 0x1d24084846510ba 0x2c00880150002 0x443ab87e88023 0x46000800b0a7e) (w 0x2c0088bb10ff1 0x2a7440340118002 0x4005853f0022 0x2642c881f08017))) (q (q (w 0x46000815b02e6 0x1400ac0a900b5 0x6e40e140178002 0x48a013c76114ae) (w 0x199c3988adb0726 0x179c48280a1136a 0x220c104810d004e 0x9417482e7023a)) (q (w 0x63436188950c7a 0x21ac0da86cb0c92 0x135c272857f0d82 0x5c3fe80051192) (w 0x162013c0010016 0xae04f817d086e 0x9c29f80171539 0x49200bc0010016)))))) (q (q (q (q (w 0x17cc24682e9015a 0x9e42e8a250c82 0xc646e8249119d 0x222c3478249074d) (w 0x112c18c4033891e 0x27c04082150686 0xde000843714fa 0x123c1aa80ad11c5)) (q (w 0x18ec2fc8693153e 0xbc0dc829311a6 0x3bc01a800f04da 0x24401b80fd01aa) (w 0xba450d899c801f 0x192431e886b136a 0x1a345e780dd021a 0xc5441d80270d2e))) (q (q (w 0x247c27540278912 0x2a6c0f98653119e 0xb2415f80330762 0x118c502858513c2) (w 0x3c418402f804e 0x1c240138463005e 0x1d2404f80810086 0x141f6882d018a)) (q (w 0x201c5028813104a 0x44015400f8002 0x280c15c88310023 0x1a4c00d402792de) (w 0x1b6c36c82bf0c92 0x4200dca3513c2 0x118c00d88310122 0x221c3a48709004e)))) (w 0x3c29f85c5018a 0x28144098825000a 0x7c001100e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,2040039),(2,67),(3,139104932773974),(4,15200594551629190643732),(5,136354474934356),(6,116556622143572),(7,74961665925812270312103976),(9,15101255893),(10,8412260286498553372738),(11,1117015867319590998),(12,1441283832758083696),(14,1013428124195627048),(15,520002966775631453461763805094961352376386),(16,117655798071382),(17,15101280465),(18,13909390028708994416669),(20,5050622080719186267824595451658306),(22,2150190462047361845669521973714953),(24,20272958263246860783006024660108541969),(26,103366039732372),(28,569520428081683032338626125920),(29,9798992004),(30,138546787582048),(32,1013428127350022302),(37,2434166483047298137000809954033704),(42,227054990180374),(49,1085494518890553480),(50,8892357587952531865700),(51,74961333852893748095025192),(54,136349911851128),(67,68727597834343),(69,153825244086824922074596353721009401135120),(70,1035945575999717572),(74,794711),(75,2150185511194969101626606468169748),(79,118208171581587),(82,1117024664420122726),(84,125350835830825),(85,13909408043109920317462),(87,1035945570361876582),(88,1008874494372872279),(92,2039848),(94,9335079445721561858256),(96,8322211925),(101,138555177050236),(114,1139547060267827320),(126,11074052136),(128,127008694263967),(137,262474421304599456974683562005),(149,945823972746265076228264656927),(161,1139537163924963430),(171,226507784855653),(172,1080987619922149404),(177,1121513962543554646),(188,8301998720048258031644),(196,117658214178902),(197,1026937277233283269),(198,175929981485087),(203,871612556682229075378531115037),(212,11807051201149951484010),(218,3129451),(229,633901471333117019188083982540),(238,127008694263941),(250,563016480988872735),(256,8389378135),(258,1040453574142902404),(261,1711543788650840109),(262,1035951067181654112),(280,1139536064412590180),(289,170431214903318),(341,968389928965824646),(396,1026937276964839556),(450,1116968032187777040),(509,77380403053824951515848824),(513,77380550699847784177729733),(533,123709487833223),(550,123708883837061),(558,2031657),(611,3449113),(636,1711436586065633325),(637,123709689479301),(645,1878069770868924493),(646,46733808074781),(662,1396176914292989974),(707,208915598630972),(708,25502392379),(743,1751958533056086060),(744,1823994134176776196),(767,131956832239737),(771,53332622876701),(775,1085494518890553540),(780,127008492937426),(798,3547447),(804,3547457),(840,131407076245681),(841,3514721),(857,33854018585804027250196524),(878,1024029),(897,1026937277233332422),(957,122060220211335),(959,127008694296791),(982,77380550699847784177729740),(990,210014841978902),(1003,8389091350),(1050,25636610142),(1058,3383607),(1062,136905372737751),(1063,3416445),(1069,262472003526792244406432153644),(1070,27716730902),(1074,1139536064413335652),(1077,3383679),(1089,170432422879279),(1098,3416405),(1099,227064654274647),(1115,25636610158),(1123,991280),(1134,262470492037476332793191841836),(1167,33551491928950896100589612),(1198,1116978477548609557),(1213,1139547059529613432),(1214,68727664902204),(1231,21475860509),(1247,20804059167),(1255,47834460635174),(1264,1024060),(1278,1135033560404377661),(1282,794715),(1284,2539539),(1286,136354743590953),(1293,210027525054511),(1306,208915598811237),(1334,3547196),(1339,21542715414),(1346,60479716868155),(1356,3137555),(1359,193520556679185),(1387,1153054011597529264),(1389,8389599342),(1400,25300754502),(1403,46733807820822),(1424,127001042673703),(1425,21475762193),(1445,1035953273653952553),(1452,1035953266204901417),(1465,1819512527667970077),(1467,15503138903),(1511,23690125317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x23742e88bcf153d 0x1432008c2bd16e6 0x2bda00dc607012e 0x4446e810d0602) (w 0x65a008c2c7057a 0x191c44a84c70d26 0x962013c6430c8a 0x173c00886250116)) (q (w 0xb1c01382e91436 0x21ac504801b057a 0x181c2318009108a 0x2814007872b12ba) (w 0x209440988070152 0x4002800b002e 0x1fb43dc80148013 0x400487f90016))) (q (q (w 0x2a4005c0b90013 0x240018b4b0002 0x254004c0010016 0x204c11888148017) (w 0x136405c400f8002 0xc3ff87fd0023 0x240588807002b 0x2aa00bc0010016)) (q (w 0x4443de80550a5a 0x21ac365863d0ffa 0x24005857f0d82 0x52004c0170002) (w 0x2440380010016 0x1ff427080098016 0x83200ac0010016 0x1ff400a88070006)))) (q (q (q (w 0x2600080090016 0x421d83c90179 0x1fbc40880090017 0x5600088150002) (w 0x54200843b10c9 0x560008009102a 0x113200bc0130011 0x110401d87030646)) (q (w 0x421583c9013e 0x6c01287208037 0x1f0426f81f50e82 0x242bf8811101a) (w 0x43f78017002a 0x18f444188c6802f 0x1aca013c57f0d96 0x82c00b80270b12))) (q (q (w 0x1b2c32486c3109e 0x21ac2d788350726 0x542c2857f0d82 0xae4cf8720802f) (w 0x2044004801700c9 0x1aca00bc0010fde 0x11ac11684c104e6 0x16bc1058299052a)) (q (w 0x1614088820115e2 0x213c365863d0c92 0x15fc360886b0d86 0xce00a8017005f) (w 0x211421e86410055 0x2405c81bf0532 0x408880031016 0x1f7c1ea80288057))))) (q (q (q (q (w 0x161440687c10056 0xcc40980031016 0x560008015002e 0x1cb200bc6490319) (w 0x4c00581a90036 0x1b2c3248005004a 0x24360886b036a 0xa600a84e50afe)) (q (w 0xd442c382bf0d65 0x21ac013820b003e 0x192431e884f0a16 0x2b6c36586c30d82) (w 0x5400484850afe 0x3200fc585000a 0xa426b801f0026 0x5e2006c0150012))) (q (q (w 0x15fc3dc80250886 0x343fd80090876 0x622012c01509ca 0x135c00f87db087a) (w 0x3401280150012 0x17fc0808018801b 0x242bf86cb0c92 0x36000800d0fee)) (q (w 0xf2003c0070ff1 0x1c00484850016 0x340048485007a 0xca40c5860e800f) (w 0x2e00083c90026 0x662cc85070255 0x17d42f9884f10d6 0x1ba400c401f8b0a)))) (q (q (q (w 0x1dec1554019909e 0xb2012c619040a 0xd2013c8351532 0x4020831901fa) (w 0xdac48f80308053 0x9c23784690052 0x1f5c21e806b0692 0x9e2c281090012)) (q (w 0x26fc31b863d0031 0x1c24013811f0226 0x19c40e801f003a 0x20942c283c90016) (w 0x2421e87e90fa6 0xae43a481090fae 0x2e00a89e10592 0x18f417481d7137d))) (q (q (w 0x20d442e86e90c82 0x774031802508ae 0x2400584d9103a 0x1d240848007002a) (w 0x141c2cc400b801a 0x10f400d800a8033 0x1c006806d0012 0x82003c009109a)) (q (w 0x5400387f90022 0x4440d4007801a 0x34003882d0006 0x2e0178007802a) (w 0x2bc42608897015d 0x100408887bd0532 0x1b0443586cb0c7a 0x2e003857f0016)))))) (q (q (q (q (q (w 0x22da006c43d0011 0x21ac02a82991642 0x130445b4011908a 0x211443580550532) (w 0x2421e806c8037 0x1c20080e51062 0x273a00ec00b0012 0x90a00fc4bd0976)) (q (w 0x2a14374885b0c7a 0x13e400c801f0b5e 0x444250801b0da2 0x8041ea80150b0a) (w 0x64025401b800e 0x6c40e80110da2 0x1fa4100846b08ce 0x3944188585003a))) (q (q (w 0x100400a80090222 0x2c3e98825000e 0x6605c800b88ba 0x136437489fd14d9) (w 0x1eb42c285210b5e 0x10f421c843b0196 0x16f400180150792 0x4004800b0032)) (q (w 0x32c26c8142803b 0xc0038401002a 0x2c004801d0032 0x100c3488ad6802b) (w 0x72c1ab808d06fa 0x10041e480150b2e 0x2c2de8003000e 0x56000801d0012)))) (q (q (q (w 0x56200cc43b0011 0x2400c80cb0dba 0x6a00ec0150016 0xc40d88210f9e) (w 0x743f380c10016 0x1354003c007002a 0x1b2c00b87408017 0x4c01c857f0202)) (q (w 0x244068007090a 0x4e00384e10002 0xe1422b8a771645 0x1d241a38109004a) (w 0x1dfc080802309f6 0x2426a881d0652 0x40098813000e 0x4e0008007141a))) (q (q (w 0x28d405281010e81 0x1b0c278884f03ea 0x14fc004857f15b6 0x40038087000a) (w 0x60c1fd40058026 0x165c2df800900da 0x2c8c38480070a7e 0x213c51a4015800e)) (q (w 0x204c00a80070c86 0x160008013000a 0x2d6400340138172 0x1a00bc001002b) (w 0xc009801709c6 0x13843fc4005800a 0x400287ef000e 0x143f7800702c6))))) (q (q (q (w 0x138400340058002 0x14200800f0027 0x2ddc405400f8afa 0x1c04380050026) (w 0x52007c001001e 0x400788130006 0x3c40980b90007 0xb2c4be40138002)) (q (w 0x161405c800d0e56 0x3c00c803d0a02 0x4c0038009090a 0x36009800709c6) (w 0x2c40e801102ad 0x25ec409803d0222 0x142008009090a 0x40068007001e))) (q (w 0x138c00140018172 0x70002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4135,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),Z2170,Z3454⟩,⟨(R u100 Z183 100),(R (R Z1310 u28 28) u58 58),(R Z2429 u127 127),Z3722⟩,⟨(R u12 Z513 12),Z1729,Z2764,Z3911⟩,⟨Z812,(R u110 (R u101 Z1939 101) 110),(R u92 Z3085 92),Z4014⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u110 (R u101 Z2304 101) 110),Z3525⟩,⟨Z335,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u57 Z2490 57),Z3794⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z1788 u36 36),Z2806,Z3953⟩,⟨Z903,(R u101 Z1997 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R u110 Z2370 110),Z3614⟩,⟨(R u1 Z415 1),(R u32 Z1511 32),Z2613,Z3858⟩,⟨(R Z668 u69 69),(R (R u100 Z1866 100) u108 108),Z2863,Z3973⟩,⟨(R u27 Z954 27),(R u100 Z2048 100),(R (R Z3313 u96 96) u127 127),Z4087⟩⟩,⟨⟨(R u65 Z127 65),Z1220,Z2389,Z3670⟩,⟨(R u12 Z471 12),(R Z1550 u96 96),(R u52 Z2658 52),Z3882⟩,⟨(R (R Z745 u16 16) u31 31),(R u101 Z1895 101),(R u57 Z2928 57),Z3997⟩,⟨(R Z1010 u28 28),(R u121 Z2093 121),Z3340,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),Z3465⟩,⟨Z262,(R u92 Z1316 92),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3755⟩,⟨(R u27 (R u12 Z518 12) 27),(R u100 Z1750 100),Z2771,Z3915⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 Z1960 37),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u101 Z2313 101),Z3550⟩,⟨Z353,(R u21 Z1456 21),(R u52 Z2553 52),Z3817⟩,⟨Z618,(R u100 Z1799 100),(R u63 Z2823 63),Z3957⟩,⟨Z922,Z2011,(R u110 Z3204 110),Z4043⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1190 32),(R u110 Z2374 110),Z3619⟩,⟨(R u65 Z440 65),(R u32 Z1515 32),(R Z2641 u116 116),Z3863⟩,⟨(R (R Z693 u16 16) u46 46),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2893,Z3978⟩,⟨Z972,(R u100 Z2054 100),Z3318,Z4091⟩⟩,⟨⟨Z139,(R Z1229 u96 96),(R u63 Z2398 63),Z3703⟩,⟨Z476,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u52 (R Z2668 u36 36) 52),Z3886⟩,⟨Z763,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4001⟩,⟨(R u92 Z1026 92),(R u121 Z2106 121),Z3384,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R Z2218 u108 108),Z3501⟩,⟨(R Z298 u69 69),(R Z1339 u122 122),(R u110 Z2464 110),Z3760⟩,⟨(R u27 (R u12 Z522 12) 27),(R u100 Z1754 100),Z2791,Z3942⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u31 31),(R u110 Z2359 110),Z3569⟩,⟨Z392,(R u85 Z1487 85),(R (R Z2589 u116 116) u122 122),Z3824⟩,⟨(R Z643 u5 5),Z1809,Z2839,Z3962⟩,⟨Z927,Z2026,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4047⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1197 32),(R u110 Z2378 110),Z3639⟩,⟨(R u65 Z449 65),Z1525,(R Z2645 u116 116),Z3873⟩,⟨Z698,(R u37 Z1879 37),(R Z2906 u116 116),Z3983⟩,⟨Z989,Z2061,Z3325,Z4096⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1242 57),Z2404,Z3710⟩,⟨Z492,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨Z771,(R u37 Z1909 37),(R u121 Z2943 121),Z4006⟩,⟨(R Z1038 u116 116),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3417,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2222,Z3519⟩,⟨(R Z326 u5 5),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u110 Z2476 110),Z3776⟩,⟨Z556,Z1763,Z2797,Z3948⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1986 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4031⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),(R u110 Z2366 110),Z3575⟩,⟨Z404,Z1500,Z2594,Z3835⟩,⟨Z648,(R u100 Z1845 100),(R Z2854 u127 127),Z3968⟩,⟨Z936,(R u100 Z2043 100),Z3302,Z4083⟩⟩,⟨⟨(R u65 Z115 65),Z1205,Z2383,Z3663⟩,⟨(R u12 Z460 12),Z1543,(R u52 Z2651 52),Z3878⟩,⟨(R u110 Z715 110),(R u101 Z1890 101),(R Z2911 u116 116),Z3991⟩,⟨(R u52 Z999 52),(R u57 Z2074 57),Z3331,Z4100⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1271 121),Z2415,Z3716⟩,⟨Z504,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨Z775,(R u101 Z1934 101),(R u121 Z3028 121),Z4010⟩,⟨(R u85 Z1061 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3437,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),Z2188,Z3456⟩,⟨(R u100 Z186 100),(R (R Z1311 u28 28) u58 58),(R Z2432 u127 127),Z3724⟩,⟨(R u27 (R u12 Z515 12) 27),Z1732,Z2767,Z3912⟩,⟨Z818,(R u110 (R u101 Z1940 101) 110),(R (R (R Z3099 u108 108) u116 116) u122 122),Z4017⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u110 (R u101 Z2307 101) 110),Z3540⟩,⟨Z336,Z1447,(R u121 Z2516 121),Z3795⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u100 Z1796 100),(R u63 Z2811 63),Z3954⟩,⟨Z906,(R u101 Z1998 101),(R u110 Z3187 110),Z4040⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R u110 Z2371 110),Z3615⟩,⟨(R u1 Z417 1),(R u32 Z1512 32),(R Z2620 u59 59),Z3859⟩,⟨(R Z669 u69 69),(R (R u100 Z1867 100) u116 116),(R u52 Z2866 52),Z3974⟩,⟨(R u27 Z956 27),(R u100 Z2049 100),(R (R Z3314 u96 96) u127 127),Z4088⟩⟩,⟨⟨(R u65 Z128 65),Z1221,(R u63 Z2390 63),Z3689⟩,⟨(R u12 Z472 12),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u52 Z2660 52),Z3883⟩,⟨(R (R Z747 u16 16) u31 31),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3998⟩,⟨(R u92 Z1017 92),(R u121 Z2096 121),Z3341,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨Z284,(R u92 Z1317 92),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3756⟩,⟨(R u12 Z519 12),(R u100 Z1751 100),Z2776,Z3916⟩,⟨Z830,(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u101 Z2317 101),Z3563⟩,⟨Z359,(R u85 Z1475 85),(R u52 Z2554 52),Z3820⟩,⟨Z619,(R u100 Z1800 100),(R u63 Z2824 63),Z3958⟩,⟨Z923,Z2019,(R Z3206 u122 122),Z4044⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1191 32),(R u110 Z2375 110),Z3620⟩,⟨(R u65 Z443 65),(R u32 Z1516 32),(R Z2642 u116 116),Z3864⟩,⟨(R (R Z694 u16 16) u46 46),(R u37 Z1874 37),Z2894,Z3979⟩,⟨Z981,(R u100 Z2055 100),Z3321,Z4092⟩⟩,⟨⟨Z141,(R Z1230 u96 96),(R u63 Z2399 63),Z3706⟩,⟨Z478,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 (R Z2672 u36 36) 52),Z3897⟩,⟨Z764,Z1905,(R u121 Z2938 121),Z4002⟩,⟨Z1027,(R u121 Z2109 121),Z3385,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R Z2219 u108 108),Z3505⟩,⟨Z305,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2469,Z3762⟩,⟨(R u27 Z528 27),Z1755,Z2792,Z3943⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),(R u121 Z3150 121),Z4028⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R u110 Z2361 110),Z3570⟩,⟨Z396,(R u85 Z1490 85),(R (R Z2591 u116 116) u122 122),Z3825⟩,⟨(R Z644 u5 5),Z1810,Z2842,Z3963⟩,⟨Z929,Z2031,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1199 32),(R u110 Z2379 110),Z3645⟩,⟨(R u65 Z450 65),Z1532,Z2646,Z3874⟩,⟨(R u110 Z701 110),(R u37 Z1882 37),(R Z2907 u116 116),Z3984⟩,⟨Z992,Z2064,Z3326,Z4097⟩⟩,⟨⟨(R u12 Z155 12),(R u57 (R u27 Z1248 27) 57),Z2409,Z3712⟩,⟨Z495,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨Z772,(R u37 Z1911 37),(R u121 Z2944 121),Z4007⟩,⟨(R u21 Z1052 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3432,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2276,Z3521⟩,⟨Z331,(R u92 Z1435 92),(R u110 Z2477 110),Z3786⟩,⟨(R (R Z559 u76 76) u91 91),Z1765,Z2802,Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u110 Z2367 110),Z3578⟩,⟨Z405,(R u32 Z1501 32),(R u52 Z2600 52),Z3840⟩,⟨Z650,(R u100 Z1848 100),(R Z2856 u127 127),Z3970⟩,⟨(R u27 Z941 27),(R u100 Z2044 100),Z3304,Z4084⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R u63 Z2385 63),Z3665⟩,⟨(R u12 Z462 12),Z1544,(R u52 Z2652 52),Z3879⟩,⟨(R u110 Z717 110),(R u101 Z1891 101),(R u57 Z2923 57),Z3992⟩,⟨Z1001,(R u57 Z2076 57),Z3333,Z4114⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1280 121),Z2417,Z3718⟩,⟨Z505,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z776,(R u110 (R u101 Z1936 101) 110),(R u121 Z3039 121),Z4011⟩,⟨(R u85 Z1064 85),(R u110 Z2148 110),Z3439,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4137,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨(R Z188 u76 76),(R (R Z1312 u28 28) u58 58),Z2435,Z3735⟩,⟨(R u12 Z516 12),(R Z1735 u36 36),Z2768,Z3913⟩,⟨(R (R Z824 u76 76) u96 96),(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63),Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u110 (R u101 Z2310 101) 110),Z3545⟩,⟨(R Z347 u69 69),(R u21 Z1452 21),Z2537,Z3799⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u100 Z1797 100),(R u63 Z2814 63),Z3955⟩,⟨Z920,(R u101 Z2000 101),(R u110 Z3198 110),Z4041⟩⟩,⟨⟨Z88,Z1182,(R u110 Z2372 110),Z3616⟩,⟨(R u65 Z434 65),(R u32 Z1513 32),Z2636,Z3860⟩,⟨(R Z670 u69 69),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2869,Z3976⟩,⟨Z959,(R u100 Z2050 100),(R (R Z3315 u96 96) u127 127),Z4089⟩⟩,⟨⟨(R u65 Z129 65),Z1224,(R u63 Z2392 63),Z3697⟩,⟨(R u12 Z474 12),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u52 Z2662 52),Z3884⟩,⟨(R (R Z749 u16 16) u31 31),(R u101 Z1898 101),(R u121 Z2935 121),Z3999⟩,⟨(R u92 Z1020 92),(R u121 Z2100 121),Z3351,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z2196 u59 59),Z3495⟩,⟨Z287,(R u92 Z1325 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3758⟩,⟨(R u27 (R u12 Z520 12) 27),(R u100 Z1752 100),Z2777,Z3940⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1962 37),(R u63 (R u57 Z3118 57) 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4162,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u110 Z2356 110),Z3564⟩,⟨Z372,(R u85 Z1481 85),(R Z2566 u58 58),Z3821⟩,⟨Z621,(R u100 Z1801 100),Z2829,Z3959⟩,⟨Z924,Z2020,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4045⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1193 32),(R u110 Z2376 110),Z3632⟩,⟨(R u65 Z446 65),Z1517,(R Z2643 u116 116),Z3866⟩,⟨(R (R Z695 u16 16) u46 46),(R u37 Z1875 37),Z2899,Z3981⟩,⟨(R Z983 u91 91),(R u100 Z2056 100),Z3322,Z4093⟩⟩,⟨⟨(R u12 Z146 12),Z1235,(R u63 Z2401 63),Z3707⟩,⟨Z484,Z1659,Z2700,Z3898⟩,⟨Z767,(R u37 Z1906 37),(R u121 Z2939 121),Z4003⟩,⟨(R u92 Z1029 92),Z2117,Z3388,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R Z2220 u108 108),Z3510⟩,⟨Z308,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2471,Z3763⟩,⟨(R u27 Z531 27),Z1757,Z2793,Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1973 37),(R Z3155 u127 127),Z4029⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R u110 Z2362 110),Z3572⟩,⟨Z401,(R u85 Z1493 85),(R Z2592 u122 122),Z3830⟩,⟨Z645,Z1811,Z2851,Z3964⟩,⟨Z930,(R Z2034 u36 36),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1200 32),(R u110 Z2381 110),Z3651⟩,⟨Z455,Z1533,(R u52 Z2648 52),Z3875⟩,⟨(R u110 Z706 110),(R u37 (R Z1888 u5 5) 37),(R Z2908 u116 116),Z3989⟩,⟨Z995,(R u57 Z2067 57),Z3327,Z4098⟩⟩,⟨⟨(R u12 Z158 12),(R u57 (R u27 Z1251 27) 57),Z2412,Z3713⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3904⟩,⟨Z773,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4008⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2141 u44 44) u58 58),Z3433,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u37 Z2287 37),Z3522⟩,⟨Z333,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2486 u108 108),Z3789⟩,⟨(R (R Z562 u76 76) u91 91),Z1782,Z2803,Z3951⟩,⟨Z883,(R u101 Z1995 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u110 Z2368 110),Z3579⟩,⟨Z406,(R u32 Z1503 32),(R u52 Z2601 52),Z3841⟩,⟨Z656,(R u100 Z1851 100),(R Z2858 u127 127),Z3971⟩,⟨(R u27 Z944 27),Z2045,Z3307,Z4085⟩⟩,⟨⟨(R u65 Z117 65),Z1215,Z2386,Z3666⟩,⟨(R u12 Z463 12),Z1545,(R u52 Z2654 52),Z3880⟩,⟨Z718,(R u101 Z1892 101),(R u57 Z2924 57),Z3995⟩,⟨(R u52 Z1002 52),(R u57 Z2080 57),Z3337,Z4115⟩⟩,⟨⟨Z179,(R Z1282 u91 91),Z2421,Z3719⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨Z805,(R u101 Z1937 101),Z3052,Z4012⟩,⟨(R u85 Z1065 85),(R u110 Z2161 110),Z3445,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4138,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3460⟩,⟨Z247,(R (R Z1314 u28 28) u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3752⟩,⟨(R u12 Z517 12),(R u100 Z1749 100),Z2770,Z3914⟩,⟨(R (R Z828 u76 76) u96 96),Z1958,(R u57 Z3111 57),Z4021⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4157,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1132 21),(R u110 (R u101 Z2311 101) 110),Z3546⟩,⟨(R Z349 u69 69),(R u21 Z1455 21),Z2541,Z3816⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u100 Z1798 100),(R u63 Z2815 63),Z3956⟩,⟨Z921,Z2009,(R u110 Z3200 110),Z4042⟩⟩,⟨⟨(R u1 Z89 1),(R u32 Z1187 32),(R u110 Z2373 110),Z3618⟩,⟨(R u65 Z437 65),(R u32 Z1514 32),Z2639,Z3861⟩,⟨Z671,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u52 Z2878 52),Z3977⟩,⟨Z969,Z2051,Z3317,Z4090⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R u63 Z2394 63),Z3701⟩,⟨(R u12 Z475 12),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u52 Z2665 52),Z3885⟩,⟨Z751,(R u101 Z1901 101),(R u121 Z2936 121),Z4000⟩,⟨(R u92 Z1023 92),(R u121 Z2102 121),Z3353,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R Z2217 u108 108),Z3500⟩,⟨Z288,(R u92 Z1328 92),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3759⟩,⟨(R u12 Z521 12),(R u100 Z1753 100),Z2790,Z3941⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R u121 Z3137 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4163,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1145 21),(R u110 Z2358 110),Z3566⟩,⟨(R Z375 u16 16),(R u85 Z1484 85),(R (R Z2588 u116 116) u122 122),Z3823⟩,⟨Z622,Z1808,Z2838,Z3961⟩,⟨Z925,Z2025,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4046⟩⟩,⟨⟨(R u1 Z100 1),(R u32 Z1196 32),(R u110 Z2377 110),Z3635⟩,⟨(R u65 Z447 65),Z1519,(R Z2644 u116 116),Z3868⟩,⟨(R (R Z697 u16 16) u46 46),(R u37 Z1878 37),Z2901,Z3982⟩,⟨(R Z988 u91 91),Z2057,Z3323,Z4095⟩⟩,⟨⟨(R u12 Z149 12),(R u57 (R u27 Z1239 27) 57),(R u63 Z2402 63),Z3708⟩,⟨Z491,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨Z769,(R u37 Z1908 37),(R u121 Z2942 121),Z4004⟩,⟨(R u92 Z1032 92),Z2126,Z3399,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R Z2221 u108 108),Z3517⟩,⟨(R Z323 u5 5),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u110 Z2475 110),Z3764⟩,⟨Z551,Z1758,Z2796,Z3947⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z3158,Z4030⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1158 85),(R u110 Z2365 110),Z3574⟩,⟨Z403,Z1496,(R (R Z2593 u116 116) u122 122),Z3833⟩,⟨Z647,Z1817,(R Z2853 u127 127),Z3967⟩,⟨Z932,(R u100 Z2042 100),Z3301,Z4082⟩⟩,⟨⟨Z113,(R u32 Z1202 32),Z2382,Z3661⟩,⟨Z459,Z1536,(R u52 Z2649 52),Z3876⟩,⟨(R u110 Z707 110),(R u101 Z1889 101),(R Z2910 u116 116),Z3990⟩,⟨(R u52 Z996 52),(R u57 Z2070 57),Z3328,Z4099⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1268 121),Z2413,Z3715⟩,⟨Z503,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z774,(R u110 (R u101 Z1933 101) 110),(R u121 Z3027 121),Z4009⟩,⟨(R u85 Z1060 85),(R (R Z2142 u46 46) u58 58),Z3434,Z4129⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u85 Z1112 85),(R Z2299 u46 46),Z3524⟩,⟨Z334,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2488,Z3792⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1785,Z2804,Z3952⟩,⟨Z898,(R u101 Z1996 101),(R (R Z3183 u46 46) u58 58),Z4037⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u110 Z2369 110),Z3602⟩,⟨(R u1 Z408 1),(R u32 Z1504 32),(R u52 Z2604 52),Z3854⟩,⟨(R Z666 u69 69),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2859,Z3972⟩,⟨(R u27 Z945 27),Z2046,(R (R Z3312 u96 96) u127 127),Z4086⟩⟩,⟨⟨(R u65 Z118 65),Z1218,(R u63 Z2388 63),Z3668⟩,⟨(R u12 Z470 12),Z1546,(R u52 Z2656 52),Z3881⟩,⟨Z724,(R u101 Z1894 101),(R u57 Z2925 57),Z3996⟩,⟨(R u52 Z1008 52),Z2086,Z3339,Z4116⟩⟩,⟨⟨(R u100 Z180 100),Z1288,Z2426,Z3721⟩,⟨Z512,Z1712,Z2753,Z3910⟩,⟨Z807,(R u101 Z1938 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u85 Z1066 85),(R (R Z2167 u108 108) u122 122),Z3447,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
