import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2744255 : Store4 := (node (node (node (node (node (lf 286725) (lf 33539064504349) (lf 6510329936) (lf 13087506460)) (node (lf 10805813389) (lf 46734412161093) (lf 1639370194458083372) (lf 1597622)) (node (lf 128104984289447) (lf 1679437) (lf 2056403) (lf 139654083887216)) (node (lf 91880723694654925561987088) (lf 14430134419) (lf 3227913) (lf 91880723694654925561987088))) (node (node (lf 4630814725) (lf 12953559213) (lf 55531981545509) (lf 12885426211)) (node (lf 1466531) (lf 125907840311429) (lf 69826438291535) (lf 126456722931776)) (node (lf 1433763) (lf 5436465167) (lf 8523833435) (lf 1433763)) (node (lf 8855301943827497320616) (lf 118761685926086) (lf 3277117) (lf 8855301943827497320616))) (node (node (lf 15944059559941) (lf 140200686117047) (lf 531485236082032678) (lf 1925155)) (node (lf 125906229469349) (lf 127007083520135) (lf 9372022478413690945710) (lf 125357748158536)) (node (lf 12684992677) (lf 62128917192783) (lf 572024230805094462) (lf 12684992677)) (node (lf 63775701377060) (lf 14698569883) (lf 3178833) (lf 63775701377060))) (node (node (lf 117110136283283) (lf 106115691323553) (lf 132506789388489) (lf 15771959336)) (node (lf 127004935774343) (lf 972891882211819716) (lf 9445818463007429755056) (lf 16107880560)) (node (lf 16040583343) (lf 123709085556937) (lf 141304358904033) (lf 16040583343)) (node (lf 106115288703145) (lf 69825498701915) (lf 92368640737296) (lf 106115288703145)))) (node (node (node (lf 1335429) (lf 33538661785629) (lf 794704) (lf 123155772080156)) (node (lf 106113677893777) (lf 55530236715013) (lf 16175177933) (lf 15033876576)) (node (lf 828759099802173604) (lf 7315497029) (lf 1728691) (lf 828759099802173604)) (node (lf 106114751783057) (lf 63777379336260) (lf 3211559) (lf 106114751783057))) (node (node (lf 13221666949) (lf 12684992669) (lf 522476937181429796) (lf 13422362659)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 140203907735783) (lf 13423370312)) (node (lf 1925307) (lf 14027448519) (lf 2056379) (lf 1925307)) (node (lf 3959857203) (lf 119311441764553) (lf 3227973) (lf 3959857203))) (node (node (lf 113809185431687) (lf 864796144299327662) (lf 131407143297191) (lf 17046683683)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 62129722499121) (lf 139651399532616)) (node (lf 8707709976289488437388) (lf 62127843418185) (lf 141304358887615) (lf 8707709976289488437388)) (node (lf 828761849185206420) (lf 1794261) (lf 3178861) (lf 828761849185206420))) (node (node (lf 954848892909928580) (lf 141300197695665) (lf 1080992019110461640) (lf 105565196386356)) (node (lf 8486285992611741450374) (lf 1044953874766045380) (lf 958515) (lf 15772418144)) (node (lf 62125695688745) (lf 123709085556881) (lf 17248952513) (lf 62125695688745)) (node (lf 4228358203) (lf 8523620447) (lf 109960827043856) (lf 4228358203)))) (node (node (node (lf 1597575) (lf 106115557187741) (lf 17248821465) (lf 131951865233436)) (node (lf 123156108116112) (lf 11953940561512800755716) (lf 15906676909) (lf 16107618416)) (node (lf 1044936280432255142) (lf 15906513101) (lf 958517) (lf 1044936280432255142)) (node (lf 132503030833321) (lf 117112149942421) (lf 3162411) (lf 132503030833321))) (node (node (lf 335877) (lf 4362592303) (lf 1062977070778040484) (lf 1753123)) (node (lf 55528894341157) (lf 56630151028807) (lf 140203907735727) (lf 15302418532)) (node (lf 4094042157) (lf 16040714439) (lf 16846266557) (lf 4094042157)) (node (lf 12550856883) (lf 123159866671304) (lf 3227975) (lf 12550856883))) (node (node (lf 936845489248256140) (lf 35738289143856) (lf 1071984270166769830) (lf 105564391079976)) (node (lf 1368103) (lf 4899528773) (lf 62129655382064) (lf 126458065109076)) (node (lf 7449485359) (lf 101553310987325458780586000) (lf 1153061709118554334) (lf 7449485359)) (node (lf 855785096552530086) (lf 1843405) (lf 3285391) (lf 855785096552530086))) (node (node (lf 119857237680274) (lf 9445602264933595480224) (lf 1941739) (lf 14362771508)) (node (lf 2751782949) (lf 1794253) (lf 1007715) (lf 15772450916)) (node (lf 35737416605737) (lf 132505178546321) (lf 3195139) (lf 35737416605737)) (node (lf 12819325083) (lf 140202833862875) (lf 125353990062096) (lf 12819325083)))) (node (node (node (lf 1089541) (lf 106115557138605) (lf 6913040483) (lf 12080021539)) (node (lf 417827) (lf 125908377215173) (lf 69826572574823) (lf 116561118134336)) (node (lf 1342104577880981538) (lf 1695823) (lf 1040503) (lf 1342104577880981538)) (node (lf 132504104607913) (lf 14295802005) (lf 3309867) (lf 132504104607913))) (node (node (lf 4899282961) (lf 8523341871) (lf 1892455) (lf 15301640227)) (node (lf 99517413531813) (lf 127007486189767) (lf 131407143362735) (lf 17047249022)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 140754267504828) (lf 7315365933)) (node (lf 32988906012708) (lf 2056411) (lf 3195211) (lf 32988906012708))) (node (node (lf 14161191059) (lf 106115691421873) (lf 128108608659625) (lf 14362673192)) (node (lf 100617059377319) (lf 119310502125765) (lf 9445818464107210014896) (lf 15034138720)) (node (lf 12819243183) (lf 114912858284177) (lf 1148555359906676926) (lf 12819243183)) (node (lf 104465887019174) (lf 1745053) (lf 3219847) (lf 104465887019174))) (node (node (lf 4026769434) (lf 1630403) (lf 1941613) (lf 15772057652)) (node (lf 97318121824421) (lf 1925327) (lf 811059) (lf 131956831289446)) (node (lf 35737416572945) (lf 14430150867) (lf 3326211) (lf 35737416572945)) (node (lf 9224227824150620029082) (lf 140202699612375) (lf 92369446043676) (lf 9224227824150620029082))))) (node (node (node (node (lf 17314365444) (lf 35738221977645) (lf 6510329936) (lf 109961632350236)) (node (lf 778267) (lf 55530505183301) (lf 16175177957) (lf 13423263816)) (node (lf 101716705222821) (lf 5436448837) (lf 2056371) (lf 101716705222821)) (node (lf 91882494582086001678942224) (lf 14698569875) (lf 3293467) (lf 91882494582086001678942224))) (node (node (lf 11074117765) (lf 12953559197) (lf 522476937181675588) (lf 12886237248)) (node (lf 1859747) (lf 125908377182341) (lf 69826438291503) (lf 15772155968)) (node (lf 1532079) (lf 6375989319) (lf 8523833403) (lf 1532079)) (node (lf 8855234388183685070992) (lf 122060287959238) (lf 3350935) (lf 8855234388183685070992))) (node (node (lf 42333143965709) (lf 140200686117039) (lf 131407277777095) (lf 1925283)) (node (lf 125905424130181) (lf 127008023109831) (lf 1974385) (lf 126457259802696)) (node (lf 11611185293) (lf 53331750412305) (lf 572024230804963390) (lf 11611185293)) (node (lf 101716973625493) (lf 16846119067) (lf 3211601) (lf 101716973625493))) (node (node (lf 99516339626117) (lf 141300197744817) (lf 132506789388457) (lf 131952670539816)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 1007733) (lf 17047404670)) (node (lf 16040452239) (lf 132505178579145) (lf 141304358904001) (lf 16040452239)) (node (lf 105565532897448) (lf 6510338139) (lf 98965710602256) (lf 105565532897448)))) (node (node (node (lf 1597573) (lf 11658630518499585654812) (lf 15101321377) (lf 125354795368476)) (node (lf 123708011454621) (lf 55531042086981) (lf 16175177901) (lf 15302312036)) (node (lf 8560118009301034123428) (lf 5167947789) (lf 137454121795762) (lf 8560118009301034123428)) (node (lf 132504104607919) (lf 7785324626) (lf 3227943) (lf 132504104607919))) (node (node (lf 13221798021) (lf 1564735) (lf 128108474179749) (lf 13423108168)) (node (lf 29139809902597) (lf 8412670170696942895236) (lf 132507192058063) (lf 14228676692)) (node (lf 1053944579064430754) (lf 14966989007) (lf 17114816731) (lf 1053944579064430754)) (node (lf 12282405043) (lf 123709622509769) (lf 3293509) (lf 12282405043))) (node (node (lf 113811198713999) (lf 1144019871287689390) (lf 1071984270166999238) (lf 17046986878)) (node (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 62129789829200) (lf 14363033684)) (node (lf 1433647) (lf 62128917192781) (lf 140204578824415) (lf 1433647)) (node (lf 846776247694688404) (lf 1794205) (lf 3309933) (lf 846776247694688404))) (node (node (lf 954862087519248530) (lf 7121298999747529801888) (lf 1080992019110461608) (lf 13087703092)) (node (lf 8486322024707295297670) (lf 181425459019852) (lf 1007735) (lf 131956428636256)) (node (lf 35737416622097) (lf 132505178579089) (lf 17248821441) (lf 35737416622097)) (node (lf 4094124083) (lf 8523604059) (lf 116557896908816) (lf 4094124083)))) (node (node (node (lf 1335443) (lf 12953559227) (lf 15101272225) (lf 139648446742556)) (node (lf 1335331) (lf 117111747322053) (lf 130307497500845) (lf 17047142526)) (node (lf 1044936280432255140) (lf 1679557) (lf 7852564565) (lf 1044936280432255140)) (node (lf 106114751766673) (lf 14564368581) (lf 3195179) (lf 106114751766673))) (node (node (lf 598021) (lf 69823350956079) (lf 1044961022799544484) (lf 1753251)) (node (lf 55528894275589) (lf 179225630408775) (lf 132507191861423) (lf 15436636262)) (node (lf 7315267629) (lf 13893165199) (lf 2105581) (lf 7315267629)) (node (lf 12282388627) (lf 6376087635) (lf 3293511) (lf 12282388627))) (node (node (lf 936845490254913678) (lf 4362584124) (lf 1071983720075411622) (lf 13087604776)) (node (lf 56628003282983) (lf 5436416071) (lf 132507192107185) (lf 15772319828)) (node (lf 7449468967) (lf 101553901283135817486237712) (lf 1153061709118554302) (lf 7449468967)) (node (lf 104465954169010) (lf 1843357) (lf 3342703) (lf 104465954169010))) (node (node (lf 119859250954395) (lf 9445602264933327044768) (lf 1958123) (lf 123157382692916)) (node (lf 3288670247) (lf 1925325) (lf 1007699) (lf 131956697071716)) (node (lf 62125695672361) (lf 132506252353681) (lf 3227907) (lf 62125695672361)) (node (lf 16845889723) (lf 123710025162959) (lf 15771762704) (lf 16845889723)))) (node (node (node (lf 106501) (lf 106115557138589) (lf 15504023779) (lf 12080930868)) (node (lf 811043) (lf 117111478853765) (lf 62129856897103) (lf 14362869824)) (node (lf 1433773) (lf 5436465223) (lf 974951) (lf 1433773)) (node (lf 132503030800529) (lf 972894631594852500) (lf 3326251) (lf 132503030800529))) (node (node (lf 598057) (lf 106115691405495) (lf 531485236082262086) (lf 15302156388)) (node (lf 95119098552453) (lf 113812943986823) (lf 9372026984762366017742) (lf 116561655005256)) (node (lf 11879686309) (lf 1712209) (lf 2089087) (lf 11879686309)) (node (lf 522450545680990244) (lf 1794203) (lf 3244363) (lf 522450545680990244))) (node (node (lf 14161240211) (lf 106115691421857) (lf 132506789404873) (lf 123156577386536)) (node (lf 127005338443943) (lf 128107668906183) (lf 8892402629997261095088) (lf 15302574180)) (node (lf 16040468655) (lf 132506252353743) (lf 17249067249) (lf 16040468655)) (node (lf 106115288719541) (lf 1679517) (lf 85771570872336) (lf 106115288719541))) (node (node (lf 4026769420) (lf 1728707) (lf 62129722662989) (lf 131953475846196)) (node (lf 101716168335525) (lf 1794243) (lf 679987) (lf 139653412798566)) (node (lf 62126769446953) (lf 14698586323) (lf 3350935) (lf 62126769446953)) (node (lf 1548349) (lf 140202699579599) (lf 98966515908636) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 794718) (lf 116558702215196)) (node (lf 778303) (lf 55531042054213) (lf 132507057823949) (lf 14228570196)) (node (lf 128104984289445) (lf 7315529805) (lf 1859795) (lf 128104984289445)) (node (lf 106114751783081) (lf 8043744303020015894674) (lf 3227941) (lf 106114751783081))) (node (node (lf 13221601413) (lf 12685058221) (lf 522476937181675556) (lf 1597475)) (node (lf 1351717) (lf 8412670172896167502018) (lf 13503521126143398363182) (lf 131954281152576)) (node (lf 1925295) (lf 7449731143) (lf 2089211) (lf 1925295)) (node (lf 8855301943827497320592) (lf 122060220809414) (lf 3178821) (lf 8855301943827497320592))) (node (node (lf 95118293082253) (lf 140200551866551) (lf 131407277777063) (lf 16107044899)) (node (lf 125906229502117) (lf 118211393151111) (lf 62129856946225) (lf 15772221512)) (node (lf 15906218149) (lf 62127843434513) (lf 572024230268092478) (lf 15906218149)) (node (lf 846777897163571364) (lf 15101288661) (lf 3244369) (lf 846777897163571364))) (node (node (lf 117110136283269) (lf 141300197744801) (lf 128108474212521) (lf 139649252048936)) (node (lf 127005875298439) (lf 1044953874296258756) (lf 958563) (lf 125359358771296)) (node (lf 1450033) (lf 114912724066449) (lf 141304358772929) (lf 1450033)) (node (lf 105565532881064) (lf 69825498701903) (lf 12214992912) (lf 105565532881064)))) (node (node (node (lf 1204359) (lf 11658617006051033448476) (lf 123710025179297) (lf 126454307012636)) (node (lf 123708011454609) (lf 55531042021381) (lf 132507057627309) (lf 15436529766)) (node (lf 1044931881915957412) (lf 14027432133) (lf 958565) (lf 1044931881915957412)) (node (lf 106114751766697) (lf 63777379336260) (lf 3309863) (lf 106114751766697))) (node (node (lf 13356032135) (lf 4362592315) (lf 130307497435301) (lf 14227767331)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 132507192058031) (lf 1753283)) (node (lf 1417261) (lf 16040730831) (lf 17114816699) (lf 1417261)) (node (lf 12550840499) (lf 123709622493385) (lf 3342661) (lf 12550840499))) (node (node (lf 5436219409) (lf 1581121) (lf 1071984270166999206) (lf 98967321215016)) (node (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 62129789829168) (lf 123159530176596)) (node (lf 3288719399) (lf 62128917192777) (lf 140204578824383) (lf 3288719399)) (node (lf 846777897163456660) (lf 15101239501) (lf 3342701) (lf 846777897163456660))) (node (node (lf 954862087519248516) (lf 9445602264933595545776) (lf 1049465172316979368) (lf 109963242962996)) (node (lf 1384489) (lf 1695949) (lf 974931) (lf 139653010145376)) (node (lf 62126769446959) (lf 132506252353737) (lf 3162371) (lf 62126769446959)) (node (lf 8254890043) (lf 8523604047) (lf 14362476560) (lf 8254890043)))) (node (node (node (lf 1597587) (lf 12685107381) (lf 9445746397715736690848) (lf 11274616867)) (node (lf 303139) (lf 125907840344261) (lf 8855504637150434525356) (lf 13087801408)) (node (lf 385069) (lf 15906480325) (lf 7852564533) (lf 385069)) (node (lf 132504104607917) (lf 14564368533) (lf 3244331) (lf 132504104607917))) (node (node (lf 335889) (lf 8523358271) (lf 1062975421309026468) (lf 15033172003)) (node (lf 88253503491431971867082756) (lf 179227241070663) (lf 140203773452495) (lf 1925315)) (node (lf 4094009381) (lf 16040845519) (lf 2105533) (lf 4094009381)) (node (lf 12550824083) (lf 6376087579) (lf 3342663) (lf 12550824083))) (node (node (lf 936845490254913676) (lf 4362584112) (lf 132506789404901) (lf 109962437656616)) (node (lf 1324083581899038754) (lf 5436416069) (lf 141303419314353) (lf 131955623329876)) (node (lf 7449600047) (lf 123709085573321) (lf 1153061709118423230) (lf 7449600047)) (node (lf 101167352135846) (lf 1745101) (lf 3252619) (lf 101167352135846))) (node (node (lf 1286173) (lf 9445602263833815416992) (lf 1925347) (lf 125356405981236)) (node (lf 3288670245) (lf 1695939) (lf 1007667) (lf 139653278580836)) (node (lf 62126769446957) (lf 1728595) (lf 3252619) (lf 62126769446957)) (node (lf 12550824091) (lf 140202833862871) (lf 139647641436176) (lf 12550824091)))) (node (node (node (lf 303109) (lf 12953559221) (lf 8634112179769926238370) (lf 1490979)) (node (lf 1351843) (lf 125907571875973) (lf 69826572574799) (lf 123158187999296)) (node (lf 1532077) (lf 6376005711) (lf 8523800679) (lf 1532077)) (node (lf 132504104607889) (lf 999917878962176198) (lf 3178801) (lf 132504104607889))) (node (node (lf 1188989886728896516) (lf 140200686117051) (lf 531485236082262054) (lf 15435874339)) (node (lf 125905692598437) (lf 127008023060679) (lf 8855513644349823500462) (lf 14362935368)) (node (lf 12685025453) (lf 53331750412361) (lf 69826438225983) (lf 12685025453)) (node (lf 63775701377074) (lf 14967070931) (lf 3293515) (lf 63775701377074))) (node (node (lf 945853788618653843) (lf 106115691389105) (lf 132506789404841) (lf 125355600674856)) (node (lf 100616656707719) (lf 128107668906181) (lf 9445818464107209818288) (lf 15436791910)) (node (lf 12819226791) (lf 123709085573265) (lf 17249067233) (lf 12819226791)) (node (lf 101717107974313) (lf 1008926177527169180) (lf 9663963152) (lf 101717107974313))) (node (node (lf 10805813403) (lf 1859779) (lf 62129722662957) (lf 139650057355316)) (node (lf 128104447402149) (lf 1925339) (lf 4501537042519412064306) (lf 16108052592)) (node (lf 62125695639569) (lf 14295916691) (lf 3178761) (lf 62125695639569)) (node (lf 35738222026805) (lf 1144037465621479630) (lf 12215091228) (lf 35738222026805))))) (node (node (node (node (lf 1204357) (lf 35738221912093) (lf 6510329936) (lf 14362574876)) (node (lf 51681207468046) (lf 46734143692805) (lf 132507057823917) (lf 1753270)) (node (lf 128105521225897) (lf 5436448781) (lf 1859763) (lf 128105521225897)) (node (lf 132503030849705) (lf 1744981) (lf 3309861) (lf 132503030849705))) (node (node (lf 11074183301) (lf 12685058205) (lf 522473088689405988) (lf 1597603)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 13503584177088541343790) (lf 139650862661696)) (node (lf 1532067) (lf 7449862223) (lf 2056411) (lf 1532067)) (node (lf 1466419) (lf 123709622509781) (lf 3195205) (lf 1466419))) (node (node (lf 112711552835717) (lf 140200551833775) (lf 128108608413863) (lf 16107462768)) (node (lf 125906229436549) (lf 127007486173319) (lf 62129856716849) (lf 131954818023496)) (node (lf 15906349229) (lf 53331750395977) (lf 572022031244836926) (lf 15906349229)) (node (lf 846777897163571348) (lf 1843419) (lf 3318163) (lf 846777897163571348))) (node (node (lf 810733704834072708) (lf 106115557171377) (lf 132506789159081) (lf 12215287860)) (node (lf 6715398561535624495238) (lf 1044953874766045382) (lf 958547) (lf 126458870415456)) (node (lf 35737416622121) (lf 132506252353741) (lf 17248952545) (lf 35737416622121)) (node (lf 1531963) (lf 6510338127) (lf 13087408144) (lf 1531963)))) (node (node (node (lf 1335431) (lf 106115557187765) (lf 15101272273) (lf 15771861020)) (node (lf 105563922071696) (lf 11953868503918762827780) (lf 15906676941) (lf 1925302)) (node (lf 1044936279962468516) (lf 1712333) (lf 958549) (lf 1044936279962468516)) (node (lf 97318390276241) (lf 7785324612) (lf 3326247) (lf 97318390276241))) (node (node (lf 139269) (lf 69823350956091) (lf 1062977070778040516) (lf 14228414548)) (node (lf 55528088969221) (lf 1630279) (lf 140203907735759) (lf 15033983072)) (node (lf 3288703013) (lf 14966972615) (lf 2056429) (lf 3288703013)) (node (lf 12148170899) (lf 119311374647496) (lf 3211591) (lf 12148170899))) (node (node (lf 114909770817677) (lf 35738356260913) (lf 1044962122311188646) (lf 12215189544)) (node (lf 8412526040113556504708) (lf 1646665) (lf 62129789599792) (lf 125358553464916)) (node (lf 4228259887) (lf 62128917192721) (lf 140203773386943) (lf 4228259887)) (node (lf 105015777091751) (lf 1843413) (lf 3244399) (lf 105015777091751))) (node (node (lf 1270064576834273307) (lf 9445602264933595545760) (lf 1080992019110232232) (lf 116560312827956)) (node (lf 26940786663461) (lf 1679555) (lf 974899) (lf 126459138850916)) (node (lf 62125695688721) (lf 123709085524113) (lf 3187075) (lf 62125695688721)) (node (lf 12819341499) (lf 123710025195735) (lf 123154966773776) (lf 12819341499)))) (node (node (node (lf 873787397950718084) (lf 12685107357) (lf 1859683) (lf 11275624488)) (node (lf 319523) (lf 112713432342661) (lf 1957999) (lf 109964048269376)) (node (lf 368675) (lf 1941709) (lf 7852433461) (lf 368675)) (node (lf 106114751733905) (lf 119311307415701) (lf 3260715) (lf 106114751733905))) (node (node (lf 598033) (lf 8523341883) (lf 1062977070777794724) (lf 15033720928)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 140203773452463) (lf 16107724912)) (node (lf 7315234853) (lf 16040714383) (lf 1941693) (lf 7315234853)) (node (lf 1482805) (lf 1827035) (lf 3162443) (lf 1482805))) (node (node (lf 12013707411) (lf 4362567728) (lf 128108608659657) (lf 116559507521576)) (node (lf 1324114368627269666) (lf 43985364631620) (lf 9445818464107210014928) (lf 139652204838996)) (node (lf 11879702695) (lf 132505178595529) (lf 1153061708313116862) (lf 11879702695)) (node (lf 104465954168998) (lf 14295867549) (lf 3187075) (lf 104465954168998))) (node (node (lf 1946370060) (lf 1614019) (lf 2056427) (lf 126455917625396)) (node (lf 26391030841380) (lf 1794255) (lf 811091) (lf 15772467302)) (node (lf 62125695672337) (lf 6107603027) (lf 3293443) (lf 62125695672337)) (node (lf 16845856923) (lf 140202833862863) (lf 10940022812) (lf 16845856923)))) (node (node (node (lf 565253) (lf 106115557073053) (lf 1876069) (lf 1491107)) (node (lf 1368227) (lf 125908377247941) (lf 69826572574767) (lf 125357211287616)) (node (lf 1925293) (lf 7449747535) (lf 2056315) (lf 1925293)) (node (lf 7084346957107568115856) (lf 122060287959250) (lf 3211569) (lf 7084346957107568115856))) (node (node (lf 1155085) (lf 106115691372719) (lf 531481387455791142) (lf 15436374118)) (node (lf 99517145063557) (lf 118210990497927) (lf 9372026984762365821102) (lf 123158724870216)) (node (lf 15906250925) (lf 62127843434569) (lf 572024230805094494) (lf 15906250925)) (node (lf 63775231590436) (lf 16846151899) (lf 3342667) (lf 63775231590436))) (node (node (lf 99516339626131) (lf 106115691389089) (lf 128108608430249) (lf 126455112319016)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 1925334)) (node (lf 16040452263) (lf 132505178595473) (lf 17249067201) (lf 16040452263)) (node (lf 106115288719529) (lf 1826911) (lf 10939924496) (lf 106115288719529))) (node (node (lf 10805813397) (lf 1613893) (lf 1639371844329504812) (lf 12886392896)) (node (lf 101716705222823) (lf 1053962173398220994) (lf 2056419) (lf 17047576702)) (node (lf 62126769446929) (lf 14698602707) (lf 3211529) (lf 62126769446929)) (node (lf 35738222026781) (lf 1843297) (lf 105563585773596) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x74a381c50903b1 0x90c09547058356 0x13cc2a1423d847a 0x117c171470789da) (w 0x1c2e1fd839c8e13 0x1502386c15f03b1 0x14042a8470f8932 0xfcc15b83a28e23)) (q (w 0x19414d839a8e27 0x1b5424186ce8e2b 0x1c6620c843a8e2f 0x10ba38dc4f7084d) (w 0x37c227471d8906 0x1a8433f82bd0e3f 0x1c8634d86510d2e 0x1a82391c2bd089d))) (q (q (w 0x194434b872108be 0x1c9615e83a08e43 0x14e21c7c50f071d 0x1bc409547278a4a) (w 0x1ca604e80b90182 0x952395c18d0255 0x13a40dc472d8456 0x140c29c41b98382)) (q (w 0x13a628c85428383 0xbac2cc85c70b79 0x12c4095472f8232 0x1cce06e81d48e63) (w 0x18439ac1af038d 0x1ce60cc826c8e6f 0x166a39dc2bf002d 0x109a2cdc1190af6)))) (q (q (q (w 0x122c095473d89f2 0x4aa39fc245048e 0x6cc00b47418276 0x1d1611381c68e87) (w 0x4aa3a3c0d903ad 0x9e439d4245848a 0x1d2620c84268e77 0x135a3a5c5210a85)) (q (w 0x14240ea474d8906 0x1d4627d838c8e9f 0x151a2ccc5990231 0x1d0c0ea47538932) (w 0x6fa3a1c0df0582 0x126421d475589ea 0x75430f47578832 0x1d123acc09f0142))) (q (q (w 0xcec17447458356 0x1d760bf82568eb7 0x6f23afc2990865 0x29407b476189f6) (w 0x1d9611a82548ec7 0x15ca3b3c5250aa1 0xc2ca87698baa 0x854112812a8ed7)) (q (w 0xc3b485ba8edb 0x17542dd476985d6 0x1dc627884248edf 0x142a3b9c48f085d) (w 0x8a409547758a52 0x2b42134217842e 0x1de61f484068eef 0x1722bcc57b0af1))))) (q (q (q (q (w 0x13dc211457b835e 0x6c4285477b8712 0xe2413f842e8efb 0x1cd602f87348eff) (w 0x4aa3c0c0ad01ed 0x18c3a247838362 0x1e1627b838c8e8b 0xe2a3c3c5270a15)) (q (w 0xa1434b47898a2e 0xd34204478b8d3e 0x137c09f84d68f1b 0x14b6296812a8f1f) (w 0x10223c8c34f080d 0x15cc00147938676 0x55c13645738aea 0x13ec1c5457582ba))) (q (q (w 0x19d23cbc1bf0f2b 0x1a0a3ccc66d050a 0x9523cdc68b050a 0x1e0c0e9479d82ca) (w 0x7123cfc09f01c6 0x7cc28547a18356 0x36e06d812a8f47 0x4623b5c76b0231)) (q (w 0x16ec17545958b2a 0x83e107812a8b77 0x6fa3d2c28505ad 0x1ea628b87a78ea2) (w 0x6fa3d5c141038d 0xdc2f047ad8a2e 0x124421845e18076 0x1ec627a85428f5f)))) (q (q (q (w 0x15b62b7856d0005 0x14b22b7c2410aa5 0xf7c202452d88ee 0x1ed60d881f88f67) (w 0x14fa3dbc5250aa5 0xa8c21947b989ea 0x19fc06f86508f77 0x7dc0fa850a8f7b)) (q (w 0x7de10c820e83eb 0x83e21983150861 0x150a10cc3790735 0x13e421247bf846a) (w 0x13623e1c1bf0f83 0x712188c4df0622 0x4fc29c85030276 0x1f1e24c853e8f8b))) (q (q (w 0xb84172836d08d5 0xfcc1ce47c98756 0xdfc1f7839c8f97 0x1f3e1c083a08f9b) (w 0x144c142871b0719 0x9041fa85548e37 0xe9420683a08fa3 0xec01a85e8881b)) (q (w 0x84410f812a8fa7 0x87e289838c8423 0x10f23eac69f0f16 0x17642d347d78832) (w 0x32c0e245a78b86 0x7523ecc11d035a 0xcc425f47db805a 0x1f7e20d844c8fbb)))))) (q (q (q (q (q (w 0x1f5a3f0c0d10879 0x126421e47e38932 0x9d411f82108fcb 0x13c421d47e784e6) (w 0x1fae23c85388fd3 0x1fb61ad83f30829 0x8ec11f81950255 0x7423f7c26f04ea)) (q (w 0x8ec09547f181c6 0x1fd612081d08fe7 0x1f423fbc413073d 0x120c29c47d18aca) (w 0x1d4e28c87528ff3 0x7340d681590e81 0x7123a0c275038e 0x15e400147fb8a0e))) (q (q (w 0x1ff61fa83a28af3 0x1ffe20d8455089d 0x7da400c18b03ed 0x200e13a8273047e) (w 0x5f6380817d0be9 0x912402c1ef0495 0x31c0e44245848e 0x154c0af81d0900f)) (q (w 0x752404c525048e 0x202e0d5870502ba 0x2012406c5290256 0x722402c7051016) (w 0x8ac0eb47ab8f56 0x1332408c0d1101f 0x8ac0e848138932 0x205e1228704902b)))) (q (q (q (w 0x14e240cc419087d 0x20140e3481b8a3e 0x90438248058356 0x6ac404876c903b) (w 0x20862968552903f 0x208e2428295085d 0x209611082130255 0x112a413c5030aa5)) (q (w 0x4fc21848298836 0x1554258852c9057 0x1dbc2d4482d8aae 0x20043f745a985d6) (w 0x11c429c476f9006 0x9bc0e387410a06 0x50c0654741843a 0x1302011c09d0046))) (q (q (w 0x11cc25d44c188e6 0x12f623984bc8977 0x1072166c2790599 0x9e4165441d84fa) (w 0xa9613b82a48597 0xab21c2c27b0709 0x9dc15342ad84ee 0xaa613b82a8854f)) (q (w 0x1c4a155c2770555 0x27c07347138756 0x3ae04f80ea81cf 0x12fa074c09f01d1) (w 0x11c424a44bf88e6 0x32e04e80ca892b 0x332064c09d0191 0x27406740cd813a))))) (q (q (q (q (w 0x20060ed881c819f 0x3523eec4730fb9 0x25c06b40d5812e 0x2d604a80b481af) (w 0x1c3a05bc095016d 0x14543bb48038a3a 0x1f1611287c48eef 0x1d0a3ecc1270fb1)) (q (w 0x15dc001474384f2 0xe2b880028aef 0x4622b8c5910231 0x165c08c45918b26) (w 0x164e2db82ea8233 0xbaa2cbc5b905d5 0x16fc17545b78b7a 0x15c62eb857085d7))) (q (q (w 0xa2c9c5d70b25 0x17642c840038bb2 0x165e2ec85968b23 0x16122c0c5d50b01) (w 0x17542c545858baa 0x16c62ea85b08b17 0x160a08cc5d10231 0x171c2d545838b8e)) (q (w 0x16ce2e385b28b57 0x16da2bbc5c70aed 0x168c2c745b78b8e 0x168e35a80168b1f) (w 0x5a17ac2f5002d 0x9dc00b427b84f6 0x16e6312801684ef 0x5a13cc279002d)))) (q (q (q (w 0xbbc00b427d84fa 0xbee17d801685df 0x5a2dec653002d 0x1aa400b45bf8d62) (w 0x174635580168b8f 0x5a2eac695002d 0x1adc00b45d78d72 0x189635680168bb3)) (q (w 0x5a329c681002d 0x1abc00b46818d66 0x19ae33580168d2b 0x5a2f3c5e7002d) (w 0x5417f40178c02 0x180631382fe802b 0xbfa005c00b05fd 0x190c30040118022))) (q (q (w 0x168e32185a285ff 0x16e220ec0a30839 0x28c13e45b98126 0x16f630b85bc84fb) (w 0x171a2dfc63b0b7d 0x18bc2e845c78c56 0x175631185d48ba3 0x17622ebc64b0bad)) (q (w 0x18cc31245d98c8e 0x189630f86528c03 0x1a52313c63f0d01 0x186c33546438c6e) (w 0x177e2ef85e68ca7 0x75a00bc5f7002d 0x14743f145e78f3e 0x1a0627c81be8cd7))))))) (q (q (q (q (q (q (w 0x6ea34ac0ad0f85 0x1daa354c0ad0e7a 0x6f405586ab8352 0x145435446ad8372) (w 0x1abe10282568d53 0x94a358c24503a5 0x119c17346b3846a 0x81435946b586da)) (q (w 0x143c28686ce8d6f 0x15540b082488d73 0x19da124c5250ece 0x1b2239ec67b0932) (w 0x1a4a3cfc6f5050a 0x5fc12a47c3846a 0x207605f81c88fc7 0x37413d482f8356))) (q (q (w 0x144433a48318e9e 0x37c22648338a1a 0x2b428a81ba906b 0x6240c987f2906f) (w 0x9ca41cc27504de 0x20940c48273847e 0xea41cd483b9072 0x20fe01381c4907b)) (q (w 0x4ac3ecc7d9035a 0x9d413787c502b2 0xddc3b447418e82 0x21061a584088ed3) (w 0x210e18b81450929 0x6f2422c3df0749 0x34c3b548478ea2 0x212629285548ed7)))) (q (q (q (w 0x1edc23c84970999 0x7ec3b286d70e4e 0x5ec12a82570456 0x1d0610e87409097) (w 0x1b5c42482410d09 0x1a6420283df07d2 0x34407b484b9096 0x6ac3d081d1014a)) (q (w 0x95c11581fb0d0a 0x71a426c17b04aa 0x4aa3ecc1ad0fb2 0x10120c9c1930312) (w 0x1dc42a0484f87d2 0x157c42786d68ee3 0x212e425884d0d32 0xbaa426c3e10e95))) (q (q (w 0x1022428c3410696 0x148429f4853869e 0x2156263885107c2 0x21442a085230b35) (w 0x1a12426c84d098e 0x215e425869903b6 0x2a42bb82310b31 0xc40ec80d101ee)) (q (w 0x8ac0bd862d0d9e 0xf8c20248598356 0x216242ec85110b7 0x9540f1825703d2) (w 0x3b442b824d02f6 0x3440ec484b9096 0x5ec3b2485781ee 0x217e0bd825690b3))))) (q (q (q (q (w 0x218604b809501ed 0x218e1c580310ed1 0x15e2432c8510811 0xf8420248678062) (w 0x21ae23c872690d3 0x2176204886710b9 0x2172433c1db0f41 0xc5c24a486d90c2)) (q (w 0x2196434886490df 0x83610681190b41 0x181a438c3d90c25 0x21a4428487387b2) (w 0x21de103825690eb 0xaf443cc7b30739 0xea40d5850b083a 0xde435186970cfe))) (q (q (w 0xaee15d82e090f7 0x1022385c2b70e15 0x542ea487d8682 0x21ea43fc00b0022) (w 0x175a43dc6a70a4a 0x220637f800b0022 0x74a441c55f1091 0xec341488583b6)) (q (w 0x166c0ed861c910f 0x148c115886504d6 0x101c263853f0a8e 0x5cc0b483e902ca) (w 0x8dc2a1426b8a32 0x222e29183e91113 0x9ac31088650b36 0x5cc0b4817b0a32)))) (q (q (q (w 0x218e30e886284d7 0x8c2af805502f9 0x218c0ed87a104ea 0x102419d83410696) (w 0x9ac0b284c301da 0x5f6310885c8047 0x8e35c817b0046 0x8ac132881b0a81)) (q (w 0x9c065814503a6 0x6ac0ed87a1038e 0xd041a584c710c6 0x99607685190ef2) (w 0x13dc40084250de9 0x76c3d080a50716 0xd041a584c910c6 0x2132132c2650812))) (q (q (w 0x166c3bc826b846e 0x5a440dc51910ca 0x21360bd862102e6 0x5ec011826502f9) (w 0x109431c40238d72 0x21b20bec0950136 0x1da2011c84b0046 0xe3c00d830b0682)) (q (w 0x17fc03d84090716 0x7ec10e82270c42 0x5ec42586b90046 0x9ac2cd401b90da) (w 0x8e264885502fa 0xde4132c3a9073d 0x5ec426887a84d7 0x90434344c98f1a)))))) (q (q (q (q (q (w 0x138c1f4853e8bff 0x5a43bc84c70046 0x1b22011c51902e6 0x1a0a132c37904ca) (w 0x157c2aa824104d6 0x13243d982650a4a 0x2122011c0230f1a 0x157c20283df0bfe)) (q (w 0x18c434d881b0dc6 0x5cc0b4817b0046 0x101a00dc01b10da 0x5a6428802387ce) (w 0x1502132c23104a9 0x151a264c14f02a2 0x1c9a2ffc14f02a2 0xddc1c546b98abe))) (q (q (w 0xc7423f85c90b26 0x4cc2048405060a 0x1372425c50d1037 0x164a426c541092e) (w 0x17061a985c110b6 0x1ae4245823d1091 0x170242ac56910a3 0x217618e828b006a)) (q (w 0x21722cbc5970b85 0x1014425877b059e 0x170e00d850d0812 0x17022cbc59706a5) (w 0x172423f45c182f2 0x4cc18285938b26 0x1dec142885c9097 0x217620284090a1a)))) (q (q (q (w 0xddc434879f0711 0xc7423c884b0d72 0x87442e8409080a 0x17043c5479f8a1a) (w 0x101418e828b0f3e 0x206c3bd82850812 0x170600d85c30a1a 0x11fa2e1c2bd0739)) (q (w 0xf8c2cb479f8266 0x10a240dc2cf063a 0x206c181830501ea 0x76c0e340f58a1a) (w 0xd407a481b8356 0x212e2ad876681eb 0x1a4434686930952 0x102400d80f490bb))) (q (q (w 0x215434840f5880a 0x2156349868f0c3e 0x6ac28584a90839 0xde4292855b0ece) (w 0x1b14364868310c7 0x2122432c6c70d76 0x218c353486d8ab6 0x1a6435286a30cfe)) (q (w 0x11cc0af876c90c7 0xec432487b813e 0x3d41f483df0036 0x13f207ac4050b82) (w 0x169c1a941eb83d6 0x5440a687d686a7 0x169e20c842489fb 0xa2c3b445c18a1a))))) (q (q (q (q (w 0x2142432c38b071e 0xc9c21d4851843a 0x206a447c323111b 0xc0c147481b843a) (w 0x224e25484de9123 0x1e8244ac4190845 0x189244bc1db043a 0xfec0058011002a)) (q (w 0x1c9c42a83b7062e 0x19fc349868f043a 0x2266120826c90ab 0x226e33f85690d21) (w 0x1e7e3cf859b0b99 0x2276117852309d1 0x227e2ad855f0d49 0x227c35385690e01))) (q (q (w 0x22861b884da913f 0x116c451c2bd0895 0xdc417148a58952 0x1bec2fa845b057a) (w 0x2062453c7010d92 0x7ec12948198a36 0x22160d588849153 0x9da190c321080d)) (q (w 0xec36048ab8056 0x212439f8538915b 0x94c292855b03f6 0x18ec1f480850dea) (w 0x1bcc34583df0de2 0xfa437a473f880a 0x1a7c34584051002 0x442df473f8e7e)))) (q (q (q (w 0x1cfa457c00b002a 0x1c9207ac0f50036 0x1f5a392c3790752 0x274455473f8a36) (w 0x22c61ef83a29157 0x1dea43fc6a310fd 0x2192459c303060a 0x101418e80310a1a)) (q (w 0xd4a45ac8610812 0x9521a9c8910606 0x6c1f48863010a 0x218e20283df01ea) (w 0x15022cbc0350b2d 0x225c42e48b78a46 0x108c2148419014a 0xd41a98597060a))) (q (q (w 0xc41f483e30a1a 0x1024202831d07be 0xd4e00d88630076 0x1c9a214c4af0ecd) (w 0x22d22cbc2250916 0x4aa1a9c35301ea 0x5413c485d8fb2 0x10141ef886c90c7)) (q (w 0x954115801b0de6 0x22d61a9869f01ea 0x95445a82350de9 0x3d61a980f50d3e) (w 0x158c20283df10a1 0x52231dc6f10c76 0x1bd2428c0450916 0x18ee379863b109e)))))))) (q (q (q (q (q (q (q (w 0x3d245ac5b10b75 0x3d600d83530c76 0xd4e0b381710b31 0x113231dc23304a9) (w 0x1a1a45cc4ad01c6 0x18cc36f8849048a 0x1b842ad85970ab6 0x3d420283df0036)) (q (w 0x22ee2ad85968037 0x6c45ec84f0dc5 0x44300401b81ea 0x3d636f80150016) (w 0x22fe0ed823f04d9 0x1552460c2bf0741 0x14942ad8597048a 0x23161bb83889187))) (q (q (w 0x1da42ec76d10b9 0x13ac2a24307860e 0x8f441645458a8e 0x8f441045478ac6) (w 0x20862b181950316 0x231e22d84a90621 0x170e1d483790b85 0xe8a464c5b50565)) (q (w 0xc4c15448cb855e 0x184467c39b119b 0x14a429c48d1800e 0x235618e840491a7) (w 0x22aa46bc0310ae5 0xf842db48d98022 0xf842dd48db87ca 0x5444048dd87ca)))) (q (q (q (w 0x62c09548818dfe 0x2740e248df832a 0x165c11e48e18142 0x239603f806891c7) (w 0x239e1d28505089d 0x218e15b82bf10c5 0x9e2474c3030845 0xde438a48eb80c2)) (q (w 0x107623a841c8e2b 0x71a476c0610735 0x58425e483f907e 0x23c6424876711df) (w 0x9ea479c2bf0745 0xab417048f58702 0x23e618c80f491ef 0xc8e16b8323080d))) (q (q (w 0x23ee32e81dd0d15 0x992191c33d0645 0x13f412a416b82d6 0x2236158888c91fb) (w 0xb5a011c33d0045 0x223c20342b5856a 0x235646a8408911f 0xc6e18f831b0875)) (q (w 0x8c447e488f911e 0x23fe06c81d091fb 0xe3a05ac1370169 0x125c21e4901851a) (w 0x24161aa84149207 0x135a274c3df09d1 0x237c13949078ace 0x1fbe3f78213104a))))) (q (q (q (q (w 0x108a410c4a91041 0x1ae2484c41908f2 0x12c4412826d09a6 0x157c3db490b8f6e) (w 0x1fbe2b487ee921b 0xb8a1a6c34d080d 0x1694148490f8676 0xfa41a642918ada)) (q (w 0x121c06284309223 0x2456142838e9227 0xe8248bc41b0861 0xcd425e491986f2) (w 0x242c4248809088a 0x246e3fa8241121a 0x1fd2471c8e31215 0x242e07184b7104e))) (q (q (w 0x9b248ec1370b25 0x14743e3491f827e 0x248614284268f8f 0x20ea491c36d09c1) (w 0xdb420a483b811a 0xecc1c549258756 0x9b445f87f28767 0xae615c844a8fe7)) (q (w 0x12a42a848bf896a 0x12bc1fb8556924f 0x24ae10281bc9253 0xe6a496c1450191) (w 0xeac173492f8532 0x88429c493186da 0xe82499c4910a4a 0xe6a49ac39f065e)))) (q (q (q (w 0x5e412a49378626 0xb1616283a29273 0x10ca49dc4830861 0x23bc2aa493d854e) (w 0xde441e48ef8aa2 0x24fe24188d2907b 0x10ca4a0c15909b9 0xdfc1cf49438836)) (q (w 0x251e0bd84ce928b 0x252629282270ff1 0x10224a5c35709bd 0xa6416f475b8eb6) (w 0x253615b835708c2 0x94a4a7c0a5086d 0x14943e849518456 0x10cc496842e8fa3))) (q (q (w 0x254e1b682e8925b 0x7524aac0df021d 0x69c0de495781be 0x247e48f872692b3) (w 0x15424adc1ab0391 0xfdc214495d87ea 0x257e2c580d68853 0x4400580150ba1)) (q (w 0xb2447a49618da6 0x12fa47ac3a3073e 0x614395496382b6 0xa41cc82ac8e57) (w 0x32601580c892cb 0x10ec21f815301a9 0x25a620d871e92cf 0x25ae1be80610af5)))))) (q (q (q (q (q (w 0x6f24b6c2450f6d 0x124c21a46ab8d56 0x25a622c89688927 0x58e0b183370979) (w 0x18f219bc23f11fd 0x23fe32287e58fca 0x26c04b846108ae 0x116423188fe92df)) (q (w 0x25bc314803b0c2a 0x23fe28c809b012e 0x205a40ec0651039 0x1ccc2dc80610f56) (w 0x7740d586410126 0x3f412281d0902f 0x190404981c90f56 0x16e24b7c1dd0356))) (q (q (w 0x25be4b780610e66 0x218238ac3a90e29 0x254490497182f6 0x117c3f249218136) (w 0x25c49087e58c52 0x25ce28c850d0136 0x11ec1a085a91121 0x5f42138869080e)) (q (w 0x44b983e9069a 0x18e4286809b012a 0x3f43fa86490182 0x60d581dd112e) (w 0x432285690fe5 0x87444b80b9020a 0x60ee86410126 0x205c2c988690c91)))) (q (q (q (w 0x18b418482b1103a 0x24840be8427087e 0x18a431e850d0a36 0x118c233845d0c72) (w 0x26c04a80970986 0x45e0ee81ab022e 0x14643f289110c89 0x16a6322809b012e)) (q (w 0x6ac0ee881d12dd 0x1f942d486488fcb 0x1e3431445a9822e 0x1cb40e947e588ca) (w 0x18f428d843d098a 0x5f4490862908be 0x26c04b87e50c72 0x431081dd0356))) (q (q (w 0x18b428781170c8a 0x7ec35940018b52 0x165c3fc885c822f 0x24c2ad881f1012) (w 0x16a629281ab0c82 0x5ec310855f1235 0x24c2d4864510c2 0x430a81ab0c82)) (q (w 0x1914230801a8b53 0xec430862902f6 0x18542d481db0c42 0x23fc00d45a98002) (w 0x430a85a90c92 0x2e408287f28003 0x8740ed86410126 0x225c00086350ad6))))) (q (q (q (q (w 0x20ec01a85dc820b 0x185432080930ad6 0x431a81db020a 0x18f448184dc820b) (w 0x1434212845b08f2 0x23fc01d86390c52 0x146404d8095012e 0x165c24b896c8b53)) (q (w 0x18f4324851b087a 0xdb422d85670b52 0x5940bd86290c8a 0x24c04b88610076) (w 0x431a809b0c82 0x2462082c1050c42 0x18b431882af074e 0x1434490851b087e))) (q (q (w 0x117431c86290c7a 0x26c04b846308ce 0x207a2cbc0010c6a 0x23fc0e286490aba) (w 0x6ac32080930182 0x16a60ee80010c6a 0x6ac167895708d1 0x18542d4859703ba)) (q (w 0x207c393462d820a 0x18d432080930aba 0x126432440018002 0x18f4000851b087a) (w 0x11e4316862908be 0x16a431c850d084a 0x25404b85970c8a 0x41430a81dd0136)))) (q (q (q (w 0x4ac20e87a28003 0x190404980b90182 0x6ac0f781c4820b 0x4f4089459783ba) (w 0x4142cb812b038a 0x4320809300b2 0x75406f87051016 0x20fa082c1dd0356)) (q (w 0x44c2cb812b027a 0x37408285b9017e 0x24c0ea880b0e0a 0x77400081ab0c82) (w 0x165e0ee880a820b 0x16a60ee8105105d 0x1740f887ab0255 0x1c142d485b90702))) (q (q (w 0x24c31887330b2e 0x4140ee81ab0c82 0x165e07187de820b 0x16a62ee88a10c51) (w 0x18e423c850d0849 0x12b41b8859709b6 0x5e431486450bba 0x218401d816502f6)) (q (w 0x1854000809b012a 0x202c0ed8621020a 0x76c4b886208b73 0x16a2316c1050c2a) (w 0x218401d816502f2 0x1854000801b0906 0x16a60ed8621020a 0x11e424185c10c71))))))) (q (q (q (q (q (q (w 0x18d42b3809509ae 0x18f431686450b52 0xdc4000880b0b72 0x10f40bc84970bba) (w 0x146c04d809710c2 0xec314862d0c8a 0x16e431e81db0c42 0x16a608286151016)) (q (w 0x522dcc4830c71 0x22ac14a83810f0e 0x18b62418431085e 0x16e20bec48302f9) (w 0x5ec322817d0a1a 0x106c452417d8c42 0x4ac11d88848b73 0x7dc43381450c93))) (q (q (w 0x5f404985a90c82 0x41430a886108f2 0x1ffc072862c82fb 0x18b615e841b0956) (w 0x18b431e851b0879 0x19141b884db092e 0x190404b862102f6 0x192204bc1650136)) (q (w 0x25c0fb8867018a 0x40d586410126 0x24e2d481050c2a 0x9fc1b783ab05d1) (w 0x6c28684270c6a 0x18c40be80930c72 0xec01a86290bba 0x404d809510c2)))) (q (q (q (w 0x630e81050c2a 0x24ba049c0c50f5d 0x1eda04bc3790752 0x106c451409b8952) (w 0x5f618a82a6820b 0xb2a0fbc3df0f8d 0x252a174c44d0662 0xb042274315895e)) (q (w 0x65c08845a981c2 0x12c441245dd81be 0x25404c81be8c2b 0x600086190a22) (w 0x125204ac2411219 0xcb42604099827e 0xa9a24ac4d909c2 0xd9c27046198056))) (q (q (w 0x12c43db461d8912 0x18a618989648c43 0x26a316c55f1265 0x156c4a4409b8ab6) (w 0x18d61d4894c8c63 0x211a31cc1db0edd 0x226c42a463d8a2e 0x1916289877a8c83)) (q (w 0x20ea324c5131165 0x145434a476f8ad6 0x1dee2b188e28d2b 0x1e035800700d9) (w 0x2342035c51d0ead 0x91c485406d86fa 0x1d5e05c8896848f 0x23623d1c4190eed))))) (q (q (q (q (w 0x14440de47df802a 0x1fce05981be8fcb 0x1d9a148c0010521 0x107428547ff8aba) (w 0x20761898618902f 0x24dc015842b0551 0x20be37888ae8857 0x1a0241dc5250a15)) (q (w 0x11ec211468189ca 0x13dc2738283108f 0x215603288ea89cf 0x1b8a42ec37f0749) (w 0x1464349486187d2 0x2c00a85de9123 0xe9244dc5f30022 0x54c26748a187ea))) (q (q (w 0x11f439748a5829a 0x421384250612 0x1f3615e87cc915f 0x6f2459c00511ed) (w 0x435648d18352 0x1dae000876a8d5b 0xa2b6c0010ad9 0x43b440038002)) (q (w 0x15e600085788ed3 0x15da2b9c0010ae5 0x42cc45778002 0x166e000859a8b33) (w 0x15c22cac0010b29 0x42c845718002 0x46600081188b23 0x1cba432c00110c9)))) (q (q (q (w 0x41a9472f8002 0x836000820c86a7 0x1e7a46bc00111ad 0x4355479f8002) (w 0x13be27787b08003 0x412355c2830845 0x15dc2cc410588ae 0x37c22c844c8f63)) (q (w 0x2b432c48d98836 0x36409548e38db6 0x23ae281852903aa 0x23de0a2813b09b5) (w 0x15f601e856d0af9 0x2dc47fc5770b0d 0x162c06a4903803a 0x44321490b8b2a))) (q (q (w 0x246e37480150016 0x2486244836309ad 0x9c2497c57905d5 0xe041cf49338112) (w 0x14e429383dc926f 0x252e05681be9293 0x1bea30ac6151219 0x11324a6c5190a36)) (q (w 0x36a4b2c50708be 0x7743d040db813e 0x384164844e92df 0x1ac406c878281c3) (w 0x9142ac478383ae 0x24ae28b892a92e3 0x114a4b9c281125d 0xdb426b497581be)))))) (q (q (q (q (q (w 0x14e24bbc47108e6 0x10c24bcc47108ee 0x11c4179842f0c32 0x98c4bc461988ea) (w 0xb4225425984b2 0x98e23a8473089a 0x71c28580590b45 0x168e23a8477107e)) (q (w 0x246a4bdc03b0d89 0xe4362497d87d2 0xbe40ce889b0073 0x246a4bfc2f305fa) (w 0xbf417982f90812 0xcec4bf89771303 0x1984238847309ae 0x19e410e853892ff))) (q (q (w 0x260e23884770a22 0x19844bf84610071 0xbf417c819d1136 0x1a3a01cc56905e6) (w 0x2616068897f83a2 0x10fc2bc849b1191 0x143c1c684f7087a 0xb3c14c86d30a36)) (q (w 0x9fc37e843908de 0x29400e8431086a 0x198423a847101ee 0x3440eb868e9193) (w 0xe412c81651192 0x1102134c2690de2 0x88c1ee48c99196 0xbf417983ff12f2)))) (q (q (q (w 0x261e239890c9197 0x69c27c89850879 0x261c37f8499037a 0x143c28d821d0cf2) (w 0x11dc2a9498583f6 0x2614137498788e6 0x1b4c46586e9011a 0x232c13389789197)) (q (w 0x49408f81a304b2 0x9a437880390dfa 0x10d414c846e9197 0x11be23a84710862) (w 0x8740fd81b90cf1 0x232c23780a512f2 0x9a437880390872 0x11cc12c85528073))) (q (q (w 0x1aa12cc55f08ee 0x1bf423582e7055e 0x17cc362819d06de 0x198421c80350076) (w 0x96437f8039083e 0x198401d86c50756 0x133c157890e84d3 0x1bf4235849900d6)) (q (w 0xec2f986c5033a 0x19e43d1827f006a 0x594134891b0036 0x1bfc330841f0872) (w 0xbe417e80f504b2 0x6f201cc03905e6 0x7ec10e86790f72 0x11c423b89830a72))))) (q (q (q (q (w 0x15ac429891a84d3 0xbe40cb889b04d2 0x126428e82f305fa 0x1bfc01c81990dfa) (w 0xd3c267426984b2 0x226c0b2856b1236 0xbcc17e82f9032e 0xe40cc86fd0932)) (q (w 0x24ba1a7c2590dfe 0x10c02083b5068a 0x183c03d8079099e 0x11dc29c81fb0446) (w 0x594134834f08e2 0xbf417c81971136 0x66437e849905e6 0xe612c86ff0072))) (q (q (w 0x11d423b83790a15 0x1b4a021c1ab0083 0x228c36f4079879e 0x11cc01c86f708ea) (w 0x11d4239844a84b3 0xdc0cb85f284d3 0x19821a2c03b0cc2 0xd14362434f8076)) (q (w 0x113406f834e868b 0x96612c8344876b 0xed623a84730769 0x19e2235c101069d) (w 0x3dc3c080a5112e 0xec3628457105e 0x59406881010cc2 0x1bdc17e82f905e6)))) (q (q (q (w 0xaf436f42fd8072 0x11d417e845312f6 0x198423980390dee 0xd1217ec68f04b2) (w 0x1bdc12c82fd08be 0x25ec33040398072 0xbf61ec860e84b3 0x10ba1a2c21d12f1)) (q (w 0x47c064c4310192 0x682237c47508e2 0x49408f845b08be 0xed436247b98072) (w 0x98c07386df057a 0x11cc23a844d024a 0x98e1c586d281cf 0x1d92073c0e704d1))) (q (q (w 0xe4351826982ca 0x962465c6ff076b 0x1a8a073c0e70f72 0x10c212cc0390f3a) (w 0x4a409286f10e52 0x20d2094c47508e2 0xe7a394c47508e6 0x1cb40eb479d8e9e)) (q (w 0x1a3c06f8729020e 0x39c01c86a302ca 0xbf610282fc81cf 0x40c0dd81a712fd) (w 0x9441158431014a 0x1a8c0b2847508e2 0x9fc1c741038072 0xbf4369842f0377))))))))) (q (q (q (q (q (q (q (q (w 0x144423a84710206 0x1da2081c0390d46 0xa2c1c587b9911e 0x106428d8511051a) (w 0xbf436980e70dee 0x81430783d30dd2 0x1bc41c780390d46 0xe435182fd0da6)) (q (w 0xbf41c786d2906b 0x20d2487c0390d46 0xfd42ac41038206 0x1bfa41ac47308ee) (w 0x25fe41a897b846a 0x1a8c0b2810304ad 0x4e421241038072 0x6ac0ea4985826a))) (q (q (w 0x19e434781dd1313 0x25bc34741038206 0x1a8c0b2825703f6 0x11dc4ae498b8072) (w 0x80c2cd495d88e6 0x6a43b5498d83fa 0xbcc21882ac8ed7 0x1e8a4c7c47508e2)) (q (w 0x8ac0ec4991850a 0x2656081834e9327 0x1a8c4cbc1650e59 0x158426b49998072) (w 0x266e238847306e6 0x1b141b8855b09ad 0x1bfc2388473132a 0x40c0cf81a1076a)))) (q (q (q (w 0x40e092811f0072 0x11cc23b89990aa5 0x41c4078258876b 0x135408f81250342) (w 0x1a3c01c8103076a 0x11dc11585528207 0x40c465410788e6 0x142c0d5868e8207)) (q (w 0xde412b82fd0cf2 0x1a8c0b2847508ee 0x3e421842598072 0x40c23a84710202) (w 0x96612c86de89ab 0xed60d085610769 0xabc35a88b301d1 0x1bdc179841f1032))) (q (q (w 0x494073810301a2 0x10fa35ac36d04b2 0xb9c13f82af0f0a 0x1ad4378846112a6) (w 0x146c08180d106da 0x1b4c28780e70dee 0xb416648b384b2 0x40407c8436805b)) (q (w 0x14153834f059b 0x964081847105e6 0x1354074434f8d8a 0x40c09286f1069e) (w 0x17ca1a7c8b301ce 0x232e0cd85f3806e 0x67c2368373120d 0x1b141a7841f1196))))) (q (q (q (q (w 0x494239811f1166 0xd3e01c80e708e2 0x12643eb84d50de1 0x47c1a786fd0342) (w 0x146c08180d1024a 0xd3e01c80e70dee 0xa94236c3ab0dbd 0xf4c30742f385e6)) (q (w 0x1a8c0b286af1167 0x1c1434746af8072 0x954357822b0cf2 0x1a8c08180ff02ca) (w 0x11b436246af8072 0x1abc1a786610076 0xdbc08082e6869f 0x47c35a81a50342))) (q (q (w 0x206415781250072 0x40c06880e70dee 0xebc396883488db 0xd3c37f825902ca) (w 0x263a1d7c0390d46 0x11c407c82cd053a 0x682166c2590206 0x67e166819f1336)) (q (w 0x1bfc01c8125023e 0x682166c3af069e 0x49408f810108c2 0xb34357c1030072) (w 0x4041da42cd875e 0x40c092811f076b 0x1ad601c834f0dfe 0xb8a41ac56112ed)))) (q (q (q (w 0x20d40d2836f05e6 0x1bc440c82af0d6a 0x34408f83af059a 0x39c37b81250206) (w 0x1ba41a786ff04b2 0x1ff436f41a58072 0x40c17c846d005a 0x1ba41a786ff01ce)) (q (w 0x96430c41a5834a 0x47c0cf81a50de2 0xd3c37f8039024a 0xed40d286f10dd2) (w 0x47c374834f0dfe 0x67e0818039024a 0x1864362846b0205 0x1d8c21841a584b2))) (q (q (w 0x11d423881290cc2 0x107c08180d102ca 0x4a426a846e8253 0xb8a094c1a50d5e) (w 0xabc487827f0f26 0x1bdc378819f1032 0x4a408180d101ce 0xe4351816504ae)) (q (w 0xa144878256834b 0x1b4c0b281a50d8a 0x1bc401c86a304b2 0x1e0433081010252) (w 0x1bc408180d102ca 0x262c33c41018252 0x3e608180f90202 0x174c253853d0809)))))) (q (q (q (q (q (w 0x9540aa81e90b36 0x3dc26180a904ae 0x47c07c86610342 0x1f5c1928165024a) (w 0x1a8c0cf88190a36 0x1bdc09486f10072 0xe608180d101ce 0x1632073c0ad0b4d)) (q (w 0x11ec39740f98aee 0xdd41c5410188fa 0x47e0fd87e48207 0x49623984770add) (w 0x2d621380b50845 0xa0414387690715 0x2bc14684268253 0x5561a38408815f))) (q (q (w 0x1ba42ad884f0dfd 0x1f4a0cfc6fd0ace 0x1374330836d06e6 0xe42388473033e) (w 0x137419d89810dfa 0xe42388473033e 0x1e4c26d419f8dfa 0x11c423986c508ce)) (q (w 0xcc2b941a18072 0x55420288dd034b 0xcc001859e84b3 0x9640d042cd8306) (w 0x159c374855b0dfe 0xdcc2f941a18dfa 0x119c19d86c51302 0x67c0d084d909ba)))) (q (q (q (w 0xe423884730dfa 0x68611788b6833f 0x198212cc0d103a1 0x98a179c19f10b2) (w 0x25e408f84fb079e 0x15ac1a289830cf2 0xbe646b859484c7 0x1ba417982630d45)) (q (w 0x5ec12842f3909e 0x98c4c386a30456 0x67c2ae897903f6 0x1ba417986ff0cc2) (w 0x8ac2ac4251880a 0xbcc37f847308ee 0x1a3a131c25107be 0x1a8c192c5590482))) (q (q (w 0x9441ef826304aa 0xbcc37f847308ee 0x9441ef832484c7 0x1bfc131817b0d46) (w 0x11cc23b866105e6 0x15740834251833e 0x98e115897e820f 0x47e08f81a703a5)) (q (w 0x94401c81df04da 0xd1433c80398d1e 0x8ac13186a30ad6 0xbce383838a84c7) (w 0x260c1e786ff0da6 0x954351856b12ba 0xc9637486df04c6 0x1b12083c10712f5))))) (q (q (q (q (w 0x236422f86f10d56 0x131437b872f0e52 0x13c42908499093a 0x14642a18545113a) (w 0x5b40ba825108e6 0x15744ae4347833e 0x138c1a3868e869f 0x1bfc08385190a86)) (q (w 0x8ac01c4107869e 0x19e436982f30ad6 0x15ac1a28983079e 0xd3c37f81070d46) (w 0x101437483250dbe 0x41e2af81248073 0x7740d587330b45 0x19e410288b2824b))) (q (q (w 0x98c12981fb024a 0xc2c3b4412584a2 0x1e5c307802100ee 0x20c1e9838b071e) (w 0x15ac1a2867907da 0x143c01c81250d46 0x1ba436f834f0dfe 0x1de37480790d1e)) (q (w 0x11dc0d581030a15 0x1da203cc50f08ea 0xe3c3cb834b0042 0x143c1f284090716) (w 0x67c03c86790072 0x7f40b6872e8043 0x94c12a83e70406 0x1bfc2ac83b30456)))) (q (q (q (w 0x11dc03c80210cf2 0x143c01c83df08e6 0x86347819f1082 0x1e608383e90dfd) (w 0x1a3c01086a30072 0x10c347402180ee 0x10e01086d30dbe 0x41e28882fd0379)) (q (w 0x69c08380790d45 0x1b7c34780390082 0x8436980430cf2 0x8bc2cc402180ee) (w 0x1fa440140398466 0x13c421e40418932 0x1de24c87c70087 0x2b414286810eed))) (q (q (w 0x41e19d82e080f3 0x1e22092c13909a1 0x133a0cfc92b09f6 0x2122119c327063a) (w 0xa2c1c442518aba 0xbce324840884c7 0x1a217ec50f0715 0xc9640d8897004e)) (q (w 0x1a22193c3030811 0x6e21a2c5fd07a6 0x4642d04347840a 0x2c40dc41198416) (w 0xdb416f420b8406 0x118427042df88b6 0x257c2ca434f8906 0xebe010880c8713))))))) (q (q (q (q (q (q (w 0x4aa1d9c0e5089d 0x75411d823f013e 0x17f21dac02103a6 0x80c0dc43e587a6) (w 0x148c444446b814e 0x148c0f4854288db 0x1154254882888df 0x25b4120862288e3)) (q (w 0x912239c0210f6e 0x76401082410c46 0x120c230843688eb 0x8b4118859488ef) (w 0x15be0b8887689ab 0x20b43b381ef0e61 0x1fe423b809d0282 0x1a720a0c0210a4a))) (q (q (w 0x220a2d0c5670ad2 0x1a2c34f85a38482 0x183e2b586ec8be7 0x1866050809f03a1) (w 0x19862af855d0d39 0x183e330860f0d4d 0x198605382090371 0x19ea33cc2410aa9)) (q (w 0x19e2347c6730ace 0x19f433386690a4a 0x1a8e33e86690abe 0x1aae20d8455085d) (w 0x4aa11ec0210479 0x842f3412b8042 0x85e01082168bcf 0x1f9a108c0210421)))) (q (q (q (w 0x8431c46af8042 0x91601082448c73 0x1db235ac0211049 0x8440f46c58042) (w 0x1ac601086b08da7 0x1d02005c0210015 0x8441c46df8042 0x64e01081928dd3)) (q (w 0x52008c0210021 0x8446140158042 0x151e01085468de3 0x237a37bc0210ef5) (w 0x8441046fd8042 0x1c1e01087ee8dff 0x1dba394c02110c5 0x844b647318042))) (q (q (w 0x1cae010872a8e67 0x25c23a0c0210fbd 0x8406d47638042 0x1856010861481b7) (w 0x23aa3b6c0210f05 0x2c32940218042 0x1dde06980f68edf 0x1dbe00a80110edd)) (q (w 0x1dee00580150b79 0x9d4137823b0e55 0x1ad4395827284df 0x922139c26f0426) (w 0x11644a14249835a 0x7f410185988e57 0x28404e81c88f07 0x5062ad81408f8f))))) (q (q (q (q (w 0x246a3efc4671245 0x182425783db0796 0x119c08847e78dd6 0x3044b747e98336) (w 0x9b40c6876c8fdf 0x41c203476d8482 0x20361e5887e820f 0x14e4270815b0d89)) (q (w 0x207e24483631242 0x2c00a8011002d 0x209605284249043 0x4aa3bdc0110ef5) (w 0x6ac4ab48358476 0x255c283871e9073 0x225a43bc45f10c7 0x7e40954883813a))) (q (q (w 0x20d611f88349113 0x95a459c28712e5 0x127c2a048c3825e 0x25a43ee88d89197) (w 0x218e22e886291bb 0x13023a1c74310ed 0x4d405b48df86ae 0x1bf413848eb837a)) (q (w 0x1abc0c28210920f 0xba4227426f84de 0x243e3ee844c85d3 0x25940eb81610fb9) (w 0x21de06f887712ae 0x10c23d7c0bd0f5d 0xa9a490c48308c6 0x172c23f42a78626)))) (q (q (q (w 0x10c4014817c9257 0x13c4457417d8866 0x134418f84cc915f 0x9be045826e863f) (w 0xf724a1c4b50ffd 0xf443b74953876e 0x20ac086495d878e 0x1f6c13c482b817a)) (q (w 0x1086210838c8fb7 0x13824afc57309a9 0x77c137496586c6 0x6fc10180b684df) (w 0x117c4aa496d837a 0x25be11a875292ab 0x4624b8c01d0371 0x25de0f48973826a))) (q (q (w 0x664245883504d9 0x77c3b6497983be 0x20361ed880c8edb 0x8f24bdc0ad0849) (w 0x25fe2aa862d8c5a 0x14942a983351091 0x104e20986de9303 0xec3e9862b0e61)) (q (w 0x1ab633086ac8dbf 0x9124c1c48b0479 0x137a4c3c09b0916 0x1274457498b8956) (w 0x11b42a28543093e 0x26c4c184d888db 0x10ca457c6ff0952 0x13824c1c29d018e)))))) (q (q (q (q (q (w 0x1bf414a874106ae 0x13fc218842f0a4e 0x263e24187f9127e 0x11324cac4b71219) (w 0x30c3954999896e 0x56c25e499b853a 0x243e487844e933b 0x1ad4110823d1329)) (q (w 0x263e230898e932b 0xd3a4cfc7571069 0x442e349a186da 0x1ab24d1c0150016) (w 0x24fc37e49a58296 0x26a61e8887e934f 0x36c4cc49ab878e 0xa543b940db8256))) (q (q (w 0x262e1ab898a8ee7 0x8627f87af0041 0x266625484ab1101 0x136215cc4ab0571) (w 0x12c439949ad82ae 0x135a10bc2170452 0x57c4d649af8966 0x32409d8430935b)) (q (w 0x14a445c812a9363 0x115448b49b389fe 0x260425e87b6922f 0x26d60b68782897b) (w 0xe124dbc4b70b2d 0x7e402dc05b0782 0x1f321c2c1b10efa 0xfe442e43c18756)))) (q (q (q (w 0x20e60ee88388f9b 0x1872214c55d0851 0x159c4d0461d8ace 0xae622d82b890bb) (w 0x1fca3cfc1330f3d 0x145c46847f38a2a 0x2be28980ae91a3 0x22ba139c1df04e5)) (q (w 0xfa43c848af8ac6 0x85e2ad82169343 0x9223cbc5170f2d 0x15a44bc42498356) (w 0x1de28e807692f3 0x104a4dcc513084d 0x157c3b644138ad6 0x219628988648edb))) (q (q (w 0x87a39ac2270e69 0x26413a421f850a 0x118438e40998a72 0x26f609c84cc9377) (w 0x1d0a4dfc3170e4d 0xedc2ab47439336 0x207c26c83dd02b2 0x12c4318848308c2)) (q (w 0x156c29287f90d8a 0x5d40b6859a8c63 0x22ec122809a903f 0x270611a85449337) (w 0xdb436284b109ad 0x14942ad86310ff2 0x14cc3bf46318906 0x270e18182908a67))))) (q (q (q (q (w 0x95c0b2879309c1 0x54005827c938b 0x6c406d49c78022 0x58446e40db8a0e) (w 0x6e4059800091bb 0x272e1ec86029393 0x27361e483d50ef5 0x1ad24e7c2411301)) (q (w 0xf642e849a5934a 0x4c004800f0bee 0x274e0fe835293a3 0x2756050809f03a9) (w 0x4aa4ebc1a703b1 0x59c31d49d981c6 0x94c4da825493b7 0x277623c8694936b))) (q (q (w 0x277e1e383d112c1 0x278609b812f09a1 0x20820acc1590255 0x20861ec83c907aa) (w 0x10924f1c99304a5 0x25644f1479f8f3e 0xf4c30249e3840a 0x9f413c871e93cb)) (q (w 0x237646e88d88e3f 0x279e0ff82070b31 0x27a610082090b31 0x27ae0dc80b10001) (w 0x109a186c30d0551 0x230c0dc49ed803e 0x14544a548c38406 0x4400a82769297)))) (q (q (q (w 0xa7e151829f05fe 0x18224f7c3050999 0xf3c33749f187b2 0x94c117835293e7) (w 0x6cc2eb422f84ae 0x27de1ed896093eb 0x27e61e483d50edd 0x13724fdc8350bcd)) (q (w 0x8f430a49fd8656 0x4f44fe46158442 0x7424fec7670a6e 0x1c40fc49ff8a12) (w 0x6640f0826c80e3 0x280627f87f883f3 0x1cca501c33509b9 0x249a399c4af13fa))) (q (q (w 0xf5448d49fd87e2 0x7840e24a058792 0x281e04e80a1043a 0x2262504c4c109b9) (w 0xfdc4a1489983be 0x66430a88989287 0x28360b382549417 0x3da4c5c45b1315)) (q (w 0x12c02940d781ae 0x12e10986b50326 0x186a109c3d90c21 0x2b40dc48e191c2) (w 0x284611c8544941f 0x27163fc81fb1389 0x284e24185250ab6 0x2cc4f64a158cfa)))))))) (q (q (q (q (q (q (q (w 0x267c2b481f893db 0x120c4e241f9843a 0xccc029499f8a4a 0x19f40fc869280a7) (w 0x271610282528667 0x285e1ab83630015 0x16a23dac23b0f69 0x15da2d4c50508be)) (q (w 0x281c3114a198066 0xa8e15184349437 0xa8a50ec03b0ca1 0x15c42ce42a3818e) (w 0x11b250fc1830b3b 0x774085446d8e96 0x239c2a784508e97 0x26e614289b891cf))) (q (q (w 0x1512403c065100d 0x75c3ce822b07be 0x20a625588288f3b 0xe2a510c3750749) (w 0x105c21847618ec2 0x3de07b843d014a 0x2511c55d11e1 0x5bc2bb8a2593d2)) (q (w 0x1b8a0b7c4d1005e 0xd42f64a278d66 0x284051850a9453 0x178c04682729457) (w 0x186c01d80370c9a 0x1952516c56b0cda 0x17862f085e9006a 0x17a62f580370d75)))) (q (q (q (w 0xed22f5c1fb1349 0x6ac0ed87578eae 0x68c2ba81d0934b 0x31441a826d134e) (w 0x225c0d5821d0ad6 0x68e44181db0e62 0x1b2a2bac9370649 0xadc1ce4a2f879e)) (q (w 0x28ce38989de9463 0x28cc51ac03b0d75 0x28ce1e786cb0cae 0x1b4428089090a71) (w 0xadc0158955073a 0xa9415683f30756 0x15ac13f831312c2 0xa9636781df078e))) (q (q (w 0x24261aa82b705c1 0xa942f483ab13be 0x19bc288862f0e62 0x24dc2e842a583be) (w 0xeac484829d11e6 0xa944ef83f30bd2 0xa9631781df0e62 0x1ad406c895903a1)) (q (w 0x144415281fb04b6 0x15ac31782730cde 0x6ac3ab42a583be 0x77c1e786cb054a) (w 0x8ec03942a59466 0x6cc1c081d300ba 0xeac205839e8bd3 0xb41f987f68eaf))))) (q (q (q (q (w 0x15ac1398757081a 0x1c4c2348112881b 0xf4424889790016 0x140441885390176) (w 0x75412d8261081a 0x9cc4ab81d3076a 0x77c2b5826f0bd2 0x1d1c35a4261878e)) (q (w 0x1fda206c1df04b6 0x9cc13085090816 0xa1444a42618ad6 0x269400382608817) (w 0xa941c3856b04de 0x1502130c1df0eb2 0xcc426e44698086 0x1cc401b85ec8bd3))) (q (q (w 0x1d1e130863303be 0x204a3abc3d101e9 0x21dc0b786dd009a 0x77c23c89790dc2) (w 0x21920b7c6e30c66 0xf1c01783d111f2 0x18cc0ef87310bda 0x5bc0bb84cc8fef)) (q (w 0x1b7429c849908f2 0x263c37087430042 0x1af43fb86db08ca 0x1db4371850f0e8e) (w 0x181c0ef87310bda 0x18cc13789a50ce2 0x103413082a50ad6 0x15ac130863304e6)))) (q (q (q (w 0x76c3988a288043 0x5be01086590c66 0x3220bbc19d069d 0x1ea0a1c4310286) (w 0x50c27f853903f6 0x234c0c9403f807e 0x8ac387414384ce 0x14e413886e30a3e)) (q (w 0x1b742f5851b0e4e 0x50c02a803f08ae 0x19c431983d30c0e 0x5dc3708659011a) (w 0xd4201fc56b06de 0x594268838f0606 0x235c2e2804b04e2 0x123c41a80f50632))) (q (q (w 0x1b8401f84790922 0x145c1e383ff02ee 0x18cc398808d0ce2 0x17b401d86bd06de) (w 0x8432c816f006a 0x1b8a01fc56b054a 0x238c3cb404b8a32 0x5bc3388021007e)) (q (w 0xeac518403f854a 0xadc173405587e6 0x15d20a1c3ab06aa 0xa941c381db0826) (w 0x1e5a0b7c03f0042 0xe3c3cc8177815a 0x1972130c8ad0327 0x9861308655122a)))))) (q (q (q (q (q (w 0xfcc130888302dd 0xf4c01f8021054a 0x54192819282df 0xf4c0b7877b105e) (w 0xa941c383c707a2 0x27c4ec416f8042 0x17820c9c41b08a6 0x68c5164261811a)) (q (w 0xe2a0d1c02102de 0x232a133c50f09da 0x1b1c4f4826f8472 0x15dc0ce86c90c06) (w 0x7ec13887d30076 0xe2c27d84f30fca 0x143c13387970156 0x161410480b684cf))) (q (q (w 0x13ec1bb85bb0fca 0xe3c1c582870502 0x17e432a83190f2e 0xe9205bc50f0ef6) (w 0x268c1f9835d00a6 0x178436f803b04ba 0x15ac133838b06ea 0x107c1e881a3016e)) (q (w 0x143c01f87d1078e 0xa94010816f07a6 0x226a029c02104c2 0x40c02a40b7806a) (w 0x5bc05b877a82df 0xf1c04683d10a1e 0xa9401f80530042 0xeac1f989048043)))) (q (q (q (w 0x1ca413d83a0816f 0xbfc00880150016 0x15ac01083d1016e 0xfc02983ab078e) (w 0xe7428284528043 0x14e0108624807f 0x68e28785110cdd 0x14c12ec7130021)) (q (w 0x2c130c3d1078e 0xff2133c3c7002a 0xa061d183a1077a 0x1f3c13583b70e51) (w 0x12d4161844a850f 0x9461fa8250854b 0x432192c90110c9 0x13a41cf434f8186))) (q (q (w 0x1da21b7c5010a3e 0xef61c7838b003e 0x10362cd85cd0901 0x113a209c1b10df9) (w 0xaf4240c09f0146 0xfe43b744e98c66 0x120c48b457587f6 0x17861bc8a2a8b0b)) (q (w 0x28c04f800f05d1 0x178629285e085d3 0x10c236fc3f50ffd 0xb5a387c0a3013a) (w 0x10d2158c31b0562 0x156c3fc431b891e 0x120c21a47318a4a 0x1d7a3a1c0a3013a))))) (q (q (q (q (w 0x1d1e051809d08c2 0x1d7e30d821d11c1 0x83e051809d041d 0x21e22cec59d0301) (w 0x1e3431583a9056e 0x4c004860106f2 0xf2417f476d801e 0xef23b6c3d50eda)) (q (w 0xe2a3ccc409063a 0x146c29f87d389e6 0x192c1f484990a1e 0x40e0818a2a8fef) (w 0x40a3ffc2b30875 0x1fdc081c5250a1e 0x6c0bb86528fef 0x115c2df845f0b7a))) (q (q (w 0x18ac3fb863f09d2 0x3c00480130f1a 0x1fca31fc76d0c5e 0x1db605985150f82) (w 0x1f060e583cf00d1 0x274050825703f6 0x4c004863f0c6e 0x28400987c08fef)) (q (w 0x192a3e0c09d0012 0x2430085e10d66 0x20be0fd800f0026 0x1a40e481dd0c49) (w 0x5ec30b87c1105e 0x18dc04e80a10fee 0x24009800f0c7e 0x1fde01d85c68f83)))) (q (q (q (w 0x188c50d85bd04c2 0x180431f86370f82 0x98600780130012 0x94c3e0c9930c49) (w 0x4c004809f0142 0xf4c31b482f801e 0x1892130c2610c7e 0x18fc31b86010fa2)) (q (w 0x1f460098009001e 0x8142fbc3d30bed 0x194c3e885d5105e 0x3c009800904c2) (w 0x1d623e8c63f0c6e 0x189401d861703be 0x20be009800f0012 0x2431f80530c6d))) (q (q (w 0x17da43bc00f0026 0x18fc31b8235138a 0x194c3e8864b0baa 0x4c004887704c2) (w 0x9e44504261801e 0x18fe13085f784f6 0x9ec13c87b30749 0xbd431f891b0ca7)) (q (w 0x18fe13082fb05de 0x25d23e8c1ab1075 0x1d4c2a28627092e 0x16f4130827904fa) (w 0x211243bc25502f6 0x21e6130827b04f2 0x175c43c823510ed 0x1ffa31fc6250c7e))))))) (q (q (q (q (q (q (w 0x21fa43bc5bb0b62 0xbec17a863f00a6 0x25f443cc26105de 0x98417d82ef05ea) (w 0xbd443c891b080a 0x21e613082fb05de 0x246a441c2790749 0xbd41ef83f5080a)) (q (w 0x175c13082ef05f6 0x9ec13c83a510f2 0xbd407a887984c2 0x226e13082fb05de) (w 0xb0c28583c30029 0xdf40fa48a18836 0xb0c41441f592d6 0x4ec0a284949053))) (q (q (w 0x10ac1cd44958236 0x12544cc84d88857 0x10ba09dc1450276 0x6241084495890a) (w 0xed40d8812a8313 0x4ec07e81d48423 0x14e41ea83c90a06 0x7ec136883512f2)) (q (w 0x3f60ef81990c96 0xa1a083c8b1020d 0x192c46085d707aa 0x25c01383a906f2) (w 0xec364413b8dae 0x304332813b050f 0x1f3c1978936915b 0xf241ec888100ce)))) (q (q (q (w 0x22b4013839507aa 0xd34380432f8dae 0xec0cd8664915b 0x1c041d1833109b6) (w 0x10143c6833b07be 0x17d41e4829f0812 0xcd41d1433b806e 0xcec36448b18662)) (q (w 0xe6c09d842b085a 0xcbe36b832f06f2 0x1b5c19783cf0dd9 0xcee36b8393065f) (w 0x129c2e9858f12cd 0xabc21f843b02a6 0x10141ef888d074a 0x54e261837901da))) (q (q (w 0x54c1c9c03b0cc9 0x105c35586fb129a 0x1bb419d8483085e 0x1b2436b832f074e) (w 0x1e3438041538276 0x4ec36481530677 0x1b5c19783a70dda 0x1c04231839282a7)) (q (w 0x1bb409d86c90f1a 0x1b5c0a9832f074e 0x54e16187ca8277 0x1bea197c01b0199) (w 0xcbc33243938e92 0xac10c432f8276 0xea41434219804e 0x1b5c332832f0432))))) (q (q (q (q (w 0xde4013839a8433 0xb12215c3a7065f 0x18444085d707e6 0x3341cd83cd078a) (w 0x10ae1d383790856 0x10b632588f50725 0xfcc1f783cd0e81 0x1bd428680a5085a)) (q (w 0x10ac015827f074e 0x1b5c09d82190dda 0x10ae01588ce8433 0x14341db85c30725) (w 0x2941c9442d8dea 0xb9a2c7c6f50a1a 0x163c2e1845f0656 0xa4c21687290e82))) (q (q (w 0xde4052864b0856 0xe4a215c02b04fe 0x77c12543938a1a 0x6cc216c95703b2) (w 0x46c08e82c90bae 0x20e41fe80cf074a 0xbc4349839301be 0xea41d382a905da)) (q (w 0x1bd41bc80a50856 0x10b2178c02b04fe 0x46c08e869301be 0x175c42a8057019e) (w 0xde432583a10592 0xe4c17883970056 0x86413f86f5014a 0x1bd2015c6d70276)))) (q (q (q (w 0x1ca408340578726 0xf3c1e483d50dda 0x1b5c015864b065e 0xf3c3c686ec820f) (w 0x192c19942f18e02 0x6e407e8692865f 0x8640528569065e 0xb142eb40fd8dae)) (q (w 0x19f4202806d07be 0x220407e86a7068e 0x9c1ec83d50c26 0xf3c1e4839b0dda) (w 0x1b241788379014a 0x1b5c09d802b020e 0x255c16489f4804f 0x278c438402b90c6))) (q (q (w 0xb24422406d8d4e 0xae01585d7115a 0x22444a689570366 0x3f405d89fa81fb) (w 0x20e433e806d03be 0x253406f83790c96 0x1bb41d486c91122 0x2ec01540fd874e)) (q (w 0x192c4ab89fb0366 0x1bb41d486c906f2 0x19f2015c1df074e 0x14340d381ab037e) (w 0xf7c1a6847e820f 0xabc2bb83a50b96 0xed4068812d087e 0x77c1bc810703aa)))))) (q (q (q (q (q (w 0xa2414185c10832 0x1bec02b86f5014a 0xea436480a50056 0x143407e83a70dda) (w 0xb54204402b8dea 0x1b433e405780ae 0xac02b80df1072 0x1bb41d486c9014a)) (q (w 0x1bd42868027074e 0x9e36b813b0432 0xae09c813304ad 0x113a013c0270d25) (w 0xdf447640578836 0xa3c2b685a480db 0x9e01386e281fb 0xa42083c3ef1289))) (q (q (w 0x1ec1c7803b0616 0x4bc0dc407b8062 0x1584449413b8262 0xa0e26a82548433) (w 0x2a144c48d12c9 0x1dba148c729056e 0xb161db832b061e 0x21da178c17b0c99)) (q (w 0x2572185c841111e 0x14143bf432b8fda 0xd42f1432f874a 0x4bc2d3408d811a) (w 0x4be286847d1026 0xabc15e806b0ced 0x154c4ce826c80d7 0xd1e209826c8667)))) (q (q (q (w 0x62635781890dd1 0x269a1a6c2af0f99 0x142a1c9c18b0d6a 0x12143554397877e) (w 0xefe2ba839e8737 0xe8a209c16509b5 0x19c419482c5081e 0x103e3c98672858b)) (q (w 0x257420742c5858a 0x158c49342c5858a 0x10ae46b864c881f 0x19ca216c3e91381) (w 0x1d9450a447d878e 0xe4e2b48392890b 0x14f407b82590ccd 0x284c202822b0cfa))) (q (q (w 0x3de28d848304aa 0x3dc339805512b9 0x79432681650ce2 0x106c33b85050a0e) (w 0x19a424184611362 0x121207bc61b0726 0x186c1c9866902ca 0xcac1e9808e84b3)) (q (w 0x19c4339868f0756 0x3dc0cd82590986 0x23e230861b0726 0x3de27b84170a65) (w 0x19ca12cc3e90ce5 0x23c42e8485880a 0x14f624b87fe8a67 0x284c33e83e90a65))))) (q (q (q (q (w 0x1184047885d0ce6 0x15a416284e08a67 0x118404785330cd2 0x41439e408f8906) (w 0x18b44c042c5892e 0x15b6427867c8a67 0x1ecc2c7c55f12fd 0x213c33e85a58a4a)) (q (w 0x199a2d3c6690c36 0x169c33985cb8042 0x157c29945a78cd2 0xc2c27b838a8a67) (w 0x19cc21685a68d5f 0x1dba216c6710756 0x115c25a87730f9a 0x19c415e81050836))) (q (q (w 0x3de07b88ee8dd3 0x1ca633885750a4a 0x9ea3a0c5090749 0x3740288433004a) (w 0x74c0f280ff01f6 0x3a2012c1630a92 0xce408d87af0092 0xcba024c5250ec6)) (q (w 0x9425e82450922 0x142c1c0804902be 0xd6433385250e82 0x110427b82af0e52) (w 0x93430d80d1087a 0x178c1d4866f0346 0x169c1d5867310a6 0x19dc28d808f0cf6)))) (q (q (q (w 0x19c43b985750dd2 0x912012c42d0cfa 0x1d3c0ec81e50f5e 0x186c33383a50a12) (w 0x1dcc2ba85a7049a 0x94216867d0ce2 0xadc07b843a804b 0x1dcc2ba8025055e)) (q (w 0x23c1d481a30cde 0x19dc28d85250ce2 0x96216867d0dd2 0xb3c20b885b0615) (w 0x19ec33883ab0ce6 0x1ba433b851b011e 0x1dda024c42d0cfa 0xac21a840d014a))) (q (q (w 0x133412a81e908f2 0xb74326817b10be 0x19dc024802508ca 0x107c216867d0dd2) (w 0x23c33d85a71082 0x9633883ab0ce6 0x41433b849b0779 0x68c4208025092e)) (q (w 0xeac1d486730cde 0x96047867b0ce2 0x95411587b30ab1 0x19cc2928409098e) (w 0x125c162867d0dbe 0x23c33d85a70ce2 0xde438589f88057 0x1aba024c0250ce2)))))))))) (q (q (q (w 0x19bc01582cf10b6 0x23c33d80490346 0x14637486770a36 0xe74074c2af0875) (w 0xe2c07bc37509ee 0x94028867307ea 0x68c33786710056 0x1ba433b851b0092)) (q (w 0x115c0af844e8093 0x12ec25f82bd0836 0x19dc11a804080a3 0xf7c1d182af057a) (w 0x12433e85191382 0x19ec2d380250056 0x19c2012c671011e 0xeac12c402b8746))) (q (q (w 0x1ac1ef86710056 0x270401286750ce2 0x193406f803e8057 0x1d94339817b0756) (w 0x1cf415e849707d2 0x199c33884c30056 0x117c178403f87be 0xfe01f84848083)) (w 0x141445180410ec9 0x125c01f83ab0742 0x130c015873d057a 0x2b8ce2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4279914870218403708932),(1,3219460),(3,116560313417877),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,125356473065513),(16,15101075639),(17,6510207049),(18,125907571736628),(19,139649050722388),(21,7416401835390738636852),(22,1035941177416278183),(28,1819524072808636460),(33,554007632735428646),(37,17047404663),(40,76775645059170552631640265),(41,1013416028829433988),(42,1013428127752904905),(43,1044962122512515238),(45,117661972979867),(54,972894630655205523),(56,619035913110468662295442718866),(59,572019281996005414),(60,454910296507981865),(61,450406696008097821),(70,8301904126864232185897),(73,1044961022799421613),(74,140203706032311),(75,1031442526463664276),(76,5192915901098432129683747402875040),(77,140203907670206),(87,454917444138770437),(90,722992045518114597826852093956),(91,9445746393866841956512),(100,71335183677961894102401192),(101,1026915284316102788),(102,1026919682362613892),(103,1026919682631049348),(106,161631296618535),(107,10847144908894574551076),(109,631419546256301607894142754978),(112,8560329705974398263431),(115,4280131070491999248425),(116,896281204415586402),(117,1035927981531652230),(122,119861130412236),(123,67103352950390560176005203),(124,2416644),(126,378344154973380612),(128,34156176249234388490338350),(129,17114095701),(130,1071983720276877513),(131,123709756735703),(139,12684615745),(140,2361457992901016780828),(143,855787845398749237),(146,508950742452011053),(148,522464291254247493),(149,102266259734690),(151,572019281996062765),(157,3557171245),(160,9408924971011048808644),(161,1044958823038181577),(169,8523409190731657134287),(170,6510190665),(172,860289795288826018),(180,1837530776884428879),(181,4362461201),(183,8302003220902126190677),(187,55531041890345),(190,70126147164364328548991125),(196,633883637574137173534135525521),(201,71939609694265668510605484),(207,46733606690845),(208,572022031244599355),(210,3252297),(220,4026966052),(221,1613909),(224,140753327587507),(245,36876591452319023630884923),(250,1017930626324930707),(251,1004372544080191591),(252,8892199938873548415138),(261,55529699713069),(262,2250764014361342476316),(263,127558718431395),(264,7121271975400315388066),(265,131955690438684),(267,9408924949018198687901),(268,77077913376038260135559344),(271,55531042127945),(279,1819524072808611881),(281,62128782958640),(286,1148524020670759074),(290,1148522920622260386),(291,77380661335251488196714671),(292,9445881505702946971827),(296,140202833797310),(302,8302016736099256836231),(304,1335409),(305,522473087817105485),(306,4362469423),(307,8302003220352572399809),(308,11879309377),(309,122060220833993),(311,572024230805119023),(313,9445602261084029599904),(315,887298196832829572),(316,896305396087570564),(317,950348591616016516),(318,124804368744580),(320,9371954914522669105350),(321,217707664769068),(323,139651399532585),(324,77380144830927622167199917),(328,8043748802220925706402),(335,1031444175731146949),(337,8707894651364685815941),(338,9408884439714182652111),(339,116561655931012),(340,1026932878649892996),(341,1026937276696404100),(342,1026937276964839556),(344,4353895526038445301828),(346,12027736547206319644740),(348,1085494518957596873),(349,7969930302377963323527),(357,963883583378350214),(358,33852616394546051948019728),(367,72846304040972138493558980),(372,1044962121505898659),(373,224306412503116),(375,923326993851793540),(377,55531847458893),(378,932334193106534532),(380,31888924573737),(381,986377388634980484),(382,696402),(383,119860593524899),(387,44535388545050),(389,292188005484501479010679341128),(390,1026935627428962436),(392,9445818464106941358256),(394,77380661380308926490812592),(397,1031448573240705188),(399,62129655373872),(400,53332622827535),(401,53331616145476),(402,6778691662),(403,6510190661),(405,633898146196754211054518796340),(409,42540468498608802787177069223349813432),(411,7121271975400583848105),(413,1144046255203950665),(418,12214599708),(419,5192893603971444587754762314080418),(422,140202431144007),(423,8560320671284265795717),(425,1819489987478298665),(439,1130522268155240510),(450,619038331847659695132846284983),(452,459399050916364327),(455,696388),(457,1085493417231130786),(459,1017936126030790834),(461,1085494519158907076),(471,9261094287951093137570),(473,8560329705973257527431),(474,869295895434641580),(478,63777379303500),(479,77076990962261834711072820),(480,1040455223679312073),(498,15100985372),(517,4280131070491999510601),(518,4021840609816753848364),(519,9408965510005369061569),(521,8892402629997261094961),(526,15436906723),(528,4280099543094510895141),(532,140203907621071),(533,218265139085364),(564,4686004479958308077606),(565,35737685041193),(566,314472437570318808775186169892),(567,572022030170824763),(568,1148550411634647238),(569,9445881514498435940416),(570,9408663734191759081536),(571,1085493417768157348),(574,120408603623476),(576,127558852591779),(578,123157382676532),(585,8449626711987856973988),(586,8892375604550803497156),(606,9445881515601101832366),(607,1144046262788145326),(608,1144045712428351662),(612,572024230804594735),(618,217707664891948),(627,508962288800735305),(628,127558852616355),(631,69825297104947),(638,531481387656945711),(662,1148555905367113890),(665,1148543812953972898),(670,98536272373740898360082504),(674,69826371108926),(675,9408924967160811716770),(694,139650057117748),(695,35737148137501),(696,213858904293420),(697,3252228),(698,9408843898519966613556),(699,3317764),(700,3350532),(701,945855437886095507),(702,39585103085572),(704,3252489),(705,3318043),(706,132506655170724),(709,3252519),(711,9408965503407695077538),(712,216057927548972),(713,4132561614353581309996),(714,217707194990636),(715,8781695141208258961583),(716,222105241501740),(717,224854020571180),(718,19344953156848290564997136),(720,141303418191936),(721,140202632290487),(722,1148543812014194785),(724,1040447525889581191),(725,3318085),(728,3252551),(729,3318087),(731,222657145061452),(732,9408924972111030313161),(733,217709342736460),(734,756685010740740136),(735,1026900988382969956),(736,59380540940324),(737,1040453574143418569),(739,900800198816596040),(741,123708011610164),(744,954843394345042004),(746,864771401797632064),(747,1143994578694602878),(748,1080944183911415920),(750,70126220802706441380372625),(751,657604719426961424),(752,140202162692259),(755,1040435979876753580),(756,77380144848943670346965168),(757,58337644395312634755620893),(761,1148543264204030016),(763,77077323003628769311244420),(767,572022030170726447),(768,117657543164036),(775,141295700672576),(778,1148550409084182690),(780,104465954168995),(782,1085495068646285488),(784,1153061708514181295),(786,100065357119620),(787,1035908187637710950),(788,15302434965),(790,1148543812014432418),(792,631422266376496412683952103586),(794,8892362086054467592393),(796,77380144655275140729553056),(797,69823350833199),(798,46733808074805),(799,7932757550916841644097),(800,7932919706341547573312),(801,1008886589873487968),(802,59380406591556),(804,55531042119757),(809,7932829615108083712097),(816,29140078370845),(821,572019281996062758),(828,9445881521098123124919),(832,6644211748),(839,1157524067797696564),(842,59380406329385),(849,999898081778991156),(852,454900949786730537),(853,1085497268072390852),(854,4279914870218403684381),(856,9408668240540568223906),(857,8523358268),(858,106115557081250),(859,69823350874141),(860,140203571814588),(866,103915996954786),(873,77380661146095355977703586),(879,140203706294487),(888,9408924967160140701858),(891,9408924951217289207970),(894,1085473625552068770),(895,9408924972108614082722),(897,116011228913830),(898,104465954169013),(899,8892199939423438389408),(900,8523332621290513662121),(902,1076464776828567727),(903,129757943210147),(904,1153061708313116883),(905,123709488226505),(906,968391031363379333),(907,1067469667436363860),(908,531485236082286662),(909,55531042054180),(910,1085495068914892996),(911,574474000446768720772995268740),(912,8338793068525097844776),(913,8560329705974398525606),(914,127008023158985),(915,140754603049148),(917,1040457421158686884),(918,12818325552),(919,3320765255823988736044),(920,140203907653820),(921,77380661380295181387358370),(922,101167217746067),(923,959370087072440467),(924,77380144655278989490192553),(925,7933005284632488460420),(926,8855473082259450224692),(927,60480052568102),(929,132506520682659),(930,828762948898103429),(931,1085493418573504675),(932,522474188402360356),(933,70124449861227770748911780),(934,9445818464106941554896),(936,63777379221555),(937,572019281996005438),(938,67627750170660),(939,123709689610446),(940,1507491),(941,1044953874296242273),(942,62126769537041),(943,106115221446708),(944,63777379156021),(946,8523358256),(947,140754603065566),(948,382851603294158852),(949,31131795439656287464644612),(950,59380406329349),(951,981897982156111924),(952,314472437570305301825064517668),(954,124258908332210),(956,8523620432),(957,981897982156013608),(958,1126024165750956215),(960,454892702644117542),(961,1819489987679658030),(962,63778318884932),(963,124259512500402),(964,5704925237),(965,8412616123095850721344),(966,7584096329),(967,9445818464106941382829),(968,62128917299217),(969,1712225),(970,7785324595),(971,5704687652),(972,522470889464963148),(973,1026930678417760325),(974,65289927187904618432553070),(975,2353036843121386543772753092526116),(976,846777897297813668),(977,463926291520200745),(978,454910296977907782),(979,522464290582994980),(980,46733808017444),(981,828761849185280148),(982,46732801359908),(983,1044961022799356073),(984,31888924573700),(985,1826913),(986,9224241334949502181530),(987,140754603065534),(988,292184982727203555923183894532),(989,8560320698775009263749),(990,1040437078246555688),(991,572024230804963393),(992,6567788568052086374463),(993,139650191073343),(994,1153022671824756909),(995,101167217795220),(996,569521335144996177919946031272),(998,140202431144134),(999,118761685827731),(1000,1148542163887775925),(1001,8255340629),(1002,8412616123095850827840),(1003,531485236082286630),(1004,8412562077158187901096),(1005,60150848751903525773131908),(1006,1144046262788087982),(1007,77380144848953015792959657),(1008,752166016339730530),(1009,62126769553425),(1010,4026966066),(1011,9408915961055632162844),(1012,8892235968219517862033),(1013,140754267111533),(1015,1031427681043259561),(1016,8523251547150365376687),(1017,55528894382085),(1018,9408708773487305965734),(1019,900800198816596009),(1020,1153058959735431356),(1021,1022420481855627428),(1022,1148541614534877382),(1023,98531808225646263629627464),(1024,140200686051509),(1025,572024230469492798),(1026,9371810781740259516564),(1027,8449568153646822473861),(1028,9445881484811622039727),(1029,101167352160431),(1030,113262583849024),(1031,101167352037439),(1032,101167351193639),(1033,572019282331623472),(1034,828762948696850495),(1035,1126026365982359730),(1036,56631627399206),(1037,106115154485396),(1038,116561655931045),(1039,1842034374364053553),(1040,14295875612),(1041,8892375604550803497161),(1042,743157717439127650),(1043,1153061708312854707),(1044,8892375605650516533455),(1045,8560320698772324950182),(1046,77380661380303427791585442),(1047,12953346121),(1048,63777626210742465494925444),(1049,15302295669),(1050,869299743725289634),(1051,454896551270432809),(1052,127005875413161),(1053,140202900865202),(1054,968391031363502228),(1055,846777897163571333),(1056,7584096333),(1057,131957302001829),(1059,4280153587390423343172),(1060,140754602934462),(1061,140203907727582),(1062,5192893616968061177324143782051902),(1063,1040481),(1064,72844717400281775747604625),(1065,7584096273),(1067,7010587004601194848292),(1068,69826572197929),(1069,794715),(1070,1085493419378811056),(1071,62126769537065),(1072,139652338819167),(1074,55531042095108),(1075,869298094457921700),(1076,8523620443),(1077,140754602655853),(1078,140203907596478),(1079,131957302001836),(1081,14363041820),(1082,1837538474539622481),(1084,968354193227153521),(1085,131404324577447),(1086,7584096335),(1087,981897982156210240),(1088,1144034165945630846),(1089,67103316034408606292033668),(1090,106115624263861),(1091,13423263785),(1092,619027450555899340452879679642),(1093,69826908004411),(1095,531481387456012367),(1096,17047142519),(1098,522476937315917892),(1099,106115154485412),(1100,77380661164111953510400169),(1101,80273342496881),(1102,69825297129531),(1103,141295700803648),(1104,4685803659969039927738732335292563),(1105,8781695141208057897161),(1106,62127776063527),(1107,628938526951468657993585328144),(1108,12684107838),(1109,108312969494662),(1111,9408924972660920164514),(1112,131406136795343),(1113,405370700942614597),(1114,179776191578188),(1115,572022031244574779),(1116,8892375605650314944687),(1117,140203907260589),(1118,17047404641),(1119,9408884439714182586569),(1120,972895731106521223),(1121,4362510381),(1122,63777782014020),(1123,77380661380308376600780976),(1124,67103352950390560176005158),(1126,125357748953220),(1128,46733271195701),(1130,794703),(1131,3252265),(1132,1071983720276615337),(1133,1824027674583752780),(1134,76775645023141754001875113),(1135,76775681952659249403863214),(1136,103366442377268),(1137,1026938374059368485),(1138,954851641688998020),(1139,77077581330132535831158950),(1140,4280131069392286523469),(1141,722992045481018437799791337476),(1143,77380661420845722727334094),(1144,9445881515601102094542),(1147,8892402627796626940069),(1149,1026922432013565992),(1150,531481387657076783),(1151,2400260),(1152,6778691589),(1153,54978534506533),(1155,633898145016045481903791554720),(1157,261234070108045351),(1158,140203706032318),(1159,76775645027646455489609894),(1160,69826572460105),(1161,8892375604550803300525),(1162,6778691657),(1164,118761685950662),(1165,1008926177124515936),(1166,4132561614353581309989),(1167,77380661164113053357637805),(1168,1085493419445657764),(1169,77380144848956865694474416),(1170,77380144799411771564171424),(1171,9445881521099398504670),(1172,9445881516150522241214),(1173,1819515829424324652),(1174,70126147164355531113824388),(1175,49483258363908),(1176,8892375602351042011334),(1177,77378373754336014173970577),(1178,118761685926095),(1180,35738288988177),(1181,1085495068914892964),(1182,574473397570472581674774593668),(1183,1153054011127464123),(1184,77380144857966262831538351),(1185,140203236532431),(1186,122060489294039),(1187,508967236401635369),(1188,77379960327461936544841884),(1189,55528894382121),(1190,17047535735),(1191,1062977070777794597),(1192,12818325564),(1193,1008928926306238620),(1196,98414075805749),(1197,828762948898160788),(1198,123708884025396),(1199,35738356121604),(1201,1144046262788145329),(1203,10847216996728672141352),(1204,1040457421293019305),(1205,117110136324243),(1206,722992045481072482645258338308),(1207,572019281996005441),(1208,4026966021),(1209,2361457992901016723484),(1211,2361467001749538906140),(1213,4280131069392286294057),(1216,140754602811582),(1217,8560320698774204096645),(1218,522473088689348653),(1219,9408924975409699152034),(1220,101167352160422),(1221,9445818460256972906672),(1222,1842007985816510510),(1223,77380144817414623725060258),(1224,3800484189480675614761),(1226,1148544911526043810),(1227,12819243073),(1229,9408924972107943026850),(1231,77380661380308927966355521),(1232,69826572460049),(1233,981897982156275784),(1236,1013429776751788096),(1237,123708884123712),(1238,9445818463007429484711),(1239,77380144848956864553672879),(1241,75868987556423628141985954),(1242,1819516376227233845),(1243,9408884439714383716527),(1244,454917444139032612),(1245,1085493419445919940),(1246,508967235126427693),(1247,140754602795196),(1249,450404497790377988),(1250,35738289086493),(1251,124809201172684),(1252,4280099521651886374956),(1253,117111410720796),(1254,117111814160424),(1255,1153061706232504503),(1256,10939432988),(1257,14905261979071758606377),(1258,12349530275),(1259,104465886920755),(1261,69823350825001),(1262,130298906320937),(1263,123709286891604),(1264,62127776047141),(1265,6752255992291876315165),(1266,123709285892124),(1267,1819489987679600669),(1269,4280099521651886374916),(1270,522473088689283077),(1271,508967236468842544),(1272,123159597285404),(1273,123707138408500),(1275,981901280825024596),(1276,117111814258740),(1277,8523265057949247439010),(1278,77380661420846272550281435),(1279,950363987329343654),(1280,1153054011127783612),(1281,77380144848951916751347888),(1282,123159598186592),(1283,106115020169379),(1284,5192925804921273132636621099106478),(1285,77380661380287484403196066),(1286,35738289037353),(1287,55529364168745),(1288,69826371108911),(1291,1085487370991116421),(1292,3317833),(1293,99517145047104),(1294,105564391153728),(1295,33852062992223840661471248),(1296,122060220710995),(1297,9408920467961378750670),(1298,122105787664418719232401412),(1299,139652338556988),(1301,16778936483),(1303,15101247572),(1306,116561655005225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744255,get4 s2744255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210420282330779 0x19bc1ef826a807f 0x944339803f080a 0x19c441982550456) (w 0xfe012802b0cfa 0xde41d483d5077d 0x209408640418ce2 0x10fc38c80d1098a)) (q (w 0xaf433b851b0832 0xefc1d282db055e 0x9441986750aea 0x594338802b0cfa) (w 0xef2024c17b0c9a 0x19d428d8419111e 0x19f4020866f1066 0x1c22020c0250056))) (q (q (w 0x288a035c2bd0626 0x104339808f87ea 0xd94035867701f7 0x19c402482ed0602) (w 0x1934261802b0cfa 0xfc0bf85e302f6 0x19c421c80fa8093 0xbb4015867d0986)) (q (w 0xa5c13d406b8602 0x19dc15e85a90e12 0x193430d836500d6 0xfc0bf85e302f6) (w 0x1ae33880490702 0x19dc22f84b51145 0x1c4c33988410082 0x14141bf806b0ede)))) (q (q (q (w 0xac33e86710092 0xae01f817b0c9a 0xfe01585cb0cd1 0x19f42af87b30ecd) (w 0x216c18584970e7a 0xb3c33b851b0832 0x19a426180250cea 0x10601f86730056)) (q (w 0x1a8a024c03f0909 0x126015804907be 0x1772035c1df0855 0x16ec035842b08be) (w 0x101c4d083410bc6 0xfa4333884110b6 0x19cc01586690092 0x19ca015c041007e))) (q (q (w 0xedc1fe403f92ba 0x14ec33882b707fe 0x10633882b7007e 0x10433e83f50909) (w 0x15b2020c67107be 0x19ec38c84971096 0x19dc28d82af0056 0xfc0128675057a)) (q (w 0x10633882b70082 0x1372024c3d10ce5 0x279c0b285b30a7a 0x1ae28c86b30eca) (w 0x11e444a827f0f91 0x106433489db00d6 0x116c3268677011a 0xf4c17385fb08ce))))) (q (q (q (q (w 0xb3c024876f0632 0x10401288330cea 0x1a3c195836d08fa 0x19cc1d5802b0cf6) (w 0x10a401f40418ce2 0x19ec33980410cfa 0x24043dc403f8056 0x19bc204864905fa)) (q (w 0x106428d803f13f2 0x156c29289270cee 0x9433a802b0cf6 0x101401f40258cfa) (w 0xfa012c02507be 0x213c01f404187d2 0x6744994025804a 0x1ae257884a8093))) (q (q (w 0x9403580410cf9 0xfc202802b0cf6 0x212a012c03f0f66 0x20a2015c4af07f6) (w 0xcf4200403f88aa 0x106c22c80e08083 0x2360d981d480d7 0x1da070c13104a9)) (q (w 0x23ba03bc7531022 0x6942dd40fb8a56 0x58e0b084be81ff 0x5fe28d84fd0f61) (w 0x68e20d84590f5d 0x5660f7813d02b1 0xeca119c01f051d 0x58c22642598582)))) (q (q (q (w 0xe140e381cf048a 0x5840ec426b8356 0xade0718597052f 0x54165882304d5) (w 0x113c0ec833103de 0x4c00681ab0836 0xe041be8501023a 0x71a08ec38300b2)) (q (w 0x7be0d581ef039e 0x140420d82150709 0x1132135c38106fa 0x16413581ef023a) (w 0x6ac20d87750836 0x38c049812a823b 0x7be08e80130836 0x1534218848702c5))) (q (q (w 0x754285812b0386 0x6ac02c82b703b2 0x113c198811d0026 0x7be20d81ef089a) (w 0x31421881470395 0x51c15b812a828f 0x106c009811d03de 0xa9c217411d8356)) (q (w 0xb1c15b84bf0906 0x964072844f089a 0x474300841b0356 0xadc36281ca83df) (w 0x7bc063898302fa 0x191a0f7c1ab0836 0x9ae04e82610b0a 0x85409541ef83de)))))) (q (q (q (q (q (w 0x260c0be81470396 0x27c0728279018e 0x106c226844b0b2e 0x2222153c11d0356) (w 0x12dc122805b0d8a 0x24c0f7883b0a4a 0x16e15381ab0836 0xa40be825904ed)) (q (w 0x106c06281470866 0x16a049c11d0356 0x1d1c174405b84d6 0x420f7c2610c8e) (w 0x142c1bd829f092a 0x112416581d903e6 0x22e4489812b0356 0x12ac02d81ef0836))) (q (q (w 0x171c01d85bc84d7 0x394160c0c7054f 0x10cc3dd8276858b 0xb1c4b482c4858f) (w 0x474135844f01ca 0x9ae02d81ef0836 0x39413c80c7058d 0x47420d844d0896)) (q (w 0x1762162c05b03de 0xb1c06382cb9136 0x51c1c8843285b7 0x1534122850b018a) (w 0x113c15b81d90fba 0x6ac20d82db01ca 0xb1402d81ef023a 0x9ac14c871c828f)))) (q (q (q (w 0x106c02d82c5028e 0x11c416f83fc80b7 0x170c16d82fb05ea 0xaf414c84e90752) (w 0x47420d82591306 0x304160414780b6 0x51c20d811d058e 0xec3a585bc83df)) (q (w 0x1c3c315844d09a6 0x27404f82610c8e 0x106c08e81ef0012 0xb241d94147828e) (w 0x22ac10a81ca83df 0x1762014c2770052 0x10bc06388790906 0x24c09580290866))) (q (q (w 0x6ac227848101c6 0x16c0f78147023a 0x14c428540298836 0xa840e5800b06fe) (w 0x31c219843102fa 0x51c08e81ab04f2 0xb0c15e841b03de 0x24f2049c05b0052)) (q (w 0x24c004809d041e 0x7bc0a38029057a 0x191a014c41b00b6 0xf441d8405b84c2) (w 0x20ec00a870106de 0x6ac1c0822b0a4e 0x9e41c081d90a16 0x111c02d81ab0836))))) (q (q (q (q (w 0x115c22a82c30592 0xdfc3c340938052 0x2c150831a823b 0x24c063811d028f) (w 0x24e16181ab0836 0x16ea0a3c0c7028d 0xb5c19f81a5118a 0x2164364417d8a1e)) (q (w 0x9fc0be86550d2e 0x15ec1ed807282fb 0x7cc0be84350386 0x142c41d8301091e) (w 0xe0400a81db03b2 0x4740a38879011a 0x116422b81ab0836 0xb240148447055e))) (q (q (w 0x195a049c0930586 0x116422b8093146a 0xec35e40938052 0x116422b817d8cb2) (w 0x1164049817c8387 0xa2049c02908ae 0xc5c00541c38386 0x1ca0f7c2a30772)) (q (w 0x7d445083c307ae 0x142c0f7827912d6 0x70c16482c306f2 0x16c0d5841b0126) (w 0x1ca049c02908aa 0x25ac0fa83c307b2 0x106c0d583790a16 0x7be43c85d880e7)))) (q (q (q (w 0x58a0f9c52f0545 0x114c0ec83350a96 0x7ba0fac0e5074a 0x142c0fa81f300e6) (w 0x11540d5841b06f2 0x72a039c0930052 0xa5a0f7c0c5044a 0x6ac095819301c6)) (q (w 0x24c014845500b6 0x1ce03981c28327 0x13320e1c0c50925 0x31443341f382f6) (w 0x1c140fac835043a 0x76c014845500b6 0x1eac3588804841f 0x18c165426b8356))) (q (q (w 0xc4c0e1405f80be 0x14a41f98193002a 0x1f3c28583a50762 0x1cc0be811d0702) (w 0xa422b84590126 0x762031c41b0356 0xb2c072845302c6 0x24c0be811d028e)) (q (w 0xa422b845508b2 0x58e031841b0356 0x70e35381f30e01 0xe2c36a81f30d31) (w 0x70c28c854109c6 0x7ce20885388387 0x143c1c682d50995 0x70c32b86630caa))))))) (q (q (q (q (q (q (w 0x1b1411581f308f2 0x125c22284b903b2 0xdd4280805b0356 0x58c1f983a3074a) (w 0x1154039820f02fa 0xa422c809308ae 0x64c02f80708387 0x20fc24881cb039e)) (q (w 0x1b1416581f3018e 0x70c22980e301ca 0xfcc1d283a30a02 0x24c0be811d00b6) (w 0xa422b845508b2 0x58c031841b0356 0x31c02f81ca80e3 0x39436282cb07ba))) (q (q (w 0xec4458845301c6 0x16c0b182ed00e2 0x24c039817d023a 0xa422b845508b2) (w 0x17e031841b0356 0x394229854f03b1 0x4741fd81470596 0x115422c809302fa)) (q (w 0x106c0d5802908ae 0x7ba038c05f00c6 0xf4c122814700d2 0xe8c1d882511286) (w 0x474031805f00e2 0x16c049807302fa 0xa422b845508b2 0x10ba014c41b0356)))) (q (q (q (w 0x20742c2405f853e 0x8f2031c4830d56 0x18ca038c2410c3e 0x118421840738bc2) (w 0x191c051809d0906 0x40c317409384c2 0xcc47f407380e6 0x31e0ef83368147)) (q (w 0x16a072c8d70505 0x157c4e741038e86 0x58e1e789de828f 0x7e20bec3cf1409) (w 0x15a44c74193940e 0x73e2ad87328387 0x102a0f7c55f1415 0x144c13141f38a26))) (q (q (w 0x83e230863083f3 0x3da11ec7c704d5 0x14544f640f789da 0x6640ef810a84c3) (w 0x9ae14a839a84c7 0xa0e2b0852b13f9 0x91214ac2451059 0x1bfc10c429780e6)) (q (w 0x14b40ab844c853f 0x2c165415789fe 0x115c14e84328543 0x106c22b87228547) (w 0xb061fa839e856f 0x2252094c129071d 0x88448f42c58a1a 0xb261e98606858f))))) (q (q (q (q (w 0x239a16bc8d709a9 0x1cb412842db857a 0x28c27b80b485bb 0x1df216fc21f0066) (w 0x4a2174c12b0a5a 0x19b4287895d0632 0x216c07f42f1804a 0x19b4011c02302aa)) (q (w 0xbc4012c673004a 0x241a012c02513e6 0xabc51042f18ad2 0x3ea157c7a5043e) (w 0x4cc2ce40fb85ee 0xe32099c4cb099e 0x1f6437e42fd8ed2 0xc2e0cc821d0726))) (q (q (w 0x2172189c5670e99 0x56426e431b8726 0xfdc257835b0aae 0x1fe41e383d101ea) (w 0xcae29286330906 0x1b72197c21d0049 0x116c14f43378136 0xf1c3ab429f86da)) (q (w 0xfc41fb80f48673 0xd962958554867b 0x1ac38f81b303b1 0xc2c13a406b88b2) (w 0xfe407d4275843a 0x138446f84d886df 0xdf6389808e86f7 0xc921bfc31d0811)))) (q (q (q (w 0x210c0e6432591aa 0x1c021c1c21d0d72 0x168a1c2c40507d2 0x1a441c283918f66) (w 0x6cc16543858dd6 0xe860ed80248737 0xe141d9c0210d21 0xd1e1a381d2870b)) (q (w 0xee633286950de9 0xa221dfc51b0db9 0x9fc4a743c3832a 0xfde31c802487af) (w 0xeac3e781070521 0xeac083825c8803 0x97622d84e8820f 0x8fc37e848d1411))) (q (q (w 0x101e176823b106a 0x904205c84f0d91 0x10ae42786be8823 0x94056886b0b81) (w 0x19543fc81db0d82 0x7bc29286c3068e 0x10ac364809b0c2a 0x15a435f84110c56)) (q (w 0xd1e0ef873883df 0x7be01081ef0709 0xd8c144845b080d 0xdc417042898482) (w 0x1cdc1ca80910fb6 0x32c24582891292 0x70c136807f0c52 0x206c13a830b107e)))))) (q (q (q (q (q (w 0x15a40c9821d112e 0x940ed81ab0ebe 0x32e0f78021070a 0x280a0c9c8bd0db1) (w 0xe920edc3fd06ae 0x149c0ed81930522 0x1bf414485390a02 0x15a441a848b0476)) (q (w 0x8760bb86cc83b7 0x1bd211dc65b0dca 0x76a13ac84f064a 0x76e1c281ef0042) (w 0xa2631b884f0c95 0x8fc14486b503b5 0x24d40be41db8042 0x1b32185c3790752))) (q (q (w 0x1b94056830b0f2e 0xd1c0e1884f0cb6 0x7bc065856903b6 0x24aa1abc3850042) (w 0x283c14789850b56 0x170418482610f2e 0x1bec3d180ad0832 0x14441ab86650dea)) (q (w 0x15a40ed83470196 0x64c1c281ef0386 0x5dc2f841938042 0x1964365828f806a) (w 0x116c0ce84d31146 0x1e0401a85f0833b 0x9d432d435782ca 0x25ec367427586ae)))) (q (q (q (w 0x105c06882750cae 0x9c4269819d08a2 0x14441ee804900fa 0x116c2b483470386) (w 0x122423c82bd0776 0x1262b487250a72 0x196436d89dd0a71 0xd1c0e187b50092)) (q (w 0x2c06640498ad2 0x24404083cb0292 0x122c1e184e106e2 0x1bf4178812b1316) (w 0xd1c0e181b70092 0x246a024c45b0ad2 0x122c1e184e10f26 0x149c4d982b90dfa))) (q (q (w 0x116c02484ff0a52 0x76c06580210326 0x1261c281ef0ad2 0x38c03ec50703b1) (w 0x1b6a040c45b1172 0x1b9a066c6590d2a 0x213c32d86e501ce 0x32c01085110772)) (q (w 0x1e5c18480fc81cf 0x1bec05687a30062 0x3f642786650dea 0x196c372817d0439) (w 0x11e426e84b301fa 0x32c010837101ce 0xd1c0f7818b0102 0x2061c2856903b6))))) (q (q (q (q (w 0x213c332828f0dad 0x20404883d90476 0x48c17880cb0042 0x15a40ed83470092) (w 0x1261c281ef0386 0x144432e86ad0c15 0x106413089ea8103 0x2042888a0f0cbe)) (q (w 0x1ad40a5822303f6 0x11e415e80cc8103 0x12b407184d908a2 0x62c2b4808108b6) (w 0xe1402481ef0d6a 0x26b403e40818196 0x20423084830192 0x15a406581b703de))) (q (q (w 0x12435a822103b6 0x1fa4048407d870a 0x1f40ef827301b2 0x8402482230d6a) (w 0xa241c2856903de 0x7f446840498042 0x276c3c1822e80fb 0x14543cd838c8103)) (q (w 0xb1a064c68b004a 0x6c01240cd8482 0x3f61e589f681cf 0x48e25582c308a1) (w 0x4400a863f01e9 0xa820c9c3d10016 0x6c32e419d8022 0x540ce401b8dca)))) (q (q (q (w 0x12d41fd8766833b 0xf2c1ed819c8387 0xf241ea819c83b7 0x8761b0819c83df) (w 0x193a10dc21b0049 0x20fc01242218722 0x8861108664845f 0x199411082510cb5)) (q (w 0x90432742218cb2 0xef2110c6650442 0x88211dc38f064e 0x10843d64221909e) (w 0x133a138c4f909ee 0x8ea139c49f0bfe 0xea448c423b8a1e 0x12c44a0855284eb))) (q (q (w 0xa3e1fc89448513 0x133a0d7c1af0049 0x204a150c49f0992 0x2e401242b9826e) (w 0x7160e280248173 0x920e4c1c90049 0x72c01241c7838e 0x7360e680248397)) (q (w 0x92033c1b700cd 0x194012406180c2 0x7860f0802480cb 0x9205fc0bf0049) (w 0x6ac01241dd83ba 0x6b60d680248357 0x9210ac2150049 0x31401240c18182)))))))) (q (q (q (q (q (q (q (w 0x7960db81e4818b 0x92067c1b7019d 0x8940124227844e 0xb1e3d08024844b) (w 0x92178c7450049 0x1f1401243279002 0xd5e3628024868f 0x921b0c6d30049)) (q (w 0x1fec01243639016 0xee63208024871b 0x921ddc8850049 0x225c01243fd9036) (w 0x10463788024880f 0x9220bc8bb0049 0x1bdc012442190f6 0x10ce47d8024885b))) (q (q (w 0x9221ac7150049 0x6dc003444192b6 0xebe1d78024800f 0x92124c2490049) (w 0x1fbc01244459072 0x11260db892c888f 0x92225c7350049 0x266c01244539306)) (q (w 0x83e107802488e3 0x9223eca1b0049 0x1cdc012406d80da 0x12163e880248903) (w 0x920fac1f50049 0x201c012423d847a 0xa60148024890f 0x322247c9890049)))) (q (q (q (w 0xe0c01240c9836e 0x6e00d8024836f 0x9614687510fe5 0xe0e00f801d0f4d) (w 0xa8a249c0210d0d 0x106c22b84490836 0x11e40f942a38e56 0x14141d244498a72)) (q (w 0x125616183fb054a 0x3ea10ec3550439 0x1054492821d0782 0x13ac02140fb87ea) (w 0xd5615e83a28087 0x154220ac3850d49 0x21fa24dc52b07f2 0xe9c0a983cd078a))) (q (q (w 0xfbc4d4415386f2 0x14408243c587e6 0x258c1a7806a87df 0x37c22c88d911ba) (w 0xb3c3c5838e80d7 0x14ec3118a1d00d6 0x2872035c1530d32 0xe941ba87d512d2)) (q (w 0x1a6403582c3059e 0xe8a035c3c502a6 0x1ac34b82bd0756 0xeac3fe406b878a) (w 0x1a9c34b834f857a 0xfce01d83a380d6 0x36e20d882b01b5 0x11d207fc33f01fd))))) (q (q (q (q (w 0x36e31180db0346 0xabc1bb84e701fd 0xf1406d869f0faa 0x36e0a98699059e) (w 0xdd41d284430dbd 0x1ef406d84590faa 0xe8c16783f30ca2 0x54c34c806b0d4e)) (q (w 0x9ba035c6a5078a 0x157c06640db8a32 0x3fe28b8760819b 0x229416a87890465) (w 0x1a54213830909f6 0x1dac1c485790b5a 0x14440dc89850352 0x1e04056894b09f2))) (q (q (w 0x15e42e6847f0cb2 0xc240dc8985003e 0x2b44a584f9084e 0x54e32c86950a22) (w 0x68e0cc85631131 0x9b2119c20510e5 0x13620c5c5630316 0x1b620acc7b702b2)) (q (w 0x1da410f42af909e 0xdd631986b48613 0x3cc0a943778e62 0xeec1bb86db0fae) (w 0x125c25486dd077e 0x90448686590482 0x46c258847282a7 0x1a6c370856302a6)))) (q (q (q (w 0x209c063411b8d0e 0x46c0d183750962 0x1a6c2b186870482 0x8cc34d40c78dc2) (w 0x54e1ac82ba8237 0x17e4e3848300bd 0x68e23082990eb5 0xf5402fc3c900bd)) (q (w 0x1b62119c63508c2 0x8cc0d182bb879e 0xea43c986d88347 0x1b62119c1a3075a) (w 0x68e0d183ad0752 0x156c26b833500bd 0xa6424183d50282 0xa6423b405f88c2))) (q (q (w 0x50442780268283 0x104a0a0c1a3070e 0x8cc02f41a3892e 0x9142a9405f8282) (w 0x14d44d783568283 0x10d403082ca8467 0x6fa04bc05f012e 0x24a2078c0f10ed6)) (q (w 0x213c33243598ac2 0xdde01589cc86eb 0x19641bb878d0cc5 0xdd41e7865b0caa) (w 0xa421bac3cf0cb6 0x185c13a83778792 0x9d632c837507aa 0x1e9a1bac0230cb5)))))) (q (q (q (q (q (w 0x10bc218827f014a 0xa8445280428713 0x94a150c4990a3a 0x16bc3ff40e181c2) (w 0x22dc2a0859109e2 0x53402143a38a3a 0x15021d6c51d0992 0x8ea0d1c2550346)) (q (w 0x8ee13a865706fe 0x195c1bfc50f0251 0xf1c3bd831904ea 0xe921e2c65507a2) (w 0xf141ba43f38702 0xc0c1de43758caa 0x67c2fc4303871e 0xef21e2c2750cae))) (q (q (w 0x83c209c6631082 0x185c202831d078a 0x143c427866506ea 0xf1620482750cae) (w 0xf6c3bd802b0825 0x1024202831d0796 0x143c4278665078a 0xf1632c82750cae)) (q (w 0x8861e282210ca1 0x126427981f701ed 0xf1c389877a81ef 0x196c0fbc65907a2) (w 0x1ffa110c3750442 0x245432a4375894e 0x195c110865d03ee 0x144c16f41f784ea)))) (q (q (q (w 0x196c11d84048443 0xf1c0c941f783ee 0x4a418c819c8327 0x2202094c3d1078e) (w 0x21bc29c423b87a2 0xc42bb808084eb 0x126402188028103 0xb7e22381f68087)) (q (w 0xf1622d837111ed 0xbde17682f707b9 0x181a209c4970129 0x144431982230bd6) (w 0x10be0a386868447 0x93406384c303de 0x254c1b283dc8887 0x238c31686b9062e))) (q (q (w 0x157c07686330f2e 0x124c22186cb0446 0x88c21781da8447 0x88e12680c70986) (w 0x1b8c24986b30d35 0xd960fd85670656 0xd6c11a82691099 0xd943fc83390a3e)) (q (w 0xcac24186e30096 0xcae249869b0ace 0xd9624982690d35 0x1174217c03b03ed) (w 0x262c25586bd09be 0x110e2b3835b06ca 0x5fc3b481ed03d5 0x106428686b30eca))))) (q (q (q (q (w 0xa2c23381f70152 0x109416286bd051a 0xc64286847903e6 0x1b7420c84930d36) (w 0x2a619586db0886 0x7cc4dc81f91239 0x1d920bfc4190d7a 0x1ffc0fb85b306a6)) (q (w 0x148c0bf82cf0fbe 0x213424b84f30a42 0xc6426180a909ba 0x159c1ad8365046a) (w 0x1b7420c84930d36 0x2a619586db0886 0x14843ff828b1169 0x11e42a081f3058a))) (q (q (w 0x2a426f84e1092e 0xd9422186dd0832 0x124c34d8567046a 0xd6c18c832b0db6) (w 0x5fe21681b68153 0x7da0f5ca1705c1 0x7d41dd41138226 0xcbc18b86b883db)) (q (w 0x30606081f683f3 0x1372087c10f03ed 0x13fc2074365861e 0xe92207c3fb054a) (w 0x12a41fd82c30e22 0x90434444258ac6 0x110e2468364885b 0x110c17480e303b1)))) (q (q (q (w 0x1a2427f85010a06 0x109448d86ff0aa6 0x18dc25485630936 0xc3c26b40e3885a) (w 0x154c4cb8310884b 0x11ce0f488b68887 0x4640df84f91309 0xfac080447592e6)) (q (w 0xdde1ea83768203 0x103223bc4891235 0x53c00044a7860a 0x144412b82531186) (w 0xc5c07a414f840a 0x260429c8317876e 0xede0fd85251092 0x107428580591061))) (q (q (w 0x8bc4708445075e 0x2e422381ab038e 0x92a02cc1dd058e 0x71e090861900e6) (w 0x8540e3836306ad 0x1660ee824d00b2 0x10443938981062d 0x92e31982970ab6)) (q (w 0xaec19c80a90d95 0x213c36c86e30096 0x105c125404b8dc6 0x1882025c04b0153) (w 0x289c125c2970ab6 0x12c0fd822506ae 0x1184189404b8c66 0x39c376431386da))))))) (q (q (q (q (q (q (w 0xc5e14383cf00be 0x1bb41e387130475 0x107c03d423b81ce 0xc5c36b82870476) (w 0x12c0fb86b30c26 0x1ee11381fb00b2 0x10841ab87031455 0xa5c2ad87b70496)) (q (w 0x1ee112807b0a4a 0x9441fc80e708ed 0x156c43687310e4e 0x89e20b802b052e) (w 0x68415988190949 0x15e42e785950b6a 0x5c401880f30ae6 0xc6428c876502ce))) (q (q (w 0x6e0fb801b0986 0x22741f683eb0b75 0x246c18088d70b2a 0x5c40b3842f0036) (w 0x89c07386ed0eca 0x68a00dc1f70096 0x235c1b885950a46 0x5c40bc81670bde)) (q (w 0x3ce11a84610eca 0x3cc0d1c03b0d7d 0xa44a681f70dda 0x7dc427828681e7) (w 0x223c159843e8477 0x7642da84f701a2 0x143c01885790716 0x25340d586fb0dae)))) (q (q (q (w 0xa411d805f059e 0x213c02581f7044e 0x89c00d848301e6 0xef200dc1f70096) (w 0x10141f38083060e 0x1b5c30984090a1e 0x8ec02f83cb109e 0x7dc025822701ce)) (q (w 0x18240ff82f88107 0x1d940b881670796 0x6c04186ed0d66 0x7dc025807b044e) (w 0x125c4de401b80b2 0xf7c1f185590e5e 0x10241a0834b080a 0xfe41fd819c8097))) (q (q (w 0x26340b4872e80b3 0x93c025407b8406 0x1a44292822d0462 0x8ac34382510d12) (w 0x216c39740838f86 0x94c1a0834b045a 0x3ce0ba816d0812 0xab207ec3d901f9)) (q (w 0x9dc04983cf07a2 0x9f4455893a82d3 0x118c217423b8596 0x5a42e382cb0476) (w 0xaac1e682a88477 0x39a0b4c1690476 0x223c2c9423b8f46 0x225409b851b0832))))) (q (q (q (q (w 0x97431388c50e92 0x9dc13f889b0596 0xc042df85130556 0x17440b48643055a) (w 0x53c1ec80168497 0x9dc16581990c46 0xab6233837a8557 0xaa418682ed1411)) (q (w 0x48416582ab055a 0x2cc16284790496 0x143413b86270e92 0x15c2090c5bf04fe) (w 0x164c2e483e1113a 0xc1420442a988fe 0xaa647e888f0552 0xb2c09085690c46))) (q (q (w 0x1d2409b84191136 0x9fc31382c50a1a 0x175c2df851904ee 0x11f2090c1690c86) (w 0x4dc0fb81210552 0x106416287490476 0x146413f889b0c4e 0x17842eb85bf0a1a)) (q (w 0x5a432186010496 0x974466412184ee 0x48613b82cb0242 0xb2c0498921054d) (w 0x9dc09088ab04fa 0x187c0f281c68243 0x49c1e7864301ce 0x49e090810303ee)))) (q (q (q (w 0x1c4c1e383d105fd 0x4dc1928642826f 0x49c2e886010fee 0x48408185bf03ee) (w 0x5943e08254824f 0x2841658467021a 0x2132050c09f013a 0x108c1b9819b08f2)) (q (w 0xdc27984f70bbe 0x8d42e88285043e 0x146416583cf0ace 0x28403985d70b8e) (w 0x48408185bf0a1a 0x28442786428143 0x188c09380730bae 0x27c13186248143))) (q (q (w 0x171a093c2cb013a 0xb2c0938467105e 0x12430f41278142 0x19c41e862a826f) (w 0x40c31980e7085e 0x7dc02986430242 0x49c31789d100ea 0x1e409b40678142)) (q (w 0x432093c53b01ce 0x66448a862b08ce 0xb2c033812703ee 0x16fc04f809d1136) (w 0x14c32181210206 0x1cc32540678142 0x190c329806780ce 0x16fa039c601079e)))))) (q (q (q (q (q (w 0x9f409089bb064a 0x190c03982cb0ba2 0xbec4d183d3013b 0x27e03382f505de) (w 0x27c1ee836d05c1 0xb2c4d1812104f2 0xbd417782fb00e6 0xeac04e409f80ce)) (q (w 0xbec07a89a3013e 0x27603382f505de 0x27204fc46703ed 0x17dc07a409d8046) (w 0x19c17a82ef05f6 0x5a050c09d0c86 0x2842eb86b707a6 0x27432180530baa))) (q (q (w 0x14e1b6821c802f 0xcf2033c01300cd 0x24c18d409d87ea 0x4e00984008127) (w 0x62a050c3ab01f5 0x17c10740fb8486 0x22604481888207 0x2142090c5250b1d)) (q (w 0x275410841278452 0x9628b8024826f 0xeb20b4c4e504e1 0x1d7c0bf418982a2) (w 0x5662ad815882ff 0x1ac20c5c5370465 0x7da0e3c1ab0eb2 0x63c0fb418d831a)))) (q (q (q (w 0x6460c881f6831f 0x7da05dc0bb03ed 0x6140fb40b98172 0x65e0cb81f6830b) (w 0x7da0ccc19903ed 0x11640fb41e588c6 0x84623281f6841f 0x7da10ec45d03ed)) (q (w 0x77c0fb422988be 0x7860f081f683bf 0x7da0cdc19b03ed 0x2fc0fb4187830e) (w 0x7760ee81f6817f 0x7da06cc0d903ed 0x2f40fb40df81be 0x30e06181f6817b))) (q (q (w 0x7da06ec0dd03ed 0x4240fb410b8216 0x44608881f68213 0x78a086c10d03ed) (w 0x146442640ed81da 0xbec44180f483c7 0x19c13d82ef05ea 0x3d41ef87be81eb)) (q (w 0x14640d5850b0a3e 0x9f431284850bae 0x3d600b806704f6 0x15a41fe88e507ed) (w 0xb2c31280f50baa 0x5e033801700e6 0x113a039c1990221 0x77c0eb40f581be))))) (q (q (q (q (w 0x132450f41f781be 0x37c10e810c8467 0x77c039419b8336 0x74405d883480e7) (w 0x53a11dc1df021e 0xe7a0a7c20512e2 0x9b2121c3a505b2 0x61c095424b83c2)) (q (w 0x77c3fa41878322 0x77c0e8425d81be 0x20d40ef85e684c7 0x14419682e684e3) (w 0x14615e810508ae 0x6a44c2826f0f61 0x5a401281b909ea 0x143437580ad0f5a))) (q (q (w 0xc2c36642778a32 0xec35f86d904ee 0x10d4036864284ef 0x6cc1cb829080db) (w 0x90c3218919083a 0x18dc14d82930e4a 0x1b603683791182 0x1e741ef80d11191)) (q (w 0x8ea121c49900ee 0x614067812b0362 0x37c088810f031a 0x25c03640cf8452) (w 0x4aa036c3791182 0x9140d881d701b2 0x644089410f8d62 0x6c606084408223)))) (q (q (q (w 0x15e06f820f00ad 0x1bb434e80e30dcd 0x122421240e38dd6 0xfe433c86888477) (w 0x246a13cc6d90a4a 0x1b640e18279137e 0x1a2213dc637132a 0x9f60fc891b028e)) (q (w 0x26fc0fd89d70fc9 0x90404a84bd02be 0xa4e36c836f04fa 0xe9214dc3290bd1) (w 0xa6c1af82a79406 0x4da0bec48b02fa 0x90413680fb032a 0x1a2414b801a81f7))) (q (q (w 0xc3c144401b882e 0x149424489bf06ae 0x6e00d869c826f 0x1f9c0cf83c90d99) (w 0x65636c84c30936 0x246c1ea819f0d99 0xa2636c802b032a 0x246c14483db0c11)) (q (w 0xac34e801b032a 0x1f9c24d401b8db2 0xac26183db1236 0x12c424d41958c12) (w 0xac09b835710fe 0x3fc34c42898c2a 0x18540fd83c90553 0xaa2155c7310512))))))))) (q (q (q (q (q (q (q (q (w 0x7ec155887f07aa 0x1cc414486150056 0x2400780668553 0x3e1d8828e8013) (w 0x125c28d80e90f99 0x1f840ec40678936 0x1c02e867f03e2 0x135c0c38497036a)) (q (w 0x106428d838109c2 0x245434b40078d3e 0xc3c34c8007013e 0x21fc1ea8489026e) (w 0xaa434f841900ce 0x1e015880d0012 0x87424d823b10fd 0xac00386a10952))) (q (q (w 0x10640334007802e 0x14941fc89270d42 0x1a6202ec2a90d3e 0x21fc1ea813702ee) (w 0xac34f800700ba 0x164a003c0090552 0x191446280b10562 0x17614284190e36)) (q (w 0x2472033c1df01f5 0x10640f987490562 0x146c1a6871881d3 0x19e42f984970d42) (w 0x3ee29283f90936 0x6440a481fb01fd 0x122414a80470176 0x11e1ea869902ee)))) (q (q (q (w 0x21942be83430805 0x5dc02383df00ba 0x1a7c35086990a36 0xf5418085110032) (w 0x2401580fb0016 0x5dc10e84248033 0x12a434f86990912 0xd92023c13707aa)) (q (w 0x4424480470dfe 0x17601584a90936 0x1e5c059888f10c9 0x17435084190a36) (w 0x17600482a90d3e 0x42038c0b900e1 0x34002873b0f9a 0x3614d82a6800b))) (q (q (w 0x2c0088015002d 0x461e883c70017 0x1a0a00ac0210d19 0x8434240bb8042) (w 0x280449d40fb8d32 0x7940608436830f 0x8643c78156836b 0x14ac00541578952)) (q (w 0x7c61fa83590aaa 0x7ce1b3848d09b9 0x7c4075825f0215 0x151c1e18145000a) (w 0x248c004829f07ea 0x66426f84b1062a 0x522002c09f06da 0x11605e8045031e))))) (q (q (q (q (w 0x2f624880bd0861 0x3ae09f81450225 0x1a0a085c0b9058d 0x26d209fc6890046) (w 0x1b0a0a2c95f0aee 0x214c01e418f8046 0xc2bf80230d8e 0x1b520f8c5110706)) (q (w 0x7c435d82198f1a 0x230c1c1814483e3 0x7c4366869d0dd6 0x8c35e41f18a22) (w 0x77406e848e8477 0x774112810a81bb 0x43e0ee810f0217 0x7c602d813f03e2))) (q (q (w 0x9d2112c4f912d9 0x14941b0810b05be 0xbaa12fc1dd00b6 0x4c40924275903e) (w 0xa6e46280e8824b 0xa7e2ad81e5133d 0x180a14dc2850535 0x2c01182a787b6)) (q (w 0x67c11d802b051e 0x2a155c3b103e2 0xac14782ad826e 0x1b6a158c0090ab6) (w 0x1af414f81550536 0xaac15883bf0dba 0xec428781f10986 0x53c1ed86048537)))) (q (q (q (w 0xa3c01582b10016 0x1b2c14d83b103e2 0x3c43f429b8536 0x1a7c46280e90602) (w 0x156c01582a90f16 0x143c31181f10986 0x1a64350869b0a36 0x6a007c29b0d2e)) (q (w 0x7c400780e98ab6 0x8ac4e283e4801f 0xf4c30641f184a2 0xf4c0a786068537) (w 0xaae18c837e853f 0x132a158c95104a1 0x125c29c84790606 0x149404786df0632))) (q (q (w 0x143c09442cb8aba 0x157412f868685b3 0xb6616c800e85c3 0x3c35e82b10d2d) (w 0xb2c36342eb85b2 0xbac28781fb0d7a 0x2792165c00f05b2 0xb661588205840a)) (q (w 0xb642ae825f0d09 0x1b2c1658699001e 0x8ac4e2425f8596 0xb6621480108597) (w 0x672007c00f04be 0x6762af81470526 0xa3c007813f0722 0x19c341425f8762)))))) (q (q (q (q (q (w 0x158c00480230c2a 0x1b92147c00f04be 0x18543988293922a 0x97c14786370d7e) (w 0x139c184428f801e 0xc642f980c9004a 0x1a4404782510c5a 0x32600483f5049a)) (q (w 0x11242f942eb8042 0x1494128862d065e 0xfd412683270d1a 0xa3c17585650012) (w 0xa3c00780bb001e 0x19a147c28f05b2 0x158c31782eb8c2a 0xa3c007825f0d0a))) (q (q (w 0x1aec10c86cc84bf 0x93407d825e8433 0x8ec12fc28f001e 0x3c249825f0db2) (w 0xf6c005400f84be 0x97e015823b8796 0x8b403d827504ad 0x21f42db89b50462)) (q (w 0x166203dc85b1082 0x5ae2bb857d02d6 0x8b603e88c30706 0x15ca147c2cf0a22) (w 0x21f442085bb0706 0xbbe28882ed90b6 0xbd6007828f0d4a 0xe0c4af87e30af9)))) (q (q (q (w 0x1a7437585111186 0xbd600782cf05ea 0xaa402e8019000d 0x130c004853b113e) (w 0x3a4147867f000f 0x2a00cc00f05ea 0x5bc047405d8796 0x5be147800e811f)) (q (w 0x3c16c8511011d 0x7401e40198032 0x5d426a85810372 0xb3c12982570eba) (w 0x259a01ec6d5001e 0x74159828f8d02 0x13544af858b0b62 0x162c14742f58a36))) (q (q (w 0x16cc2ca801d0566 0x1f8c4da816d0afa 0x7f410182f504aa 0x12a147c51b10fa) (w 0xa3c01e404b8462 0x1b4436a800f059e 0xf600c86990d9a 0x1a640a7825f0c09)) (q (w 0xac401ec019007a 0x1a6410280190d32 0xdd200cc03d0032 0x1e0c4c685b30ba6) (w 0xf620c88fd111e 0x1a6a102c8090979 0x1120b7c01902de 0x5bc36540458922))))) (q (q (q (q (w 0x3cc12b40198032 0x57c02c855881e7 0xf6c022812b02ba 0x149410880c1021a) (w 0x10641598966808b 0x17f4022868b021b 0x5b413a89e703ce 0x7ec041825502ca)) (q (w 0x16ec2c685b101e6 0x216c43e85e50b6e 0xb3c34488531082 0x1e6420240458986) (w 0x43c02240838a1e 0x1160048019001e 0x114079c10f0d19 0x116261805b0032))) (q (q (w 0x16c022851b01e5 0x1a42022c0190986 0x472079c009021e 0x107400583f90492) (w 0xac2ad8103026e 0x3c00480f30207 0x442022c0450032 0x4460ee81c70172)) (q (w 0x11433f8623021d 0xa2c42340458032 0x18cc00c810e823b 0x1160228687008a) (w 0x10da0aec37d001d 0x40c0ae415f8376 0x1140048019001e 0x5be26182e08207)))) (q (q (q (w 0x1b8404f81110d0d 0x3c022810302de 0xc7418140198032 0x40e2d28688808b) (w 0x2a088c3f90015 0x157c299836f137e 0x16c081416f80b6 0x216c49741038032)) (q (w 0x9408e81bb90fa 0x143c344868b02d2 0x641c28103023b 0x40c1be84928207) (w 0x2562081c019001e 0x12f4199880903f6 0x9042af8525028e 0x640ef850f028f))) (q (q (w 0xcbc0b741038206 0x5be0cb811282d3 0x71e00c810302d1 0xdbc04c807f07b9) (w 0x14940fc832f02fe 0x7840e3807f8abe 0x2660ae80190206 0x8440b788530bd9)) (q (w 0x1b6408181e10182 0x3c00c83850132 0x57600c80990926 0x1cfa0b7c0990d0d) (w 0x6ac0e880d10826 0x1b7436d816f0482 0x40c0f0809902ba 0x14440a340998032))))))) (q (q (q (q (q (q (w 0x26400c868503be 0x7840b4807e8207 0x26436580190206 0x26400c824d01f6) (w 0x1024022840480ff 0x44a022c5110d12 0x19a04cc199013e 0x11412081df023e)) (q (w 0x11600c807f0ac6 0x124c01080050141 0x1fc2b1800f008a 0x2417586850032) (w 0x1600c807f0ac6 0x66412580710131 0x1419781e10ac6 0x16007801900fe))) (q (q (w 0x3e348807b0d11 0xba200cc07b0dc1 0x106c05e82970e06 0x2406f820f136e) (w 0xc8c1844045800a 0x1b1c3798155050a 0x114287838300f6 0x19c14986be80cf)) (q (w 0x8c34e4067808a 0x19e09f80670d2e 0x250c4d5407183e2 0x1a1c033800500e2) (w 0x64a022c04500e3 0x19c002807f9286 0x26448a86f28133 0x82c0b54099808a)))) (q (q (q (w 0x2643608025804a 0x19c035804500fa 0x1b82022c00500e2 0x19c022869b00fe) (w 0xb6c0ec4045800a 0x3c06f80f50a0e 0x1a72007c2bd0452 0x11400786a505de)) (q (w 0x6436c400f800a 0x3e007869b001e 0x8a420d88bf0325 0x1f40124019800a) (w 0x1b8416780190db6 0x3c0028045069e 0x114007834f0d36 0x110c005400f800a))) (q (q (w 0x1494015855b0936 0x261c0ac87268033 0x4fc012c4a90ab6 0x140078009043a) (w 0x11c24d887e808b 0x130c29d889f0056 0x87400c40478952 0x11c002800f0952)) (q (w 0x3c00480450b72 0x8740124045800a 0x3c00280090d0e 0xd9c0054045808a) (w 0x249c27f8157054a 0x11e141856107ea 0x50404e819103e5 0x37c22684ff0aa2))))) (q (q (q (q (w 0x19e2b0821d0952 0x87402280470d0e 0x3e0048005001e 0x4fc022c24103ed) (w 0xf72038c00f000a 0x4844df83f903b6 0x157c0e18009132a 0x2762af827a8133)) (q (w 0x28612e850701e9 0x2841c280990239 0x3c0388229057a 0x3341744071800a) (w 0x97412389ff0a0e 0x157c12081df01be 0x3c00280090d0e 0x103c005407180e2))) (q (q (w 0x26625485630936 0x24038821d115d 0x42007c00f000a 0x1400780719286) (w 0x1a244208082801f 0x3c0798009021e 0x4dc24d800a8107 0x12a4050c02b0ab6)) (q (w 0x3c00280090106 0x42c14b81d08107 0x1a1c0d581dd01be 0x3e041800f000a) (w 0x12a410e83110131 0x3a041c1990ac6 0xab2007c00500e2 0x86204cc5610852)))) (q (q (q (w 0x3f430240cd801e 0x144406f849513c6 0x1406682290d32 0x1b2c0078685001e) (w 0x11400240cd801e 0x33600780cd0d0a 0x3c04180190d31 0x14066821d0952)) (q (w 0x3ea00cc00f0d96 0x1b5400c800500fe 0x11c365407f801e 0x1400c807f043a) (w 0x43a002c00f0012 0x3c34280050012 0x9544e98252800b 0x165426a8a0c801f))) (q (q (w 0x1403e88d708d6 0x5ec23580e48033 0x6fc1eb838e808f 0x20e01881ba80ff) (w 0x1052066c2230d35 0x20a079c01905de 0x3f600280839082 0x14ec307836f0339)) (q (w 0x3cc00c86d90d3a 0x12079c0f30d12 0xec34b4103808e 0x14081808f023b) (w 0x1a0a081c0f30a1e 0x84079837d0192 0x1b1a064c10301e6 0x143c04781038076)))))) (q (q (q (q (q (w 0x23e07980050192 0x1b8424980470d35 0x23e002808f01e6 0x11c34e409d813a) (w 0x27607e8005013a 0x15dc46184d5001d 0x1054007c0310ae6 0x23a04ec09d000a)) (q (w 0x832047c09d00e2 0x125c26681390462 0x95411581e90ab2 0x23c002817b10be) (w 0x15bc072409d8a4a 0x276002817b013a 0xd401d831f06a1 0x235c09281390b8a))) (q (q (w 0x101442f817b01ca 0x2741ef80590602 0xdbc13e409d800a 0x3f429d869d0c1e) (w 0x12a064c08f013a 0x12e12a822b03d2 0x7e40e182790015 0x3f404e869d0c1e)) (q (w 0x276064808f0a76 0xb72064c06b0cfd 0x1408e80f382f6 0xc9c44340fd813a) (w 0x3f6047800501fa 0x3f208ec22b04a1 0xfd41aa809d06fa 0x27604e80fd0756)))) (q (q (q (w 0x3f637580230d8d 0x95409a822b10ad 0x1022072c25701ca 0x3f4167838f1386) (w 0x1bac0738031083e 0x23e047809d000a 0x1c401d837d0d8d 0x1c604e808f000a)) (q (w 0x1403880830db1 0x8ac2ae83b6811f 0x1a6c0bd885f04aa 0x1c404780050926) (w 0x95a038c0710dc2 0x217a047c17b0096 0x1b540bd86cd0096 0x12e0388525000a))) (q (q (w 0x1a6403883910d99 0x12e03886850096 0x1b5402580f301f5 0x1c43658071000a) (w 0x2ac00f87a88097 0x276007800480e3 0x39c36c82270d11 0x12c12b81fb0e62)) (q (w 0x1e0204ec09d000a 0x1c433086e501e2 0x38c30a81950e62 0x2404284050036) (w 0x14ec44f850f000a 0x27402584c3018e 0xee4144822680e3 0x227c06380050012))))) (q (q (q (q (w 0x2ae02584c30a76 0x442038c09d00e2 0x156c436802b026e 0x38e16b8004813b) (w 0x12c261811d018d 0x20b2071c07101c6 0x1b6a079c56107ea 0x31c19580990416)) (q (w 0x158414a83f10986 0x38c09680f3025a 0x24025822b00e2 0x38c09680f30d0e) (w 0x12c004822b00e2 0x1a2204cc25500e3 0x12c43683df080a 0x1e003869c81c7))) (q (q (w 0x1e5c05684050dc9 0x38c00386150e62 0x2ac04d886d07be 0x1e02580050012) (w 0x5dc2f940e38132 0x227c00280090552 0x2ac02584c30a76 0x90400d40ab8f66)) (q (w 0x26444f80ab0d12 0x38c02584c30a76 0x6c12a80c68037 0x6e038804b0986) (w 0x6c038c2d90095 0x2423886868037 0xf9c19080868133 0x64004809c810f)))) (q (q (q (w 0x22a439840198096 0x6602580190456 0x1c055862d01d1 0x6600c804b0012) (w 0x1e7a04ec25f0c15 0x1aa427c81a90516 0x16da071c0ad106e 0x216c037808705e6)) (q (w 0x7f4127819f0b06 0x130c28780e30f06 0x6c00281670096 0x39c025819f013a) (w 0x64025800501d2 0x10b4074406f849a 0x1e02580070156 0xf7c208406f80de))) (q (q (w 0x12c004819f080a 0x38c4c8803c810f 0x1cc436d80a902ce 0x14ec0438607042e) (w 0x130c063801b0012 0xefc28780050096 0x1bc34386dd0db2 0x2842588356807b)) (q (w 0x94343406f8e62 0x12c00484550032 0x1e42f84019807a 0x231c26e82a706d6) (w 0xac24d800b0912 0x6c0b280050ab6 0x5e40cf804b0952 0x6c0028019007a)))))))) (q (q (q (q (q (q (q (w 0x27600c800501ce 0x1e409383c50d79 0x1b6c12280870c0e 0x1a1c19b80990bda) (w 0x240bc8019013a 0x10e400d8165000a 0x66025803d0952 0x12c2618007018d)) (q (w 0x93400c80e8800f 0x1e038804b000e 0x104443682cb0c09 0x1a14025800904be) (w 0x1c36687b3000e 0x58a00cc0070d96 0x12c00c80070852 0xc433080f08033))) (q (q (w 0x1b3c24b86050e7e 0x24154890d04be 0x904002804b0ac6 0x144400380190d32) (w 0x6434c86d1064e 0x1a1400386cb000e 0x1c3424005800e 0x1c00c8699012a)) (q (w 0x1602580050952 0x1a44344878d0d05 0x6601b82cc800f 0x1a74352878d0d2d) (w 0x1641bb839c8037 0xea402d837907aa 0x1e0028007007b 0x43c3c6814f1395)))) (q (q (q (w 0x202cc00500b6 0x230c01985770f06 0x53c10940718a22 0x16c002810f00b2) (w 0x230c0a24059800e 0x43c0a789f080f3 0x164003800500b6 0x16e019807880b3)) (q (w 0x6a043c3d50009 0x6e002803d00b2 0xac02cc3c90015 0x157c478402b87aa) (w 0x6c1d382c0812b 0x25400dc00506f2 0x1d9c19883a4812b 0x1404a83790abe))) (q (q (w 0x30c089401b8036 0x7bc00240958422 0x26416183a48133 0xac002801b06f2) (w 0x1494047401b800a 0x6c01d8697011f 0x6a003c0070b46 0x12003c0070206)) (q (w 0x1c0d1403d807a 0x14015801b007a 0x2a003c005079e 0x1c1fd83f9010e) (w 0x6e16a82fc800f 0x8c015c0070815 0x21e23788d0807b 0x46204cc0d90d69))))) (q (q (q (q (w 0x25dc0df409d88e6 0x120c1c440a1837a 0x2a620d851708aa 0x1b9a02ec26b00b9) (w 0xda400540ab87a6 0x26413640c386ba 0x26600481df03ae 0xd5a071c0090255)) (q (w 0x2438340e98012 0x3f6004829081e7 0x20d2081c009075d 0x240e7410f8012) (w 0x47600489fa8223 0x7d2044c0090111 0x241c9411f8012 0x49e004818a8243))) (q (q (w 0x9c2095c00903d9 0x2401241358012 0x33e00480ce804b 0x1ba033c00900cd) (w 0x3f449840098012 0xe6a037c3c70c3a 0x8fc0c287f1012a 0x8a420d8259121e)) (q (w 0x77c067409581be 0x37c107844c826f 0x54c005413f8836 0x4c44de41418792) (w 0x6fc05281088263 0x213c19d41098a22 0x7540d38108828b 0x37c01b85ef032e)))) (q (q (q (w 0x16c34e415383be 0x51434486eb02a6 0x4ca0a9c1450dce 0x16ec45b83490542) (w 0x6941f583ed010a 0xdc24c851900ee 0x55e34e81df0dd6 0x54c0ab805b0dd5)) (q (w 0xec0a286890dda 0x1c3c686e0828b 0x1c0664153828a 0x1c0a986d882af) (w 0x54e1e78145828a 0x49609289e10371 0x49404382730b29 0xfac45982b4810f))) (q (q (w 0x15e42da808707da 0xcc01086930ae6 0x32606486a0810f 0x21c19f83490035) (w 0x51428880fb0066 0x16c0a981450192 0x8402d806a8037 0x51400d8891129a)) (q (w 0x21e01086a68037 0x6c249805b0d35 0x124c34d401b828a 0xcc50c8a24824b) (w 0xcc00041598a22 0xae40dc40018a22 0xb4c21d415d8276 0x146c15080db09e2)))))) (q (q (q (q (q (w 0x27400040db8932 0x16c24c851b02b2 0x4c40ae400181b6 0x600d84990002) (w 0x1b5a00dc90b0879 0x21c349405b879e 0x1a4a043c03300f2 0x404340db8042)) (q (w 0xf3c07d4001828a 0x40a9804a810f 0x243c0a580708003 0x106c107869101be) (w 0x12e00383b30d4a 0x1bcc1ec89150da9 0x53c30886f90096 0x40a283b30d4a))) (q (q (w 0x12e00086e10076 0x1c043b2818900e1 0x1b841d986a5000e 0x6000804b028a) (w 0x1b2a025c18f0dcd 0x1a220a2c6cd007a 0x1e6c1c7414b909e 0x1a341e7868500c6)) (q (w 0x18e00082cf0296 0x54e37d80070db9 0x1b8a063c0c70dc5 0x56600286ed007a) (w 0x57634380070d25 0x213c373406380c6 0x37c10e807282c7 0x59e427869c80e7)))) (q (q (q (w 0x53c410416980e6 0x87406f812302d2 0x5a6031800102c6 0x1d9446187d30465) (w 0x1cc34e803700fa 0x5a40258145007a 0x426182cf0a22 0xf6157851900c6)) (q (w 0xa6c01086b70d41 0x1f609180108097 0x12c000821d01be 0xb220a2c063007a) (w 0x37c0a2812513c6 0x18c288803d0096 0xdc0cd85f4807b 0x12e1c38007004e))) (q (q (w 0x87402580250dc5 0x96167815302b2 0x19c06f807d0dc5 0xf40128153043a) (w 0x9601d800100c6 0xf635380070d35 0x12e36c80070dd9 0x262031c1e5030d)) (q (w 0x2440be8067821e 0x77c079819900ea 0xa0203ac9f106f2 0x70417b81d5005a) (w 0x17bc12d848b0112 0xec401b809900ce 0x6640ef80f300ea 0x1b642d0869d0d12))))) (q (q (q (q (w 0x10e400082cf109e 0x42016c53b004a 0xb601680870556 0xf24027800d0015) (w 0x96c245814907aa 0x77c04c806701e6 0x9c01b85f502ba 0x36c0ac838706f2)) (q (w 0x31c44f8199000e 0x130c167802d007a 0x6a43f240018002 0x62431d400b83fa) (w 0x9e10186b2801b 0x5442c382250879 0x23f412a8577029a 0x1444019807112be))) (q (q (w 0x401288c30a36 0x1042db40018076 0x960aa886911b6 0x162016c1b30769) (w 0x414345403787aa 0x106341868d0d0e 0x1e440c0887509a1 0x166c2cc840d11b6)) (q (w 0x1de2027c5910b3e 0x1464445804f0696 0x1664f78132809f 0x602033c0210dc9) (w 0x103426584cd009a 0x2da026c5910b3e 0x17f4133856b0116 0x1c634186890d0e)))) (q (q (q (w 0x1b9a03ac0ab0c19 0x104033813f0042 0xbc0c0805880fb 0x1f424b804d0ae6) (w 0x13c2c885950b3e 0x16611b88b6809b 0x13c026807d092e 0xfa4508404d8a32)) (q (w 0x240c0df404f893e 0x13413784f50a22 0x8040de404d8a32 0x101203ec5110352) (w 0x210403e859911b6 0x144408c89c88113 0x6f40d480890117 0x40427740918a22))) (q (q (w 0x1fca04cc7f30eda 0x16542b9826109f2 0x4640dc40ab80fa 0x2ce3f980b30352) (w 0x37c08e818d0211 0x24bc180807103be 0x148c2a183eb0166 0x2ac28c808b0352)) (q (w 0x6a43d84071893a 0x144405980710142 0x49436c40718156 0x2ac03880748117) (w 0x1c64278001009a 0x13d42a080850a7d 0x1444055809d037a 0x3ec36640858a32))))))) (q (q (q (w 0x13403880848143 0x23a426540718002 0x24ba042c51108f6 0x21402687f307da) (w 0x13d427885210a8a 0x1c424f826f0472 0x1360008519009a 0x1b8c36482b70de9)) (q (w 0x54c0ae804501be 0x11409b86c880e3 0x1c06d86ec810b 0x2140ae40ab8116) (w 0x1340a98071083e 0x106c390404d8002 0x125c04e40718d42 0x1a7c3de809108a2))) (q (q (w 0xaf4114851900e2 0x22434d86a10d2e 0x14c1734071807a 0xaf411483ab0782) (w 0x1a74027807080a7 0x1a6c01e869700a6 0x136000804d0d42 0x1b6c36080530dc9)) (q (w 0x15ca020c041027e 0x1d402082350132 0x127424b800b029e 0x150400e8754809f) (w 0x146428882350ae6 0x213c0058595009e 0x9f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,598069),(1,3219460),(2,2089172),(3,2089175),(4,1148550411500314676),(5,4362559541),(6,69825901109295),(7,4362510377),(8,1843406),(9,1013428127350202515),(10,126458938269798),(11,9798992004),(12,4132399462224859856936),(13,292187098531859811015072251944),(16,15101075639),(17,794697),(18,222659628245065),(19,69823350874157),(20,127008962437172),(21,118210922553416),(22,869295895434592403),(27,1745102),(28,1819524072808636460),(30,12885934144),(31,1085494519158989007),(32,71939609122254633724084264),(33,572019281995743270),(34,1148544911525994536),(35,62126769479721),(36,1144020420506026056),(37,15033417824),(38,4169423563008279674920),(39,2576145824942905663866202170425384),(40,76775645023141755679858889),(41,1040455223410761768),(42,1013428127752904905),(43,1040457421293019176),(44,69826908110907),(45,139653077254228),(46,8892371100949833916573),(47,132506520821961),(48,117107988783156),(49,9445818459156185907240),(50,117107988668468),(51,1026926830194294880),(53,72544072586067930839965760),(54,554662427527168882059179196468),(55,8892375602351042011312),(57,1085494516742807592),(58,126450683084828),(59,6789226047683496304734),(60,62126769479684),(61,62128917061685),(62,3959857181),(63,71335183677901414586556466),(64,69823350874153),(65,7584096297),(66,571997214042831161324114190376),(67,15100182592),(69,14362083392),(70,101167352037523),(71,1148480033896538153),(73,1085493419378811073),(74,5152326320370296867074787543277608),(75,8449577176790337634356),(77,140203907670206),(79,132506789158952),(80,116554675683392),(81,2400329),(84,1085494519157923893),(85,106111328583744),(87,454917444138770437),(90,722992045518114597826852093956),(92,95118829191208),(93,123708481478728),(94,1044961022799355944),(95,90718635196456),(96,125905154768936),(97,123709689569425),(98,125905692565556),(99,117656200806464),(100,8855450583507128860736),(101,869295340913229876),(102,1148535557019050025),(103,571997214338024134393027010600),(106,161631296618535),(107,10847144908894574551076),(108,100617059360808),(110,100614374064168),(111,127005875298344),(112,4362584109),(113,12483674284),(114,824256592706142249),(115,125350835552297),(116,12685000756),(117,1067480667385077800),(118,105565532897321),(120,35062649036818402492342276),(122,8560329705973257527336),(123,7969961783588983464019),(124,2416644),(126,981902929958609095),(127,5704745013),(129,1130504673822081076),(130,1071983720276877513),(131,1013428127350202503),(133,100616924201000),(134,807225766015705142166215524392),(135,106115691372716),(136,1148550410023706807),(137,1044936280432214056),(139,12684615745),(140,2361457992901016780828),(141,963887431131045941),(143,1031430430359216180),(144,132506520658097),(145,8892375605649576943782),(146,15101247552),(147,8892375593004656205876),(148,1080987613412368457),(149,125907034890292),(151,572019281996062765),(152,62129789444141),(154,1040437629076996136),(157,3557171245),(160,65289853491010213759819911),(161,1044958823038181577),(163,631421964071092387750863601717),(165,15033876607),(167,4362510365),(169,15436071014),(171,140192027942953),(174,1491070),(175,1062977070777532501),(177,126458870620262),(179,123158188253248),(187,55531041890345),(194,106114751782952),(196,69825900978223),(208,572022031244599355),(209,123158724870185),(213,12282388532),(214,12550823988),(215,12013690932),(216,8449437548705657290792),(218,8892393618947298459688),(219,77077876464514820734091316),(220,4026966052),(226,846777896962129972),(228,828760198978109492),(229,846774597487591476),(230,846777896022474804),(238,101717106917416),(239,106115288719400),(240,106115287646248),(241,633898146602546530435076145214),(242,132506789388328),(245,72845824385085578860331141),(252,140201491439668),(258,633902377990588221119073280178),(263,128108608659496),(264,128108474212392),(266,12685107252),(269,106115556941876),(270,132506789404712),(271,55531042127945),(272,3726625148994394161192),(276,128108608430120),(278,4280027470655723577384),(279,846777896961876020),(285,1687709),(286,864792295807025204),(289,534855083523314612758394052711),(300,8560329705973458854023),(305,7121298996998347997224),(306,4362469423),(308,11879309377),(311,572024230805119023),(315,72543813890235456817635369),(323,139651399532585),(331,140200551833772),(335,123709419954229),(337,8523427196882553962549),(343,15034138751),(349,14363041888),(354,59380540940356),(355,846777897297674292),(363,35738356121641),(367,1031427681042202664),(374,522479685692203061),(376,828762947287294004),(380,31888924573737),(389,118211795820640),(393,1085498367449768137),(405,132506520920278),(407,12953559092),(418,12214599708),(419,1153022671556288564),(425,1819489987478298665),(433,101167352111156),(449,63777379098629),(454,1022420481855488052),(455,696388),(464,106115288719412),(465,314470019238906591668364230700),(473,131956496408688),(477,106115624263732),(503,76775645023141755612676297),(505,122060220711059),(515,106115154346036),(518,4021840609816753848364),(522,16107044928),(533,123158725124168),(537,1026922426577354792),(549,101165607051316),(553,8560320698774203703348),(564,4686004479958308077606),(565,35737685041193),(566,314472437570318808775186169892),(570,287232616852611486064744710172),(576,959370087072161844),(579,8449568153646620778548),(583,101167352037428),(595,4021840612565532917804),(608,1144045712428351662),(674,69826371108926),(695,35737148137501),(699,3317764),(700,3350532),(712,216057927548972),(714,217707194990636),(716,222105241501740),(729,3318087),(733,217709342736460),(788,15302434965),(798,46733808074805),(816,29140078370845),(821,572019281996062758),(832,6644211748),(842,59380406329385),(857,8523358268),(902,1076464776828567727),(905,123709488226505),(907,1067469667436363860),(909,55531042054180),(914,127008023158985),(920,140203907653820),(946,8523358256),(952,314472437570305301825064517668),(962,63778318884932),(966,7584096329),(970,7785324595),(971,5704687652),(973,1026930678417760325),(980,46733808017444),(982,46732801359908),(1003,531485236082286630),(1013,140754267111533),(1031,101167352037439),(1033,572019282331623472),(1034,828762948696850495),(1035,1126026365982359730),(1036,56631627399206),(1063,1040481),(1065,7584096273),(1068,69826572197929),(1070,1085493419378811056),(1071,62126769537065),(1072,139652338819167),(1074,55531042095108),(1081,14363041820),(1091,13423263785),(1102,69825297129531),(1107,628938526951468657993585328144),(1118,17047404641),(1120,972895731106521223),(1121,4362510381),(1131,3252265),(1141,722992045481018437799791337476),(1150,531481387657076783),(1157,261234070108045351),(1159,76775645027646455489609894),(1160,69826572460105),(1162,6778691657),(1165,1008926177124515936),(1169,77380144848956865694474416),(1178,118761685926095),(1180,35738288988177),(1181,1085495068914892964),(1183,1153054011127464123),(1187,508967236401635369),(1189,55528894382121),(1190,17047535735),(1203,10847216996728672141352),(1207,572019281996005441),(1261,69823350825001),(1265,6752255992291876315165),(1267,1819489987679600669),(1303,15101247572),(1306,116561655005225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c637a80070db5 0x106c48780bd052d 0x1c40ec8161041e 0x1a0421381a70082) (w 0x1e400e801f037e 0x57406f84c30a22 0x76027815300f6 0x7400fc16d04c9)) (q (w 0x1a0a00ec001009a 0x1a1a020c69700e6 0x1a32026c69b0092 0x1a22027c6a10092) (w 0x104029869d00e6 0x14ec427808b009e 0x10600e8001082a 0x54c01e807302b9))) (q (q (w 0x10600e84150082 0x1b1c37080530dd5 0xf3c11686ba809f 0x8ea039c5110d7e) (w 0x1a2430480df0246 0x8743b2816500de 0x13e027814f00e6 0x13c30383d30db1)) (q (w 0x40a7884f00ea 0x1c02027c041003a 0x184a039c6e1000e 0x37c4f181230476) (w 0x874288800702ba 0x46c129407982a6 0x1b8c002809b0456 0x1cc0a9824d00f2)))) (q (q (q (w 0x7600e8041009e 0x1060a7884f00e9 0x1a12027c0570d09 0x1b3a03ac6990092) (w 0x540b1404f809e 0x1e60a980158d42 0x4ec03c820304ad 0x1a0c09a869680f3)) (q (w 0x1c364812d004e 0x1ee000801d00f2 0x22634580670d3d 0x213c31e827f0546) (w 0x6e405280b1009e 0x43c131404f8412 0x244029869c8123 0xd1406f80f50a0e))) (q (q (w 0x8a4096804f109e 0x1c940138079057a 0x13e00e807900f6 0x15c04288c30079) (w 0x1ec15e804f02ba 0x13e000801d00f2 0x77c2618095019d 0x9c343869b009a)) (q (w 0x95a026c0010a76 0x1a6c370820302ea 0x1b8c14b80450136 0x740968687009a) (w 0x13c36e80010d7a 0x560208014803b 0x434180210855 0x10404086968083))))) (q (q (q (q (w 0xa8a020c01d0002 0xe3c34580a504fe 0xb8a022c1770f2e 0xcd41f98017053a) (w 0x115c1f78259065a 0x9dc372841b020a 0x1c01080490986 0xdb4173404d857a)) (q (w 0x1a7403583ab08b6 0x213c0508045009a 0x11615e80010e4a 0xbe201fc03f00b9) (w 0x114005804d93b6 0x10600e80150082 0x2ac022c0830091 0x13e0ae80070d4e))) (q (q (w 0xfc03880ad0f51 0x11c03988a704fe 0x1b5c01a814f0c26 0x1c0a986c90e4a) (w 0x740008041009e 0x35c01880f8806b 0xfe053811502e6 0xfc024846b0d2d)) (q (w 0x10600380010d06 0x11e34580490d3d 0x2a40dc81390d2a 0x1c9401f841500ea) (w 0x10423580a7000e 0xd400e8001002a 0x124235803c802b 0x400a815d007e)))) (q (q (q (w 0x5600e8035000e 0xd600a884f0115 0xd4427829f0db1 0x3c0664035802a) (w 0x5400e80350dc6 0x7601586bc802b 0xea41bc8935006d 0xd6000801d0057)) (q (w 0x12201fc51100fd 0xf40ae86d705da 0x14440038035109e 0x130c0a340358002) (w 0x77c42786e3018e 0x5421c85110d0e 0x1b2201ac0350d36 0xd40ab884f0056))) (q (q (w 0xd40ab88bd0002 0xf4022815c8057 0xd40158005109e 0x8b436b402b8002) (w 0x213c0a7861307b2 0xac0008511000e 0x1060a78872806b 0x104022c0050dc5)) (q (w 0x3c0158035109e 0x2ec35f400f8056 0x90c024402b8d2e 0xea434e868903be) (w 0x14ec015851b079e 0x1e5447587ac806b 0x8e406a40418a22 0x12841f687d70a8a)))))) (q (q (q (q (q (w 0x16342d78041021a 0xe0c2bb80030b0e 0xd4050851b0a22 0xc2c01540038116) (w 0x1664251843c806b 0x3c41c5857709ee 0x144403e86610062 0x22c01a80a10a36)) (q (w 0x46407f40418006 0x34c11c84688093 0xfa027c51b0946 0x105402384610906) (w 0x148c11b85410932 0x1e5c05380490352 0x146c027853b0056 0x22c01a80a10082))) (q (q (w 0x6a423a40358006 0xd4056894b0372 0xc288804f0082 0xc055803c8007) (w 0x1d9402181828007 0xaca017c02f046a 0xd600d89670942 0x16442cf890b005d)) (q (w 0x2c2cc85770016 0x16cc01a400b804e 0x9e2c885890b32 0x54007800b0005) (w 0x3c001800d0002 0x1b82005c0150002 0xf3c35d400d8656 0x2c0408002805f)))) (q (q (q (w 0x2e0008015001e 0xd6003805b0dd9 0xd601a82bb0089 0x1430983d30dd9) (w 0x2c01a8387029e 0x54000800f0006 0x1af400386c88003 0x184c00386068007)) (q (w 0x3e00286d68017 0x130200ac0bb0d2d 0x14201ac14302b6 0xafc172403f8756) (w 0xa6404b83a90422 0xe640e540418002 0x61407140438002 0x40ee8362808f))) (q (q (w 0x1240a5815c8093 0x6d4283804301d2 0xf3c24181e51276 0x5a021c0010182) (w 0x3740d8848700c2 0x13e00081ab03ba 0x5741e789110d11 0x10c02786830d22)) (q (w 0x203c12940418082 0x1a6c0fd80e901b2 0x1a1c20381dd05be 0x10600080c10082) (w 0xde404b83a91181 0x7435f40438002 0x760218387005e 0x204c1a581310819))))) (q (q (q (q (w 0x6844a389db10be 0xbe24c851902f6 0x15bc4f3803904a5 0x72012c9db004a) (w 0x9b200ec0410076 0x48419783a1023e 0x9601288728073 0x9434d85690071)) (q (w 0x17c35e80410d0e 0x1a1a012c001003a 0x1b8c39880370222 0x1da012c01d004a) (w 0xbc34d83a110c2 0x1b8420f80290dba 0x14ec00e8041004a 0xbe00e86870002))) (q (q (w 0x81201bc08f0dc5 0x1a6c1d0811f0abe 0x1a1c01481ab006e 0x94370802f0dc6) (w 0xaec000801d0082 0x4095401d803a 0x410a893e804b 0xde1c68430805f)) (q (w 0x41d483cf00d9 0x106241815e8073 0xda021c84f02b9 0x304089813d01d6) (w 0x6b408980470002 0x844060821b038a 0x71201bc00103c2 0x40e440478002)))) (q (q (q (w 0x14600081cc809f 0x19202bc00100c1 0x40d7405b8002 0x17e00081aa80bb) (w 0xcba030c0010189 0x416340658002 0x1b600082f080d7 0x3a2038c001068d)) (q (w 0x41c640758002 0x1e600083ba80ef 0x39a03dc001080d 0x4219407d8002) (w 0x206000822e80ff 0x112a042c0010205 0x4229408f8002 0x25600084808123))) (q (q (w 0x2d204bc0010479 0x401440998002 0x26e000848e8053 0x6da04ec0010195) (w 0x409340a18002 0x2a600080c0814f 0x782055c00103f1 0x405f40ad8002)) (q (w 0x2ce00081dc8163 0x88205ac0010171 0x416f40b78002 0x2f6000810a8173) (w 0x2205fc00101b9 0xd6c05340018002 0x2a42b380630022 0x56c071400983ca))))))) (q (q (q (q (q (q (w 0xbc189885d00e2 0x24348402f8ace 0x221a004c0430d12 0x10c3448691005e) (w 0xbe126800901da 0x19fc049803b0175 0x2402186890d22 0x2440344009805e)) (q (w 0xbe00e80370422 0xfb40ba816d0745 0x12644b78765046a 0x1dc02e802e806f) (w 0x2b40328051008e 0xdc33f402f8152 0xb3c01f868d005e 0x57400280090986))) (q (q (w 0xbe00e80430d12 0x143c02181290d11 0x7434280090986 0x42004c02f0d06) (w 0x10c344802f8e26 0x1a0c01d8008807f 0x1d2004c687007e 0xfe00480b90092)) (q (w 0x436b884f0d99 0x15451a4043803a 0xfc29c80110a02 0x45c00e80430ace) (w 0x436b841f0e2e 0x129a000c01d0daa 0x68426788130262 0x5ec20f885f13b6)))) (q (q (q (w 0x140048029129a 0x3c24c803f003a 0xa400e86d10002 0x11840d140018012) (w 0xc0448d835f09b6 0x12842dd4011807e 0xfac1e580110dce 0x68444e8609092e)) (q (w 0x235c026848303fe 0x5c442786eb0bde 0x1acc3b2893902ca 0x14ec014894d046a) (w 0xd4a008c03f0012 0x1c32021c03f0aee 0x18426d80e302c2 0x17d40f3804106e2))) (q (q (w 0x17c0b281790086 0x120c0008009007e 0xc402f80e508c2 0x2401f801d000a) (w 0x401180028003 0x6008804b00e6 0xc4c42e84610069 0x78a008c0090052)) (q (w 0x30c2ed40238a3e 0x148c0ff83c703c6 0x38449c81650b2a 0x8d43b286b311ae) (w 0x276c241856707a6 0xf4c3084035807e 0x1acc070804d03fe 0x401a803f046a))))) (q (q (q (q (w 0x1cc0088286806b 0xfc000801d000a 0x216401f4001806a 0x20c01f40358002) (w 0x81c1e9800a8083 0xb5c01f817b04ae 0x5ec12a80410096 0x601a803f0002)) (q (w 0x114000800d055d 0xfc42c8001003a 0x6000801d008a 0x2400e80250d31) (w 0x40b3400b8002 0x760128008801b 0xec00a400d801a 0x1a94000803f0022))) (q (q (w 0x4629d8001003a 0x1a5c1c583ab01ed 0xa400086a10076 0xfc00880090a1e) (w 0x409280090042 0xf2005c00b001a 0x2c0008009004a 0x25404080168003)) (q (w 0x16c058804e8013 0x5c02b80968017 0x17c05980bf0016 0xe435f803b0017) (w 0x52c42786cd0db2 0x23c0368016801b 0x2da008c0bf0166 0x20640ff802705a2)))) (q (q (q (w 0x94c47e80e10832 0x34406f822b0dce 0x44304809b03a6 0x1b9428c805f0166) (w 0x38402640118002 0x9644e801d846a 0x3bc2da82b31031 0x1064213803b0af2)) (q (w 0x16ec02c84a50516 0x741f683eb0b9e 0x146442c876511ae 0x944ed80310a1e) (w 0x213c00886e5003b 0x59c000800d0296 0x460588050801b 0x17c05f80650011))) (q (q (w 0x16c0084009815a 0xb400b4011802e 0x2fc05680b50162 0x260048688804b) (w 0x1b32008c0950021 0x26006884f0012 0x68a013c00100fa 0x9c36686890072)) (q (w 0x9403d40098012 0x344278689004b 0xa6000807c804f 0xb61468785015d) (w 0x8ac23683ed10c9 0xb438d809d00f2 0x1b94344807b014a 0x2428780270052)))))) (q (q (q (q (q (w 0xabc0008519001a 0x27c134806e8013 0x9e0178008801b 0x62014c0010db6) (w 0x8ac12a80e10312 0xa4360807f03a6 0x1a2c033869f00be 0xec000800907fe)) (q (w 0x6600080290d82 0xdb415e845b05cd 0x37c04d40298756 0xec000868b00fe) (w 0x6437780290d82 0x437986db0012 0x159c01185388033 0x3400440238012))) (q (q (w 0x5c13f81ea801b 0x41c00980fd058a 0x7ec01183d108f2 0x8d43b286b302ca) (w 0xf3c01486d106da 0x4e00483ab078e 0x36009801d0019 0x23404280df102d)) (q (w 0x2f404080170702 0x402f80b3017e 0x1e6c05b86828027 0x7ec1e780130d0a) (w 0x400c80090d66 0x28d200bc019001a 0x3400483cf003a 0x22006c0170032)))) (q (q (q (w 0x5200bc00d010e 0x2400c8027122a 0x22a006c00d002e 0x2943b84015849a) (w 0x137c0358479092e 0x1acc0b281fb1246 0xdb42b382350eca 0x27c28c850d0012)) (q (w 0x7451740178166 0x5e34380170012 0x1ac052871b145d 0x2434381170166) (w 0x6400680170d7a 0x6400b86bd0076 0x54006869b001a 0x3600483ff001a))) (q (q (w 0x1a4200ac1170025 0x343708015001a 0xf3c00e86d4802f 0x640068009002e) (w 0x5c1d986a4802f 0x1a2a006c009001a 0xdc00640178002 0x14c3464019859e)) (q (w 0x6a00cc0090032 0x106409781a1003e 0xf3c004401b8932 0x1a143cd80b6803b) (w 0x5c00c8683003a 0x5e00688590002 0x6600685190035 0x5c00688590029))))) (q (q (q (q (w 0x75200bc687002b 0x1b6c00c86dd01be 0x5c059805f002a 0x5600688590002) (w 0x5e00083ff0111 0x53428f87eb1025 0x15ac02c890b04de 0x4bc3eb867f00ca)) (q (w 0x2400a80170932 0x13dc04c4019801a 0x1e6c10f80330146 0x1a3404380530056) (w 0x4941ff85190032 0x2400a80170a1a 0x2cc04d40198002 0x76335800c8037))) (q (q (w 0x34400e80210191 0x3426180190036 0x540048125002e 0x9c01d802a801b) (w 0x54006812507fe 0x360ae80098012 0x2e006824d0015 0x1d412980d91029)) (q (w 0x2cc02f801303f6 0x3400580050dc6 0x24349400b8012 0x2400586a7004a) (w 0x3400380c6801b 0x1a6a009c0090016 0x5600680070016 0x18a442981410bd9)))) (q (q (w 0x2840558011072a 0x3400384c300ca 0x3c35e8001015a 0x5400680070026) (w 0x1e34009400f8012 0x2c045400f801e 0x1e0068007001e 0x3400383870009)) (q (w 0x12c000807d000b 0x1e1e780018012 0xec004802f0005 0x1c00280450002) (w 0x12 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h110 h122 h123 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u11 := (R (R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u4 := (R (R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u68 := (R u4 Z141 4)
  have u75 := (R u11 Z512 11)
  have u9 := (R u15 (R u12 (R u11 Z513 11) 12) 15)
  have u27 := (R u15 (R u12 (R u11 Z518 11) 12) 15)
  have u43 := (R u15 (R u12 (R u11 Z519 11) 12) 15)
  have good : Claims4 f s2744255 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1506,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3948⟩,⟨(R u110 Z712 110),Z1723,(R (R Z2778 u53 53) u62 62),(R Z4052 u27 27)⟩,⟨Z1022,Z1905,(R u121 Z2940 121),Z4164⟩,⟨Z1203,(R u121 Z2106 121),Z3353,Z1203⟩⟩,⟨⟨(R u1 Z45 1),(R u126 Z1541 126),Z2551,Z3987⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,Z2823,Z4072⟩,⟨(R u85 Z1065 85),(R u37 Z1962 37),(R u57 Z3117 57),(R u85 Z1065 85)⟩,⟨Z1230,(R (R Z2220 u75 75) u123 123),Z3602,Z1230⟩⟩,⟨⟨Z258,Z1586,(R (R Z2619 u52 52) u179 179),Z4006⟩,⟨Z924,Z1801,Z2858,Z4106⟩,⟨(R u85 Z1107 85),Z2019,(R (R Z3233 u64 64) u191 191),(R u85 Z1107 85)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u154 154),(R u101 Z2320 101),Z3689,(R (R (R Z1314 u10 10) u28 28) u154 154)⟩⟩,⟨⟨Z495,Z1640,Z2685,Z4029⟩,⟨Z972,(R Z1866 u68 68),Z2911,(R Z4129 u43 43)⟩,⟨(R u85 Z1170 85),Z2048,Z3298,(R u85 Z1170 85)⟩,⟨Z1431,Z2385,Z3900,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1517,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3952⟩,⟨Z817,Z1728,(R u126 Z2793 126),(R Z4056 u27 27)⟩,⟨(R Z1036 u68 68),(R u37 Z1911 37),(R u121 Z2944 121),(R Z1036 u68 68)⟩,⟨Z1216,(R (R (R Z2138 u44 44) u46 46) u170 170),Z3500,Z1216⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1546 126),(R (R Z2567 u52 52) u178 178),Z3993⟩,⟨Z896,Z1761,Z2837,Z4080⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u126 (R u121 Z3138 121) 126),(R u85 Z1073 85)⟩,⟨(R u57 Z1242 57),Z2251,Z3635,(R u57 Z1242 57)⟩⟩,⟨⟨Z333,(R Z1600 u79 79),Z2639,Z4015⟩,⟨Z930,Z1811,Z2875,Z4113⟩,⟨Z1128,Z2023,Z3246,Z1128⟩,⟨(R Z1338 u122 122),(R u126 (R u110 Z2361 110) 126),Z3810,(R Z1338 u122 122)⟩⟩,⟨⟨(R Z507 u76 76),Z1650,(R Z2694 u124 124),Z4035⟩,⟨Z985,(R Z1870 u68 68),(R u57 Z2918 57),Z4136⟩,⟨Z1189,Z2052,(R u126 Z3305 126),Z1189⟩,⟨(R u21 Z1449 21),(R u15 Z2392 15),Z3906,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1529,(R u110 Z2473 110),Z3957⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1735 u33 33),(R u126 Z2797 126),(R Z4061 u27 27)⟩,⟨(R Z1040 u68 68),(R u101 Z1934 101),(R u60 (R u57 Z2950 57) 60),(R Z1040 u68 68)⟩,⟨Z1221,Z2152,Z3517,Z1221⟩⟩,⟨⟨(R u12 (R u4 Z155 4) 12),(R u15 Z1561 15),(R Z2589 u122 122),(R Z3997 u43 43)⟩,⟨Z901,Z1771,Z2841,Z4088⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R u126 Z3193 126),(R u21 Z1078 21)⟩,⟨(R u121 Z1274 121),(R (R Z2275 u76 76) u124 124),Z3645,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z402 u68 68),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z4019⟩,⟨Z936,(R u4 Z1822 4),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4117⟩,⟨(R u21 Z1133 21),Z2033,(R Z3258 u123 123),(R u21 Z1133 21)⟩,⟨(R Z1389 u123 123),(R u126 (R u110 Z2369 110) 126),Z3823,(R Z1389 u123 123)⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z1656,(R u101 (R u85 Z2736 85) 101),(R Z4040 u43 43)⟩,⟨(R u4 Z992 4),(R u101 Z1891 101),(R u57 Z2923 57),Z4143⟩,⟨Z1193,Z2056,Z3319,Z1193⟩,⟨(R u85 Z1487 85),Z2411,Z3910,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨Z35,Z1537,(R u57 Z2490 57),Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),Z1752,Z2811,Z4068⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1958,(R u60 (R u57 Z3000 57) 60),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1226,(R u110 Z2161 110),Z3524,Z1226⟩⟩,⟨⟨(R u4 Z160 4),(R u15 Z1573 15),Z2594,Z4001⟩,⟨Z920,Z1797,Z2851,Z4102⟩,⟨(R u21 Z1085 21),Z2009,(R u126 (R Z3206 u122 122) 126),(R u21 Z1085 21)⟩,⟨(R (R (R Z1309 u10 10) u28 28) u154 154),(R u110 (R u101 Z2310 101) 110),Z3663,(R (R (R Z1309 u10 10) u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z441 65),Z1634,Z2677,(R Z4024 u43 43)⟩,⟨Z967,Z1846,Z2907,(R Z4124 u43 43)⟩,⟨(R u85 Z1157 85),Z2044,(R Z3263 u123 123),(R u85 Z1157 85)⟩,⟨(R (R Z1393 u75 75) u123 123),(R u126 (R u110 Z2374 110) 126),Z3868,(R (R Z1393 u75 75) u123 123)⟩⟩,⟨⟨(R (R (R (R Z694 u10 10) u16 16) u46 46) u142 142),(R u101 (R u65 Z1698 65) 101),Z2753,Z4045⟩,⟨Z1016,(R u101 Z1896 101),(R u57 Z2927 57),Z4150⟩,⟨Z1199,(R u121 Z2093 121),Z3327,Z1199⟩,⟨Z1496,Z2420,Z3943,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1511,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176),Z3949⟩,⟨(R u15 (R u11 Z737 11) 15),Z1724,(R u126 Z2790 126),(R Z4053 u27 27)⟩,⟨Z1026,(R u37 Z1906 37),(R u121 Z2941 121),Z1026⟩,⟨Z1205,(R u121 Z2109 121),Z3447,Z1205⟩⟩,⟨⟨(R u65 Z67 65),(R u126 Z1542 126),(R (R Z2562 u52 52) u178 178),Z3988⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,Z2824,Z4074⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u57 Z3118 57),(R u85 Z1066 85)⟩,⟨Z1231,(R (R Z2221 u75 75) u123 123),Z3613,Z1231⟩⟩,⟨⟨Z262,Z1588,Z2626,Z4008⟩,⟨Z925,Z1808,Z2859,Z4107⟩,⟨(R u85 Z1108 85),Z2020,(R (R Z3234 u64 64) u191 191),(R u85 Z1108 85)⟩,⟨Z1328,(R u101 Z2322 101),Z3690,Z1328⟩⟩,⟨⟨Z502,Z1641,Z2686,Z4030⟩,⟨Z980,(R Z1867 u68 68),(R u57 Z2915 57),(R Z4132 u43 43)⟩,⟨(R u85 Z1171 85),Z2049,Z3299,(R u85 Z1171 85)⟩,⟨(R (R Z1445 u76 76) u124 124),(R u15 Z2386 15),Z3901,(R (R Z1445 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1524 u62 62),(R u110 Z2465 110),Z3953⟩,⟨Z819,Z1729,(R u126 Z2794 126),(R Z4057 u27 27)⟩,⟨Z1037,(R u37 Z1912 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z1037⟩,⟨Z1217,(R (R (R (R Z2140 u10 10) u44 44) u46 46) u170 170),Z3501,Z1217⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z2583,Z3994⟩,⟨Z897,Z1762,Z2838,Z4082⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z3143 121),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z1265 121),Z2254,Z3639,(R u121 Z1265 121)⟩⟩,⟨⟨Z336,(R Z1603 u79 79),(R Z2641 u123 123),Z4016⟩,⟨Z932,Z1813,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4114 u43 43)⟩,⟨Z1129,Z2025,Z3251,Z1129⟩,⟨(R Z1339 u122 122),(R u126 (R u110 Z2365 110) 126),Z3816,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z508 u76 76),Z1653,(R Z2695 u124 124),Z4037⟩,⟨Z988,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2919 57),Z4137⟩,⟨Z1190,Z2053,(R u126 Z3306 126),Z1190⟩,⟨(R u21 Z1452 21),(R u15 Z2398 15),Z3907,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1530 126),(R u110 Z2474 110),Z3960⟩,⟨Z830,Z1749,Z2798,(R Z4064 u27 27)⟩,⟨(R Z1041 u68 68),(R u110 (R u101 Z1936 101) 110),(R u57 Z2954 57),(R Z1041 u68 68)⟩,⟨Z1222,(R u110 Z2154 110),Z3519,Z1222⟩⟩,⟨⟨(R u12 (R u4 Z156 4) 12),Z1562,(R Z2591 u122 122),(R Z3998 u43 43)⟩,⟨Z903,(R (R (R Z1787 u3 3) u33 33) u43 43),Z2842,Z4090⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),(R u126 (R u110 Z3198 110) 126),(R u21 Z1080 21)⟩,⟨(R u121 Z1277 121),(R u37 Z2287 37),Z3649,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z404 u68 68),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2646 u123 123),Z4021⟩,⟨Z943,(R u4 Z1825 4),Z2889,Z4119⟩,⟨(R u21 Z1142 21),Z2034,(R Z3259 u123 123),(R u21 Z1142 21)⟩,⟨(R (R Z1390 u75 75) u123 123),(R u126 (R u110 Z2371 110) 126),Z3825,(R (R Z1390 u75 75) u123 123)⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z1657,(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨(R u4 Z995 4),(R u101 Z1892 101),(R u57 Z2924 57),Z4144⟩,⟨Z1195,Z2057,Z3321,Z1195⟩,⟨(R u85 Z1488 85),Z2413,Z3913,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1538,(R u121 Z2516 121),Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),Z1753,Z2812,(R Z4069 u43 43)⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u60 (R u57 Z3001 57) 60),(R u85 Z1060 85)⟩,⟨Z1227,(R Z2167 u122 122),Z3525,Z1227⟩⟩,⟨⟨(R u12 (R u4 Z161 4) 12),Z1580,(R (R Z2615 u52 52) u179 179),Z4002⟩,⟨Z921,Z1798,Z2853,Z4103⟩,⟨(R u85 Z1103 85),Z2011,Z3211,(R u85 Z1103 85)⟩,⟨(R (R Z1310 u28 28) u154 154),(R u110 (R u101 Z2311 101) 110),Z3665,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z450 65),Z1635,Z2679,Z4025⟩,⟨Z969,Z1852,Z2908,(R Z4125 u43 43)⟩,⟨(R u85 Z1159 85),Z2045,(R u126 Z3292 126),(R u85 Z1159 85)⟩,⟨Z1421,(R u126 (R u110 Z2375 110) 126),Z3896,Z1421⟩⟩,⟨⟨(R (R (R (R Z697 u10 10) u16 16) u46 46) u142 142),(R u101 (R u65 Z1703 65) 101),Z2765,Z4046⟩,⟨Z1017,(R u101 Z1898 101),(R u57 Z2928 57),Z4153⟩,⟨Z1200,(R u121 Z2096 121),Z3328,Z1200⟩,⟨Z1500,Z2425,Z3944,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3950⟩,⟨(R u15 (R u11 Z743 11) 15),Z1726,Z2791,(R Z4054 u27 27)⟩,⟨Z1028,(R u37 Z1908 37),(R u121 Z2942 121),Z1028⟩,⟨Z1213,Z2112,Z3491,Z1213⟩⟩,⟨⟨(R u65 Z68 65),(R u126 Z1544 126),(R (R Z2563 u52 52) u178 178),Z3990⟩,⟨Z883,Z1759,(R Z2829 u53 53),Z4075⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R u126 (R u121 Z3132 121) 126),(R u85 Z1068 85)⟩,⟨Z1232,(R (R Z2222 u75 75) u123 123),Z3632,Z1232⟩⟩,⟨⟨Z287,Z1592,Z2627,Z4009⟩,⟨Z927,Z1809,Z2863,Z4109⟩,⟨(R u85 Z1109 85),Z2021,(R (R Z3235 u64 64) u191 191),(R u85 Z1109 85)⟩,⟨(R Z1336 u122 122),(R u110 Z2356 110),Z3691,(R Z1336 u122 122)⟩⟩,⟨⟨Z505,Z1642,Z2689,Z4033⟩,⟨Z982,(R Z1868 u68 68),(R u57 Z2916 57),Z4133⟩,⟨Z1182,Z2050,Z3300,Z1182⟩,⟨(R (R Z1446 u76 76) u124 124),Z2390,(R Z3902 u27 27),(R (R Z1446 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1525 u62 62),Z2468,Z3954⟩,⟨Z823,Z1732,Z2795,(R Z4058 u27 27)⟩,⟨(R Z1038 u68 68),(R u101 Z1932 101),(R u60 (R u57 Z2948 57) 60),(R Z1038 u68 68)⟩,⟨Z1219,(R (R (R Z2141 u10 10) u44 44) u170 170),Z3505,Z1219⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1556 15),Z2586,Z3995⟩,⟨Z898,Z1763,Z2839,(R Z4084 u43 43)⟩,⟨Z1076,(R u101 Z1987 101),(R u121 Z3144 121),Z1076⟩,⟨(R u121 Z1268 121),Z2260,Z3641,(R u121 Z1268 121)⟩⟩,⟨⟨(R u4 Z372 4),Z1606,(R Z2642 u123 123),Z4017⟩,⟨Z933,Z1814,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4115⟩,⟨(R u21 Z1130 21),Z2028,Z3252,(R u21 Z1130 21)⟩,⟨(R Z1340 u122 122),(R u110 Z2366 110),Z3817,(R Z1340 u122 122)⟩⟩,⟨⟨(R Z511 u76 76),Z1654,(R Z2697 u124 124),Z4038⟩,⟨Z989,(R u101 Z1889 101),(R u57 Z2921 57),Z4140⟩,⟨Z1191,Z2054,Z3317,Z1191⟩,⟨(R u21 Z1456 21),(R u15 Z2402 15),(R Z3908 u43 43),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1533 126),Z2486,Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,Z2802,Z4066⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u57 Z2955 57),(R u21 Z1044 21)⟩,⟨Z1223,(R u110 Z2156 110),Z3521,Z1223⟩⟩,⟨⟨(R u12 (R u4 Z158 4) 12),(R u15 Z1563 15),(R Z2592 u122 122),Z3999⟩,⟨Z904,(R (R (R Z1791 u3 3) u33 33) u43 43),Z2849,Z4094⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),(R u126 (R u110 Z3200 110) 126),(R u21 Z1081 21)⟩,⟨(R u121 Z1280 121),(R u37 Z2291 37),Z3651,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z405 u68 68),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2674,Z4022⟩,⟨(R (R Z957 u3 3) u27 27),(R u4 Z1831 4),Z2903,Z4120⟩,⟨(R u21 Z1144 21),Z2042,(R Z3260 u123 123),(R u21 Z1144 21)⟩,⟨(R (R Z1391 u75 75) u123 123),(R u126 (R u110 Z2372 110) 126),Z3854,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨Z671,Z1658,(R u101 (R u85 Z2745 85) 101),Z4042⟩,⟨(R u4 Z1001 4),(R u101 Z1894 101),(R u57 Z2925 57),Z4147⟩,⟨Z1197,Z2064,Z3322,Z1197⟩,⟨(R u85 Z1490 85),Z2414,Z3917,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u126 Z1539 126),Z2537,(R Z3985 u27 27)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,Z2814,Z4070⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u57 Z3010 57),(R u85 Z1062 85)⟩,⟨Z1228,(R Z2217 u123 123),Z3545,Z1228⟩⟩,⟨⟨(R u4 (R Z164 u3 3) 4),Z1583,(R (R Z2616 u52 52) u179 179),Z4003⟩,⟨Z922,Z1799,Z2855,(R Z4104 u43 43)⟩,⟨(R u85 Z1104 85),Z2016,Z3231,(R u85 Z1104 85)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u154 154),(R u101 Z2313 101),Z3668,(R (R (R Z1311 u10 10) u28 28) u154 154)⟩⟩,⟨⟨(R Z455 u75 75),Z1637,Z2680,Z4026⟩,⟨Z970,Z1858,Z2909,(R Z4126 u43 43)⟩,⟨(R u85 Z1166 85),Z2046,(R u126 Z3293 126),(R u85 Z1166 85)⟩,⟨Z1422,(R u110 Z2377 110),Z3898,Z1422⟩⟩,⟨⟨(R u110 Z701 110),(R u101 (R u65 Z1704 65) 101),Z2766,Z4049⟩,⟨Z1019,(R u101 Z1901 101),(R (R u57 Z2929 57) u185 185),Z4155⟩,⟨Z1201,(R u121 Z2100 121),Z3351,Z1201⟩,⟨Z1501,(R Z2432 u79 79),(R Z3945 u27 27),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1514,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3951 u43 43)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1727,Z2792,(R (R Z4055 u27 27) u43 43)⟩,⟨Z1033,(R u37 Z1909 37),(R u121 Z2943 121),Z1033⟩,⟨Z1215,Z2117,Z3495,Z1215⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z1545 126),(R (R Z2565 u52 52) u178 178),Z3992⟩,⟨Z894,Z1760,(R Z2830 u53 53),Z4078⟩,⟨(R u85 Z1069 85),(R u37 Z1972 37),(R u126 (R u121 Z3137 121) 126),(R u85 Z1069 85)⟩,⟨Z1235,Z2250,Z3633,Z1235⟩⟩,⟨⟨Z292,Z1597,Z2630,Z4010⟩,⟨Z929,Z1810,Z2869,Z4110⟩,⟨(R u85 Z1111 85),Z2022,(R (R Z3236 u64 64) u191 191),(R u85 Z1111 85)⟩,⟨(R Z1337 u122 122),(R u126 (R u110 Z2358 110) 126),Z3756,(R Z1337 u122 122)⟩⟩,⟨⟨(R Z506 u76 76),Z1643,Z2692,(R Z4034 u27 27)⟩,⟨Z983,(R Z1869 u68 68),(R u57 Z2917 57),Z4134⟩,⟨Z1187,Z2051,(R u126 Z3304 126),Z1187⟩,⟨Z1447,(R u15 Z2391 15),Z3905,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1527,(R u110 Z2472 110),Z3956⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1734 u33 33),(R u126 Z2796 126),(R Z4060 u27 27)⟩,⟨(R Z1039 u68 68),(R u110 (R u101 Z1933 101) 110),(R u60 (R u57 Z2949 57) 60),(R Z1039 u68 68)⟩,⟨Z1220,(R (R (R (R Z2143 u10 10) u44 44) u46 46) u170 170),Z3506,Z1220⟩⟩,⟨⟨(R u12 (R u4 Z152 4) 12),Z1557,(R Z2588 u122 122),Z3996⟩,⟨Z899,Z1765,Z2840,Z4086⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),(R u126 (R u110 Z3192 110) 126),(R u21 Z1077 21)⟩,⟨(R u121 Z1271 121),(R (R Z2273 u76 76) u124 124),Z3644,(R u121 Z1271 121)⟩⟩,⟨⟨Z394,Z1608,(R Z2644 u123 123),(R Z4018 u27 27)⟩,⟨Z934,Z1818,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4116⟩,⟨(R u21 Z1131 21),Z2031,Z3257,(R u21 Z1131 21)⟩,⟨Z1372,(R u126 (R u110 Z2367 110) 126),Z3821,Z1372⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z1655,(R Z2698 u124 124),Z4039⟩,⟨Z990,(R u101 Z1890 101),(R u57 Z2922 57),Z4141⟩,⟨Z1192,Z2055,Z3318,Z1192⟩,⟨(R u85 Z1475 85),Z2409,Z3909,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z1536 126),Z2488,Z3982⟩,⟨(R u21 (R u1 Z842 1) 21),Z1751,Z2806,Z4067⟩,⟨(R u21 Z1045 21),(R u110 (R u101 Z1939 101) 110),(R u57 Z2956 57),(R u21 Z1045 21)⟩,⟨Z1225,Z2158,Z3522,Z1225⟩⟩,⟨⟨(R u12 (R u4 Z159 4) 12),(R u15 Z1569 15),(R Z2593 u122 122),Z4000⟩,⟨Z906,Z1796,Z2850,Z4096⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R u126 (R u110 Z3204 110) 126),(R u21 Z1083 21)⟩,⟨Z1288,(R u110 (R u101 Z2304 101) 110),Z3661,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2676,Z4023⟩,⟨(R (R Z962 u3 3) u27 27),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2906,Z4123⟩,⟨(R u85 Z1156 85),Z2043,(R Z3262 u123 123),(R u85 Z1156 85)⟩,⟨(R (R Z1392 u75 75) u123 123),(R u110 Z2373 110),Z3866,(R (R Z1392 u75 75) u123 123)⟩⟩,⟨⟨(R (R (R (R Z693 u10 10) u16 16) u46 46) u142 142),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u57 Z2926 57),Z4149⟩,⟨Z1198,(R u57 Z2070 57),Z3325,Z1198⟩,⟨(R u85 Z1493 85),Z2416,Z3942,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z1540,Z2541,(R Z3986 u27 27)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1755,Z2815,Z4071⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),Z3105,(R u85 Z1064 85)⟩,⟨Z1229,(R (R Z2219 u75 75) u123 123),Z3546,Z1229⟩⟩,⟨⟨Z247,Z1584,(R (R Z2618 u52 52) u179 179),Z4004⟩,⟨Z923,Z1800,Z2856,Z4105⟩,⟨(R u85 Z1106 85),Z2017,(R (R Z3232 u64 64) u191 191),(R u85 Z1106 85)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u154 154),(R u101 Z2316 101),Z3670,(R (R (R Z1312 u10 10) u28 28) u154 154)⟩⟩,⟨⟨Z491,Z1638,Z2683,Z4027⟩,⟨Z971,Z1865,Z2910,(R Z4128 u43 43)⟩,⟨(R u85 Z1168 85),Z2047,(R u126 Z3294 126),(R u85 Z1168 85)⟩,⟨Z1425,Z2382,Z3899,Z1425⟩⟩,⟨⟨(R u110 Z710 110),Z1712,(R (R Z2777 u53 53) u62 62),(R Z4050 u27 27)⟩,⟨Z1020,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4161⟩,⟨Z1202,(R u121 Z2102 121),Z3352,Z1202⟩,⟨Z1503,Z2435,Z3946,Z1503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
