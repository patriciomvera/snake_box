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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702215196) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 127007083520135) (lf 128108608659657)) (node (node (lf 900812293645844612) (lf 116560447045686) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751733905) (lf 5302181903) (lf 62129789829200)) (node (lf 47832446984199) (lf 12819341499) (lf 52232641372183) (lf 2105581)) (node (lf 1368103) (lf 4362584112) (lf 6376087639) (lf 3309875))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 114912455614661) (lf 1925347)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 53331750395977) (lf 958547)) (node (lf 10805813403) (lf 106115557187741) (lf 999917328870719638) (lf 1153061709118423230)) (node (lf 100617059360903) (lf 9445602264933595545760) (lf 794718) (lf 3293515))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 647245) (lf 130307497500845)) (node (node (lf 12013723795) (lf 15772221512) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 132505178595473) (lf 1859795)) (node (lf 303139) (lf 1564735) (lf 14967070931) (lf 3195139)) (node (lf 97318121824421) (lf 11953868503918762827780) (lf 59930162520101) (lf 3244399))) (node (node (node (lf 2751537157) (lf 139649252048936) (lf 2751537157) (lf 2751537157)) (lf 62125695639569) (lf 5167947789) (lf 140203907735759)) (node (node (lf 5704687621) (lf 125359358771296) (lf 5704687621) (lf 5704687621)) (lf 855785096552431766) (lf 6107619411) (lf 7986798679)) (node (lf 88255274378863047984037892) (lf 8523341871) (lf 1745101) (lf 3227941)) (node (lf 8560081976655523119240) (lf 1630279) (lf 61029808365639) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 3288702989) (lf 127008023044231) (lf 128108608430249)) (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 7084346957107568115856) (lf 16040730831) (lf 132507192107241)) (node (lf 117657878806662) (lf 12550824091) (lf 531472590289027094) (lf 2089087)) (node (lf 56628540153895) (lf 106115691389105) (lf 8523604047) (lf 3178821))) (node (node (node (lf 11074084997) (lf 14227767331) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 119311039013063) (lf 62129722662957)) (node (node (lf 360314359609655304) (lf 14362894422) (lf 360314359609655304) (lf 360314359609655304)) (lf 12550824083) (lf 62128917192777) (lf 974931)) (node (lf 6375858199) (lf 12685107357) (lf 123709622493385) (lf 17249067233)) (node (lf 8486322024707362447522) (lf 1614019) (lf 15101321377) (lf 3244369))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 1794253) (lf 62129856897103)) (node (node (lf 237587) (lf 123159530176596) (lf 237587) (lf 237587)) (lf 531454995955236886) (lf 132506252353741) (lf 958565)) (node (lf 1351843) (lf 35738356211759) (lf 15101288661) (lf 3293443)) (node (lf 101716705222823) (lf 125907840344261) (lf 522473088689405988) (lf 3187075))) (node (node (node (lf 4899086345) (lf 109963242962996) (lf 4899086345) (lf 4899086345)) (lf 91882494649641645491191824) (lf 1679557) (lf 140203773452463)) (node (node (lf 3691175955) (lf 139653010145376) (lf 3691175955) (lf 3691175955)) (lf 106115288719529) (lf 14698586323) (lf 8523833435)) (node (lf 125905692598437) (lf 140200686117047) (lf 1008926177527169180) (lf 3211559)) (node (lf 385069) (lf 47833655336967) (lf 531485236082262054) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 44535120453701) (lf 132506789159081)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 13893165199) (lf 9445818464107210014928)) (node (lf 10404369013426366930962) (lf 35738222026805) (lf 119311441649815) (lf 572024230804963390)) (node (lf 88858040197222780681601030) (lf 106115557171377) (lf 140202833862871) (lf 3342661))) (node (node (node (lf 13221798021) (lf 15033172003) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 128106595147913) (lf 16175177957)) (node (node (lf 7674638247921714299016) (lf 1925315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 522450545680990244) (lf 101553310987325458780586000) (lf 1007667)) (node (lf 51681207435278) (lf 106115557073053) (lf 123159866671304) (lf 141304358772929)) (node (lf 26940786663461) (lf 1613893) (lf 15101206689) (lf 3318163))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 1925327) (lf 69826438291535)) (node (node (lf 5704687635) (lf 131955623329876) (lf 5704687635) (lf 5704687635)) (lf 105015777091735) (lf 123709085524113) (lf 7852564533)) (node (lf 1351717) (lf 69823350956079) (lf 14698586269) (lf 3211529)) (node (lf 101716705222821) (lf 125907571875973) (lf 128108474179749) (lf 9663963152))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 15906480269) (lf 8855513644349823500462)) (node (node (lf 712727) (lf 139653278580836) (lf 712727) (lf 712727)) (lf 105565532881064) (lf 14698569875) (lf 2089211)) (node (lf 99517413499013) (lf 864796144299327662) (lf 6510338139) (lf 3195179)) (node (lf 1433773) (lf 12027664488512367419398) (lf 128108608413863) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 43985364631620) (lf 1080992019110232232)) (node (node (lf 113811198713999) (lf 123158187999296) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 1712209) (lf 9445818464106941382832)) (node (lf 1286173) (lf 35738221912093) (lf 999917878962176198) (lf 140204578824415)) (node (lf 127005338443943) (lf 141300197695649) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 8560226109437932765320) (lf 16175177901)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 101167217918116) (lf 132505178595529) (lf 4501537042519412064306)) (node (lf 105563922071696) (lf 12685058221) (lf 6376087579) (lf 141303419248833)) (node (lf 26391030841380) (lf 46734143692805) (lf 1594330349893869602) (lf 3309933))) (node (node (node (lf 1140924423) (lf 125355600674856) (lf 1140924423) (lf 1140924423)) (lf 35737416605713) (lf 1679437) (lf 13503584176538181550126)) (node (node (lf 434181) (lf 126458199326806) (lf 434181) (lf 434181)) (lf 105015642742935) (lf 1728595) (lf 974903)) (node (lf 55528088969221) (lf 8523341883) (lf 15101239453) (lf 3277077)) (node (lf 101716705222793) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 100065222246416))) (node (node (node (lf 110510650499205) (lf 139650057355316) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833321) (lf 7449747535) (lf 62129856946257)) (node (node (lf 3691175955) (lf 16108052592) (lf 3691175955) (lf 3691175955)) (lf 4094124059) (lf 63777379336260) (lf 17114816699)) (node (lf 6641602578041397330052) (lf 35738289143856) (lf 69825498701903) (lf 3326251)) (node (lf 1433763) (lf 127007486189767) (lf 1044962122311188646) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 1417261) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607913) (lf 7449862223) (lf 62129789829168)) (node (lf 118209782145171) (lf 16845873339) (lf 531476438915366982) (lf 2105533)) (node (lf 30239724216359) (lf 4362567728) (lf 8523604059) (lf 3178813))) (node (node (node (lf 303109) (lf 1597603) (lf 303109) (lf 303109)) (lf 15906349229) (lf 119310502125765) (lf 2056427)) (node (node (lf 44533509398537) (lf 139650862661696) (lf 44533509398537) (lf 44533509398537)) (lf 12148170899) (lf 62127843418185) (lf 958515)) (node (lf 10805813389) (lf 12953559227) (lf 123709622509781) (lf 1153061708313116862)) (node (lf 127005875364007) (lf 9445602264933595480224) (lf 6510329936) (lf 3342667))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 181425459019852) (lf 8855504637150434525356)) (node (node (lf 14161207443) (lf 131954818023496) (lf 14161207443) (lf 14161207443)) (lf 279253416822489110) (lf 123709085556937) (lf 1859763)) (node (lf 319523) (lf 35738356244535) (lf 16846151899) (lf 3227907)) (node (lf 101716168335525) (lf 11953940561512800755716) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 4899020805) (lf 100067638165556) (lf 4899020805) (lf 4899020805)) (lf 62126769446929) (lf 14027432133) (lf 140203907735727)) (node (node (lf 10182981059645553131524) (lf 126458870415456) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 855784546461073558) (lf 5839151123) (lf 7986798647)) (node (lf 88255274414894044026257412) (lf 106115691405495) (lf 14295867549) (lf 3260709)) (node (lf 8560118005452542083208) (lf 47834058006599) (lf 56631493189671) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 7896134315035445444742) (lf 132506789388489)) (node (node (lf 95118293082253) (lf 15772074038) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320616) (lf 14027448463) (lf 132507192107185)) (node (lf 188425) (lf 16845856923) (lf 531476438915268630) (lf 69826438225983)) (node (lf 56627600613383) (lf 106115691389089) (lf 123710025195735) (lf 3195205))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 128107132035271) (lf 62129722466349)) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (lf 6863008549520194945170) (lf 53331750363153) (lf 974899)) (node (lf 34086605471758) (lf 106115557138605) (lf 123159866687700) (lf 17249067201)) (node (lf 8486285992611741450374) (lf 1630403) (lf 15101272273) (lf 3293521))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 1925325) (lf 62129856897071)) (node (node (lf 434195) (lf 125358553464916) (lf 434195) (lf 434195)) (lf 531458844581478422) (lf 123709085556881) (lf 958549)) (node (lf 1368227) (lf 4362592311) (lf 1843419) (lf 3326211)) (node (lf 97318121824393) (lf 112713432342661) (lf 522476937181429796) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 116560312827956) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 15906480325) (lf 131407143362735)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 106115288703145) (lf 14295916691) (lf 8523833403)) (node (lf 99517145063557) (lf 140200686117039) (lf 1826911) (lf 3227943)) (node (lf 368675) (lf 56629748359175) (lf 531481387455791142) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 3984766962290204639244) (lf 40136939708425) (lf 1080992019110461640)) (node (node (lf 1140973575) (lf 109964048269376) (lf 1140973575) (lf 1140973575)) (lf 3691421747) (lf 16040845519) (lf 9445818464107210014896)) (node (lf 119857237680274) (lf 35738222026781) (lf 122609976631447) (lf 572024230268092478)) (node (lf 88859811084653856798556166) (lf 141300197728433) (lf 140202833862863) (lf 3211591))) (node (node (node (lf 882795696314450053) (lf 15033720928) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449468967) (lf 128107668906181) (lf 132507057823949)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916265447589) (lf 101553901283135817486237712) (lf 811091)) (node (lf 106113677893777) (lf 12953559213) (lf 1794139) (lf 17248952545)) (node (lf 22542605918217) (lf 46734412161093) (lf 9445746397715736690848) (lf 3162467))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 1794243) (lf 69826438291503)) (node (node (lf 237573) (lf 139652204838996) (lf 237573) (lf 237573)) (lf 101717107859607) (lf 132505178546321) (lf 1040503)) (node (lf 29140078370853) (lf 8523358271) (lf 1794205) (lf 3244301)) (node (lf 128104984289445) (lf 125908377247941) (lf 130307497435301) (lf 10939924496))) (node (node (node (lf 110510650499207) (lf 126455917625396) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 3691175943) (lf 15772467302) (lf 3691175943) (lf 3691175943)) (lf 1531963) (lf 8043744303020015894674) (lf 2056411)) (node (lf 125906229502117) (lf 1144019871287689390) (lf 53332690001999) (lf 3244331)) (node (lf 1417379) (lf 12027736546106405347334) (lf 131407143297191) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 40136872591368) (lf 1080992018976014504)) (node (node (lf 95667176464518) (lf 125357211287616) (lf 95667176464518) (lf 95667176464518)) (lf 3691405331) (lf 53331750412361) (lf 9445818463007429755056)) (node (lf 4093878285) (lf 11658630518499585720348) (lf 999917878962176150) (lf 140203773386943)) (node (lf 100616656707719) (lf 141300197630113) (lf 1144037465621479630) (lf 3162443))) (node (node (node (lf 2617319431) (lf 15436374118) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 8560262138234951729288) (lf 132507057627309)) (node (node (lf 188435) (lf 123158724870216) (lf 188435) (lf 188435)) (lf 103366241173668) (lf 114912858284177) (lf 2056419)) (node (lf 123156108116112) (lf 12685058205) (lf 1827035) (lf 1157564758318907584)) (node (lf 22542538801160) (lf 55530236715013) (lf 15504023779) (lf 3342701))) (node (node (node (lf 2751537159) (lf 126455112319016) (lf 2751537159) (lf 2751537159)) (lf 62126769446957) (lf 5436448837) (lf 140203907735783)) (node (node (lf 696325) (lf 15772336214) (lf 696325) (lf 696325)) (lf 855785096552530086) (lf 5839167571) (lf 8523800679)) (node (lf 55528894341157) (lf 4228309039) (lf 1843405) (lf 3293467)) (node (lf 128105521225897) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 105562780467216))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 5436465167) (lf 62129856946225)) (node (node (lf 47832446984211) (lf 17047576702) (lf 47832446984211) (lf 47832446984211)) (lf 8254890043) (lf 14564368581) (lf 16846119099)) (node (lf 8412490009117514285188) (lf 35738289143856) (lf 6510338127) (lf 3178801)) (node (lf 1532079) (lf 113812943986823) (lf 1071984270166769830) (lf 105563585773596))))) (node (node (node (node (node (lf 155655) (lf 123155772080156) (lf 155655) (lf 155655)) (lf 3288703013) (lf 118211393151111) (lf 132506789404873)) (node (node (lf 9887797121271134789636) (lf 123157516910646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030800529) (lf 14027448519) (lf 62129789599792)) (node (lf 118209782145159) (lf 12819325083) (lf 423386199232135190) (lf 1941693)) (node (lf 56628003282983) (lf 106115691421873) (lf 6376054863) (lf 3277117))) (node (node (node (lf 565253) (lf 13422362659) (lf 565253) (lf 565253)) (lf 15906218125) (lf 128106595147973) (lf 1941613)) (node (node (lf 216182128902242312) (lf 13423370312) (lf 216182128902242312) (lf 216182128902242312)) (lf 12550856883) (lf 62128917192781) (lf 1007735)) (node (lf 846764701413228684) (lf 103916399665309) (lf 119311441764553) (lf 1148555359906676926)) (node (lf 127005875298439) (lf 9445602264933327044768) (lf 794704) (lf 3178833))) (node (node (node (lf 9597689991) (lf 17046683683) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 1695949) (lf 1957999)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 531458844581576742) (lf 132505178579145) (lf 1728691)) (node (lf 417827) (lf 4362592315) (lf 14698569883) (lf 3252619)) (node (lf 92919941079177) (lf 11953940565911115702276) (lf 522476937181675588) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 105565196386356) (lf 40134925950981) (lf 40134925950981)) (lf 91882494649641645491191848) (lf 1712333) (lf 132507191861423)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 12470404365078758055954) (lf 7986667575)) (node (lf 99517413531813) (lf 140200686117051) (lf 1745053) (lf 3309861)) (node (lf 8560118009301034123400) (lf 56630151028807) (lf 61029808136231) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 8486430125394151096454) (lf 132506789388457)) (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 14966972615) (lf 132507057856689)) (node (lf 180232) (lf 9224227824150620029082) (lf 119311441748119) (lf 572024230805094494)) (node (lf 56628540203047) (lf 141300197744825) (lf 140202833862875) (lf 3227973))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 114912455614601) (lf 1639371844329504812)) (node (node (lf 6493974569610265067656) (lf 15302418532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 62127843385361) (lf 1007715)) (node (lf 51681207468054) (lf 106115557138589) (lf 119311374647496) (lf 141304358904033)) (node (lf 8486322024707295297670) (lf 1728707) (lf 17248821465) (lf 3342673))) (node (node (node (lf 10134610055) (lf 105564391079976) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 1695939) (lf 69826572574799)) (node (node (lf 696339) (lf 126458065109076) (lf 696339) (lf 696339)) (lf 101717107957911) (lf 132505178579089) (lf 958517)) (node (lf 1466531) (lf 69823350956087) (lf 15101288605) (lf 3350935)) (node (lf 128104984289447) (lf 125908377215173) (lf 130307766132933) (lf 3342715))) (node (node (node (lf 4899282953) (lf 117659824472116) (lf 4899282953) (lf 4899282953)) (lf 132503030849705) (lf 13758931085) (lf 140203773255855)) (node (node (lf 188423) (lf 15772450916) (lf 188423) (lf 188423)) (lf 105565532897460) (lf 14698602707) (lf 8255135803)) (node (lf 125906229469349) (lf 140200551866551) (lf 53332690034775) (lf 3309863)) (node (lf 385059) (lf 56630687948871) (lf 531485236082032678) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 44535120453641) (lf 1080992019110461608)) (node (node (lf 9961593105863934074886) (lf 116561118134336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3959857203) (lf 16040714383) (lf 8892402629997261095088)) (node (lf 119859250954395) (lf 35738221977645) (lf 118211661586583) (lf 572022031244836926)) (node (lf 88859811120685952352403462) (lf 106115288670369) (lf 140202699612375) (lf 3227975))) (node (node (node (lf 1105927) (lf 15301640227) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 8560262142083443769540) (lf 132507057823917)) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571364) (lf 101553901350691461298487312) (lf 811059)) (node (lf 123708011454621) (lf 12953559197) (lf 6376087635) (lf 17248952513)) (node (lf 26940786663433) (lf 55530505183301) (lf 1859683) (lf 3178861))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 35737416605737) (lf 1925339) (lf 13503521126143398363182)) (node (node (lf 434205) (lf 123159664394326) (lf 434205) (lf 434205)) (lf 105015642841239) (lf 132506252353681) (lf 974951)) (node (lf 55528357437477) (lf 4228341815) (lf 15101239501) (lf 3293453)) (node (lf 101716168319113) (lf 125907840311429) (lf 1062977070778040516) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 15772057652) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 5838659591) (lf 131956831289446) (lf 5838659591) (lf 5838659591)) (lf 4228358203) (lf 1744981) (lf 2056379)) (node (lf 125905692565637) (lf 1581121) (lf 69825498701911) (lf 3260715)) (node (lf 1532077) (lf 12027736550504854511622) (lf 1071984270166999238) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 43985364631560) (lf 1941739)) (node (node (lf 113259362508934) (lf 126456722931776) (lf 113259362508934) (lf 113259362508934)) (lf 92484965266054652776169490) (lf 62127843434569) (lf 974965)) (node (lf 32987295203340) (lf 11658617006051033448476) (lf 972895731106496662) (lf 1153061709118554334)) (node (lf 127005875314855) (lf 7121298999747529801888) (lf 1843297) (lf 3195211))) (node (node (node (lf 4764803079) (lf 1925155) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 417811) (lf 125357748158536) (lf 417811) (lf 417811)) (lf 103366442524836) (lf 132506252353743) (lf 2056403)) (node (lf 123158188531868) (lf 12684992669) (lf 2056411) (lf 3162371)) (node (lf 26391030841352) (lf 55531042086981) (lf 8634112179769926238370) (lf 3162479))) (node (node (node (lf 4899020807) (lf 15771959336) (lf 4899020807) (lf 4899020807)) (lf 35737416572945) (lf 7315529805) (lf 132507192058063)) (node (node (lf 696373) (lf 131955757547606) (lf 696373) (lf 696373)) (lf 855785096552530070) (lf 6107603027) (lf 8523800663)) (node (lf 55528894275589) (lf 69823216672815) (lf 15101173917) (lf 3178789)) (node (lf 6789194545579406164104) (lf 8412670170696942895236) (lf 1062977070777794724) (lf 13087408144))) (node (node (node (lf 110512261177481) (lf 13087719478) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607917) (lf 6375989319) (lf 62129856716849)) (node (node (lf 5838659591) (lf 139654083887216) (lf 5838659591) (lf 5838659591)) (lf 4228341811) (lf 118761551708356) (lf 2056429)) (node (lf 8412526037914533249156) (lf 4362584124) (lf 8523620447) (lf 3211569)) (node (lf 1925295) (lf 127008023060679) (lf 1071983720075411622) (lf 13087506460))))) (node (node (node (node (node (lf 1161947396767268868) (lf 125354795368476) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4094042157) (lf 127007486173319) (lf 132506789404841)) (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 14966989007) (lf 62129655382064)) (node (lf 100065692762246) (lf 16845889723) (lf 531476438915366934) (lf 140754267504828)) (node (lf 30239321546759) (lf 141300197744829) (lf 8523604055) (lf 3350935))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 110514274869385) (lf 62129722662989)) (node (node (lf 360314359609671688) (lf 14228676692) (lf 360314359609671688) (lf 360314359609671688)) (lf 12282388627) (lf 62127843418129) (lf 974947)) (node (lf 6375858203) (lf 12685107381) (lf 123709622509769) (lf 17249067249)) (node (lf 6715398561535624495238) (lf 9445602263833815416992) (lf 15101321433) (lf 3211601))) (node (node (node (lf 10134560903) (lf 17046986878) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 1679555) (lf 69826572574823)) (node (node (lf 945853788618670227) (lf 117661971955796) (lf 945853788618670227) (lf 945853788618670227)) (lf 531458844581576726) (lf 114912724066449) (lf 137454121795762)) (node (lf 811043) (lf 69823350956091) (lf 16846119067) (lf 3260675)) (node (lf 128104447402149) (lf 117111747322053) (lf 522476937181675556) (lf 3252619))) (node (node (node (lf 2751602697) (lf 13087703092) (lf 2751602697) (lf 2751602697)) (lf 91882494582086001678942224) (lf 15906513101) (lf 140203773452495)) (node (node (lf 188435) (lf 131956428636256) (lf 188435) (lf 188435)) (lf 101717107974313) (lf 14430150867) (lf 2056315)) (node (lf 95119098552453) (lf 106115691372719) (lf 1679517) (lf 3326245)) (node (lf 8560118009301034107016) (lf 56630687899719) (lf 531485236082262086) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 1646665) (lf 128108474212521)) (node (node (lf 918820095555379332) (lf 139650191573046) (lf 918820095555379332) (lf 918820095555379332)) (lf 8855301943827497320592) (lf 16040714439) (lf 141303419314353)) (node (lf 1269787) (lf 1548349) (lf 122610110881943) (lf 572024230805094462)) (node (lf 56628540137479) (lf 141300197744817) (lf 123710025162959) (lf 3293509))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 128107668906183) (lf 1639370194458083372)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074917) (lf 62128917192721) (lf 1007699)) (node (lf 51681207468046) (lf 12953559221) (lf 123159866687688) (lf 141304358904001)) (node (lf 1384489) (lf 1859779) (lf 15101272225) (lf 3277139))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 1794255) (lf 69826572574767)) (node (node (lf 3557007379) (lf 15772319828) (lf 3557007379) (lf 3557007379)) (lf 105015777091751) (lf 132506252353737) (lf 7852564565)) (node (lf 1859747) (lf 4362592303) (lf 1794261) (lf 3178761)) (node (lf 101716168335497) (lf 117111478853765) (lf 130307766132901) (lf 85771570872336))) (node (node (node (lf 79791760605864921497911300) (lf 123157382692916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783057) (lf 1941709) (lf 9372026984762366017742)) (node (node (lf 450583) (lf 131956697071716) (lf 450583) (lf 450583)) (lf 105565532897448) (lf 14430134419) (lf 1702429936633724986)) (node (lf 125905424130181) (lf 140200551833775) (lf 69825498701915) (lf 3162411)) (node (lf 1342104577880981538) (lf 56630687883271) (lf 131407277777063) (lf 139647641436176)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 44535120437257) (lf 1049465172316979368)) (node (node (lf 113809185431687) (lf 117660629778496) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (lf 119859250946194) (lf 35738221977629) (lf 122609976533143) (lf 141304358887615)) (node (lf 100617059377319) (lf 141300197695665) (lf 140202699579599) (lf 3293511))) (node (node (node (lf 1006706695) (lf 15302156388) (lf 1006706695) (lf 1006706695)) (lf 11879702695) (lf 7969930299079227113608) (lf 16175177933)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366442524850) (lf 123709085573321) (lf 679987)) (node (lf 123708011454609) (lf 103915996946589) (lf 8255168603) (lf 17248821441)) (node (lf 26940786647049) (lf 55531042054213) (lf 6913040483) (lf 3195245))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 1053962173398220994) (lf 13503584177088541343790)) (node (node (lf 696349) (lf 125358687682646) (lf 696349) (lf 696349)) (lf 100617327796375) (lf 8265082710607389065360) (lf 974935)) (node (lf 55528894308389) (lf 69823216705591) (lf 1843413) (lf 3244303)) (node (lf 128105521160357) (lf 125908377182341) (lf 1062977070778040484) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 6376005711) (lf 1974385)) (node (node (lf 5838921751) (lf 139653412798566) (lf 5838921751) (lf 5838921751)) (lf 4094124083) (lf 5704933445) (lf 17114816731)) (node (lf 125906229436549) (lf 35738356260913) (lf 6510338135) (lf 3309867)) (node (lf 1925293) (lf 118211393167559) (lf 1071984270166999206) (lf 98966515908636)))) (node (node (node (node (lf 73733) (lf 12886237248) (lf 73733) (lf 73733)) (lf 15906218149) (lf 43985364615176) (lf 1958123)) (node (node (lf 113261375774854) (lf 15772155968) (lf 113261375774854) (lf 113261375774854)) (lf 12282405043) (lf 62128917192783) (lf 1007733)) (node (lf 88521223397517) (lf 106115557187765) (lf 999917878962077846) (lf 1153061709118554302)) (node (lf 127004935774343) (lf 9445602264933595545776) (lf 6510329936) (lf 3244363))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 123709085573265) (lf 2056371)) (node (lf 1335331) (lf 7084401006900703232156) (lf 1794203) (lf 3187075)) (node (lf 26391030824968) (lf 55531042021381) (lf 1876069) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 131952670539816) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446953) (lf 7315497029) (lf 132507192058031)) (node (node (lf 5704687645) (lf 139652339056726) (lf 5704687645) (lf 5704687645)) (lf 828762948696850582) (lf 5704933395) (lf 8523800631)) (node (lf 88253503491431971867082756) (lf 8523341879) (lf 1843357) (lf 3195173)) (node (lf 8560118009301034123428) (lf 8412670172895966150788) (lf 1892455) (lf 109960827043856))) (node (node (node (lf 900799099506311300) (lf 109963377180726) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030833297) (lf 7449731143) (lf 62129722499121)) (node (lf 5838921751) (lf 8254906427) (lf 1761367) (lf 16846266557)) (node (lf 8412526040113556504708) (lf 35738289143856) (lf 69825364451415) (lf 3309873)) (node (lf 1925307) (lf 118210990497927) (lf 132506789404901) (lf 109961632350236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a47fc34b06f9 0x144c2cc490187ce 0x1506362854105c6 0x141a481c29f05b9) (w 0xdac100490589b6 0x1abc388490786ca 0x182421c49098d52 0x142c35485049217)) (q (w 0x1462285c5770a0b 0x1ad4164490d8b2e 0x184003490f8bd6 0x90c171491180b6) (w 0x245636185f69227 0xaec0b681650c85 0x1c7248bc6c508d6 0x1ac416349198d7a))) (q (q (w 0x141a48ec7111237 0xb1a48fc6ab0d6e 0x248e07f89218526 0x249637280ff0a11) (w 0x249e2c783f70a3d 0x142a494c3cf09f9 0x18c4438450b81e2 0x18c4465492b90ee)) (q (w 0x16dc2f3492d91a2 0x24c635985c8925f 0x2134449860f1135 0x24d631885d49267) (w 0xff449bc19d0bf1 0x2134449889d10f6 0xff42fc4939912e 0x24e4304889c9277)))) (q (q (q (w 0x147249cc84d1126 0x1abc386493d87fa 0x25063788706927f 0x5940b688ed0401) (w 0xd3438849438292 0x251e0b28200928b 0x234a4a4c2750401 0x252e41588cf120e)) (q (w 0xe024a6c283074d 0x1afc383494f8682 0x254e369871092a3 0x110c3bb87b10f41) (w 0x198c100495583de 0x25660cd82de92af 0xe7a4adc2a3056d 0x1d343bc495d8506))) (q (q (w 0x241c1cf477983de 0x17224afc32f02ca 0x18e410049618d6a 0x168a4b1c36d06de) (w 0x85410049658ad6 0x25a61a6838092cf 0x17ea4b5c2a70035 0xcec15b496d833a)) (q (w 0x25c60cb82e092df 0x17224b9c36d0401 0x52c0f149758b6e 0x1ba438849778292) (w 0x25ee36282de92f3 0x1c523bbc77703dd 0x67c0f2497d8c8e 0x123c33a497f8c12))))) (q (q (q (q (w 0x10044b582de9303 0x191c2f3496b833a 0x242428349838b6e 0x25be14f896e9213) (w 0x2616308828303c9 0x1b1a4c3c3cd0bb1 0x5440dc46fb8df6 0x262e1a983809313)) (q (w 0x1d0a4c6c6f10e39 0x1c3b9898f8f8e 0xc9c19c82009323 0x1c4c7879e9327) (w 0x251c15c498f8886 0x265614982b0928f 0x17524cbc7c70f3d 0xc3c1bf49998c7a))) (q (q (w 0x267637a86c69337 0xc3c15b499f8552 0x268e14982c49343 0xcf410049a58dbe) (w 0x55c2e443298652 0x26a62be85a2934f 0x31a3a5c74d0e95 0x1acc2e2474d8546)) (q (w 0xa9436349ab89f2 0x13e41d885d4935b 0x26c60ab81b8935f 0x140a4d9c2a50401) (w 0x26924dac4db0dba 0x1bcc36349a5869a 0x226c1db8892936f 0x26ee25485a49373)))) (q (q (q (w 0x26f634c82190d21 0xe02491c6e51245 0x1be410049bf84be 0x270e078810c9383) (w 0x168a4e2c0e50219 0xedc27c49c7895e 0x272e06b87f69393 0x1a4e6c4990b49)) (q (w 0xe7a4e7c7450e86 0x4324e8c23f046e 0x13b437d49d380ce 0x275e036841a93ab) (w 0x276643483b710e1 0x21fa4edc6250d29 0xe024eec887076e 0x26cc16e49df8496))) (q (q (w 0xad24f0c14b0346 0xc1c36349e3853e 0x279e14f887493cb 0x10724f4c1990401) (w 0x7ba4f5c06d0952 0xec42ec49919322 0xaa436349ed82a2 0x1dcc0f742a98df2)) (q (w 0x1e7e3cf84428ee7 0x251a4f7c31f0401 0x251e31186bf0606 0x1ffa4f8c3b70831) (w 0x35c40649f381ae 0x27de10d82b693eb 0x89a4e5c0dd1395 0x1a43ea49f98116)))))) (q (q (q (q (q (w 0x1d0c48849fb80da 0x18fc2eb47438e8a 0x1b7c07782ca8e8b 0x27f635887109223) (w 0x1cf639f873d000d 0x1b1a39fc35f1221 0x15d44da49118186 0x270631189c0936b)) (q (w 0x1f8a4ffc56b0b41 0x3cc0864a0180ce 0x2816152830c9407 0x281e372834b0595) (w 0xb0a504c6f10e3d 0x432161c2cb0d56 0x1adc16442cb80ae 0xf5c2ec4a0b8a12))) (q (q (w 0x283e0ab81ba941b 0xa9c3634a1180da 0x1b7c4a24a1389d6 0x28561a589a2928b) (w 0x1b1a50bc4e70a35 0xe0a184c30b0612 0xcac4f74a1984ba 0x176423585d693df)) (q (w 0x287627384fc9437 0x161c50fc3530e21 0x288e35a85c69443 0x289634c84670d25) (w 0x6f2513c241013d 0x4c0844a2980da 0x161c2824a2b802e 0x1acc2f34a2d87ce)))) (q (q (q (w 0x9bc4f74a2f8a12 0x1fe2518c3a50742 0x9ec4834a3381ae 0xad251ac3a1074e) (w 0x86438386bf042a 0x28e6323870c946f 0x10dc21d84cf0c29 0x240844a3b8a4e)) (q (w 0x19a41004a3d8016 0x29062c78518947f 0x290e276858b0a31 0x291608184ef0a39) (w 0x291e1b485910e41 0x292603680670fbd 0xc8619083310401 0x17a2198c3b10bb5))) (q (q (w 0x1f2c3c54a4b8b6e 0xb7a526c7a70f17 0x19ca527c05300aa 0x1acc2f54a51891e) (w 0x29562dd85f694a7 0x25ec16e823f0355 0x191c5254a578d8a 0x296e32385e894b3)) (q (w 0xe941d383670641 0x297631287068643 0x297e25e858f0b65 0x1914530c3e10bf9) (w 0x299620b85ca94c7 0xe92533c4ad083d 0x9f41004a69846e 0xe841d3836306ce))))) (q (q (q (q (w 0x29b60d182da94d7 0x16dc537c3e70bd5 0x29ce529850894e3 0xb6a53ac3630401) (w 0x148c50b4a7786d2 0x29e601482bc942f 0x140a523c731148d 0x69a529c3e714a6)) (q (w 0x29ee11f82d900a2 0x25f253ec6310e0d 0xf9c284497d8da6 0x259e11c896694ff) (w 0x2412540c04b0bf1 0x1aec38f4a838dae 0x1b0c15a4a858bfa 0x2a261d8841e950f))) (q (q (w 0x147a3a5c74b000d 0x17fc2fc4a8b8b22 0x29a416d4a8d8b76 0x69416f4a6986ce) (w 0x288636e8a20951f 0x25ca548c30106e5 0x5dc15c497386de 0x2a5612182da9527)) (q (w 0x2a5e378836f0e3e 0xa7c481823f05bd 0x2a464818a911533 0xae254dc4010879) (w 0x164428d49f793ee 0x2a7e3238682953b 0x2a8612f825d0fd9 0x240a551c34105b5)))) (q (q (q (w 0x16dc2f54aa592e6 0x18943738706954f 0xa7c54882b69553 0x29c63708a709523) (w 0x264a555c3691205 0x1c7a556c29f152e 0x9844684aaf9382 0x9843ef4ab18fc2)) (q (w 0xf242ea4ab39186 0xc8c1004ab58c66 0x1afc38f4ab78666 0x2aee2dd85f49573) (w 0x2af63ed82611141 0x270255fc3e10a39 0x2b0639187210cc6 0xf0c22189970f19))) (q (q (w 0xb410e817a932f 0x13e0278a26843b 0x872513c14b14f5 0x52c0d4421d8292) (w 0xaae0a682aa8353 0x19ba33ac61f0ce9 0x187c338466f8c3e 0x10361d5840c8ce3)) (q (w 0x102a2dec3af0b79 0xeb4279440b8756 0xf7e1d483de89e7 0xf6a1ecc3a907b1) (w 0xea41ee43db8752 0x249e293892687bb 0x6b20d3c14b034d 0x52c0d541ad8296))))))) (q (q (q (q (q (q (w 0x19ce30f86728357 0x5ea321c61d0c85 0x5240bc417b8292 0x5f60a4817c82f3) (w 0x26020bfc14902fd 0xb9455549818c3e 0x259e0a4896694f7 0x642528c61f14a1)) (q (w 0x50c0ca41918286 0x64e0a18192832b 0x57a14ec1450539 0x5040b0415f8282) (w 0x58e0a0816282c3 0x24024bfc07512fd 0x1b444d34aab8dc2 0x28b60788a2c934f))) (q (q (w 0x28da503c0ff140d 0x187448b4a378672 0x25ae1d5896a922f 0x257a561c6df0e21) (w 0x1b8453f495f8292 0x1d263a4800694ff 0x1a3a0c741000d 0x1dbc0f740078e8e)) (q (w 0x1dbe3b881ee8e8f 0xa720f7c77503dd 0x1e6c221429d8f02 0x1dd63ce84428ee3) (w 0x110a3c0c7a10885 0x1ebc27244438f46 0x16e63d985b889cb 0x1ef2377c7cd0ddd)))) (q (q (q (w 0x1f243a3479b8f92 0x1dc63e487708e8f 0x1d7a2dcc7c90b71 0x1f2c3db475f8f96) (w 0x1d063e587408f3b 0x1dd23b7c7cb0edd 0x1f1c3b047758f96 0x1dae3e3876a8ec3)) (q (w 0x1e523c6c7c70f19 0x1f0c3b147958f8e 0x1e3e180068ec7 0x1d520f7c7c303dd) (w 0x1ec43ad47558f62 0x1e3e3d8878e8eb7 0x1eaa3cbc7b10f2d 0x1ec43a447a18f62))) (q (q (w 0x1e063d887808e93 0x6a3b3c7870ecd 0x113400d47879162 0xeb61d6801a889b) (w 0x6a1d4c3a90035 0xeac00d47a39042 0xebe1d7801a8757 0x6a223c4470035)) (q (w 0x213c00d445388a6 0x1ebe456801a8f57 0x6a3d8c8a50035 0x224400d47b3914e) (w 0x1ef645a801a8f6f 0x6a3e1c8b30035 0x21f400d47c79152 0x1f2e457801a8f93))))) (q (q (q (q (w 0x6a3e6c8ab0035 0x1f7400d482190ce 0x6e3fe801a8fbb 0x115a00cc01908ad) (w 0x3c22b47fd9046 0x5600a8456801f 0x1e1a22bc83f0ff9 0x53c2de4787907e)) (q (w 0x1e8e09f87a28b7b 0x16e21d7c14f075d 0x204c3d545b9828e 0x1ebe41b87ae8f57) (w 0x1eca3d8c8270f61 0x207c3db47b39056 0x1ef642387bc8f6f 0x1f1a3e1c8430f85))) (q (q (w 0x206c3e447c7905e 0x1f2e41d87ca8f93 0x20823e6c8330f99 0x1f4c3ee47fd902e) (w 0x6e3f9801a8fa7 0x29623eec9e105c1 0xbac4af48218db6 0x213e1a589229047)) (q (w 0x55c433c9610561 0xc5c1c1487d8da2 0xd2c07f82c69123 0x78c10a817e914b) (w 0x229e0cf860912fe 0xdf2454c97305b9 0x184421e48ab86a6 0xc5c45548ad899e)))) (q (q (q (w 0x1b2c36488ca915f 0x82c22f89549163 0x1a4a459c5c70b92 0xdc245ac6070cb6) (w 0x1bc44c68721048a 0x21dc323887292bf 0x23c41db88c492c3 0xd4c1a5888e92ff)) (q (w 0x2966131838093c3 0xa7c562c16b0571 0x2b261a5887e958f 0x2b2e36486cd10e1) (w 0x78c16d836d12cd 0x196c303891503ca 0x181c48a4967833a 0x6742fb4acd8cb6))) (q (q (w 0x6fa568c65b159f 0xac2569c26100ce 0x29d256ac1570da2 0xe9c1d0826f04f6) (w 0x2b661b383a495af 0x2b5e56b8ab704de 0xe0a56dc291058d 0x13744c74add861e)) (q (w 0x12a420f4adf89be 0x1692571c06d15c3 0x5442e44ae5894a 0x1b3c27c86b3057a) (w 0x11bc10f864295cf 0x2bae2b5852095d3 0x2bb60c2818b1321 0x1a0a577c6f10e41)))))) (q (q (q (q (q (w 0x250450486250c8a 0xc3c4c58af191a6 0x97c1c083830682 0x2b6e0778ada95e7) (w 0x87c44082b50db2 0x2bbc48383690682 0x15ac2be88d31282 0xcbc467882b0b42)) (q (w 0x6e2579caf3112a 0x278c16d81510302 0xd2c4404af5853e 0xe0c1a0830f15ea) (w 0xada57ac25f0702 0x9bc1004af78542 0x15c05b426f84f6 0x54410e81bf04f7))) (q (q (w 0x3a44e74af9835e 0x2bf62be85a095f7 0x234a57fc0ef058d 0x22543958b0195fa) (w 0xb1a579caf315ea 0x2be415d829106be 0x2bd608589cd11a6 0x2c0e2fe83fd0c35)) (q (w 0x1bac3878645122a 0xaec46687730d86 0x6241608183139e 0x5440aa81590302) (w 0x6fc0de80f30176 0x232c0d78af5021a 0x1b6446986771052 0x2c162b7897895eb)))) (q (q (q (w 0x2c1e24f84a50885 0x1f84584c4af0b49 0xb944408af51617 0x1c3257acaf3112a) (w 0x189c3404b0d8dd2 0x2c460da82c2961f 0x19f4583856f1619 0x1c2c5878442961b)) (q (w 0x2c342d185790ade 0x1de2587c3570ef2 0x19f4583870f0dd6 0x2c3c4d48b05960a) (w 0x232c57a824f04ae 0x220436c88d31052 0x2c3e579889505ca 0x2c3a589c1891495))) (q (q (w 0x2bcc44a872b072e 0x1f8457c82ba961f 0xa7c12f8499095e 0x2c5e2b885a0962b) (w 0xbd43bc8b19960e 0xb8c28986c69637 0x8dc58ec5b50e4a 0x55414585c7047a)) (q (w 0xd3c58d82030c52 0xa7c37885a5162a 0xbbc39d83830682 0x2c3c1ba825f0702) (w 0x20a446581af0b3a 0x231c57988b10cee 0x19140c08b1c961f 0x55434181b90b8e))))) (q (q (q (q (w 0xd3c58d4b158c52 0xd0458acb15163b 0x97c1c085a50706 0x1cec44a829f0de2) (w 0x1674587839905de 0x19dc41488cb035e 0xe664638af31162 0x6f257ac37515e9)) (q (w 0x4b2160c10d0582 0xc34087857d01de 0x20ac13786f50542 0xe241af8b0b119e) (w 0xb9444088d315ea 0x15ac38e410f95e6 0x1a0c2d0812d8c8a 0xe2637889410c4a))) (q (q (w 0x3bc48e410f821e 0x2c3e2be835f15eb 0x1b64087838b15e2 0x43e57982e51102) (w 0x171c2da8b030bed 0x2c0e0d781810362 0x56458fc2991321 0x2c0a590c1bb058a)) (q (w 0x2c0e33b86450cf6 0x2aa63408aa90e1d 0x232c0c48b031199 0x6dc2e34b039162) (w 0x3cc07486b51642 0x19ec58182c3058a 0x1b6445888291196 0x2aa2581c257049e)))) (q (q (q (w 0x9ec0864aa9960a 0x2c86077849904f7 0x250431282250d02 0x2c0c55488d31296) (w 0x1b6441483a30682 0x2ac412b824f0496 0xd543bb4aa98cee 0x6d406487490586)) (q (w 0x3bc086806100b6 0x2ac455481331002 0x2204087824f04ae 0x2bcc33b882905ca) (w 0x2aa612f898a821f 0x97c1c0834115e2 0x231c1cc810f112a 0xe6612f8382821f))) (q (q (w 0x43c187832f112a 0x50c0a081b8821f 0x1f6409987f89563 0x1ee43174af181ae) (w 0x3cc3a54af38f02 0x2c0e08680db019a 0x2c8e030805b0e95 0x1692581c0cd1606)) (q (w 0x3a41634b25960e 0x60c3bc874b0532 0x6f40ac8155030e 0xa6c1634b27837e) (w 0x2c9a595c0e91653 0x1d2a591cb2b1646 0x43406d80cd01da 0x16c066874a964f)))))))) (q (q (q (q (q (q (q (w 0xada593cb2700c2 0x1682596c29f05ca 0x2c0c58c4b2f8ade 0x2cce31289409663) (w 0x2c9e2d28b271631 0x2c9a59ac2e513c5 0x190a59bc10f1562 0x1adc1634b3988de)) (q (w 0x2cf636a85e69677 0x1a0a59fc1510575 0x2d0e3228b418c52 0x1e12592cb2f1649) (w 0x201a0f7c31d03de 0x1594407431d8aca 0x2d1e2b287f8968b 0x1d625a4c5651005))) (q (q (w 0x2d043bc4759800e 0x2c8c1ae83570e16 0x168424f856f0886 0x203c40385a515ca) (w 0x2cbc5834b418aca 0x16c03080c90e96 0x2be410a817a9697 0x3243a58b1895f3)) (q (w 0x43258cc05b00c2 0x169458c8b4d81de 0x223a58cc6d91682 0x5641e04b4195fa) (w 0x2d3e36485c50b8e 0x2cb45588b191681 0x1cac1c44b19966e 0x2d2c16043899632)))) (q (q (q (w 0x2c8c44d4b199562 0x2cbc5838b190702 0xd2c1c04b199562 0x2d144c587fa9683) (w 0xc641c14b518aca 0xe0c18c8b1c96a7 0x2d4457e88a30702 0x4f25a8c5a51562)) (q (w 0x2d4459b4b558aca 0xa7c58a4b518712 0xe0c1a08b41168e 0xc743fd86c90702) (w 0x159437885a51562 0xb043a18772962b 0xc641c083430692 0x1d0e0648ab10706))) (q (q (w 0x13f415e83cf15f1 0x1d0c3ed88930a4a 0x139c0d782bf05de 0x2d5e4ff851895f3) (w 0xa7c36385bd07fa 0x227c449887b0a4a 0x2ac458e4b5989ce 0xe0c18c83810b4a)) (q (w 0xe2458a8af916b2 0x169425784a90932 0x2be659b8b510de2 0x2d5258ac21103dd) (w 0x6242f54b1d8b3a 0xff444e85b716b7 0x224c292851907c2 0x139c36c87431136))))) (q (q (q (q (w 0xe2458e8af896bb 0xb045914389966e 0x2d245978b4b0886 0x235c558849f094a) (w 0xb0636c88df0b4a 0xd045918571160d 0x1684322856b0e46 0x25042d286250d06)) (q (w 0x235c55882c10e56 0x2d0444b42c18db2 0xa7c15b42c18582 0xe2459b82c11106) (w 0x8c459f81b895f3 0x42420085fc960f 0x60450988d905c6 0x6e432285b50b6e))) (q (q (w 0x84410686830b8e 0x12a445c8b071636 0xd045a886f10b4a 0xb9444b83810706) (w 0xb04441829f15f2 0x2ac41c488d70d92 0xfdc48642c1966e 0x2be606487488713)) (q (w 0x1692583c49f0b49 0x643db4b199632 0x165458dc00f002a 0x2d741c48561163b) (w 0x139c44f840f0a4a 0x6fc2e186869647 0x2cde03684a9083e 0x1b645918b191145)))) (q (q (q (w 0x2c6644d8b371126 0x2c8e45186f116b1 0x43c59b8b1915fa 0x226c44b87fb01ae) (w 0xcbc19d830f0706 0x1ac416242c18582 0x1b41db841e9633 0x36c0c38b1e966f)) (q (w 0x2c7e59582c3058e 0x23ec00780150f79 0x21c03c80b69697 0x2d663958aee96a3) (w 0x2b8a5aec2e505b9 0x20624eec87f13ba 0x2c941ce877905ca 0x1c3438a86eb0682))) (q (q (w 0x15f412585a30cfa 0x2b8e3698257049e 0x15f45afc3590e21 0x207459287790dd6) (w 0x93c12f86d315c6 0x125404f4ae384ae 0x2dc0598b6180e6 0xe8c12289070116)) (q (w 0x35c395898d0ff2 0x222c40d89dd111e 0x12642b58b2d0fb2 0x98412585a50b42) (w 0x3b408649dd95c6 0x2c9a5b1c05b15c7 0x97c4ee8b27903a 0x9845968af093bb)))))) (q (q (q (q (q (w 0x2d961ac8b0495e3 0x2c9659287791352 0x95c1278b678da6 0x2dae12f881d16d3) (w 0x97c4ee8af1164d 0x51c2e3883493bb 0x19fc5988af18282 0x43c16089dd0b4a)) (q (w 0x35c3fd49dd9162 0x2774197833b164f 0x43e160825f021e 0x4324eec0f315f5) (w 0x2d943bc4afb80da 0x2cc633f8b0d15e2 0x1b4c12b824f1352 0x2db6596888e96cb))) (q (q (w 0x2cc43f8b611319 0x1264254856b016e 0x16942d082250fb2 0x1584321836906d6) (w 0x2db439589410746 0x984125867716ca 0x2c141ab877896c3 0x19fc5788b05961a)) (q (w 0x1b6412b824f0b4a 0x16f415186c6961b 0x23dc47981070de2 0x146428d83fd07fe) (w 0x4325b2c4e70a4a 0x3bc1a08b119622 0x2d94462872b15de 0x19c25b7c2bf1626)))) (q (q (q (w 0xdac28c838907fa 0x1cac4c68aef0a4a 0x139c5b788f1117a 0x169433e8b6f93fe) (w 0x2d8436c8b0d16e3 0x2c8a5b0c9bb0cee 0x2c8e4dd825f16d6 0x22741fe8b1d0a31)) (q (w 0xe242d2867d1626 0x1b645868b1d9146 0x224c29285611646 0x97c5b0889f1136) (w 0x2c92586c4e71376 0xda44434b25906a 0x19f43958b6f0746 0x226c59285a511e2))) (q (q (w 0x26ec586869d0d92 0x93c12f824b0cee 0x20b45b4469d84ae 0x8945908882961b) (w 0x158432183690b4a 0x237c39589410746 0x1a7444b87e3161a 0x97c130824b0cee)) (q (w 0x1c32130c10f0582 0x19f4598869f0afa 0x1b4c12b824f1352 0x2c3608287bc8d3b) (w 0x14942ef83890ce1 0xda41b5887f16ca 0x1bc43958721131a 0x2c8c4ff84e716da))))) (q (q (q (q (w 0x2c8634e89bb0cee 0x1b645aa867716e1 0x16744dd869d1642 0xda457f88828d3b) (w 0x1ad43538aef0682 0x15c43cf878d169e 0x12a424f84a50ad6 0x250431285a50b42)) (q (w 0x225c5b388df0e56 0x98434e882d11ae 0xb0412b824f04be 0x1692130c10f09ea) (w 0x207412b824f160a 0x14942b08b1d04be 0x2c8c4dd86d91126 0x227c44d889709ce))) (q (q (w 0x97c0878261065e 0x15ec2d1410f8582 0xb0636a892e84c3 0x1c3a34ec34f0701) (w 0x1c523c6c22d045e 0x2502582c22d045e 0xfc39e4b1d8e56 0x170c08681bb0286)) (q (w 0x13e403380db019a 0x1dc43d084dd0966 0x11dc31687b50f72 0x2c862d285a108ba) (w 0x2c8e20786c90416 0x2c9638786450d2d 0x12cc3d28b170ee1 0x2c5c076898e8f4b)))) (q (q (q (w 0x18e44838aee9663 0x2d8639a8b55963a 0x19c08680cd1661 0x11dc1df83bd0f4a) (w 0x2d9e3ba87a69663 0xaf415d829f05dd 0x43401f81ba85df 0x103c5984b6980b6)) (q (w 0x168459189ab15e2 0x2c8e08786c90b4a 0x1e925b3cb670965 0x1e743be47a584ba) (w 0x82c22e82690c5a 0x1dc43da862c96d7 0x2dbe105845d16db 0x2bc44d583b71661))) (q (q (w 0x2cc62d085a50d92 0x1374597897f09f1 0x11dc3128b6f163a 0xcbc59885a50b42) (w 0x13744e4497f8d92 0x11dc1058b6f1642 0x26e2590c5a50b42 0x11dc1de897f0f4a)) (q (w 0x26ac1db85a50b42 0x43c59186c91642 0x8ac58c878c8f4b 0x1d1c3bd497f845a) (w 0x942e5426984d2 0x1ad40d882c48ef7 0x146258cc5c50b96 0x82c3164b2187fa))))))) (q (q (q (q (q (q (w 0x11dc2b88b669647 0x3bc4404b31881e 0x43415d829f16ca 0x172c2db8151036e) (w 0x2cc422d845d0b8a 0xcbc2b586c90afa 0xfdc00c83a896cb 0x13f428f854f07fe)) (q (w 0x139c29289290ac2 0x2dbe440888b1036 0x941e0874b0f21 0x2cb40778b6e96e3) (w 0x2d94033810d01ca 0x16942d0856b065e 0x139c292851a96cb 0x2dce393898c96df))) (q (q (w 0x2234444888f0cb6 0x2254094837c96eb 0x39415d8b6f061e 0x6dc5ba810d053e) (w 0x17142e585b702a2 0x1b24598845b08ba 0x6d41644b318ad6 0x5643bd4b77821a)) (q (w 0x3a407987410ef7 0x2bc45a786b516ee 0x1e9c3c5879d1646 0x1e7636c86c90966) (w 0x1ad43d3c0ef16ed 0x1e7422d845d0b8a 0x11dc3648b310db2 0x3945b74b31881e)))) (q (q (q (w 0x19c12e810d112a 0x43c5b2857d1662 0x16842b585a50f4a 0x206c5b0888c9663) (w 0x2cb45a7c88f1116 0x2d325b2c32f0ad6 0x11dc3ce8b7980da 0xd0439a8aee96f7)) (q (w 0x128458c88c3118a 0x1b645bd845b08ba 0x2d962b586c916ca 0x209c4608b611189) (w 0x2d9405084ab1566 0x15ac2d2832f0afa 0x12ac4494ab38b42 0x196c2de4b6184ba))) (q (q (w 0x1c9c4c6829f0d8e 0x21fc5b2c4e70de2 0x230c45b88c1118a 0x82c2b88b6c96f7) (w 0x2dfe3938aee96fb 0x227c43d8b651145 0x263a5b2c8951142 0xbbc0a885cb0776)) (q (w 0x4a4076837d061e 0x187c12189929703 0x15c45c04b838296 0x2ec5be8af116ca) (w 0x2dec03684a1021a 0x15ac364810f035e 0x2c625bdc57d08ee 0x116c22e87210682))))) (q (q (q (q (w 0x23143ce87270de2 0x1e7636c86c91186 0x191432d8b131139 0x22844518727131a) (w 0x2dec5bc879c9633 0x2cc45598b610afa 0x11dc2b587a5021e 0x2b023cec5a50b42)) (q (w 0xb941b4839f0656 0x1ad42f547a58e5e 0x8b411582c29567 0x2d8617b86b89663) (w 0x38a526ca4d0965 0x54417740e38eb2 0x2dee02085ea8eb3 0x2df6117822b1495))) (q (q (w 0x1b245c0c5b70b8d 0x2d561978b54970b 0x11f45c3c4830bcd 0x2e2e1978b2c9713) (w 0xf025bdc03f16f5 0xd041624b8d88b6 0x2e4632d8698971f 0x6ea5c9c5b70b89)) (q (w 0xcbc4a04b9580da 0xb9419789e2972f 0x5400c87c89733 0x14ec2378597001e) (w 0x222c1978941169e 0xe7a5a7c87b111e 0x1cd44464b9b86d2 0x1de43dd4b9d90f6)))) (q (q (q (w 0x1bac4a94b9f9646 0x1cac4504ba1868e 0x1cd447e4ba38e4e 0x1c8a5d2cba31146) (w 0x134c34a4ba78cb6 0x2eae1fe85f49753 0x2dea5d6c65b0c0a 0x171a5d7c6d50b6e)) (q (w 0x1b545534bb18b6a 0x2ece187837c954f 0x2d725dac06d0839 0x2ec0714b5d853e) (w 0x11ee23d85a2976f 0x107a5dcc0310751 0x18e40bd4bbb8956 0x2efe02d8a02977b))) (q (q (w 0x128420d80250789 0x148445e83e100da 0x2f0646584e716de 0x1b445e85251251) (w 0x414081810d0f5e 0x1d2a5e1c4e701ca 0x9405d816316d2 0x1b420d8767021a)) (q (w 0x2f0445e83e10f22 0xab45e18b6f0a42 0x2f1646584e7106a 0x2f025e3c0230375) (w 0x1843a44bc181ca 0x2f045bb810d0536 0x20d43bc87770f22 0xa643d34bc1977e)))))) (q (q (q (q (q (w 0x2f1444386d91782 0x2da23d3c255049a 0x1dcc3a4876102c6 0x258c3834b698eee) (w 0x1bc4393830f15de 0x15f409488f106fa 0x258e2b588ed106e 0x221a5e0c0d7100d)) (q (w 0xc41ef496392c6 0x23ac30283fd0872 0xaec35486b30bd6 0x116422d833b09f2) (w 0x1ea43cc84b307e2 0x22f44e7874b100e 0x16c0da80cd01ae 0x258c086805700da))) (q (q (w 0x23bc41a8887053e 0x13d423b849904ba 0x3bc58f46a981b6 0x1b640668b690686) (w 0x1e9c36580db0d52 0x9542d085a50ad6 0x1aa641a82ad049a 0x29ec3d3c57d11e1)) (q (w 0x226c4438bc30b42 0x81c093811c92c7 0x38c13482c30412 0xa6c0308067036a) (w 0x2cc45bb810d0532 0xab45df85a101de 0x232c4b186d9106a 0x543d741278d52)))) (q (q (q (w 0x49a0dac00f0032 0x1e9a093c79d021e 0x226c41b88870f4a 0x116c27c42098ad6) (w 0x2c5c5bb84430d6e 0x82436c8b0301de 0x92c2d085a508ee 0x49c36588ef106a)) (q (w 0x49e087879d0d52 0x1860ac8061037d 0x82627385251279 0x2eda134c6d51495) (w 0x2ac40de810d007e 0x1e762be87108d53 0x6fa3d2c65b0bf5 0x5245dc47a78eb2))) (q (q (w 0x1e9e0d787a68f5f 0x1d4c29c80830239 0x12ac4e7874b0886 0x2ec0aa84a10936) (w 0x6f42d285a1007e 0x1b40868061037e 0x47644f8b1a8107 0x273c29cc5710f3d)) (q (w 0x3344e787a88ea7 0x258e02d80670966 0x2c6e22d845d1355 0xe0c58fc33b0ff5) (w 0x36c4b187a7061e 0x168423b8b1b01ae 0x1b240878ab10b4a 0x13e401f8ade92c7))))) (q (q (q (q (w 0x2c6c24d810d037a 0x50406d86c9083e 0x2da603683b7037e 0x29365c6845b1499) (w 0x6e42e582311629 0x65258ac2f51562 0x1dcc2db876b0e86 0x2ac40dc85c90462)) (q (w 0x172c58a82110702 0x19c52682ef02a2 0xe041a2830f0f4e 0x1b240d782ad0706) (w 0x1d0e5b1847700c2 0x1d0c5b286d91631 0x1694093810f0afa 0x20a3a1c5a10ad6))) (q (q (w 0x1b43d386a9061e 0x18455882ad0e86 0x19c5b34083824e 0x1d0e375870e8d53) (w 0x2dd23d3c0ef0591 0x5440d987a71732 0x172c35a86a70b6e 0x2934354845d0b8a)) (q (w 0x2d3a0d9c6c900ce 0x6fc07781511732 0x15c45d281b3021a 0x11dc2b580610afa) (w 0x6ce1ba85a50b42 0x6f401f80bb0ea5 0x6cc03684a1021a 0x16942d084770106)))) (q (q (q (w 0x49c0878ab100c2 0x6ce330898c8107 0x2502353cb6912c5 0x1d4e19c86a98c72) (w 0x1a9e04181270d4d 0xdd45d28b8b169d 0x29360338b4c92c7 0x2c0e58187ad0966)) (q (w 0x11dc581857d12c5 0x2ac42d285a11636 0x1b24093810f16d2 0x802041c6a70106) (w 0x641d546a795ee 0x16842b58b7e92c7 0xd0408788ef1607 0x20c44d81270702))) (q (q (w 0x2c541a988f0962b 0x20c093889b0702 0x16842b58b54824f 0x2c5647688370e5e) (w 0x2c660458639044d 0x23bc58a8afd11e1 0x20e0878083024e 0x49e3928a270a41)) (q (w 0x23be12682550eed 0x17da58ac3510701 0x2c4a5aac65f0346 0x220c46c8b658db2) (w 0x26344b986450cb6 0x1c9c41788db15de 0x43c46e87270ea6 0x20c46b85a10ad6))))))))) (q (q (q (q (q (q (q (q (w 0x2d9e3938752821f 0x20c0878afd11bd 0x3c00a87c68107 0xe7a087c8db0032) (w 0x17d25b4c2e506ce 0xff432d85210d82 0x1aec3924b758c0a 0x2dd42fa8a2716ef)) (q (w 0x2dd61fe865b0f4a 0x2e361ff81050a39 0x1c9c3a989730e41 0x139c2904bb98de2) (w 0x2f160c081ba9787 0x1a9a5e4c4dd09f1 0x1a9438946a79326 0x1ac44a247138e2a))) (q (q (w 0x241c5604715858e 0x241c5574bcb8e5e 0x2abe397827d04e2 0x2f125e6c3bb0835) (w 0x6240dd4bc582a2 0x2dd63028b74979f 0x16dc589847f0bd5 0x2892589c1890dc6)) (q (w 0x196c55786050cb6 0x139c5904bd18e5e 0xff421e4b218a4a 0x13f423483da97a7) (w 0x2f5e37a870697ab 0x8044c986390e0d 0x33406d89ce97b3 0x543d74b6396c6)))) (q (q (q (w 0x15e42b7878097b7 0x15e42b7879e97bb 0x23ec00c8b4a97bf 0x2d6e3718b5a9697) (w 0x4325f0c9c505bd 0x9c410041298252 0x12ac2d14be384fa 0x188c38e88fa97cb)) (q (w 0x5340a482b497cf 0x2f9e30f8be697d3 0x14825f5c753120d 0x1c325f6c0e507c2) (w 0xffc4b14bef97be 0x543e143ff87ee 0x1c524b1c8f90032 0x139c49447158dbe))) (q (q (w 0x1c561a6871497e3 0x17e42fa8243034d 0x16f631085bc97e7 0x2fd621e802b0869) (w 0x6e25fbc3df0869 0x9143384bf98312 0x2ff6577898d17f7 0x10da5ffc4ef0759)) (q (w 0x198c38f4c0187be 0x301606b88029807 0x2eea603c3710e49 0x11f42d14bbb80d2) (w 0x1a72604c49b0832 0x2cc41c0425184a2 0x50c0a282c89663 0x2df41c0414581de))))) (q (q (q (q (w 0x30361f28b869817 0x303e077834b058d 0xfd2130c49b04c1 0x304620f841900ba) (w 0xfc25c4cb890b45 0x6341624c138086 0xb2260ac6e30692 0x1d244ee8c17831e)) (q (w 0x179a60cc7770ee6 0x2e2460dc47908ea 0x1c403b87b69713 0x307612581e480e3) (w 0xb6a60fc7bf0cad 0x302a610c19706de 0x9641c14c0b869e 0x308e0cb82da84b3))) (q (q (w 0x57a612c5950a31 0x181c5684c27841e 0x3bc1a582c295a3 0x30663718c189853) (w 0x1032615c6450bd1 0x145c2054c2d891e 0x45a617c053091a 0x15dc2d04c31817e)) (q (w 0x30d606184f29867 0x16ca61bc34d06f9 0x15ac4a94c39896e 0x30f639986909877) (w 0xc8c55b8be315b1 0x196c5574a6b94d6 0x30fe1db841a955f 0x1a6a540c0491501)))) (q (q (q (w 0x1a2c58e4c418c66 0x28243318ab7073e 0x90c2f981aa9887 0x1cac5044c4580aa) (w 0x29ae39a8a6a988f 0x5ea624c4a90b45 0x10e2625c0310ba2 0x1e241e14c4d8932)) (q (w 0x15f46244c4f8e7a 0x18d40b985d698a3 0x31561db8ae698a7 0x272262bc5770b45) (w 0x16ec2eb49c98d9e 0x2a561228a9498b3 0x241262dc4e70a39 0x124c3384c5d8dc2))) (q (q (w 0x310c5778a970bde 0x317e53b8369188e 0x1a5a621cbeb1885 0x2ae453b4c618932) (w 0x6aa631c1a30cd2 0x12a43434c6580a2 0x31a61078b6c98cf 0x28e2635c219073d)) (q (w 0xf9c20e4a398db6 0x1c8454a89c098db 0x1722637c9730e46 0x1a45334c71876e) (w 0x31ce267869a94cf 0x316a56bc13715ad 0x15b42d04c75820a 0x149c26785b298ef)))))) (q (q (q (q (q (w 0xe7c5b48a7498f3 0x2536175894c94eb 0x31ee14986d9058d 0x17d263ec6630e45) (w 0x32063338c7f87f2 0x17da641c65b0e39 0x87c0bc4c858382 0x5b417582bc990f)) (q (w 0x322e1e684fc9913 0xa0c175861103bd 0x2fde5fa8bf6991b 0x31cc26785270c6e) (w 0x32461998706991f 0xd041634c938de2 0x18fc6494c9581de 0x325e25f85b29927))) (q (q (w 0x326628d848d0a39 0x13f264dc29315fd 0x9741c04c9d88d2 0xc2c1828720993f) (w 0x1b7c1af8c9a8617 0xc2c27681169943 0x1464029851a822f 0x328e31885d68617)) (q (w 0x1472652c3d90bb1 0x1a40864ca780a2 0x1c745fd87209953 0x32ae1e685d497f7) (w 0x246a656c0f70219 0x1af4185491b8db2 0x32c618788fe995f 0x2f5a452c6d91149)))) (q (q (q (w 0x8e434b4bd78c62 0x32d62dd85d89967 0x1c8a65bc34d06f5 0xb1a65cc4870912) (w 0xd341634cbb81ca 0x13b41854cbd8526 0x330612f8684997f 0x29f2661c08d016d)) (q (w 0x1a62662c6f10676 0x103428c4cc78972 0x332e65c86969993 0x146a666c34106f9) (w 0x321c2ea4ccf89da 0x78a643c6c10bb2 0x18943434cd1833a 0x33564a7872499a7))) (q (q (w 0x195a66bc34106f5 0x6042f54cd98466 0x33761b482e099b7 0xdea66fc19d05bd) (w 0x2502670c3410496 0xa7c15c4c6b98d6 0x33962c8871c99c7 0x6520d9c5930365)) (q (w 0xb9c15b4ce78ed6 0xb9c0b68ce299d3 0x33b619d82ba99d7 0x33be304807b03c5) (w 0xf7a678c079086d 0x11ae21a8bf508d6 0x1eca679c91f0591 0x233c00a800f0032))))) (q (q (q (q (w 0x146c2048bfe99eb 0x8f43394bff8a3e 0x5b415082b499ef 0x2526135894899f3) (w 0x5e267dc4db0a11 0x8cc0c84cfd8062 0x24da67fc5e70bd6 0x13ac3a64d018b76)) (q (w 0x12dc26180149a07 0x341e4b98a089a0b 0x3426372891f058d 0x15944684d0b81ee) (w 0x343606a80dd101a 0x258e47c800f12c5 0x141a612c4ed1849 0x343e26d86d701e2))) (q (q (w 0x3402320c6410bb5 0xcd43834d018c06 0x12543384d118d76 0x10c2844d13848e) (w 0x242268ac1010592 0x345e2c386d306a6 0x270a488c5bd1221 0xd9c6114d1980da)) (q (w 0x50c3708a6e9a37 0x296c41c4a6f828e 0x180468ec84114b7 0x347e0a381430c16) (w 0x34860a081431729 0x2044301860d1a39 0x50c68f88251a42 0x256268ec6d3028e)))) (q (q (q (w 0x27dc5524959820a 0x4fc4ac87a30206 0x2a96173829f107a 0x27dc0e3897305b5) (w 0xa7c41e813f0572 0x14945f841c785ce 0x347e690882497e3 0x2ac2691c4ff0105)) (q (w 0x5046384d2584be 0x182452d4d27828e 0x2cbc4224a5b904a 0xf945628aa516da) (w 0x29bc2f5845f105a 0x1b2436a8af10b92 0x181c41a88251072 0x50c33b860d0c22))) (q (q (w 0xa7c0f581470282 0x31444204a6f85ce 0x51c0a186d314b6 0x29bc0e388451082) (w 0x296e18788aa838f 0x1c9c54b87530d4d 0x1a9e14f883d027e 0x97c40e872b18bd)) (q (w 0x4fc35388411562 0x71c408829f107a 0x191436b85e88d4f 0x1d4c68380831072) (w 0x2104393860b0c0a 0x3484558882504be 0x50c35382e5103a 0x20440a3883d027e))))))) (q (q (q (q (q (q (w 0x2e2425946a7838e 0x18143dc88390f42 0x97c2d188410c5a 0x209455881eb028e) (w 0x50c0dd80671a42 0x2dac2d141eb8282 0x167a0f6c1ed0cee 0x7ac0f688410cfe)) (q (w 0x171c2ba806708be 0x2ac40dd86c90b92 0x1b4c68e88350106 0x71c40886a7108a) (w 0x71e0a381410286 0x4fc0b281d314e9 0x1cdc19782e5107a 0x7ae5cc81c71062))) (q (q (w 0x5040a180670375 0x4fc39b8ad70fa2 0xb940f58811107a 0x1a5a0f5c1c71062) (w 0x181431288391856 0x20d441286c90b8e 0x5040a18d1d1a42 0x341a0f6c6d3028e)) (q (w 0x1b542f487530c8a 0x1ccc0f68839108a 0x209442084cf0c0a 0x2ac4690824b04be) (w 0x51c41e813f0286 0x7ac40e81c71062 0x139c29184fc83db 0xec4414882d0967)))) (q (q (q (w 0x1b242e48d2714e2 0x181c41a88251072 0x5040a1860d0c22 0x1a9e0e38831028e) (w 0xad442287291559 0x20f409f816d1a3a 0xb9c0e38831053e 0xd044d0837c8ea7)) (q (w 0x103c309819d05b6 0x207435382e7053e 0x7b4408875303d6 0x1ca4556894083d7) (w 0x71c418883d027e 0x17a43238844838f 0x182441c81c70daa 0x171c31281eb104a))) (q (q (w 0x21043a988350d92 0x51c0a081430d4e 0x71e0f6881105ce 0x4220f5c0f11a2d) (w 0xb6c028819d1222 0x251c1be834105ba 0xb9c14f813f061e 0xa7c15b84ff19d6)) (q (w 0x7ac4228c2105ce 0x77a0f6c2e7053e 0x40c11c87a302d6 0x71c0cb8a9905b6) (w 0x1a9e14f82e712b2 0x25640818ac50f45 0x7b4416829f05ce 0x1e861738ac68ea7))))) (q (q (q (q (w 0x31c18289f70401 0x240c3d087a309de 0x20b44ac86a70ea6 0xa7c41e813f03da) (w 0x27bc15b40c785ce 0xa7c41e813f03db 0x346c063881d05ce 0xa7c17380c7103a)) (q (w 0x10e42e9821c818f 0x1f4426980b10d2a 0x15c41283e11082 0x34842f5825f04ba) (w 0x5040a18ab10376 0x2422182c811028e 0xd041b788450b0e 0x134c21f46a78dae))) (q (q (w 0x97c1d887d11082 0x2ac42e4805700ce 0x1b240a38141021a 0x1d4c5c5881c8ea7) (w 0x20d407281c70a4e 0x1e8c54980831062 0x2a6441681050206 0x347c0638811053e)) (q (w 0x29523a9c0c71022 0xc1440e47a38346 0x2ac412581c7152a 0x31c40887530dae) (w 0x9045c5829f0572 0xc1635382da8483 0xc140d182411071 0x1d4c54c80e5053e)))) (q (q (q (w 0x1f445d488248483 0x189436485c6860b 0x134c3d18695106a 0x209442087d10cbe) (w 0x3484125825f04ba 0x1a9e0a381411562 0x71c35347539072 0xb9440e80c71022)) (q (w 0x349440e46a78482 0x240e063881105ca 0x3484125825d0609 0x71c04186311562) (w 0xb9440e80c71022 0x18c45c28834860b 0x50434889118c4a 0x210418288310e66))) (q (q (w 0x90435388391206 0x19143e884d3038e 0x50c55885e904ba 0x240c42086d5028e) (w 0xb9440e8d21104a 0x204412086a71072 0x18c441a4305818e 0x134c48886948d4f)) (q (w 0x97432288410fa2 0x2ac42f4824b04be 0x1b5c0a381410286 0x71c69088251207) (w 0x207418280c71022 0x20743a9824105ca 0x20440e3824105ca 0x26dc00c4241818e)))))) (q (q (q (q (q (w 0x17543d783c909de 0x141a182c6310bae 0x7ac4224753927e 0x20e426986950cb6) (w 0x207412f89031082 0x2ac412581c71716 0x19c3e88d21104a 0x20440a081430376)) (q (w 0x15d42d04845818e 0x24463188af09207 0x210448886c90d4d 0x18945c5881d04be) (w 0x204455888450d4f 0x16ec5d64845818e 0x20443538ab09223 0x69418246a7818e))) (q (q (w 0xff42dd865d151a 0x20e436a85e8860b 0x134c34a8645060a 0x50c40e825f1082) (w 0xc161258147107a 0x4fc18282e503d9 0x20440e3829f107a 0x10fa09fc241018e)) (q (w 0x20c41d884d10a4e 0x20d404186c90b92 0x211441686a7027e 0x348403388250fa2) (w 0x50c55881bb00ae 0x20440e381470282 0x3fc16440c7818e 0x156c3218706827f)))) (q (q (q (w 0x206436c81448283 0x5cc3a240c7818e 0xd7c48d8ac28287 0x322a0a2c0ef0afa) (w 0x28220a3c4e70a4a 0x16ec5d541c78cb6 0x1c9435e852083db 0xbac18f8cf88483)) (q (w 0x17dc247840a860b 0x1a9e3308cc6863f 0x1f460cf84010bf1 0x792408c2a505b5) (w 0x205240cc19d0502 0x2ada40ec0c701ba 0x12642d148258cc6 0x1fc2418c56b105b))) (q (q (w 0x207441480d50aca 0x311a063c0c7102a 0x298c3a947f186d2 0xb6c07286c30a0a) (w 0x268a40ac57505c2 0xc41ec481d8db2 0x18dc264869a9053 0x20e63318a08906b)) (q (w 0x71a41ec72b1925 0x1c9c66241c78e4e 0x208e39588229083 0x2d3a422c009114d) (w 0x1b3c4d548a7973a 0x251e3678b1a927f 0x2faa4bfc6df12fd 0x1b8451749a18e5e))))) (q (q (q (q (w 0x27be36b8cfa9357 0x33ca517c6e51a29 0x1b743a94a558dca 0x298e3978c428ea7) (w 0x2052537c733191d 0x1b6c4c148158dae 0x211603a88449307 0x45a53ac44b17a1)) (q (w 0xdbc6314117818a 0x2a960b28b9886df 0x2be24d3c5b7134d 0x2f6a558c0c701a6) (w 0x2dec4c84ac38032 0xac411682f50176 0xa4c4d182c90372 0x264606381890dc6))) (q (q (w 0x26440dc82070561 0x6ec00f81890526 0x1dcc31486569323 0x6ea562c0c70f82) (w 0x313a563c18b00b6 0x1ca44c64ad7818e 0x18e413f869a95e3 0x2c6e0c482c895f3)) (q (w 0x20a25a7c55f0ff5 0x3ac2844b6b88d2 0x1b841f38b9d89c6 0xbd417b82c49753) (w 0xc42e883da97a3 0xf9c2f345d1993a 0x23b40da4bdb8b6e 0x2fae37886c6836b)))) (q (q (q (w 0x141a610c03b0321 0xfb44c74c2b81d6 0x31c62e850301d6 0xed431385c4931f) (w 0x1482350c6b30d42 0xa6c1644c4389da 0x8140b14c4f81f6 0x317e07b8a5498bb)) (q (w 0x318e2be857711bd 0x323e36986d9111d 0x324e36b86d91105 0x2422662cc630b41) (w 0x242607f858706be 0x28fe2fe861f147d 0x12bc460826f0fbd 0x643e9426f8952))) (q (q (w 0x331e3f58015001e 0x33ae11582330d09 0x33ce174819d14ed 0x33a2272c53509c9) (w 0x15428f4535853e 0x12c28f4ce980a2 0x18a44aa4047808e 0x31c2e485c708be)) (q (w 0x290e1fe8a4299f3 0x3002678c3cf19e1 0x1d4a600c00900e6 0x141a67dc0f10b0e) (w 0x1c3a68ac0f10b02 0x1e641f94d179236 0xf406d874b1a3b 0x249406380cd021a)))))))) (q (q (q (q (q (q (q (w 0x2bb268fc0f109b6 0x31c4594aed818e 0x1cf6063873c9167 0x1d02003c0c7000d) (w 0x31c56f4741818e 0x1d2e063874a95bf 0x1d224e7c0c7139d 0x31c3bb4749818e)) (q (w 0x1de606387788eef 0x1d1a3b9c0c70ee5 0x31c3b74747818e 0x255606389548edf) (w 0x7ba477c0c711dd 0x31c5b141ef818e 0x38e06380e296c7 0x2dc25dbc0c7176d))) (q (q (w 0x31c5cf4b71818e 0x277606389dc973f 0x27f2063c0c71831 0xed42e246ab8d56) (w 0x1d243b6819293fb 0x7b630081ec9833 0x642690c7490eed 0x2dec692c7490eda)) (q (w 0x273c3e04d278176 0x245416f4d298caa 0x67430185f69a57 0x55c42a4d2d8b76) (w 0x85434a4d2f91ae 0x1cf43a74d31843e 0x1dac0c8474f80de 0x12a434241918ee6)))) (q (q (q (w 0x3c00a87cc9a67 0x1a4269ac8e50032 0x110a69bc637098a 0xd0c4774d398e96) (w 0xe8a69dc37d0706 0x1ad42f44d3d8266 0x40c28d4d3f8592 0x1bcc2b44d4189de)) (q (w 0x20946234d438e0e 0x79401481de904b 0x1b4c36a88f69a8b 0x352606a88009a8f) (w 0x52c4f44d4b81ba 0x2ffc206851e93d3 0x5d60ba85dc9a9b 0xcfe0f881fb067d))) (q (q (w 0xac26a7c0ed139d 0x278a6a8c6cd02b6 0x10242fc4d5385ce 0x15b43cf4d55833e) (w 0x65c4d94d578ae6 0x1c924d9c2e11152 0xecc69c4d5992e6 0x35760c08a609ab7)) (q (w 0x1a426afc19d0bf9 0x358630e861f099e 0x358e30e86230e0d 0x112c2ea88290bad) (w 0x17f2414c6210c3a 0xe3c6b14d658302 0x18046554385870a 0x23e21c7c6210c3a))))) (q (q (q (q (w 0x23b2655c7eb050e 0x6e40a881570bba 0x17dc2fa81810846 0x359e310861d0c3e) (w 0x17da6b4c06b037d 0x55c0df4d6b8bfe 0x187c0e98c849adb 0x1542fa41d38c42)) (q (w 0x74c6258c858bee 0x1b1415184fd0f5e 0x187c0fb82bd056e 0x187c64241d38c42) (w 0x1b44604c858c42 0x6245384d6f837a 0x35ce0c482c49ae3 0x35ca6bac1890379))) (q (q (w 0x6d26b9c6d50526 0x3bc1614d7782ae 0x15f469a4d798312 0x35a66b488c09af7) (w 0x11441438cc70496 0x175c0a8844b08aa 0x34d26bec61d0c42 0x115422584510b4a)) (q (w 0x35f46c0cd611aff 0x187430f86910932 0x5441984d7d90ba 0x18740df841f0663) (w 0x360e03584ab0c42 0x1b3443a832f0e0d 0xb826c2c61d0c46 0x6040c4888b138a)))) (q (q (q (w 0x182c460806b037a 0x21741c2824b1afa 0x11542288287198e 0x360c4604d7d8896) (w 0x2fe44454d83879a 0x35f639a8d7c97f3 0x1a4441484991b01 0x21d26c0c61d0c3e)) (q (w 0x222c5968d8781ba 0x230403581bd0312 0x331c42e8d810c16 0x233c225845508a2) (w 0x182c0a88d689b03 0x187412585d50bb6 0x11441438cc70c42 0x1e1a6b4c44b08aa))) (q (q (w 0x43c2918c75148a 0x6241f083e71116 0x114422581bd0836 0x2394460806b08aa) (w 0xec46c183cd07ae 0xe5c1c88d811ad2 0x331c42e824b1afa 0x112c22a8451050e)) (q (w 0x62416d888a9ad3 0xaf443a4d7d8302 0xf3446780dd1b03 0x175c2ed85df0c32) (w 0x188430e81b902a2 0x3744674d8390ba 0x21d430c83cd1b13 0x312e0fb8c4b166a)))))) (q (q (q (q (q (w 0x33f46bec29f1af9 0x18740fb8c4b0bae 0x62444585df0c42 0x191c67d4c4b90ba) (w 0x7dc6be81789b17 0x363642e81891116 0x4946c7c0d51015 0x5dc01688751862)) (q (w 0xb8422a81ff1b1a 0x60442e81891116 0x188430e8c4b0bb6 0x35a41c2824b1b06) (w 0xe6c1cb839311da 0x358c19a8568805b 0xe6e22a844b0b3a 0xcbc40580df10e9))) (q (q (w 0x188c38f4c31866a 0x30c41d04c4b8c3e 0x233c1cd88e5026e 0xe6c1c88d628737) (w 0x7f40fb828d070a 0xe6e01688ed1ad2 0x175c2ed83cd0c31 0x2fba618c6210c3a)) (q (w 0x33c35884a5139e 0x6e415886850316 0x5e42ab801d1a6a 0xcbc187880b10ea) (w 0x112c0fb8d63066a 0x1b5442e845508a2 0x23ec32381511b0a 0x92c1cd8c311896)))) (q (q (q (w 0x35a447c85df070a 0x2a9a016c02d11da 0x62462f40cf87c2 0x187c1c2871e82f3) (w 0x2dc21cdc72b0c46 0x1b45f7c0dd0196 0x2b1c2e381bf08be 0x20c43a89a702ae)) (q (w 0x21742db85bf0496 0x260a618c02d0d92 0x23e430a843d07c2 0x1fac460828709a2) (w 0x177c02b806700da 0x23ec01685bf10ba 0x35d44454d698736 0x6f40ab88751afa))) (q (q (w 0x149c6b44d7d837e 0x35a642e806d1182 0x92c61888e51afa 0x1154087885d070a) (w 0x30c6016844b08a2 0x35f60ab82e510e9 0x35a46ba81bf1116 0x35a6016885d0496)) (q (w 0x260c34283e11899 0xa1c47c86150c8e 0x19c03687eb1182 0x269c1d881bf00ae) (w 0x34d4041887502ae 0x16fc2ef824b1ad2 0x43c1cd88fb10ba 0xb4225845108aa))))) (q (q (q (q (w 0x6244d84c319862 0xb6c63282dc989b 0x2d7463282da9ad3 0xe140fe8c65853e) (w 0x1c2c1614d838bbe 0x6240bc80f716ca 0x23ec42e8d831116 0x360e0168c310736)) (q (w 0x141c1f384e316e1 0x3942c38a830a0a 0x6e40c0818b05c2 0x92c4d38b8508be) (w 0xe6c47d86db070a 0x217401681571862 0x55c5fc8d8310ea 0xb41258d8310ea))) (q (q (w 0xe5c6b1402d90ba 0x1c1a016c02d0722 0x1cac6b143918722 0x363c43a439b865e) (w 0x188c383832f066a 0x2c2469a4a838c3a 0xa046638a830e6e 0x23e4225845508a2)) (q (w 0x1b1a016c02d0506 0x2fe6310862309ce 0x279c16d4c31853e 0x6f40df818102ae) (w 0x242636b890893cf 0x18845d588db1116 0xb4479871f11f6 0x360e311861f070a)))) (q (q (q (w 0x136c6c2c557119d 0x36362d9856b0a06 0xf8414684d1026e 0x360c2fb85f5033a) (w 0x1b5c0fe81f71ac2 0x187c3108bab11b6 0x6d26c1c02d11e6 0x2d741c788751362)) (q (w 0x14144da80e5119e 0x6040ce83e110ba 0x112c12585f70bea 0x23ec2ba845508a2) (w 0x236c31183850e3e 0x23cc30f86211756 0xf842fd49b5805a 0x3dc52a85050302))) (q (q (w 0x34d42ba89b51116 0x18845d588db1b06 0x23ec225845108aa 0xe1401688f30e3e) (w 0x17d26c1c6230c3e 0x1faa6c7c6210c3e 0x107442e80690502 0xf842fa4d91976a)) (q (w 0x18842fa4d939b22 0x365630f802d11e6 0x217451481810bed 0x23e425687eb0502) (w 0x92c6c884990d22 0xb447986210c3a 0x365e1f088c10c3e 0x6746ccca2910b9))))))) (q (q (q (q (q (q (w 0x36526cdc5f70302 0x366a6c1cd831b2e 0x23926cac6210c3e 0x27bc2ba88cf0a52) (w 0x2d726cdc0f70a0a 0x359c4f7887501ca 0x674294885d119e 0x222c4da85f711ca)) (q (w 0x365c5d588db1b36 0x23ec310824b07c2 0x188c30f83850e3e 0x360c2fa802d11e6) (w 0x187c01688f30c42 0x359e0c0873e936b 0x7346cc4d839116 0x34763a58d1c9b2f))) (q (q (w 0x20fc13784ab1955 0x106a137c8c103fe 0x186c03681bf0662 0x1fac140885d0663) (w 0x187412588f9095a 0x26d44608d910c42 0x366e1db8d849957 0x17fc42e81b513ae)) (q (w 0x23cc4608cab0506 0x114422a89b5005a 0x242446d4cab8896 0x23ec1f08cab07fa) (w 0xe1401688f30e3e 0x32ae44586230c3e 0x188430f8d670bf9 0xb4479871f11f6)))) (q (q (q (w 0x222c311861f070a 0x9bc6c84cab9956 0x17f41f083fd1182 0xb447986210c3e) (w 0x15d4137859e9acf 0x187c1c2871f11f6 0x1843a04d9d8c46 0xfcc42e81b50f26)) (q (w 0x367420786090c02 0x1d4c271804308fe 0x15d4283850514aa 0x360c6b388db01ee) (w 0x92c4458cab1a6a 0x23cc38f88fb0da6 0x188c30f8385005a 0x26d4225845108aa))) (q (q (w 0x5445cc887480c3 0x2052283c1b91362 0x92c28381810722 0x23cc38f88fb0c3a) (w 0x188c30f8385005a 0x1824300885d036a 0x23cc22a84510896 0x6045144391805a)) (q (w 0xf8414085fd10ba 0x9bc5f28d910fd6 0x92c2ba83911182 0x23cc38f88fb0c42) (w 0x188c30f8385005a 0x20c4d8887484df 0x1b44608601036a 0x6040e6885d037a))))) (q (q (q (q (w 0x92c137810f1ace 0x23cc22a84510896 0x141c0da426f805a 0x6f403688c10c02) (w 0x92c0c081cd10ba 0x23cc22a84510896 0x363446d4391805a 0xf841fe842f0856)) (q (w 0xcc4460442b8da6 0xa3409b842b0663 0x18740fe81f70496 0x17f41f0826f11ca) (w 0x1c7c47d86210722 0x187c1c2802d11e6 0x279a137c85d0c46 0x6d452481bf1afa))) (q (q (w 0x9bc14385ff0c0a 0x23cc1c2824b10ba 0x112c2288455005a 0x3642137c061136a) (w 0x23e4146c8c1095a 0xa041418609198e 0xe442fe83e104de 0x112c2288455136a)) (q (w 0x23cc03086210c3e 0xa346634061805a 0x114422582810c12 0x9be01688f308aa) (w 0x2174310861d0661 0x27bc27e88ce851b 0xff4217842511b6 0x1b14072826f051a)))) (q (q (q (w 0x17f416d82e107c2 0xe5c310861f0496 0x1841c2868f11f2 0x21d2198c02d11e6) (w 0x6d44d8839193c6 0x28a40a888c10c02 0x6040e6885d0372 0xe5c1c9824b0662)) (q (w 0x1154030802d11e6 0x3602198c44b08a2 0x11540da815102ae 0x17f2212c4510896) (w 0x188430f81d3085e 0x10ae2b2880a83a7 0x74c283c87501aa 0x13dc49288da83a7))) (q (q (w 0x17f457383e107fa 0x74c46780dd10ea 0x6d421281b90302 0x188430f824b0c02) (w 0xb447983970726 0x222c225845108aa 0x74e030885d0662 0x28a40c08a610519)) (q (w 0x92c42e81d31182 0x23cc34786210c3e 0x9ba0e9c061005a 0x23e40e981cd14c2) (w 0x184310861f0d1e 0x364a0e9c02d11e6 0xa0c66388f9095a 0x74c310861f0502)))))) (q (q (q (q (q (w 0x114422a802d11e6 0x35dc43a426f8896 0x54448a82b50bae 0x1b40de81bf0302) (w 0x187c125826f10ba 0xe5c1c986210c3a 0x112c228845500c2 0x9be0e9802d11e6)) (q (w 0x187c31081d30bed 0x361a146c02d11e6 0x233c4f780e516ba 0xf845d588db071e) (w 0xcc6310861f0bea 0x6e40a881570721 0x32140d38331036a 0x92c42e828d0302))) (q (q (w 0x1841cb839303fa 0x74c13788c1070a 0x114422a802d11e6 0x3dc50540618896) (w 0x6741f0888b051b 0x1b5c2fb85f50302 0x187c3108bab11b6 0x9bc46080610663)) (q (w 0xb601688f303a6 0x1752030c32f1ac5 0x7dc0e9c5d719fa 0x69a137c6210c3a) (w 0x1824145438580a2 0xb40fe81f70c0a 0x10f4268828e8723 0x188c26c86c68727)))) (q (q (q (w 0x7ac47d43978c42 0x187426a86910e5a 0xa2444f828b0c3e 0x10960fe81f7005a) (w 0x236c1fe8d951181 0x32140d3824b084a 0x187c31085f703fa 0xff46b744259b1e)) (q (w 0x21d414f8396895b 0x13de07f8714872f 0x92c4c548158aea 0x26d6016889f1363) (w 0x55c1cb49e791f6 0x233c1c788ed0372 0x15dc205850309b6 0xf8422884ff0dae))) (q (q (w 0x18842fb8181190a 0x12b446d438f8c3e 0x32140c081a7071e 0x10944728d8f0bee) (w 0x217412586210c3e 0x35b443a438f83fa 0xe5e476824b0106 0x92c2c8898b11f5)) (q (w 0x2f9a212c02d113e 0xe5c47284251316 0x1a3c42e824b00da 0x17fc44f83911182) (w 0xb40fb828b071e 0x21721cbc4ff03fa 0x236c1c888c11a32 0x227a1c7c38f072e))))) (q (q (w 0x175a1cbc02d13be 0x7fc0fe88ed1286 0x2b3a256c6210c3a 0xb124a1c6210c3e) (w 0x2cec49246ab8d56 0x335447d49df81ee 0x92c30f8623136a 0x1dba52ac02d113e)) (q (w 0x64c67c8769041a 0x193432786ad0dd2 0x2e843898945007e 0xd343558715196e) (w 0x15ac0d785df0496 0x23b436486d914aa 0x227c30388f90c06 0x567c38f005a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,15772164273),(35,999917878961578119),(39,13825794191),(48,140753260519605),(56,7084310912915574169664),(65,1026920227353051177),(99,255033179546539802133392408580),(103,109408320004134),(113,3099287206958198734852),(135,981902380337037398),(139,9445881505704490721435),(142,981897982156210240),(147,5172633490890096238072543470485671),(148,6375858184),(150,1153061709117513823),(159,531472588476923942),(160,77380476908362391952523436),(161,1044961022799421613),(162,8523620407),(163,125908511531209),(175,10773132750418941878276),(176,10773348923201055662084),(177,10773348927599370608644),(186,8707908163811694452869),(188,463922444504588329),(189,1026915284316102788),(190,1026919682362613892),(191,1026919682631049348),(200,17531416839961858464342022),(201,10847144907794660253702),(202,10847144912193109417990),(211,819750800968704134),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981531652230),(217,1153061708514468047),(218,1026940575633997924),(227,140203907670206),(233,71335183677961894102401192),(245,8523538497),(246,1071983720276877513),(247,2250764014361342476316),(260,1040449725718405270),(270,125355601207437),(288,77077802650529023699435670),(296,4362461201),(300,35738154803217),(304,6510207049),(308,60480052568102),(311,1058473471150293160),(317,7674638256168252833814),(326,531472589483597862),(334,14905230450026009223186),(340,1148542163887808659),(341,837769598330101906),(352,60480052568134),(353,34088551759894),(357,1122326),(375,864794494696226980),(386,1031430430090764457),(388,124258908332187),(389,999917878962176135),(398,125358620573724),(399,574474002033391393989526339718),(400,5192876272810673208979631618916509),(404,1053946228331790493),(408,1058473471284682921),(415,864795044384989340),(439,77380661335251488196714671),(450,819750800968704151),(452,9408812373322977894601),(455,129208119861416),(456,1058474021040496817),(457,326709624420055699159579174282885497979016),(459,15772033086),(460,62126769537065),(461,140203504705717),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(511,579421832775745762476176982148),(517,963883583378350214),(518,1035941177416278150),(530,1058469622457229489),(533,15772327964),(545,224306412503116),(547,923326993851793540),(550,932334193106534532),(553,986377388634980484),(555,119860593524899),(565,586853704731496090487578239174),(573,53332622827535),(598,1058473467928977508),(601,123709488275652),(626,14757823148216879308818),(633,981902380739747986),(635,572008835561562167),(642,51682885550102),(643,15772328116),(645,6510272582),(666,103366375415977),(668,1783478785128644684),(672,67708074096648892068585638),(732,213861857525859),(734,15436906723),(744,70427898945374174727151781),(800,8449626711987856973988),(801,1080994217999302828),(823,1144046262788341966),(824,1080995317645164718),(825,1144046262788145326),(826,1144045712428351662),(846,4362469423),(848,508962288800735305),(851,77380661380308926490812592),(852,1153061708514164909),(853,4686004471159463534630),(887,1837537925454839866),(893,1017933926403367090),(905,69826371108926),(906,572008834085085206),(926,213856219611140),(927,8523276326),(928,216055242866692),(929,572022031244574779),(930,1044961022799356068),(931,213858904293420),(932,222652312633348),(933,224851335888900),(934,945855437886111891),(935,21762140573662811898560516),(937,572017632124526614),(938,3318029),(940,864794494696226853),(941,3318043),(943,3219749),(944,3252517),(945,3285285),(947,3350821),(949,3252519),(951,216057927548972),(952,213861052039244),(953,217707194990636),(954,216060075294796),(955,222105241501740),(956,224854020571180),(957,522476937181208581),(960,222657145061452),(963,129202415255684),(965,3219781),(966,572024230804594735),(967,3318085),(970,3252551),(971,3318087),(973,3187055),(974,572024230804987966),(975,217709342736460),(976,100617462030469),(977,8781695141208258961583),(978,9408924972660920205478),(979,64874877435942),(981,756685010740740136),(983,108312969494662),(984,900800198816596040),(985,954843394345042004),(987,864771401797632064),(990,1143994578694602878),(993,1080944183911415920),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(998,1008886589873487968),(1000,8560329705973458739335),(1001,657604719426961424),(1006,70730683699002957085638806),(1016,140203706032311),(1022,810728206269186100),(1032,855786745887121574),(1034,572010484829003831),(1036,574474000815771167788012544136),(1038,34088551882790),(1040,572019281996062758),(1041,77077654945953351655039141),(1042,77077913385024566320406690),(1044,1058473471150555336),(1046,14026547294),(1048,14966988897),(1050,9445818460807936712880),(1052,1153061708514181295),(1054,140203102052525),(1056,1148550411500036253),(1058,69823878703367138647023751),(1063,47833118335029),(1075,4280099526050402705444),(1086,454900949786730537),(1096,35737685065757),(1106,47833118335026),(1107,64986478234349957720571958),(1108,631420148985217471730276384918),(1109,8523358268),(1110,72846082639502610793832584),(1111,69823350874141),(1112,15302557813),(1113,2353009607533532761797753332678692),(1114,77380661380311127124476073),(1143,1819489987478298665),(1151,4362567735),(1152,4353895523839958990921),(1153,8523620439),(1154,531476438915391510),(1155,9408893426020367302818),(1156,8523538487),(1157,69823140833611887920095368),(1158,9408812373322977894598),(1159,4353895510643671613462),(1160,9408924972111030313161),(1161,8818399451779626819734),(1162,1071984270166614182),(1163,72544293883936524698296489),(1164,1153061708313116883),(1165,67624126308374),(1166,4686004471159463534614),(1167,51682885394454),(1168,531458844581601302),(1169,47832917008437),(1170,47834259308599),(1171,1013428127551529110),(1172,972894631594893445),(1173,1067452075250319412),(1174,1067469667436363860),(1175,531485236082286662),(1176,522473087682773028),(1177,8597047484457519939624),(1178,1085495068914892996),(1179,8560329705973257527465),(1180,559606929959856526646206447656),(1181,8560329705974398525606),(1182,8523368657784919367830),(1183,59380406591556),(1184,140754603049148),(1185,1058473471284535465),(1186,572024229194113079),(1187,55531042119757),(1188,8633945523490613698722),(1189,7822288786995836600404),(1190,77380144655277889508679840),(1191,12818325552),(1192,140753327587507),(1193,69827176415294),(1194,3320765255823988736044),(1195,77077913407565104177053858),(1196,7932928714643804070023),(1197,103366442524819),(1198,77380144655278989490192553),(1199,9445881505702947012790),(1200,8855473082259450224692),(1201,1080983771162443888),(1202,14966071376),(1203,631422266450292380783674204296),(1204,69823350890544),(1205,4685734330490177342700902465847428),(1206,8781695141206178586793),(1207,101167352160413),(1208,7010591510958125162646),(1209,9408893424920318804130),(1210,522474188402360356),(1211,1044936279962443912),(1212,572022030171070526),(1213,950360688727212182),(1214,572019281996005438),(1215,69822679752751),(1216,1144045712428294318),(1217,572019281996062790),(1218,72845197092194933510815880),(1219,8560320698775009566884),(1220,90712930852902),(1221,8523358256),(1222,140754603065566),(1223,19608202258776616674093961422349320196),(1224,287233222569872866044232908836),(1225,1053946228801650850),(1226,522450545815232548),(1227,30226466255621554296102916),(1228,1044961022799618244),(1229,103908211408944),(1230,124258908332210),(1231,124258908332179),(1232,77077913385024566387450018),(1233,531458844581601318),(1234,571992890495377446),(1235,463926291520200745),(1236,8523620432),(1237,495452589698629654),(1238,1126024165750956215),(1239,71335183677961889806721106),(1240,11879309377),(1241,5172593862300327173842513933123734),(1242,15772033151),(1243,124259512500402),(1244,8412616123095850721344),(1245,7584096329),(1246,9445818464106941382829),(1247,62126769553449),(1248,1148555905367113890),(1249,712712),(1250,1237000),(1251,62128917299217),(1252,55531042127945),(1253,12080873557),(1254,1712225),(1255,218254266122244),(1256,9445602263833815408807),(1257,2751643665),(1258,1017933926738911410),(1259,40136872591401),(1260,8412616116498780954676),(1261,8892402627796626964589),(1262,218256749289476),(1263,531472589483655223),(1264,139650191073343),(1265,846777897297813668),(1266,1017928977325973682),(1267,17047576753),(1268,8634116660276118233255),(1269,508960089106333737),(1270,1044961022798503973),(1271,47834460635158),(1272,454910296977907782),(1273,109961632456776),(1274,131951865233493),(1275,101167217918125),(1276,71333560125763489279221905),(1277,92368641007625),(1278,4280131069392286490697),(1279,1826913),(1280,963849490866184201),(1281,3691053063),(1282,9224227824150620070042),(1283,47833118335014),(1284,140754603065534),(1285,4353823453049633685526),(1286,8560320698775009263749),(1287,454892702174330888),(1288,454903698095939622),(1289,1126024165952250003),(1290,531460493849042982),(1291,1013431976379195542),(1292,35738154770449),(1293,1044961022799618212),(1294,118761685950660),(1295,572024230804963393),(1296,69827176357953),(1297,522476937181290532),(1298,9445818464106941358256),(1299,105014636109975),(1300,40135395975206),(1301,14362632343),(1302,69825901289545),(1303,391858251249369095),(1304,5192876272810894574414864539975825),(1305,100066027806774),(1306,5192928278684144909916849378164881),(1307,1153022671824756909),(1308,572024230469492830),(1309,4665518777507808689520197888180360),(1310,14362534021),(1311,631419243840446821342454792354),(1312,8302007728900404797638),(1313,8523409192380991725769),(1314,972895730301067411),(1315,9408965501208202059959),(1316,109960826789897),(1317,531485236082286630),(1318,3691323409),(1319,896317493198864519),(1320,1144046262788087982),(1321,4353895523839958917158),(1322,15772401841),(1323,569516195697485668369336287366),(1324,62126769553425),(1325,12684615745),(1326,140754267111533),(1327,77380144799408473029337248),(1328,1071983720075149383),(1329,77077913385024565917687970),(1330,35062833720452264814215177),(1331,62127306473489),(1332,77378373727311667765043360),(1333,72846414577303799280713888),(1334,8523251547150365376687),(1335,4888635187575354709876354617753776),(1336,463926292795432998),(1337,4353895519990527082518),(1338,77077913371520365246292130),(1339,9408708773487305965734),(1340,846777897163235461),(1341,1148524020133961878),(1342,1153058959735431356),(1343,463918595878494230),(1344,1044962122310688903),(1345,17181794497),(1346,77380661366797577248817318),(1347,1022420481855627428),(1348,108307264643080),(1349,9408852906269715513494),(1350,1085494519158849702),(1351,8523224525002509566087),(1352,9371810781740259516566),(1353,1031425481885761669),(1354,1076461478293684399),(1355,9445881484811622039727),(1356,828762948898250902),(1357,70126220906302428157116551),(1358,9408852906269715611798),(1359,572019282331623472),(1360,1080943079768596521),(1361,828762948696850495),(1362,869295345544569001),(1363,56631627399206),(1364,69826572197929),(1365,463922444504809545),(1366,633902377769042641351234461858),(1367,77077913385045457242562722),(1368,27179327494),(1369,531481385576587302),(1370,8892375604550803497161),(1371,1053948428361777314),(1372,1153061708312854707),(1373,1071984270167023814),(1374,8855301925678172479529),(1375,972895731106103367),(1376,77380661380303427791585442),(1377,8634058124478226407589),(1378,980486596373007170792585642030),(1379,56627600588807),(1380,900819985864597567),(1381,15302295669),(1382,9408924972107674493094),(1383,8671019180362138902583),(1384,9408924972110828724393),(1385,62125158727697),(1386,454896551270432809),(1387,30225949719762040749342724),(1388,77378373727311667630825632),(1389,98414210039863),(1390,12684107824),(1391,3136320334185749331972),(1392,508960089106317320),(1393,65543),(1394,7584096333),(1395,6936804533558808584260),(1396,131957302001829),(1397,968389381894357087),(1398,31131979875570177766735876),(1399,140754602934462),(1400,140203706294494),(1401,4021840617514677665836),(1402,572022030170832951),(1403,103366643876021),(1404,9445818460806795600017),(1405,4899282966),(1406,1040481),(1407,64875347238962),(1408,139652204601428),(1409,140203907334241),(1410,572022030170726447),(1411,7584096335),(1412,7584096273),(1413,954842293423841364),(1414,76774722469722402436710526),(1415,69826908004407),(1416,279253416755404822),(1417,463926292258414633),(1418,69823350833199),(1419,794715),(1420,72844717400281775747604625),(1421,4353895502396998885398),(1422,140203571814588),(1423,864795044451188764),(1424,1040453574143418569),(1425,1639371844329504817),(1426,5192893616968061177324143782051902),(1427,105563585945664),(1428,531458844581347347),(1429,64875347238931),(1430,106115490046133),(1431,8523620443),(1432,292768064330915862),(1433,140754602655853),(1434,869298094457921700),(1435,454910296977907753),(1436,131957302001836),(1438,60480052543558),(1439,103366241173541),(1440,4362526768),(1441,1076422440126906413),(1442,139652271947804),(1443,117110202613788),(1444,117662039064604),(1445,1144034165945630846),(1446,450568),(1447,123707943551004),(1448,62871559003799854209179781),(1449,35737349496861),(1450,8892375605650314944687),(1451,972895731106496609),(1452,140202632290494),(1453,463924642386993193),(1454,869299193969549462),(1455,572024230804963387),(1456,36876591452319023630884923),(1457,26642915369),(1458,495452590638030889),(1459,140203907260589),(1460,77378373745326066475860143),(1461,116561655931045),(1462,4132561614353581309996),(1463,999917329072070806),(1464,3099395317541934088198),(1465,140203907727582),(1466,77077913371529712034717864),(1467,1148548762098712766),(1468,4899397673),(1469,531481387455406087),(1470,531481387656945711),(1471,140203907596478),(1472,522476937315917860),(1473,131404324577447),(1474,59380540940324),(1475,4353895526039519092806),(1476,531481387456012367),(1477,12953510069),(1478,7969961829224622252167),(1479,860252403705200678),(1480,77380661380308928101482672),(1481,522476937315917892),(1482,40134926188580),(1483,1153061708178661557),(1484,106115154485412),(1485,77380661164111953577566384),(1486,64877025083411),(1487,33853944681723146380099628),(1488,69825297129531),(1489,141304357847104),(1490,141295700803648),(1491,9445881516150925017278),(1492,56630687899667),(1493,8781695141208057897161),(1494,9408924972110828986569),(1495,56631627014151),(1496,1022380894336098340),(1497,12684107838),(1498,43985364631593),(1499,3099287206958534279172),(1500,77077913385040508769181858),(1501,53331213451281),(1502,8892398121995291893892),(1503,3691323399),(1504,125354795368533),(1505,999917329072046230),(1506,91820294217736),(1507,22542538571781),(1508,63777782014020),(1509,77077913385040509440196770),(1510,454903699236519941),(1511,463901000940683272),(1512,531458295094239270),(1513,70126220906306276918108296),(1514,8412688192243150422148),(1515,1153054011127464123),(1516,633900866870225203179308826786),(1517,4353927053986092474441),(1518,1824027674583752780),(1519,1783495277937418316),(1520,828762948696850440),(1521,8892384591956164354210),(1522,53332622778385),(1523,140753260757118),(1524,103366442524835),(1525,140202900865202),(1526,999917328869679127),(1527,342313158729703430),(1528,118211795820677),(1529,70126220951332925597876358),(1530,8560262142083443769477),(1531,574473094970082798742581878982),(1532,129207046414514),(1533,77380661420845722727334094),(1534,9445881515601102094542),(1535,69823657410009289765077124),(1536,4624924243810295344893577338691719),(1537,9445881521099398168751),(1538,117658213859413),(1539,631424986680919938290595315886),(1540,53331616145476),(1541,531481387657076783),(1542,4353895526039519092809),(1543,64875548565554),(1544,98531217821736868141146180),(1545,12027664488512367419431),(1546,463906499438460975),(1547,4353895502396998729735),(1548,30829305680793252013326340),(1549,531481387455881295),(1550,8560118005452541853745),(1551,14462814868921438027822),(1552,10846928735012546469897),(1553,7010591510958326538409),(1554,1148538315999994054),(1555,10773389459995748507652),(1556,4362526758),(1557,531476438915366931),(1558,1076486768202145926),(1559,122608969900183),(1560,1058464124227739829),(1561,794711),(1562,981902380739747991),(1563,69823350931511),(1564,77379554490087314904653984),(1565,122604070322238),(1566,8892402629997261234384),(1567,454910296508121096),(1568,77380144830940816776732848),(1569,999919528229519510),(1570,131404995559591),(1571,140203706032318),(1572,62128917299273),(1573,140754603040958),(1574,3800484172986658979881),(1575,531472588476825619),(1576,69826572460105),(1577,8892375604550803300525),(1578,6936804533558808584265),(1579,6510272592),(1580,1062977070912282788),(1581,972895731307823254),(1582,10773348927599706152964),(1583,51682885427238),(1584,9445818464107209556049),(1585,139652338819167),(1586,569510755752662843269804572840),(1587,508966138030923824),(1588,4132561614353581309989),(1589,77380661164113053357637805),(1590,463918595744276488),(1591,5192928278685214803058177340702882),(1592,4280099542544755007524),(1593,77380144848956865694474416),(1594,7969961830873688367239),(1595,6510305367),(1596,77380144799411771564171424),(1597,34088551882774),(1598,9445881516150320775343),(1599,8781695141208057831625),(1600,9408884439714182586569),(1601,9445881521099398504670),(1603,70126147096801536703266948),(1604,1031430430157873321),(1605,1031443076219551945),(1606,72845197092193284243374244),(1607,17047142519),(1608,1153058959399592109),(1609,14362787959),(1610,105011279749170),(1611,77379554490087314904318097),(1612,972895731106570390),(1613,64875347238965),(1614,118761551708365),(1615,35738288988177),(1616,8523276341),(1617,1085495068914892964),(1618,574473397570472581674774593668),(1619,7969961829224420794503),(1620,4899127313),(1622,5838921736),(1623,1130525566757953671),(1624,12684107831),(1625,77380144857966262831538351),(1626,1044962122512498852),(1627,571992890830938160),(1628,1153061706366836926),(1629,680108419080183858),(1630,4686004455216075153430),(1631,999919528296767623),(1632,508967236401635369),(1633,62871706577752443885592712),(1634,17047404641),(1636,569519521424225367597751271558),(1637,633902378027517763353822347440),(1638,12818325564),(1639,999919528296767638),(1640,70126220762173494038659208),(1641,130299711848496),(1642,9408965508355496353840),(1643,105007723020336),(1644,13503584177088541343783),(1645,752166015869927494),(1646,9408708773487305867414),(1647,8523224525002509721750),(1648,105015239254076),(1649,101167352160420),(1650,9445881521099197128919),(1651,14647174191377277050886),(1652,999917878961823879),(1653,62127776063527),(1654,99517749035165),(1655,69822882502617717389164677),(1656,65289853509024612403519621),(1657,9408879915220948369577),(1658,981901280825409620),(1659,1144046262788145329),(1660,2353039319001465177594693394219044),(1661,8523726935),(1663,727944410211952903635519995910),(1664,1040457421293019305),(1665,959366236768223379),(1666,8634089656273023344775),(1667,77380661366799225509478562),(1668,423386197889835030),(1669,51682885484599),(1670,16107044917),(1671,6308946005),(1672,1153051262214217885),(1673,131957436235919),(1674,64877293658194),(1675,4686004479955556556822),(1676,5839069225),(1677,7121271975400583848105),(1678,30830486416546749686530052),(1679,3763527650938809024567),(1680,2140029502323630850052),(1681,1026938924687958057),(1682,16322195845417701916852228),(1683,2393579378499664934468355992248324),(1684,277332120254906584634660798468),(1685,71939646596753318401589398),(1686,1071983720276615337),(1687,8412679160296561352741),(1688,8892402627796626940069),(1689,508967237542551600),(1690,1008926177124515936),(1691,9445818464106941358281),(1692,3320765255821304053764),(1693,1819489987612565545),(1694,77378373754336014173970577),(1695,4353927053983005065238),(1696,999917878961954963),(1697,77379960327461936544841884),(1698,8560118009301034123397),(1699,17047535735),(1700,116558702215221),(1701,14228357173),(1702,4503229787095005882048728666259588),(1703,218254601764868),(1704,454896551270432813),(1705,846777347407683748),(1706,8560329705974398263431),(1707,1783478785128718412),(1708,631424986680973997978596769954),(1709,222854899623056136557652131844),(1710,1071983720074371111),(1711,8781690634857772146857),(1712,9445818462457674080457),(1713,17181794492),(1714,1071983720075411495),(1716,69520245219352135872135336),(1717,8892402627248280846502),(1720,3800484190580187258921),(1721,463904850171043881),(1722,463901001410486280),(1724,56629010030633),(1725,8265123243004034801759),(1727,15772418128),(1728,1058449278874452020),(1730,15772426324),(1731,15772057685),(1732,15772319797),(1733,69826572509271),(1735,129208187412678),(1739,71032988882326760829878310),(1740,1058438276308140070),(1741,1058469614268784709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb444f824b1681 0x76c4a782e09677 0x2cec445819d1286 0xb444f824b185e) (w 0x357a52aca55071e 0x23ea642c6210c3e 0x7dc2fd8a3f159e 0x18840ff883f0c3e)) (q (w 0x20fe1c78c851116 0x187c41f81cd0be9 0xcc241fc38f0c42 0xe3c41f8a550722) (w 0xe3e45683928663 0xaea1c8c3151aa1 0xe4e18782b703a2 0x10aa41fc34b1115))) (q (q (w 0x2b3e6c48a55862e 0x1c92642c02d113e 0x32ae30f86230b22 0x32ac663c35311f5) (w 0x92c642838299fb 0x1e1a642c02d113e 0x1ca42cc478782d6 0x187c311871f0e4a)) (q (w 0x92c66b845508a2 0x227a22ac02d113e 0xb6a66bc02d19c2 0x222c670c2e7053e) (w 0x115447d8cd7196e 0x21d4016889f0496 0x14041614455990a 0xa444524501954e)))) (q (q (q (w 0xc3c29a888b0726 0xb444f88db08aa 0x171a1c9cc8510ea 0x78a22ac20d0422) (w 0xb9c14f89590f0e 0xb9c14f82df0206 0x321443a8b3b1116 0xa7c5f043938726)) (q (w 0x2cee5a0888a8f0f 0xe4c02b81d90f0e 0x227c1258c8510ea 0x354c41f41d9805a) (w 0x92c1c18381061e 0x33921c9c02d113e 0x1de23c3c61f0c46 0xf7a5f0c311062a))) (q (q (w 0x188430e844b0bae 0x335e1db89a6996f 0x9bc52a88ed119e 0xb444f829f10ea) (w 0x339642e833111e6 0x33941a080e505c5 0x1b41c18381021a 0x227c0ec885d0496)) (q (w 0x92c4a74ce5805a 0x359e016889f1aa3 0x187c26a872d0d21 0x339459d4d6d8c3a) (w 0x2cee016889f0496 0x4061f7810114e5 0x1a42539c20d0705 0x2cec46084d30e4e))))) (q (q (q (q (w 0x26d447d861d0c3e 0xb40ec82890516 0x1c7a0ecc1fd03ee 0x26d630f86231ace) (w 0xa7c43a8acf0705 0xd0444f824b05b6 0x7f414581db072e 0x7644da868f03ee)) (q (w 0xe5c44f883f005a 0x1d843b941d9805a 0x346446d41db82be 0xd0438f43978f0e) (w 0x5e2347c61f0c46 0x6fa0bcc1890a02 0x7644f3450180da 0x1240e581aa83b3))) (q (q (w 0x6a402a8c748397 0x15465341a98356 0x33a416c81ac907f 0x1b1c14f888a85b3) (w 0x295443a83810696 0x188431184e70706 0x279e016889f0496 0x2b3e0e681c10bad)) (q (w 0x7640c0857714a5 0x294e19888f30daa 0x764310861d159d 0xa2c396871c959f) (w 0x1acc281856b159e 0x7dc53885eb11da 0xb40fe861f0c46 0xf9c36a81d90302)))) (q (q (q (w 0x294c472833111e6 0x279e46089e711b6 0x1fac529c4ab0b49 0x292c32388f9050a) (w 0x7640c08acf11da 0x23042ab88e50daa 0x279c47d833111e6 0x60412588c11b32)) (q (w 0x14940d449e783b2 0x2cee0f588da8353 0x7640fe89e70352 0x6a6198802d113e) (w 0x188c6b387270e3d 0x1cb44da4ca78c3e 0x329c47d49b58516 0x7dc016828b0352))) (q (q (w 0xf841c741a983fa 0xb40fb8529154e 0x279c0fe81cb0302 0xcc447981d9039a) (w 0xe3e0d48acf11da 0xad44458291027d 0xc3c52a88751aa6 0x92c29288db0706)) (q (w 0x7244f386d50302 0x6a4016889f0382 0x4fe19888f303b2 0x279c09f89cd0879) (w 0x2a9c1f081fd0396 0x6040e6838f11ca 0x6a456788ed03b2 0x6aa09fc33111e6)))))) (q (q (q (q (q (w 0xf8445682891802 0x112c0fb85bf154e 0x72c0c088f3005a 0x4fc0fe833103b2) (w 0x12b46c341a9899e 0x182c21e80550356 0x72c26781a911da 0x233c19881fd03b2)) (q (w 0x154206438f827e 0x7340e085dc915b 0x241ec8d9913cf 0x604125861d0896) (w 0x3006460813f03b2 0x23b46008acf0355 0xe3c19881d903fa 0x1a44e2851e9803))) (q (q (w 0x109614287eb084a 0xa2430b84d51879 0x16fc53888db084a 0xe3c46088ad1802) (w 0x11440fe861f03ee 0x60419888f30c3a 0x23b21c7c02d03b2 0xa2c3238a4b159e)) (q (w 0x7f40fb838f11f2 0x23cc36a81d90302 0x202a1c7c02d0662 0x92c44884258abe) (w 0x3602600c02d113e 0x92c1c18c01061e 0x227c0ec81c10392 0x149c59d4c01805a)))) (q (q (q (w 0x21740de806d1182 0x227c1c7824b0302 0xe3e0ec8c01005a 0xa2c26881cd0879) (w 0xb40fb81a9051e 0x2a9c1f081fd0396 0x7640c0833111e6 0x14b44a78caa8353)) (q (w 0xe3c47d813f0496 0x32da296c02d113e 0x18740e089e707a2 0xa2a4f3c13f03b2) (w 0xa264f382891ada 0x23ec01681fd03ee 0xa2a4f3c52d071e 0x7f40fb81cd0c16))) (q (q (w 0x279c59dc1d9005a 0x7344da49e78a5a 0x23ec0ec81fd03ee 0x35824dac02d071e) (w 0x1e840d64c018e5a 0xf7c6c4800910ea 0xa3c14584d10872 0x2a9c1f089b51802)) (q (w 0x7dc29689e711da 0x7640e581810896 0x4fc19888f303fa 0xb4472838f11f6) (w 0x32ac16c8a8a8397 0x22b41f388db0b22 0x7f40d48aa71182 0x23cc0ec818108a2))))) (q (q (q (q (w 0x23941c788fb0662 0x4fc41441a98396 0x7dc14481a911da 0xe3c47d802d03fa) (w 0x72e0d488ed11ca 0xa2c460872d072d 0x72c0e68b3b10ba 0xe3c47d81a911da)) (q (w 0xb40fe81f711ca 0x92c6cb41a983b2 0x20a446081d90302 0x26242eb413f827e) (w 0x188430e84ad10ba 0x16fc0ec81810496 0x72c567826e8397 0x21d209fc13f1676))) (q (q (w 0x7640e08c850726 0x195c38585a08383 0x8d417a87790f8a 0x19dc0aa83830702) (w 0x70442e828b0372 0x11fc12581fd03ee 0x6a455386d51496 0x4fc476802d113e)) (q (w 0x7640c0833111e6 0x4fe1578382805b 0x25520d4c1571701 0x2a0a0e0c6290c4e) (w 0xd046bc41cb8e5e 0x7661a08922839b 0x604507806110e9 0x1b45da83e10bfa)))) (q (q (q (w 0x181c47688c110ba 0x227c31085ff0c0a 0x187c34b84990d26 0x7de016861d11f2) (w 0x2392137c0cb018d 0x72c47d84991352 0xb430e861f0d2e 0x2d320e5c8f9113e)) (q (w 0x12cc6c4428980d2 0x107c1f383b111b6 0x1a40308875083a 0x133c26a88c10fd6) (w 0x12640fb88f30396 0xb430e861f0d2e 0x3192030c8f9113e 0x309c2e241cb85ca))) (q (q (w 0x1cd403041f78b92 0xf12030c8f9113e 0x30a2147c74b0f22 0x1d1c3da42d98302) (w 0xe3e3a488ee8663 0xe4e0aa8255037d 0xe5e0ac83bf0b91 0x13460c583ef154d)) (q (w 0x23ea296c4a10b49 0x1ccc472872715fa 0x46c0f747b591f2 0xbd41068351055e) (w 0xe0c1c081bf0152 0x266c6b140a984ba 0x97405488fb0d1e 0x133c26a87eb1492))))))) (q (q (q (q (q (q (w 0x1a5c030849910ba 0xb430e861f0f6a 0x1a5c24c8d7f11f2 0xb430e861f0f6a) (w 0x273434a40a991f2 0x187430f88c10c22 0x8c2e4411b805a 0x2ebc05d89cf0776)) (q (w 0x1ed62db86c9021a 0x33446780c90855 0x1ed4031805d139e 0x10ae29685a117be) (w 0xac446d829117f1 0x168c3668a550aea 0x175c24c887502a2 0x183434a84ad1052))) (q (q (w 0x188430e861f11da 0x1d043be44ad805a 0x1074133806300ba 0x2cac1f0897f040e) (w 0x363c050838106fa 0x222c24c84d7069a 0x23cc30389430d2a 0x46c20784ad0856)) (q (w 0x1874228844b0c3e 0x23ec36981af005a 0x23e439988e50e4e 0x1a46cd841e8143) (w 0x35fc24c84d50fd6 0x183424c88c111da 0x28434986970c22 0x187c47c80610152)))) (q (q (q (w 0x1d0a016c02d0c3a 0x60416d4061868e 0xb4554885c8143 0x46e39b8a828153) (w 0x1dca133c06d07e1 0x2d8c3cf442b96c6 0x1146036841e8897 0x2a4256c11b113d)) (q (w 0x36c4cb40a991ca 0x61c4e744d789f2 0x2bf405445758ee6 0xd0412f837a8153) (w 0xc3c08d8c4b113e 0x217401687291ac6 0x241208dc0a911f6 0x46c472477d81e2))) (q (q (w 0x1b6464d411b8b42 0x3ac07a874a8f6b 0x188c1a087248fd7 0x15ac05488fb0c3e) (w 0xadc43a48298236 0x1b6457f8c9b0522 0xda41c683871116 0xe0444f872517ce)) (q (w 0x188c08d856b1052 0xe1e05488fb0c3e 0xda444580ef1621 0x46c2b587250682) (w 0x23ec1c3825f113e 0x187c311885d0152 0x1ca434740a9805a 0x155c3be88ce8237))))) (q (q (q (q (w 0xe3636b88e5070f 0x33f21c3c6d7070d 0x1dca347c4ad0682 0xe04256477d8c9e) (w 0x23941c688db0d1e 0x46e08d8cc6871b 0x182447689fd1181 0x23cc4aa89431a5a)) (q (w 0x1ba4323864d0cf6 0x1c443898ba10d5a 0x96c054861f0da6 0x1e1a347c02d04a6) (w 0xfc0c947878e52 0x1a3c44586ab1236 0x1a7c323876f0ed2 0x6bc38887131742))) (q (q (w 0x94c12d86d30152 0x1e1c47d811b005a 0xe341c388db095a 0x337c206411b91ca) (w 0xe3612d837a870f 0x12b6342820b0d01 0x109208dc5a10235 0x23946c288e501ae)) (q (w 0xcec06b880a884b 0x2a66c380a90a6a 0x188c3838c070e75 0x18740ff81fd0c3e) (w 0x167408d856b0cee 0xd2c1be830f06ea 0x2a6054802d1116 0x7f61cd857d11f5)))) (q (q (q (w 0x2a444f8d870236 0xec50540a9884a 0x46a0ffc0f7007a 0x2dba1cdc4250aee) (w 0x1b1c46082911976 0x1884311834b1376 0x139c016811b0ad6 0x7f444f402d8db2)) (q (w 0x236c618888b005a 0x2a4467811b0736 0x2a44678507084a 0x2a6021874a805b) (w 0x46e0c9876f0ed1 0x7f61a883470eed 0x17721a8c58709ed 0x281a1cdc431084e))) (q (q (w 0x1ab42f444258312 0x3fc48f88a4884f 0x63c08044318aee 0x8c411a85e88203) (w 0x268c0d882b089ef 0x17f2283c29306f6 0x84434345178a2e 0x55c2db89908c3b)) (q (w 0x18861db89308c3f 0x188e3c081550eed 0x1a3e01e80430379 0x11dc342469f87e6) (w 0x1ca457747878906 0xbd410687769017 0x6f40df87490462 0x42c07a83810706)))))) (q (q (q (q (q (w 0x6e453981629053 0x1d2c1f7850890bb 0xe44f748758fd6 0xe60c583ef037a) (w 0xa7417e82f706f5 0xbf61de84f8853b 0x142423e85370f3e 0x1b5c3658829120a)) (q (w 0x1ae406680db09b6 0x1b2c3a489cf053a 0x33406d84db0dae 0x195a01cc5b70072) (w 0x6c45258aa708fe 0x1eec3e28b23170a 0x15fc5d0488b96fa 0x292c32887770886))) (q (q (w 0x222c5918b850362 0x1b5c43a87490f76 0x222e268824d04aa 0x1e7c4c783ed170d) (w 0x222a44fc4db139e 0x1b2c17e803904be 0x36c156803989b6 0x1a3c284488b819a)) (q (w 0xfca347c7eb0e96 0x1a7a1f9c50908fa 0x136c482850908fa 0x1b5c34787991052) (w 0x20a606680db09b6 0xfca456c4db1392 0x1d2c3cc8d0f01e2 0x33406d84db0dae)))) (q (q (q (w 0x230602d89c287e7 0x1eb425a43f387e6 0x275c1f483e30e96 0xfcc59b83b7128e) (w 0x97433b80cd01b6 0x136c4e443f3915a 0x6ec19d8758896b 0x97c02d8043101a)) (q (w 0x11f425a88291a3a 0x136c36b80f10a12 0x343c06680db06ea 0xfce44583f301ae) (w 0xe606680db0071 0x355c3acc9470b49 0x1eb607a89cf0b42 0x15cc02d806d1a39))) (q (q (w 0x1eb44828509021a 0xfcc01c84db0dae 0xe606680db055a 0x215a1f9cd150885) (w 0x35c3fa88298abe 0x110a01cc0391117 0x15cc2b6874b05fa 0x4344828509007a)) (q (w 0x36c06680390f5a 0xe626d86d70d96 0x2b143b981551709 0x273c1a18349069a) (w 0x5e6268817916ca 0x36c23e84b51a39 0x5e45df84b5819a 0x249423e80db019a))))) (q (q (q (q (w 0x1b5c07b890509b6 0x273c6ab882882f3 0x249436583ef05fa 0x1b5c07b890509b6) (w 0x35c3fa80cd01b6 0x34720bcc03902f2 0x136c492847d1392 0x36c36b80f7120a)) (q (w 0x1eb60bc8039019a 0x1eb4456c3e91a3d 0x2494482847d02f2 0x136c36b803901ee) (w 0x5e61978b1e8073 0x203c3fc8a7b0ff5 0x6fc11581948f5b 0x345444f48cf8376))) (q (q (w 0x13441cb82fd019a 0x136c36b86cb0b6e 0x142402181ba913f 0x233a46dc0f500b6) (w 0x1d0428487690216 0x36c26d88db096a 0x5e417748e5819a 0xe4472815101ae)) (q (w 0x227e36b8d0f113e 0x1fe42af85771109 0x343c44f80d71716 0x21d417e83f2913f) (w 0x136c492847d0d96 0x36c36b80f7120a 0x22b425a42fd819a 0xbf6492847d05fa)))) (q (q (q (w 0x3dc48283f389b6 0x212a25ac89f0dae 0x12d401c884d1716 0x157c2bb88568073) (w 0x3dc48280d70fea 0xe636b84b50072 0x6f225ac1e90329 0x317446d489f84be)) (q (w 0x1a3e3b3868f0e96 0xd141be82f90255 0x25612688ef012a 0xfbc46d8c5d0d3d) (w 0x1e0c3c2873d0ec6 0x226217cc68f0f32 0x1bbc35c469f969e 0x217414e82f50bc6))) (q (q (w 0x345404a83830702 0x1a3c5b1875700ce 0x16c68e87490eca 0x36c26d86d70a12) (w 0x1b415686cb019a 0x16c68e84251386 0x161c34f89c300da 0x36c06b80390aee)) (q (w 0x3c4284847d019a 0x25668784db0dae 0xa76403855f11c1 0x1fe4212c55f1109) (w 0x1a7e1978b2d0bc7 0x1bbe0dd8c5d0379 0xcbc18d8b3f0425 0x1ddc2f4865704ae)))))))) (q (q (q (q (q (q (q (w 0xd6c1aa82910d6a 0x6246bc87490592 0x118434f8d1f07de 0x14241e182f908be) (w 0xab434787c50f22 0x136c27c83750dae 0xecc22142138d96 0x161c68a84f90426)) (q (w 0x1a3c284847d01ae 0xab406d80cd0d96 0x6fa109c6d709b6 0x15dc10942f9841a) (w 0xe468780f1012a 0x842098ad68073 0x15dc01c888a8043 0xe636b80f1120a))) (q (q (w 0x2564e5855f10dd 0xe601c821381ba 0xe601c85771a1d 0xc6e30284cf0869) (w 0x1a6a1e1c5e10d71 0x34e2230c6310c16 0xe9a1f1c3b907c6 0x17e22f0c32f0e6e)) (q (w 0x52c100468f834a 0xb7416f836306ce 0x7c5e3469f805a 0x7c01181be8eaf) (w 0x1e0e2af87f88ec7 0x2d7a3c2c769119d 0x82c0df485d8dd6 0x22b631f85da9117)))) (q (q (q (w 0x239637582f50e21 0x23b62ff865b1575 0x28246838369103d 0x207c4b948f3805a) (w 0x1dca47cc02d06d2 0xb8a47dc257049e 0x157c3ff48f991f2 0x182c2ee49059176)) (q (w 0xd3c3b9491f8c62 0xc4c1be4931868a 0x262612a8b529287 0x1ae24c7c7050bb5) (w 0x1fda4c8c2c505fe 0x1c9c47347ad8f5a 0xfa41f1499b8e52 0xc044ab43e38766))) (q (q (w 0x52410d8ac1131a 0xb43788a7d123e 0x1ccc39a88988437 0x26d61b48b5892af) (w 0x14224f3c8871136 0x1cdc47440fd81fa 0x5340a582da93df 0x1cac394889893fb)) (q (w 0x283c4f788a2941f 0x16ec32d8d6a93df 0x29561b48720941f 0x21ba539c1890bd9) (w 0x29ee44288991732 0x2a0e437873310ed 0x295207ec3e901f9 0x21e443188650de2))))) (q (q (q (q (w 0xfa643c88650e56 0x1752567c49919a5 0x3ec5944b118bfe 0x21cc507887681f7) (w 0x347258fc87110f2 0x1a1a591c02507c6 0x16ec5884b2984be 0x21cc49588771623)) (q (w 0xb44834b2d90e2 0x8060168200920f 0x1f72411c02d1045 0xb419447dd805a) (w 0xc8601683208653 0x2ada4b9c02d12e5 0xb44c94ab7805a 0x2ab60168aac9327))) (q (q (w 0x22a2518c02d1461 0xb44b348a9805a 0x3e016800e92cf 0x5251ac02d1469) (w 0xb400c4015805a 0x2cee0168bb88033 0x2f2a5a7c02d17b1 0xb45314b53805a)) (q (w 0x2d7e0168be294c7 0x2aba4d0c02d1341 0xb45354aaf805a 0xffe01683fe94d7) (w 0x341a5c3c02d18dd 0xb44a44bb9805a 0x2f1e0168d049293 0x3562561c02d1585)))) (q (q (q (w 0xb44f44bcb805a 0x2096016882493d3 0x2642016c02d1365 0x6bc01c49918532) (w 0xda45348d689367 0x3c3fe4a69853e 0x2f8e0c281b897b3 0x1f225f3c3490eed)) (q (w 0x1f2a5fcc00f0032 0x30060078019002a 0x3341de88750885 0x1b2c26d80db09f2) (w 0x1f421b4c078dae 0x30c606e8864984f 0xe9c61ec32b120d 0x241c1d043a5874a))) (q (q (w 0xe961d28275065e 0x2f6600c801517b1 0x312e0b486350bad 0x178a62ec4ff18c5) (w 0x35c39586f114aa 0xfce2bb856b07e6 0x318e06b855f101d 0xfce1f98c5d11d2)) (q (w 0xa7262ec55f1395 0x35c109832f1912 0xfce1f980390aee 0xadc41182a11291) (w 0x208e1978be9057a 0x1eaa632c9a112b9 0x3192637c00f0032 0x31961978be90e56)))))) (q (q (q (q (q (w 0x252418286f50281 0xcbc2f0894d146e 0xe841b189488283 0x252456c45e1874e) (w 0x17862f08323156e 0x273c57383bd1aad 0xa440b6889b145e 0x25bc15b82bd10f6)) (q (w 0x36c06687fb02f2 0x30c44d9884d01ae 0x301c499494d89b6 0x15c0ff843b1646) (w 0x224c1f083b10dae 0x136c27c892507c6 0x3dc08680cd0d96 0x14ac4a682e710f6))) (q (q (w 0x13d42ce85730ada 0x30c44d9884d09fe 0x24ce2af8b268a57 0xfcc295894d9132) (w 0x14ae150895e87e7 0x33fa51bc0dd10c5 0x21c0194ad996f6 0x1d2c01e85088067)) (q (w 0x136c06687eb021a 0xb9c01c4ae78dae 0x2b9c22d84429647 0x136c27c80250b4a) (w 0x2a42844ae78d96 0xd2c07f8a0701f6 0x1b0c2ec40a98886 0x180c65a40fb8576)))) (q (q (q (w 0xc4418a8776940f 0x30c606e886e980f 0x15b62b9856d15cd 0x136c06b82fd0bc5) (w 0x183c07d42fd8ada 0x201445d816d0676 0x191457840fb91c2 0x3ec2af880d0d02)) (q (w 0x2a41f1845b08be 0x941f9856b0dae 0x1b2c26d84f90762 0xa7410d89048153) (w 0x16041f180a90e4e 0x15b42b585e3124a 0x13e41d880cd01ae 0x2312054c6cb09b6))) (q (q (w 0x183c3b6819314fe 0xb242ec87490692 0xa443618a2f058e 0x3dc0b6833b0576) (w 0x3ee44788f1101e 0x178c054847d1249 0x35c06683b101f6 0xbf42b684f9004a)) (q (w 0x26cc36b86cb09b6 0x2e1a01cc03907e6 0x201440781490e52 0x35c4b782b913ee) (w 0xe414f8b230ada 0x52415c40398ad6 0x1c9c10d40a9829a 0x86e06e887681f7))))) (q (q (q (q (w 0x84a17ec0dd10e1 0x34d201cc0390ada 0x1984109c5670aa6 0x7921f1c8e7100a) (w 0x281a1f9c2850c22 0x25cc61144db82da 0x16060b68d528adb 0x16622f1cd0111ed)) (q (w 0x24165778a090926 0x472016c9730059 0x8f44c949258aa6 0x131469b87070d36) (w 0x5400d423d8c6e 0x171a4d9c00f0032 0x2df41bf4a2f82a2 0x133c308869886ff))) (q (q (w 0xe601c8d0e95cf 0x181c32d82790d25 0x2e1e00a8c6e9647 0x8025fcc01517f1) (w 0xa7c66f4c2386c6 0xd24129838098df 0x337c3618936990b 0x64a655c609194f)) (q (w 0x161c01c41938462 0x1f2c30489368073 0x32de0ce82da996b 0x22120a0c7370281) (w 0xe46874cbb9716 0x331e18682008073 0x502611c3671845 0x264c4f1414197d2)))) (q (q (q (w 0x33961dc8d5a99a7 0x33a606680db0e95 0x32d61d78cb50f61 0x33f610682050705) (w 0x34b2682c64f0e1d 0x2582683cd0114a2 0x1a0a687c6451a5a 0x181c6534d1f8c9e)) (q (w 0x25ae4b58caa994f 0x19d2655c76b0f3d 0x2d7c1d14d378972 0xc7e18f85f89a73) (w 0x25ca6a9ca510bed 0x355e16d81dd042e 0x20126acc0d7101d 0xf2c21b4d5b81ae))) (q (q (w 0x1a7c5484d618986 0x25ca6b1c29f13ee 0x5a43a24d6782ca 0xfce03e83f28e8b) (w 0x1a5a6b5c65f0bed 0x264c382826d0cca 0x18c430685d69adb 0x35de23483d89adf)) (q (w 0x17da1cec1330739 0x33a42214d7d8c8a 0x36063dc862c9aff 0x8026c1c6b10e1d) (w 0xadc15e82a102ca 0x192c0c685e89b0b 0x15342ae80189b0f 0x36363568cf89b13))))))) (q (q (q (q (q (q (w 0x363e3fb833510c9 0x1a0a6c8c03b0e9d 0x30626c9c68708f2 0x199c5784d958076) (w 0x36662dd8d6e9b2f 0x366e08680690fad 0x36762a5855b17b1 0x6b268fc2531a3d)) (q (w 0x6041644d9f846e 0x33463018cd09b43 0xcc266ec2e919b9 0x24c2198c62f0dd6) (w 0x131434d4da3939e 0x11ae2358c729b4b 0x2f9a3afc75f0ea1 0x308c1cf4be78686))) (q (q (w 0x31ce17482830c72 0x249236ec6dd1201 0x35bc42149018ace 0x55c2e349258292) (w 0x20f641e89069adf 0x124c5774da78e42 0x35a26d4c6f10e3e 0x17ea4e8c2db13a2)) (q (w 0xf7c21c4d698cba 0x36b631c89069b57 0x36be0e3863912e5 0x36c60e38dad1281) (w 0x36326d9c65d0d31 0x1c4c388864f0c9a 0x36b4349471190ba 0x3636557865b038e)))) (q (q (q (w 0x36b61e881770bb1 0xf2456184b90d35 0x175c2ea86f316be 0x25dc4a481e49b6b) (w 0x2f5c35d8db492ef 0x311a6dac63114fa 0x19a42fb4db78cd2 0x36660b68d989b73)) (q (w 0x1d144a489e903bd 0x36ee2dd830502da 0x281e1e8816f140d 0x36326a9cd530bf1) (w 0x308c16d4d8d8c0a 0xbac14f819d154a 0xccc4838db69b7b 0x182c6da4db7956e))) (q (q (w 0x2a965528c229b6b 0x2382230c4cf08c1 0x36fe47388bb1b6a 0x6400780150f61) (w 0x1a4c32f8ab69b83 0x37165eb8b5e9b87 0x4721fcc3f91ad1 0x371e2a58d698ab6)) (q (w 0x36e2591c6391645 0x26624f4c20113d2 0x12e46d949998792 0x18e410b86929b67) (w 0x31fe32e8c7e9b73 0x2ee26e4c2370d25 0xcf6194833d0cc6 0x37226e5c6650d21))))) (q (q (q (q (w 0x8542eb4dc98486 0x2d54100421583a6 0x31626e6c6bb0dea 0x8940924c598bfe) (w 0x8963388a08824b 0x2dc057823b0515 0x8ee3a48c06815f 0x892145c45d15e5)) (q (w 0x1c2c34242259b52 0x373e1298c068ce3 0xd2c1a78ce71261 0x3142a284f299cf) (w 0xa944d6830d018b 0x151602f81bc89e7 0x310a521c5271485 0xb9c6374c438b2a))) (q (q (w 0xfe630283f898df 0x20d20d9c7290365 0x1b9462748358e66 0x208e1758822989f) (w 0x32f2632c2eb18c9 0x53c4924cbd8dbe 0x11863998460924b 0x2e7a63fc60518fd)) (q (w 0x138468a4b9f8416 0x2f6e3708bda9a2b 0xe5a539c6e314e5 0xbac1d243978d9e) (w 0x5061758140874b 0x17826c3c6e31b0d 0x15f44e345e185d2 0x36165f48d84938f)))) (q (q (q (w 0x277a19ec7270679 0x1b7c35549df8dca 0x40637281008d57 0x29a2295c29f0a55) (w 0x1cd46394a6985ca 0x36ee3018dba98e7 0x1722537c46114dd 0x1b940ff4dd18d9e)) (q (w 0x1b963698d1683ff 0x256a43ac6e110e9 0xf40104d178676 0x50619781408043) (w 0x6a26ddc2eb1b75 0xa2c34246d18da2 0x12e433286988517 0x375635f82e29ba7))) (q (q (w 0x1a0a6ebc60b1269 0x11bc4a04dd98422 0x377606b87f29bb7 0x15a411c853b0e45) (w 0x18c4305823d0d26 0x29f44c986631082 0x5ea11ec7270de2 0x35c3fa4841801e)) (q (w 0x378606f87f89bbf 0x201a6f1c0df1011 0xc041b84de581be 0x202219fc33f044a) (w 0x94c3bc4de781ae 0x264c6c24de984b6 0x2d9c4b981c69bd7 0x28863738a209bdb)))))) (q (q (q (q (q (w 0x1086210846307b1 0x1a426f7c3530e25 0x29f426789930cc6 0x18c43788727047a) (w 0x37c638089ae847b 0x25ca57ccaf90fcd 0x2c8e39381c71646 0x2b46591814f15a1)) (q (w 0xe0c12589cd0d35 0x211c32d85f69647 0xeba6f9c14b029e 0x37d600a8019001e) (w 0x37de36182a513d1 0x37e60ce897305b6 0x2212683c2451a0d 0x15943ff4dfb909e))) (q (q (w 0x153c2b08b869bfb 0x38061b48da89bff 0xb7a190c1330641 0x3472701c14d0296) (w 0x27fc6414e0588fe 0x68c1004e078de2 0x382e1268b149c13 0x3836399872711d1)) (q (w 0x373e1be8dcf0701 0x156c67a4e0f83fa 0x18044c34e118a96 0xf4c2ed4e138b76) (w 0x8e41004e158c7a 0xa0c639869a8473 0x153c2b089b298e7 0x7f270cc5651c2f)))) (q (q (q (w 0x2e7c2e34e1b84b6 0x16ec0b78a0c9c3b 0x38862af88009c3f 0xeac49b4e238aae) (w 0x341c6964937875e 0xc4c18c87769a0f 0xdf470d83829c4b 0x389e62488689c37)) (q (w 0x383c70d81e9180d 0x38a612e81be9c1f 0xea209fc13f037d 0xf4c22b80150032) (w 0x7ac4ab4e2b87ae 0xe471188049c5b 0x15944024e2f8aca 0x38ba719c5571c63))) (q (q (w 0x1d043c24e2f81aa 0x38be6198e2e8f0b 0x388c71acc331191 0x38be06a80391c5e) (w 0x106a71bc7890789 0x16c7024e3988b6 0x434282875300da 0xe42ab886a8ea7)) (q (w 0x38ee15387bc9c0b 0x232271ec5571131 0x301c1c14e3f9c46 0x1d243a7826304a2) (w 0x390e2b38cf49c83 0x3312720c03d1c81 0xa4c6d04e4589fe 0x391e2b08bd89b43))))) (q (q (q (q (w 0x21ba702ce2f1c09 0x38167178e051866 0x1df2723c54f1c8d 0x128c34386850c56) (w 0x268a315c79f11f6 0x2b523bec35d0306 0x1f7247dc1571446 0x5ec15d47dd9846)) (q (w 0x39262a789049447 0xa5c5b84e4b86d2 0x36c66db8db09c9b 0x2e12727c4870d2d) (w 0x2c744038625055e 0x3946378830f14fa 0x183470b86610d25 0x56c0634e178c62))) (q (q (w 0x342c15884f706aa 0x32c70b88070b6e 0x3542bb8e5101b2 0x159414986cd0dae) (w 0x3544044e178506 0x35470b87f49ca3 0x1e9a70bc5651ca2 0x394414986d70312)) (q (w 0x2c6a70bc5651c2e 0x15943fd4b1b8526 0x23e270bce1701aa 0x5340a5881b1456) (w 0x241c41241f383e6 0x241c48248258666 0x23e658e854f0c72 0x7cc2ce84ff104a)))) (q (q (q (w 0x332c2cc41f389fe 0x28ae391854f0e0a 0x393a0f9ce1703e5 0x332e4c68705042e) (w 0x17f4302848d0815 0x4c0a5814f1be6 0x393e36282da9c2f 0x7ca728c6651695)) (q (w 0x159406a880d06ea 0x196c70b8c8283e7 0x36c637887091b62 0x392c1a089231119) (w 0x7cc6d8854f120a 0x28aa0f9c59d09fe 0x241c5af82010cc6 0xcbc1998323102e))) (q (q (w 0x18e46328a228647 0x5340068817163a 0x167419188f8920b 0xc8c53e890509fe) (w 0xc8e37884ff0b3a 0x23e614182eb073d 0x1b1a482c3411a15 0xc5c3fc4a2389d2)) (q (w 0x1aec53e4a2b90f6 0x159406a88049a17 0x238a729c86f1c97 0x124c34b4c6d98da) (w 0x20cc4b98e489cab 0x19846658bb89caf 0x39662c68c829997 0x28244c6856b1209))))))))) (q (q (q (q (q (q (q (q (w 0x34d43308bb9110a 0x20cc2b08b670a9e 0x17fc24c8c6c920b 0x80433286930d2e) (w 0x1b415d81731066 0x1afc37985611a6a 0x36fc53e8dc517ae 0x16fc4198677065e)) (q (w 0x24244424c6d8c62 0x396e66586a89b7f 0x37ee6fd88331cae 0x1dda72bc0d510dd) (w 0x1ad414c88b3040a 0xd2c6078d1506f2 0x8a623982291c4a 0x1a6447184871905))) (q (q (w 0x5440eb81d1170a 0x250415086250576 0x8a44c98deb169e 0x1b5c08681ff1562) (w 0x221407b86f10d92 0x19844198b671772 0x153c2b08d3483a3 0xcbc17582b483af)) (q (w 0x1d22114c149029a 0x1ddc06580d903fe 0xe4408683490686 0xde614980f71246) (w 0x4046c382991a41 0x2e140ac82c9189e 0x5660c485b70dae 0x75a1c8c56b1a11)))) (q (q (q (w 0x23a4419883d1b52 0x3dc0ac4c4f9132 0x37ae33a869682b3 0x2e6a72ec4570759) (w 0x164c6cb4b9b85d2 0x229435b8a7e9b2f 0x20945cd48a581fe 0x62430f4a7f8506)) (q (w 0x397e22f83c08c3f 0x398633b81f310ad 0x36c433b81f311c5 0x30345624db189fe) (w 0x2f6c5388aab0466 0xa540128b71139e 0xc3c56a86b7017a 0x171c22f8625163a))) (q (q (w 0x16dc0ab84d1134e 0x1b3436b87090072 0x2b140f988e0958b 0x7ce33b8e611b62) (w 0xc8c482c90510dd 0x36e447941f383e6 0x21ec31286451282 0x187c5c28bdb0c2e)) (q (w 0x226c0ab86cd0bbe 0x25ca191c84d1126 0x153c43d85991cb6 0x320c0e383411246) (w 0x13fc40f8323113a 0x213c191c1f30de2 0x12644de8bb88c3f 0x212c5ed8c570c8a))))) (q (q (q (q (w 0x195a491c85710a2 0x2aac3df8185181a 0x2dc43a08a7117b6 0x2b5435b80bd004a) (w 0x117c3128941061e 0x55c26889a7170a 0x16dc36b87090072 0x36c440989229b63)) (q (w 0x126457c49238cee 0x15dc62b8be512e6 0x20dc47084ff1c92 0x185c49188bd110e) (w 0x202230fc5df0c3e 0x2b5418b88378aca 0x332c4a0492390b6 0x171c27486251802))) (q (q (w 0x55c14886b517d6 0x216c41d89231112 0x248e36685610b7a 0x28aa57cce0710ad) (w 0x250431c85651772 0x236c3a44a2b861e 0xa5414b802511de 0x55c56a887d0d6e)) (q (w 0x28ac1bd8af90dae 0x71c32d8e170682 0x1c2427f89231906 0x187c42781f30de2) (w 0x381c47541f38646 0x7ce30f81f311c2 0x7ce0f98c331209 0x22ec42b806d1959)))) (q (q (q (w 0x21bc44c8cbb1866 0x34ea191ce2f1866 0x9341c0461f9c4a 0x391230fc61f0692) (w 0x1ac714484f83e6 0x236e1a3894280d7 0x213c475c1eb11d1 0x238a0f9c1f30646)) (q (w 0x7cc6c68905158a 0x7ce47088571066 0x36fa191cc331c95 0x248e437884f9716) (w 0x22640f988e90646 0x37ec0eb41f39866 0x7cc61984ff120a 0x3d607a8752920b))) (q (q (w 0x241447481eb03e5 0x18146d941f39866 0x7cc6368e528ea7 0x2212482cc3310ae) (w 0x75c4198ccb1962 0x22640f986311282 0x8024a1cc33120a 0x296c44c427384e6)) (q (w 0x30cc4a188e9120a 0x28ac5108a7c9457 0x241444c894311d2 0x20320f9c1f31866) (w 0x5e46c749058aca 0x641d7898e82f3 0x153c00a800f1c56 0x12a454449438ac2)))))) (q (q (q (q (q (w 0x28e435786dc931f 0x28ae5f488168dbb 0xcd4402832f1cad 0xe6442b4a399866) (w 0x239c1878a391132 0x36a251ccc3303e6 0x2264700888503b2 0x189447088fb062e)) (q (w 0x313c12f889083b3 0x239c42b86cd03b2 0x20140eb894103e6 0x30cc51c88e90aca) (w 0x26341a0839083b3 0x56447186670e3e 0x5663788a7b01ee 0x97c1c083411b51))) (q (q (w 0x190c101821f02b2 0x7cc473885711c2 0x75c4a0846f0c4a 0x1c7a0accc331472) (w 0x1bc43418645129e 0x7640ac8c4f04be 0x18940f988e710ae 0x30cc51c88e91282)) (q (w 0x56406a892282b3 0x30cc7188c331132 0xe46510870683b3 0x2ac4002800101e9) (w 0x1a0c54f8e250e16 0x18941c08e0b0706 0x56451c839104be 0x215c0f988e703b2)))) (q (q (q (w 0x3d66198e311866 0xe0c1be825b17cd 0x2b54726887c82b3 0x19241f6892e83b3) (w 0x16c43a8d1c83e7 0x1fac284810d0192 0x54462c439181a6 0x1acc56c850490eb)) (q (w 0xeb247dcaab07ce 0x32147124923802a 0x223a510c78102b2 0x8cc60f45e38bc6) (w 0x28e65ed8a710eea 0x2c8a0acce2502b1 0x1c9c538ca7d061e 0x21e453dc6310de2))) (q (q (w 0x28865728a209513 0x2b1606c80cb0e95 0x2b6630783cd0871 0xb9c19c856d1325) (w 0x1cd447c456d853e 0x261a552c32f154a 0xd044fe4af98c1e 0xb9c187856d06fa)) (q (w 0x9c2e245358a6a 0x1bc43188a709647 0x1984243898c94e3 0x249453e89431ada) (w 0x1c9c378867702da 0xa8448b86c6924b 0x245e37889e9064e 0x250e4bb83631021))))) (q (q (q (q (w 0x25de709816d1c09 0x38325dcc3e713ad 0x155c61980f51c5a 0x27bc2c386dc97d3) (w 0x161e61988bb01ea 0x97c2b288911009 0x215c4378c3311ce 0x30cc47188e70b0e)) (q (w 0x15ac66a46dd97d2 0xa7c5f584d91556 0x35c45ed88850c8a 0x1bc447185bd11c2) (w 0x54438085dc97b7 0x1b45dc81bf0762 0x97c39d86dd17b6 0x239c45d858706ea))) (q (q (w 0x30cc47180f510ae 0x161e2ab8be90c32 0x215a36ecab11c49 0x2f6e619873b8aae) (w 0x1dda60fcd8b13dd 0xc6427b8c4f9562 0x20141c183810626 0x134460f825f0aca)) (q (w 0x3d436b88e10b6e 0x2fa45ed8c3311ce 0x58c5638ab089a3 0x192c71287730ec2) (w 0x307e60f88e68c97 0x18bc27083910f75 0x3304341845d15e6 0x192c12f83830632)))) (q (q (q (w 0x34c1c183130632 0x11cc60f825f1122 0x16fc2b281d7100a 0x1b5c07a88e709a2) (w 0x2fa42c3840f1866 0x10d21c8c55717b6 0x238a025c43f0096 0x30cc1c884d18aae)) (q (w 0x221448488e88723 0x395c4198aa518ca 0xe4444c8565100a 0x23a22c3c5571866) (w 0xc8c43788231b16 0x30cc47383911866 0x38f22c3c5570b0e 0xdf22c3c5871866))) (q (q (w 0x74472b464b862e 0x23a42b281d7100a 0x74661988e11c1a 0x224625c84c5001d) (w 0x161c2ab81eb03a1 0x18c5e64aa58722 0x2f36012841a95e7 0x36428280cb1c81)) (q (w 0x34925edc0f11386 0x2fa6525892f07de 0x2fa260fc4e31855 0x16dc27b80cb01b2) (w 0x13843508caa97d3 0x15ac5ed8aab11f6 0xde45f486450e4a 0x23a437886d703e6))))))) (q (q (q (q (q (q (w 0x2ac40ac41f38682 0x1f32350c10106f3 0x1e8450982db0336 0x1a8444282e7053e) (w 0x7cc4378565100a 0x6bc36b834109ee 0x30cc47486f10b6e 0x361c3508e3083e7)) (q (w 0x38c2350cc330b6e 0xada47dcc330c96 0x21bc173829f0ada 0x7cc350888511f6) (w 0x30cc41988e711d2 0x16f42c38aa50aae 0x155c47041f38722 0x161c0f58c3303e6))) (q (q (w 0x21bc1978c8883e7 0x161e61988990646 0x634350c3791c61 0x30cc36b8101051a) (w 0x15b42c0428d87ce 0x16d46c386a091f7 0x40414688bb15f2 0x249447388fb110a)) (q (w 0x21bc0b685871066 0x161c4758c330646 0xe440f985571866 0x94c1458d1e8203) (w 0x30cc26841f383d2 0x1b0c5f941018202 0x27bc4278e048517 0xa36619889901ea)))) (q (q (q (w 0x23a2191c3631409 0x221448488991046 0x22641468e051b7a 0xa3661988330202) (w 0x2ac21c8c45503dd 0x1594402861f177e 0x5ea268cc3310ae 0x339c1718203147a)) (q (w 0xbbc0a881b90302 0x270c1c0805b0682 0x221414f837509fe 0x97c7028add09a2) (w 0x4042ef88e91336 0x30cc146885701ea 0xde2268c28d03d6 0x239c0868c8503fe))) (q (q (w 0x134414681d101ee 0x359c16d41d19866 0x67414f856d056a 0x23a40e8888505ce) (w 0x134461988330202 0x38c414681eb1c0a 0x18243e841d19866 0x155c0e841ff8d82)) (q (w 0x213468c889283a3 0x13460ce8ce0851b 0x30cc45d8d1910ad 0x22646dd8e048b0f) (w 0x30cc41981d10202 0x175c48b88ea8d43 0x38146cc816d09b6 0x161c30187450d42))))) (q (q (q (q (w 0x7442dd8c331066 0xf5c2ed44db8202 0x155c26d458782ee 0x25dc38080f489b7) (w 0x16ec30083cd0baa 0x155c0e8810109b6 0x2ca42e181be81eb 0x406254825f15c2)) (q (w 0x14620e8c9790e21 0x291c35e85910a4e 0x170e17381de89b7 0x5ac1738d570579) (w 0x3742350c29f033a 0x148c28c4701876e 0x197455d471189ce 0x213e06c89ce8fa3))) (q (q (w 0x175a2bac1830ae9 0x6e42f481510b6a 0x11dc359850291d7 0x1540d345039836) (w 0x2ff20d3c5f70bea 0x22ac46f48fb8e52 0x249607a8896922f 0x2fb420e4977912a)) (q (w 0x53c3634979821a 0xe4436499b829a 0x3544014a0590d6 0x3d46a48a04948f) (w 0x1a445b4aa58072 0xe43d94abb8fc2 0x2be64178add81ea 0x2ca600b800d0026)))) (q (q (q (w 0x2a9627f82ad1549 0x14625edc557118d 0x3547114be987ee 0x155c5c58bf390d6) (w 0x31b61db8b929857 0x1a5a644c4270e1d 0x1b4c46f4cab891e 0x163c2938be8995b)) (q (w 0x30ac5c589ca97d3 0x52c7044c2b8abe 0x2142658c5bb0bfa 0x341266ac9fb1492) (w 0x163c61c4ce186c2 0xffc18d4c398a4e 0x3c4b18c010752 0x300629380150032))) (q (q (w 0x3476087803919e9 0x347e28c86c10bf9 0x1f2264bc58f192d 0x24f2692cc2b1942) (w 0x50249ec527020e 0xd7c6bc8b870b52 0x34ee61587c90a96 0x34ec6abc1070a3d)) (q (w 0x1f2c2938d250ffa 0x1ef42268c2b127a 0x21aa49ec54b07fe 0x2fca692c6cb0d9a) (w 0xcbc2af89cb0aae 0x10f41ef85cd0e0e 0x32bc5f9c047086e 0x2f1c00a858f0aae)))))) (q (q (q (q (q (w 0x149c2a583ff127a 0x41c493493d8e6e 0x2fca69dc01308ae 0xeb45e380150b1e) (w 0xffc49e86bd09ce 0x149c2a58c2b1a76 0x3c49ec55b0e6e 0xffc6ab4bf38032)) (q (w 0x5400c800f0b22 0x152c6158bf308ae 0x20f41ef4d578a4e 0x13bc0838d3b0012) (w 0x152c615838915de 0x149c2ab89270b1e 0x41a69dc7371aae 0x30ac49e8d678012))) (q (q (w 0x13bc5f44d6d924e 0x10dc69d8d6d1ae3 0x355c29383f7096e 0x199c20185f49a77) (w 0x41408183a89aaf 0x362e00f810c9adb 0x782405c5911015 0x36360b785d90056)) (q (w 0x1564768055141d 0x1af43738c3b0a35 0xec01e85ea941f 0x2ebe5d7810d1877) (w 0x43414c803b1a41 0x2cc416382c31b16 0x1462598c6d91656 0xeb428c4d8f8d8a)))) (q (q (q (w 0x202c3de4d998756 0x22026d8c341069a 0x225a6d9c8830072 0x36ee4bb8db98072) (w 0x18be3bc87bb0c5d 0x7723bcc2a516bd 0x4b428247bb82ce 0x15fc555412d9356)) (q (w 0x3d4464457f89c2 0xcbc6c24aab8072 0xc143094d8585d6 0x7740f182831292) (w 0x1144424461385d6 0x252643589d910d2 0x36f60a5814f0bf1 0x2f626dfc82f07fa))) (q (q (w 0x28126e8c5970b2a 0x1dba6fdc86d01ea 0x18c462c49919322 0x3826273899a9c0f) (w 0x53c0a58013063d 0x38263788e08863f 0x175a709c59115e1 0x106270bc14f0292)) (q (w 0x176a1f2cc1b07ca 0x1c9c53e463d8c7a 0x12541204e298de2 0xfac2f642418922) (w 0x261a248c6e3031e 0x38b60a781490c16 0x28ae40b832f1455 0x286e0a781491435))))) (q (q (q (q (w 0x1d0a720c6250bb5 0xfdc5ab4e4586ae 0x139c4dd88270a4a 0x5c0068add0f8e) (w 0x153c22b4e498026 0x1e62724c5611c92 0x33b440b4e4d99d2 0x5240a680dd1bba)) (q (w 0x17a460985e699db 0x3776676882a9827 0x164450b4e499c92 0xe0c18782ba942f) (w 0xaea729c149029a 0x1f2272bc149029a 0xae41be82e71b62 0x97c4098e57061e))) (q (q (w 0x20cc0a4814d1ca6 0x4c56e87c71c92 0xaea6d8c00d002e 0x5346d8881f065e) (w 0x3456e4db18292 0x1fca729c013002e 0x37441547f38abe 0x5c0068db10ffa)) (q (w 0x394c3e38e090026 0x394e00b800d0026 0x1ff47298ca1108d 0x4c00b800d1b62) (w 0x395c61587c89caf 0x5c0068e491066 0x192c3f94e578026 0x1edc724883306a6)))) (q (q (q (w 0x36c43fe8e53108e 0x4c00b800d1cae 0x35c2af89b28fe7 0x114c2c887110f66) (w 0x1fcc223844d0756 0x146441884369b63 0x1ff429a87c89c93 0x148229ac0dd1662)) (q (w 0xeac29a80e513fe 0x97c3d5825b075a 0x11346d88d350702 0x14d63f98453088e) (w 0x370424c8525184d 0xeac1d489bb0b4a 0x111c2268db11a6a 0x14d43d987f308a6))) (q (q (w 0x97c3d58a590fa6 0x31243d845358702 0x148428e856b0a4a 0x309e3f983ad0756) (w 0x394e29289bb0f61 0x2faa29ac34b0a69 0x14d43e48e57853e 0x14d63f983ad075e)) (q (w 0x11346d88e531a69 0x1fcc6cc8453088e 0x396e06e87b29ca7 0x394e29a87fd1ca6) (w 0x143c06e84fd0f65 0x1fcc1d683a91ca6 0x396a729c5350ffa 0x11346d88d35184e)))))))) (q (q (q (q (q (q (q (w 0x14d43fe8453088e 0x2cc229ac7f31ca6 0xe04613c25b01de 0x14d43de8db1869a) (w 0x1f2c3228d5e9ca7 0xeac1d7897d0e26 0xe0412f87ab0fe6 0x1eac173896e9abf)) (q (w 0x35c12f87fd1366 0x148c3d9898b01ba 0x15ac6cc857d1a6a 0x1fcc223844d08a6) (w 0x394c3e485350f7a 0x39841a98d5e9cc3 0x394c3e485350f7a 0x357e1af87c88a6b))) (q (q (w 0x394e06680db0e91 0x17e42fa82430ce5 0x398e07282ca9cc3 0x39963cf87951825) (w 0x14d408e8c2b1abd 0x1fcc2238453089a 0x111c2268d7b1abf 0x34d42d087f308a6)) (q (w 0x114c223844d1abe 0x35c00d4d5f8fe6 0x399e2ab87b30abe 0x34d43698d5f0f39) (w 0x114c22684471cce 0x399c6bd479d8fe6 0x1fcc229844d088e 0xa7c35587c89af7)))) (q (q (q (w 0x19142fe86c70302 0x35ec4be87130f96 0xeac1d7879d0dce 0x1e763f98d5f075a) (w 0x1e763ce80dd0ff9 0x114c22685570b35 0x1fcc3ce87b30e12 0x34d462887b09abf)) (q (w 0x357c28c87110a4a 0xeac229879d0f66 0x1fcc1d68447089a 0x43402b8e488f3b) (w 0x34d26afc51d01ca 0x11342b585910b42 0x1ef43f9844708a6 0x26d40834d7b8f3a))) (q (q (w 0x114c2268535023a 0xeac6bd8521088e 0x1e743de87f3075a 0x1e7456e810e8f3b) (w 0x1fcc2298447089a 0x17d40ce861a9af7 0x162c1854e498bfa 0x1b1c2a380189ccf)) (q (w 0x176a734c5bb0806 0xc22735c2b30dfe 0x288a184cd0309d6 0x12d40b14a238dee) (w 0x1cf43a4875d0eda 0xfc01180f701d6 0x1b451481bf021a 0x32c3a040eb84be))))) (q (q (q (q (w 0xdfa25ac5b7175e 0x76a1bfc5b709ee 0xbfc45981b7040a 0xc1bf838306fa) (w 0x7ba0dbc6c90b6e 0x6dc17d84551816 0x32c05e86b90a6e 0x2f636485b7021a)) (q (w 0xc0af875f00dd 0x188427c4003800a 0x100c3e840058d9e 0xbfe12f8d32836f) (w 0x2d121bfc5d109f9 0x122c05644f781aa 0x18cc2ea448b816e 0x1a7c15282008a6f))) (q (q (w 0x80418382e28ba3 0x2d541538a13033a 0x51c46946218206 0x14ec2468e2a8ebf) (w 0x1f462738bff0a3a 0x22ce2fa84930a31 0x21e2736cc4911f9 0x1e7c0b689cf0196)) (q (w 0x174250857110c2 0x362c2d285a100da 0x3943af88c5021a 0x5b403688609cdf) (w 0x203c06a8879021a 0x9847374e718ab2 0x23140728e7111d2 0x2182737c8d30ebe)))) (q (q (q (w 0x106c34a806d050a 0x23f428f83e1091e 0x16844dd84990ad6 0x1fbc2a78e2b0b4a) (w 0x147a5ddc3b11776 0x2312738c48f0926 0x1d7c1bf85d31776 0x234c27384fd1cde)) (q (w 0x174c2ab88e88ba7 0x1b45e745d391a6 0x234c27d85d29777 0x273c02e8ae2979f) (w 0x17401f810c95c7 0x39bc065884e9cdf 0x179c11986570f82 0x303429083e10bd6))) (q (q (w 0x5b443c85a10ad6 0x2602427c67709ce 0x12642908695048a 0xb8c2d085a50ad6) (w 0x6040c4824b111e 0x139c0a881bb0a02 0x213c430806d0d86 0x16d458888f71a8e)) (q (w 0x23a45e786310baa 0x231446985d30a46 0x26ec47e484f8ebe 0x1d7c462884f1303) (w 0x234c2e9852311d2 0x9405d828e909f 0x1b4563841b021a 0x1834290886107c2)))))) (q (q (q (q (q (w 0x168425088fd0ad6 0x139c0a885a51376 0x23a43af88c50b7e 0x234c42785d30a46) (w 0x2f3e0368978851f 0x39b443084a90ad6 0x30362ff860311fa 0x213c606828f11ed)) (q (w 0x23a43af88c509ce 0xa3e46985d30a46 0x231414780e515f5 0x40c586484f8ebe) (w 0xe8c6338ba4961b 0x84410382810266 0xd2c18780c71146 0x26541a082f506b6))) (q (q (w 0x2c344478c9b0526 0x1a403180cb0fde 0x1b3406a810d101e 0x21840b6816f10f2) (w 0x23140a886d5109e 0x174c29188e90ebe 0x31e14780e511a6 0x21e42fc86d91b41)) (q (w 0x3940b686030bc6 0x16ec2e9828f0a22 0x2182063c0c711ee 0xa3c07280c715f6) (w 0x2312063c75f118a 0xc427e852515f6 0x139c27f808302fa 0x2902147c0e510c2)))) (q (q (q (w 0x139c64e45d38806 0x2d2a3afc5230bc7 0x148c2e9875f0a92 0xa3e273828f11d2) (w 0x54427e83b112e9 0x23dc47886c909ce 0x203a147c523051e 0x13dc43c475f81aa)) (q (w 0x29064308d23109f 0x23da147c28f11d2 0x31c5204c0d92ea 0x2ffc6064a4191a6) (w 0x15545614c67908e 0x544633858f0b16 0xec429188f10d92 0x290447484b30062))) (q (q (w 0xa3e46980c7051e 0x3032259c03117a9 0x23c4364853b1642 0x1b240a88c0c9483) (w 0x7142fd4bd591e2 0x18242438493087a 0xffc5618bd51642 0x211c25983c71482)) (q (w 0xc41d884e702a2 0x2c41238672838b 0x17f42fc82810c0e 0x303c47b81811146) (w 0x1ad42da85b70f4e 0x15c03485c90fde 0x14444478c8f021a 0x1b2442380e51ada))))) (q (q (q (q (w 0x2e43de44878762 0x39bc11884091832 0x1e9c57f85211b16 0x16dc47b859b01de) (w 0x54436c85c90d6a 0xec40d786c909ce 0x1b2460644b38062 0xb8c17483729483)) (q (w 0x10243de82a719be 0x5fc29081f103ea 0x29040ce8c6f0b36 0x118c24384b3111e) (w 0xf6c222844908da 0x7142928523118a 0xec447884e702a2 0x234c063828f0062))) (q (q (w 0x118e52088f0838b 0x71646981c51439 0x329c66f84091c75 0x39b42048aea88db) (w 0x213a236c46d0f7a 0x121e6478d4718de 0x121c586816b109d 0x19ac5a54487991e)) (q (w 0x158c2a885fd0402 0xb6c40786c3054a 0x59c43c8c2301aa 0x211c2888b0d02d6) (w 0x11b2259c19d05d2 0x337c3ee82a702ce 0x231427388470966 0xba429188e90a4a)))) (q (q (q (w 0x33fc20885a488db 0xa7c43c84b50ed2 0x16dc5d783bb057e 0x15ac624862c8967) (w 0xf843a485210f72 0x1ef410185eb0172 0xb7c4ac869f0302 0x6bc2738baf0966)) (q (w 0xed45c285b705d2 0x12d647881510776 0x308c15289710401 0x211c25a81670d3e) (w 0x104c66d44b585d2 0x308c259810d05b6 0x12d40728b0d02ce 0x11b447b84630b6e))) (q (q (w 0x6bc0a8884705d2 0x148c4748525118a 0x1692236c8f1090e 0x15c42d144b3882e) (w 0x273c2f5879f0822 0x12cc08680bb1a4e 0x2e245d783b50776 0x23dc23185b71816)) (q (w 0x25944bc43b591e2 0x31ba209c4130822 0xed4427816b161a 0x54415f846d1146) (w 0x23a429288c5035e 0xa3c0e284870a46 0x2cc21dac8d3018e 0x23fc4f086b508aa))))))) (q (q (q (q (q (w 0x223c3648c0f01de 0x844105838288c7 0x23c4243846288db 0xed446980c7051e) (w 0x12d602e8a0288c7 0x12ce36484b30b91 0x64c3b483550edd 0x1ad42db82c90462)) (q (w 0x12d40d7810d0966 0x54447888c501de 0xed4447852311d2 0xa3c0e28525090e) (w 0x223a0c9c0c711a6 0x12ca316c3b501de 0x18b4163810d0d6a 0x149446281510326))) (q (q (w 0x714243852311d2 0x234c063828f11e2 0xe720c9c3b5111e 0x21e440782eb065a) (w 0xd0460c80cb0192 0x16dc14082c70592 0x1a425987ef0d6a 0x12d40d78d8b021a)) (q (w 0x5440c981e901de 0x148c4748525118a 0xa3c47881c5090e 0xed444788d3018e) (w 0x17e2063c4631146 0x13ac27e41938b76 0xa3e4e987ee838b 0x303a1dacab10c3d)))) (q (q (q (w 0x3d446f44638d6a 0xf12063c8d3018e 0x162c667448788b6 0xbac14181de8967) (w 0x18b61fe831a8c3f 0xe023dcc72d1721 0x18ec6d247dd9262 0xffc1fb800e909f)) (q (w 0x25c6123809e87ff 0x3992520c25f1091 0x33e2561cae51712 0x94c0f74aeb82aa) (w 0xe041be8bd104b6 0x2f5652f8d9c97a3 0x303608281030ff9 0x26be29086c1135d))) (q (q (w 0x272a633c1890e7d 0x8145c04cdb826a 0x337e3648629153e 0xf841fe898310e5) (w 0x349e14c85749a47 0x31023bcc779073d 0x2adc6e24c41898a 0x15545ec4da184e2)) (q (w 0x37162a186c69b4b 0x14f43e880c10d8d 0x1f462dd84e709fa 0x3692154c2a913d1) (w 0x139c2e98da58a92 0x399600587d09c77 0x1b1c33981fb0555 0x150c6e885fd18ea))))) (q (q (w 0x139c41f830b0812 0xf5c27e44498892 0x205c73284490ffa 0x2f62224c5bb09ce) (w 0x11262738449193a 0x22cc2b586011c4d 0x21bc22484030a32 0x21dc2dd84e71c76)) (q (w 0x27ac2098ae08893 0x139c424841380da 0x148c437852510d2 0x17622a1c8770892) (w 0x16ec154816909f6 0x4fb8c06 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,178279083316243392578520743945),(2,454910296508104740),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,3689691127350883926025),(22,77075810226505036154028182),(25,7231862353554427674757),(28,712789),(35,999917878961578119),(37,8560262142083443753095),(39,13825794191),(42,1148550411634647175),(48,572022031244599355),(53,328798509677707281),(56,7084310912915574169664),(65,1026920227353051177),(74,98962489647156),(80,855785096552529959),(84,12349513891),(87,4868293345967529398097962876371080),(94,19608202276109288196864828273848401939),(98,117661972979867),(99,139649050722388),(103,109408320004134),(113,3099287206958198734852),(117,279805280176636783217185554473),(122,1744983),(125,9408924971011048808644),(126,531472590289051655),(128,34155881083305463906639880),(135,981902380337037398),(139,9445881505704490721435),(141,30829748429675369062522886),(142,981897982156210240),(146,8744603462786767626394),(147,5172633490890096238072543470485671),(148,6375858184),(150,77380661420770396583018518),(159,292763116058779656),(160,1013416031178530976),(161,1044961022799421613),(162,8523620407),(163,125908511531209),(172,14905478154053029838877),(175,10773132750418941878276),(176,10773348923201055662084),(177,10773348927599370608644),(186,8707908163811694452869),(188,103908144218140),(189,1026915284316102788),(190,1026919682362613892),(191,1026919682631049348),(200,17531416839961858464342022),(201,1044962122512515238),(202,10847144912193109417990),(211,71939646596776408078729384),(212,4280131070491999248425),(213,1035923583082487942),(214,1035927981531652230),(217,140203907621071),(218,1026940575633997924),(219,8892375605650516533455),(224,34156176249234388490338350),(226,118761551593619),(227,140203907670206),(229,69520355926838176094994600),(230,105010273116201),(232,314472437570318808775186169892),(233,71335183677961894102401192),(235,123159598186592),(236,250089278182088114108220383238),(237,17531343052985563626119172),(245,8523538497),(246,1071983720276877513),(247,2250764014361342476316),(249,314470926191624808760659681327),(251,722992045518114597826852093956),(254,1819524072808636460),(255,1040447525889581191),(256,102266259734690),(260,1040449725718405270),(265,123159128023136),(266,71335183677961894102442152),(269,131953475846229),(270,125355601207437),(274,9445881515601101832366),(276,106115020169379),(284,860289795288826018),(285,19647295310230786880356356),(286,631422266376496412683952103586),(288,77077212323189069018480783),(296,4362461201),(300,35738154803217),(304,6510207049),(307,98530627489892762130653190),(308,60480052568102),(311,255033179546553315131432206340),(313,8892168410377017901201),(317,7674638256168252833814),(324,4899397649),(325,70126220825223339737153670),(326,900825489865367616),(327,1143993478645358614),(334,125351037239324),(340,5172588922933209331470744918704275),(341,837769598330101906),(352,60480052568134),(353,34088551759894),(357,1122326),(364,11207712823),(375,864794494696226980),(380,274745968568901640),(382,125356405981269),(383,4169459609948582846505),(386,1031430430090764457),(388,8338887690853832376467),(389,999917878962176135),(397,72846304040972138493558980),(398,125358620573724),(399,1044962121505898659),(400,633883637574137181230851137681),(401,9224241334949502181530),(404,103915527094429),(408,38387933162753948912042028),(414,9408924949018198687901),(415,5192928280498898716417396277936284),(424,69824827367479),(439,77380661335251488196714671),(444,4169256924873794756614),(447,8597155632980245938341),(450,819750800968704151),(451,4178671614518807011346619657535622),(452,9408812373322977894601),(454,508942496182009901),(455,19647184611749197334495236),(456,287232618106990083076927111196),(457,454899299512557576),(459,454917444138770437),(460,62126769537065),(461,8707894637619850805385),(462,58337681405931764137042065),(466,77380661164108104280064160),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(474,292764215100547078),(481,302093037177455999925646581810),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(497,9408915961055632162844),(498,4353895526038445301828),(500,8191165085933495566388),(505,8892235968219517862033),(508,1085494517682479270),(511,8043748802220925706402),(517,963883583378350214),(518,1035941177416278150),(521,7933045769745772126249),(528,954878033323925636),(530,100066095005750),(531,554007632735428646),(533,382837857251065897),(536,53332152950839),(545,224306412503116),(547,923326993851793540),(548,594281042772646958276701225012),(549,405370700942639145),(550,932334193106534532),(552,43985364615209),(553,986377388634980484),(554,522473088689348653),(555,119860593524899),(560,1085493419378811056),(561,64877830348855),(565,348489191426497603892315798599155198771376),(566,7315398701),(573,53332622827535),(579,11953940565911451246596),(581,7637744768020833730696),(584,495452588758982663),(598,62129789599789),(601,1013430327178879126),(602,4899397639),(616,1040435979809628329),(619,287232315580495373827222110280),(621,77077323003650213278130359),(626,14757823148216879308818),(633,619038331847659695132846284983),(635,139652271947829),(637,5172586446448335823041243364212883),(640,40135395975204),(641,4353895519991265615942),(642,51682885550102),(643,292188910518474554870438731817),(645,6510272582),(651,71939609680768615469858967),(661,9445881505702946971827),(662,6510190665),(666,7932757550916841644097),(667,8892375604550803497156),(668,1783478785128644684),(672,67708074096648892068585638),(673,594281042772642453575347535924),(674,328789163828887559),(694,9408690758538906378402),(698,17531453724441157293981700),(703,572013783632502857),(704,1031427681043259561),(707,8707894651364685815941),(732,213861857525859),(734,15436906723),(737,70124449861227770748911780),(744,58337460022479383659036822),(745,8523409190731657134287),(752,9445602261084029599904),(753,118761685950669),(777,4665449443192947628577975480631432),(782,508950742452011053),(783,72846340790325854235574436),(784,328070754009458673667922133300061698015379),(785,250091091644622525645348741157),(789,980486898678163469707078221865),(790,72846304040972139433107652),(791,4021840609816753848364),(798,1031448573240705188),(800,8449626711987856973988),(801,1080994217999302828),(805,35738289086493),(823,1144046262788341966),(824,4685981953712290521136),(825,1144046262788145326),(826,1144045712428351662),(839,8560329705973257527431),(846,4362469423),(847,7121271975400583823510),(848,631419242253950260463247884421),(851,77380661380308926490812592),(852,1153061708514164909),(853,572008833883758630),(872,486445391383273513),(878,292767513970974726),(882,572017629976780822),(887,88255274414892394825711620),(893,1017933926403367090),(896,454917444139032612),(904,1013431976379195590),(905,69826371108926),(906,572008834085085206),(925,117109263433768),(926,213856219611140),(927,8523276326),(928,216055242866692),(929,572022031244574779),(930,1044961022799356073),(931,213858904293420),(932,222652312633348),(933,224851335888900),(934,945855437886111891),(935,21762140573662811898560516),(937,9445818460256972906672),(938,3318029),(939,2751774725),(940,55531847458893),(941,3318043),(943,139648446742581),(944,3252517),(945,3221561349),(947,3350821),(949,3252519),(951,216057927548972),(952,213861052039244),(953,217707194990636),(954,216060075294796),(955,222105241501740),(956,5192893603971444587754762314080418),(957,522476937181208581),(958,4686004449718382747689),(960,222657145061452),(961,123707272380444),(962,252556090025577527100190015492),(963,62128782958640),(965,3219781),(966,572024230804594735),(967,3318085),(970,3252551),(971,3318087),(973,3187055),(974,968354193227153521),(975,217709342736460),(976,100617462030469),(977,8781695141208258961583),(978,9408924972660920205478),(979,64874877435942),(981,756685010740740136),(982,47153641555681391724101660),(983,108312969494662),(984,900800198816596040),(985,954843394345042004),(986,4161200181),(987,864771401797632064),(988,77077913376038260135559344),(989,55617081735402543207481477),(990,1143994578694602878),(993,1080944183911415920),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(998,1008886589873487968),(1000,4685803661178187157829537433280644),(1001,657604719426961424),(1006,217707664769068),(1013,224855966539780),(1016,140203706032311),(1017,1335409),(1022,810728206269186100),(1029,140202833797310),(1032,855786745887121574),(1034,572010484829003831),(1036,574474000815771167788012544136),(1038,34088551882790),(1040,572019281996062758),(1041,140200686035113),(1042,1148550409084182690),(1044,92369513611304),(1046,14026547294),(1048,14966988897),(1050,1085495068646285488),(1051,126458132217884),(1052,1153061708514181295),(1054,1148543812014432418),(1055,972895731106242695),(1056,68916815426303685291212965),(1058,69823878703367138647023751),(1063,77380144830927622167199917),(1070,69826907979835),(1075,4280099526050402705444),(1082,1085497268072390693),(1086,454900949786730537),(1093,490917101146767368),(1096,1085487370991116421),(1103,508942494772543496),(1106,463918595274448951),(1107,64986478234349957720571958),(1108,77075810226508334890238102),(1109,8523358268),(1110,1031448572636536996),(1111,69823350874141),(1112,15302557813),(1114,77380661380311127124476073),(1120,5838807047),(1127,88859811120683203371794438),(1133,69823350923293),(1138,572022030170824763),(1141,4787223139855379736490607284396070),(1142,1148550411634647238),(1143,1819489987478298665),(1145,9445881514498435940416),(1148,77380144655278989490167977),(1149,9408920467961378750670),(1151,4362567735),(1152,113262583849024),(1153,8523620439),(1154,131955690438684),(1155,1148524020670759074),(1156,8523538487),(1157,69823140833611887920095368),(1158,9408812373322977894598),(1159,4353895510643671613462),(1160,9408924972111030313161),(1161,8818399451779626819734),(1162,1071984270166614182),(1163,1144031958868172860),(1164,1153061708313116883),(1165,67624126308374),(1166,4686004471159463534614),(1167,1085493417768157348),(1168,531458844581601302),(1169,65894242622850079749456004),(1170,117662039932992),(1171,1013428127551529110),(1172,972894631594893445),(1173,1067452075250319412),(1174,1067469667436363860),(1175,531485236082286662),(1176,217707664891948),(1177,123707943723072),(1178,1085495068914892996),(1179,574474000446768720772995268740),(1180,559606929959856526646206447656),(1181,8560329705974398525606),(1182,76775091548746555648524420),(1183,59380406591556),(1184,140754603049148),(1185,70124818809623892112752776),(1186,572024229194113079),(1187,55531042119757),(1188,68916594038340008603680820),(1189,7822288786995836600404),(1190,105559559413824),(1191,12818325552),(1192,140753327587507),(1193,69827176415294),(1194,3320765255823988736044),(1195,141303418191936),(1196,7932928714643804070023),(1197,103366442524819),(1198,77380144655278989490192553),(1199,9445881505702947012790),(1200,8855473082259450224692),(1201,1080983771162443888),(1202,14966071376),(1203,77077913371508819166044296),(1204,69823350890544),(1205,571989053461507392895953584260),(1206,8781695141206178586793),(1207,101167352160413),(1208,131405465116806),(1209,1148522920622260386),(1210,522474188402360356),(1211,117660629762112),(1212,8191322758101015797768),(1213,950360688727212182),(1214,572019281996005438),(1215,69822679752751),(1216,1144046255203950665),(1217,572019281996062790),(1218,72845197092194933510815880),(1219,8560320698775009566884),(1220,35737148137501),(1221,8523358256),(1222,140754603065566),(1223,887271255509114888),(1224,7971279163146842526344248188829734),(1225,103915996954786),(1226,522450545815232548),(1227,30226466255621554296102916),(1228,1044961022799618249),(1229,16778936483),(1230,124258908332210),(1231,124258908332179),(1232,9408924951217758970018),(1233,531458844581601318),(1234,571992890495377446),(1235,463926291520200745),(1236,8523620432),(1237,495452589698629654),(1238,1126024165750956215),(1239,39216931961726706746885188756047568978),(1240,11879309377),(1241,981897982155915292),(1242,140202632290487),(1243,124259512500402),(1244,8412616123095850721344),(1245,7584096329),(1246,9445818464106941382829),(1247,62126769553449),(1248,1148555905367113890),(1249,712712),(1250,1237000),(1251,69826572460049),(1252,55531042127945),(1253,12080873557),(1254,1712225),(1255,218254266122244),(1256,5192866369290580309388714533339304),(1257,2751643665),(1258,1017933926738911410),(1259,40136872591401),(1260,8412616116498780954676),(1261,8892402627796626964589),(1262,218256749289476),(1263,47833453936695),(1264,139650191073343),(1265,846777897297813668),(1266,1017928977325973682),(1267,9408866420359413891126),(1268,631419546256495266526410383522),(1269,508960089106333737),(1270,1044961022798503973),(1271,141295700672576),(1272,454910296977907782),(1273,109961632456776),(1274,131951865233493),(1275,101167217918125),(1276,71333560125763489279221905),(1277,92368641007625),(1278,104465954168995),(1279,1826913),(1280,963849490866184201),(1281,3691053063),(1282,117661972725812),(1283,1040457421494231173),(1284,140754603065534),(1285,4353823453049633685526),(1286,8560320698775009263749),(1287,9261238420729274294334),(1288,454903698095939622),(1289,1126024165952250003),(1290,531460493849042982),(1291,1148541614467752086),(1292,35738154770449),(1293,127558718431395),(1294,118761685950660),(1295,572024230804963393),(1296,34155733477830425617817629),(1297,1148542164492001458),(1298,9445818464106941358256),(1299,105014636109975),(1300,40135395975206),(1301,106115221446708),(1302,69825901289545),(1303,743157717439127650),(1304,633883637795502616463772221585),(1305,100066027806774),(1306,633902376256405123706014400657),(1307,100067638419510),(1308,2555860939762476901350322098241609),(1309,4665518777507808689520197888180360),(1310,14362534021),(1311,631419243840446821342454792354),(1312,6641584533399606296625),(1313,1040455223679312073),(1314,972895730301067411),(1315,117658213859381),(1316,109960826789897),(1317,531485236082286630),(1318,3691323409),(1319,896317493198864519),(1320,1144046262788087982),(1321,6510157841),(1322,9445881521098123124919),(1323,569516195697485668369336287366),(1324,62126769553425),(1325,12684615745),(1326,140754267111533),(1327,77380144799408473029337248),(1328,1071983720075149383),(1329,9408924951217289207970),(1330,35062833720452264814215177),(1331,62127306473489),(1332,633902377621486702610177392800),(1333,8892199939423438389408),(1334,8523251547150365376687),(1335,596757224935094164644416766128),(1336,77380661380308927966355521),(1337,495452588557656105),(1338,77077913371520365246292130),(1339,9408708773487305965734),(1340,846777897163235461),(1341,9408924972660785160257),(1342,1153058959735431356),(1343,77380661380287484403196066),(1344,1044962122310688903),(1345,1157524067797696564),(1346,77380661366797577248817318),(1347,1022420481855627428),(1348,596757225082510443961154805812),(1349,9408852906269715513494),(1350,1085494519158849702),(1351,8523224525002509566087),(1352,9371810781740259516566),(1353,1031425481885761669),(1354,1076461478293684399),(1355,9445881484811622039727),(1356,828762948898250902),(1357,70126220906302428157116551),(1358,9408852906269715611798),(1359,572019282331623472),(1360,1080943079768596521),(1361,828762948696850495),(1362,10469695541),(1363,56631627399206),(1364,69826572197929),(1365,15033172055),(1366,77380661146095355977703586),(1367,9408924972108614082722),(1368,27179327494),(1369,531481385576587302),(1370,8892375604550803497161),(1371,106115557081250),(1372,1153061708312854707),(1373,954873081829687305),(1374,8855301925678172479529),(1375,972895731106103367),(1376,77380661380303427791585442),(1377,2393604140929036116055485162635336),(1378,27447959558),(1379,56627600588807),(1380,900819985864597567),(1381,15302295669),(1382,9408924972107674493094),(1383,130306154569776),(1384,1148550411634270377),(1385,62125158727697),(1386,454896551270432809),(1387,30225949719762040749342724),(1388,69218862422772157221511304),(1389,98414210039863),(1390,80273342496855),(1391,3136320334185749331972),(1392,508960089106317320),(1393,218257957208068),(1394,7584096333),(1395,77380144857960215047700649),(1396,131957302001829),(1397,19276098101260002734855728285442482217),(1398,31131979875570177766735876),(1399,140754602934462),(1400,140203706294494),(1401,55530236723205),(1402,572022030170832951),(1403,103366643876021),(1404,963859940253941892),(1405,4899282966),(1406,1040481),(1407,64875347238962),(1408,139652204601428),(1409,140203907334241),(1410,572022030170726447),(1411,7584096335),(1412,7584096273),(1413,954842293423841364),(1414,9371914363979785339006),(1415,69826908004407),(1416,1085497268072390852),(1417,463926292258414633),(1418,69823350833199),(1419,794715),(1420,72844717400281775747604625),(1421,4353895502397200211990),(1422,140203571814588),(1423,54407786769205916978675764),(1424,1040453574143418569),(1425,4280131069392286162949),(1426,5192893616968061177324143782051902),(1427,105563585945664),(1428,1753251),(1429,64875347238931),(1430,7231934386406568001588),(1431,8523620443),(1432,292768064330891286),(1433,140754602655853),(1434,869298094457921700),(1435,454910296977907753),(1436,131957302001836),(1437,9408924967160140701858),(1438,60480052543558),(1439,103366241173541),(1440,4362526768),(1441,1076422440126906413),(1442,139652271947804),(1443,117110202613788),(1444,117662039064604),(1445,1144034165945630846),(1446,450568),(1447,77380476912842898882805922),(1448,62871559003799854209179781),(1449,9408924967160811716770),(1450,8892375605650314944687),(1451,972895731106496609),(1452,140202632290494),(1453,463924642386993193),(1454,869299193969549462),(1455,1085473625552068770),(1456,36876591452319023630884923),(1457,26642915369),(1458,495452590638030889),(1459,140203907260589),(1460,77378373745326066475860143),(1461,116561655931045),(1462,4132561614353581309996),(1463,999917329072070806),(1464,3099395317541934088198),(1465,140203907727582),(1466,77077913371529712034717864),(1467,1148548762098712766),(1468,4899397673),(1469,531481387455406087),(1470,531481387656945711),(1471,140203907596478),(1472,522476937315917860),(1473,131404324577447),(1474,59380540940324),(1475,981897982156013608),(1476,531481387456012367),(1477,12953510069),(1478,7969961829224622252167),(1479,860252403705200678),(1480,77380661380308928101482672),(1481,522476937315917892),(1482,40134926188580),(1483,1153061708178661557),(1484,106115154485412),(1485,77380661164111953510400169),(1486,64877025083411),(1487,4132561606655657517102),(1488,69825297129531),(1489,141304357847104),(1490,141295700803648),(1491,9445881516150925017278),(1492,56630687899667),(1493,8781695141208057897161),(1494,9408924972110828986569),(1495,531481387657347079),(1496,1022380894336098340),(1497,12684107838),(1498,43985364631593),(1499,3099287206958534279172),(1500,463918595274473513),(1501,463910897484898340),(1502,8892398121995291893892),(1503,3691323399),(1504,125354795368533),(1505,999917329072046230),(1506,91820294217736),(1507,1013429776953188487),(1508,63777782014020),(1509,77078245444448234050519202),(1510,40136872099845),(1511,8191322758101015797801),(1512,292188003824109841149577183260),(1513,70126220906306276918108296),(1514,633898146196754211054518796340),(1515,1153054011127464123),(1516,981897982156111924),(1517,123709420126292),(1518,1824027674583752780),(1519,1783495277937418316),(1520,1842007985816510510),(1521,463897153052680228),(1522,53332622778385),(1523,1819489987813892140),(1524,1013428127752904905),(1525,140202900865202),(1526,999917328869679127),(1527,342313158729703430),(1528,118211795820677),(1529,628941550078075305860471005377),(1530,8560262142083443769477),(1531,574473094970082798742581878982),(1532,981897982156128310),(1533,77380661420845722727334094),(1534,9445881515601102094542),(1535,69823657410009289765077124),(1536,4564081967666118052877509807964262),(1537,9445881521099398168751),(1538,117658213859413),(1539,1819489987679658030),(1540,53331616145476),(1541,531481387657076783),(1542,7932924209393097015348),(1543,64875548565554),(1544,98531217821736868141146180),(1545,807172572984494191654445105224),(1546,463906499438460975),(1547,4353895502396998729735),(1548,30829305680793252013326340),(1549,531481387455881295),(1550,8560118005452541853745),(1551,64877494984723),(1552,10846928735012546469897),(1553,869299743725289634),(1554,1148538315999994054),(1555,508942496181968945),(1556,4362526758),(1557,15101075639),(1558,1076486768202145926),(1559,122608969900183),(1560,123157382692949),(1561,794711),(1562,981902380739747991),(1563,69823350931511),(1564,9445746393866841956512),(1565,531481387455291399),(1566,9408708777335999340706),(1567,454910296508121096),(1568,77380144830940816575373488),(1569,1148538315932745878),(1570,131404995559591),(1571,140203706032318),(1572,62128917299273),(1573,8892375604550803234985),(1574,3800484172986658979881),(1575,261234070107955206),(1576,69826572460105),(1577,8892375604550803300525),(1578,6936804533558808584265),(1579,6510272592),(1580,1085497268072390820),(1581,972895731307823254),(1582,15100969045),(1583,51682885427238),(1584,9445818464107209556049),(1585,139653077254229),(1586,1148550409084117161),(1587,69825901027369),(1588,4132561614353581309989),(1589,77380661164113053357637805),(1590,4280131070491999510601),(1591,1040432131384615062),(1592,4280099542544755007524),(1593,5192893615759135434304247471349922),(1595,6510305367),(1596,77380144799411771564171424),(1597,34088551882774),(1598,9445881516150320775343),(1599,1085494518957596873),(1600,9408884439714182586569),(1601,9445881521099398504670),(1602,62126769496111),(1603,70126147096801536703266948),(1604,4686004479958308077606),(1605,1031443076219551945),(1606,72845197092193284243374244),(1607,17047142519),(1608,1153058959399592109),(1609,14362787959),(1610,105011279749170),(1611,77379554463065167384281233),(1612,972895731106570390),(1613,64875347238965),(1614,118761551708365),(1615,35738288988177),(1616,8523276341),(1617,1085495068914892964),(1618,574473397570472581674774593668),(1619,72846303919357355160314006),(1620,4899127313),(1621,77380144848943670346965168),(1622,139652338999382),(1623,1130525566757953671),(1624,71939609694265668510605484),(1625,77380144857966262831538351),(1626,490279570148915054280358805576),(1627,8523251547150365376681),(1628,1153061706366836926),(1629,1008912431550562358),(1630,571992890495377430),(1631,999919528296767623),(1632,508967236401635369),(1633,62871706577752443885592712),(1634,17047404641),(1635,619027450555899340452879679642),(1636,569519521424225367597751271558),(1637,77380661380295181387358370),(1638,12818325564),(1639,999919528296767638),(1640,69823915520293541906776200),(1641,6789226077374404395170),(1642,109962438246409),(1643,3800484189480675614761),(1644,13503584177088541343783),(1645,1013416031111356501),(1646,9408708772936610529430),(1647,572019281996062765),(1648,572024230805119023),(1649,101167352160420),(1650,27203967239142594794635270),(1651,3763428559650096996358),(1652,27448221702),(1653,62127776063527),(1654,1335381),(1655,69822882502617717389164677),(1656,65289853509024612403519621),(1657,9408879915220948369577),(1658,981901280825409620),(1659,1144046262788145329),(1660,2353039319001465177594693394219044),(1661,8523726935),(1662,4362444837),(1663,727944410211952903635519995910),(1664,1040457421293019305),(1665,959366236768223379),(1666,4686022498755535159343),(1667,76775645023141754001875113),(1668,423386197889835030),(1669,1153054011127783612),(1670,16107044917),(1671,594280436612474541299710418996),(1672,1153051262214217885),(1673,131957436235919),(1674,7919591511),(1675,101167217746067),(1676,5839069225),(1677,7121271975400583848105),(1678,981902380739707084),(1679,71939609662750368669941926),(1680,2140029502323630850052),(1681,532374972757764012418553126964),(1682,14228553845),(1683,16624611785777595736539140),(1684,277332120254906584634660798468),(1685,71939646596753318401589398),(1686,1071983720276615337),(1687,8412679160296561352741),(1688,8892402627796626940069),(1689,508967237542551600),(1690,1008926177124515936),(1691,76775681952659249403863214),(1692,633898145016045481903791554720),(1693,8302003219252859379848),(1694,77378373754336014173970577),(1695,4353927053983005065238),(1696,999917878961954963),(1697,77379960327461936544841884),(1698,8560118009301034123397),(1699,17047535735),(1700,116558702215221),(1701,14228357173),(1702,4503229787095005882048728666259588),(1703,218254601764868),(1704,12819243073),(1705,76775645027646455489609894),(1706,8560329705974398263431),(1707,9408884439714182652111),(1708,139648446742613),(1709,123155772080213),(1710,1071983720074371111),(1711,65289927305008106496884833),(1712,68010047270111171421732997),(1713,1144015472704266390),(1714,1071983720075411495),(1715,100065692762245),(1716,1013429776751788096),(1717,8892375605650314879142),(1718,7932987261437885997188),(1719,4280131069392286294057),(1720,1013428127551529107),(1721,463904850171043881),(1722,463901001410486280),(1723,116561655931012),(1724,56629010030633),(1725,80273342496881),(1726,1044962122310926447),(1727,405370700942639110),(1728,1819515829424324652),(1729,572022031244574771),(1730,106115020210345),(1731,508963389318815791),(1732,123708883837075),(1733,180229),(1734,70126147164344535259332741),(1735,999917878962077875),(1736,21762140668239504054755332),(1737,62129655373872),(1738,30829305680793252013350916),(1739,140203236532431),(1740,67103352950414751847989380),(1741,810727102663262230),(1742,123708884025396),(1743,1035927981732978822),(1744,9445818459156521558178),(1745,2398360480549229871108),(1746,1013427027972620340),(1747,77380661420839674876272802),(1748,140754602811582),(1749,4706083592785844875715963922743428),(1750,8560320698774204096645),(1751,9408924975409699152034),(1752,69826572197943),(1753,117661972742198),(1754,77380144817414623725060258),(1755,1148544911526043810),(1756,117660629770304),(1757,14362869824),(1758,127558852591779),(1759,1044962120633180246),(1760,981897982156275784),(1761,5192893616968946868773949726392482),(1762,1017936126030790834),(1763,123708884123712),(1764,9445818463007429484711),(1765,77380144848956864553672879),(1766,75868987556423628141985954),(1767,1819516376227233845),(1768,9408843898519966613556),(1769,77380144830928721678827695),(1770,1130507972356915350),(1771,1085493419445919940),(1772,508967235126427693),(1773,140754602795196),(1774,1736867),(1775,92369446412328),(1776,819740899793092661),(1777,1035913683047981109),(1778,1026906483659022389),(1779,126454307012693),(1780,1842034374364053553),(1781,5192925804921273132636621099106478),(1782,9408924972107943026850),(1783,69826371108929),(1784,77682044230938692973928530),(1785,1085495069048594558),(1786,124809201172684),(1787,631419546256301607894142754978),(1788,631419546256306113692793381026),(1789,14362771508),(1790,117111410720796),(1791,117111814160424),(1792,1153061706232504503),(1793,101167352012950),(1794,1474647),(1795,132506655170724),(1796,140202162692259),(1797,69823350825001),(1798,141303418437728),(1799,1819524076029878325),(1800,123709286891604),(1801,140203706294487),(1802,1031448573777649828),(1803,129757943210147),(1804,14295875612),(1805,1819524076029878332),(1806,2353036843121386543772753092526116),(1807,8560329707623531487365),(1808,123709285892124),(1809,15100182556),(1810,1819489987679600669),(1812,140203907653820),(1813,1031444175731146949),(1814,1085493418573504675),(1815,712757),(1816,123159597285404),(1817,14294974492),(1818,123159530102868),(1819,14315123807345938309124),(1820,364833905914200072),(1822,117110874046528),(1823,116554675683356),(1824,1031448572636463213),(1825,981901280825024596),(1826,572022031244550199),(1827,117111814258740),(1828,594283158466672309414565298359),(1829,123159597285429),(1830,21945294854),(1831,950363987329343654),(1832,76775681952652651998339198),(1833,27179786246),(1834,77380144848951916751347888),(1835,1148542163887775925),(1836,77380661420846272550281435),(1837,954843394345041973),(1838,65894242622850078675615876),(1839,11953981098307493601284),(1840,76775645027646455489872070),(1841,1237129),(1842,571997517233665424539738456211),(1843,8302021240249378291847),(1844,4685803659969039927738732335292563),(1845,75868544807525020297797813),(1847,4899266567),(1848,1076479072627450006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce43b8c5110f1 0x205c45984e709f5 0x1494434852310de 0x11246aa8e1f0ffa) (w 0x11262a186030b76 0x323c2918b0f10dd 0x218c27382a910f2 0x355470f87fd0c42)) (q (w 0x16ec22485ff1896 0x38ac59642a9902e 0x177c2df82a90fa2 0x387c3fe81b70cee) (w 0x16ec22485ff1aaa 0x24ac0e942a9902e 0x17fc33b85bb0b7e 0x255227dc2a90892))) (q (q (w 0x14b40df885d160a 0x148c437857d1812 0x21a42998e6500da 0xec41e68e2b02a2) (w 0x80c31a85d518b2 0x16ec40b86d309f6 0x212422485ff036e 0x27b420d44fb8552)) (q (w 0x21a41f0806d0376 0x2c7c5d688ed0302 0x16ec2ef85bf10f2 0x2cb2299c5ff0cee) (w 0x150e33b85df0b7e 0x1e54102897f0ee5 0x6f40dd88631c8a 0x6040d2864507ea)))) (q (q (q (w 0x114454685f508ea 0xd4204806d0836 0xf5c1e687fd10d2 0x177c27f85430762) (w 0x13ec36985ff0b76 0x112415488490a66 0x11266e8851a8553 0x13ee6128cbf0819)) (q (w 0x25c2299c24b0d29 0x154c5ec4543892a 0x2c425d84c70c43 0x1f412589cb010e) (w 0x97c42482630fae 0x242a1886b10d2 0x18c02e89ce810f 0x1f464e5886a80c7))) (q (q (w 0x21ba459c5570abe 0x102a4b8c8b3139a 0x320a02ac8ed00aa 0x2d8c42449ed8e5e) (w 0xd7c3698af4960b 0x2c3e2ab886e95eb 0x36d258fcb7b182d 0x37ba596c735156e)) (q (w 0x152c4374b7b8afa 0x2a264c58a889813 0x218a60bc7351b41 0x1c2c1a688eb0142) (w 0x29ec2d0834110f2 0x28636a86310702 0x2844378be91b39 0xbc4424824b1bf6))))) (q (q (q (q (w 0x16ec43986c10d86 0x2194318860b042a 0x2a22050c817182e 0x205c60b88650496) (w 0x2f542af8138842b 0x37ec4378a830a4e 0x28414282150cee 0x2863058817182e)) (q (w 0x85635985b51be1 0x21ba142c57d10dd 0x284230870b8b42 0x2a263228c1291d7) (w 0x29ec43c857d11d5 0x182c050846110de 0x1cd44b8869a88c3 0x182c050846110ca))) (q (q (w 0x7b44b040a18c62 0x20f46d444618c8a 0x29ee57e887891d7 0x27fc625c72b1b4d) (w 0x205c57e88790de2 0x22cc4374c7590ca 0x2bf44374c7598ea 0x368639588ea997f)) (q (w 0x2b9456186b309ad 0x21bc5bd8c7489af 0x35ea6d3cdfb0a4e 0x30416b828b140e) (w 0x13b462186c700a2 0x17e4333899917b2 0xff40f685bb0c02 0x1bc46fd80a110ee)))) (q (q (q (w 0x85610a8bfa8517 0x281e6fd8dd10de2 0xb5e36282d70a41 0x2c42ec802f0759) (w 0x7240e181cf0336 0x344c38b82dd05e2 0x1d1404b81aa805f 0x1bc45e5849703e2)) (q (w 0x25cc31f89ae8393 0x724121802f044a 0xb5c36384ef0a1a 0x30a4431402f8de2) (w 0xf8450384bb005e 0x6042f485ed0d66 0x21ac6928375102e 0x21bc58487d70a4a))) (q (q (w 0x28443b8c750a4e 0x374414588730daa 0x369c43c8dfb1332 0x72607982c8805f) (w 0x3340108a0315ad 0x8657284f9004a 0x136401084630bcd 0x34942df840f0a42)) (q (w 0x149c437852510d6 0x21cc36a80a110ee 0x21e44cc8dd10516 0x37ec63a88631b4e) (w 0x63c066874e8043 0x34fc6c5810d0312 0x103c431802101ca 0x21bc584852510d6)))))) (q (q (q (q (q (w 0x28443b8dfb0a4e 0x21e414588730daa 0x21c56740219b4e 0xf4439284390baa) (w 0x1b1c6bd805705aa 0x14340818105021a 0x31d4292840f01ca 0x374437880a110ee)) (q (w 0x25ca0e7cdfb1332 0x25ec17182f10e8a 0x840e785210d8a 0x374463a8375102e) (w 0x369c43c8dfb1332 0x8542f34021805e 0x374401083e107ee 0x1494692886b1332))) (q (q (w 0x1b543788dfb0142 0x369c43c828b10e6 0x16d458b8ac28043 0x149c437840f09fe) (w 0x1b5405088771bf6 0x369c43c828b10e6 0x18bc0a88be2805f 0xbd4312846d0bb6)) (q (w 0x97c1cc86830702 0x8430784331092 0x21e41458873005e 0x31d457285bf1b4e) (w 0x149c43780a110ee 0x19f42d240219bf6 0x374439283410702 0x21e437889cb0ace)))) (q (q (q (w 0x21ac010864508c2 0x37ec293852510de 0x86050887718ea 0xe041a089ff0e49) (w 0x21bc37885a50cfa 0x191423088791c26 0x28443b8c751bf6 0x139c1c48e46805f)) (q (w 0x135a010c0211bf6 0x13fc2d2849f162e 0x21ac01785bf081e 0x28443b80211a4a) (w 0x37ec14588730daa 0x8564df8848839f 0x8443581cf0129 0x180412185f88043))) (q (q (w 0x19bc33983fd0b76 0x8465f8878839f 0x94c06b81ee8517 0x22ac4c5874304b6) (w 0x155c16ac86b06a6 0x8443c86d30516 0x28443b8c75005e 0x146427382d48043)) (q (w 0xa12017cdfb0da6 0x15ac6fd802f0a4e 0x844388dfb1a46 0xef4311402f9bde) (w 0x182443585c51092 0x17ec1048cf90382 0x60407286ad0dd2 0x1aac38a8ba1128a))))) (q (q (q (q (w 0x1934327864510e2 0x37ec017896107fa 0x2b2c33b8863069a 0x6045e840a18042) (w 0x21bc2fe856f1442 0x147c29085270d82 0x25841fe864d0c8a 0x218c1a68dfb005e)) (q (w 0x2842b586770da6 0x17ec30482148143 0x28407282c30302 0xff43228863069a) (w 0x37ec33b802f12c2 0x21240ce8d1e8143 0x262c437825f0a4e 0x25841fe86450afa))) (q (q (w 0x2846fd8677005e 0x182452041c18ad6 0xa160e0870a842b 0x1b045d582151315) (w 0x191414285270a3a 0x19dc017896107fa 0x97c0ed42159bf6 0x262c0e8801d04b6)) (q (w 0x40c0828d7b06a6 0x2840e08ba1042a 0x37ec369802f0c9e 0xbe0108acb10e2) (w 0x17ec04386671c8d 0x40c082819d196a 0x177c0178879081e 0x21243048dfb07fa)))) (q (q (q (w 0xb640f2408784be 0xdd4043886305da 0x212403e86090496 0x21e13187d704be) (w 0xd3c3928b4303dd 0xe041c18341068a 0x21c4590886b01ae 0x21e43788dfb0042)) (q (w 0xd2c43140a1805e 0x357c1e58d6d0702 0x3744287851310de 0x205c04380a10b22) (w 0x37ec1fe802f10f2 0x1e2c31383c0810f 0x3343a88b810b92 0x2ebc3a7806f0006))) (q (q (w 0x16dc36a810d1b16 0x2b2c43880e5081e 0x96c010808710e6 0x7ba001c25f04c6) (w 0xbd422a87771562 0xe041c18c0b175e 0x21cc36a85b70006 0x845658871010e)) (q (w 0x1f04582886a8007 0x2eac32c82090c12 0x16dc322847910e6 0x115434186870b6a) (w 0x272a037c1e90c52 0x2860f780878232 0xbd4104886b069e 0xc1c1838100de))))))) (q (q (q (q (q (q (w 0x844388acb005e 0x15ac5b741c19bf6 0x302c05085a110d6 0x1bc0e088730daa) (w 0xd0417a880b10de 0x2b2c43883810706 0xbc43c80031bf6 0x1584224406f8042)) (q (w 0x2866fd84e70a4a 0x60433d8a2f03c1 0x1b542db85eb125e 0x10bc1f083fd10e6) (w 0x21c46e884490a42 0xbc43c80211596 0x1f412580031bf6 0x98c3eb825f1092))) (q (q (w 0xefc33d8b928383 0x1ae426e8adf1586 0x4640f782fb05ee 0x16dc5c48baf1396) (w 0x103c6fd84ff0daa 0x2844358acb10e2 0x8401788790006 0x7a6037825304b6)) (q (w 0x8561fe84691215 0x21bc142c59111f5 0x854439828b83d2 0x7042228459098e) (w 0x19dc01788791bf6 0x1f5c12f884900fa 0xa2a10ac06f04c6 0x21e433b8dfb0bbe)))) (q (q (q (w 0xa2e22c8445005e 0x7fc48583cb0759 0x131c145887307fa 0x97c424807d102e) (w 0x13bc03782630fae 0x2eaa145cdfb042a 0x7a443986090cce 0x2f64493886f15ca)) (q (w 0x85436084ed0516 0xbc43c80031bf6 0x7a6037825f1092 0xca4045811f198d) (w 0x19b44e580b1016a 0x13b45ec84bb0482 0x37440e087250d8a 0x28443586f1102e))) (q (q (w 0x212403e824b0006 0x37ec13187d704be 0x27a08fc02f10f2 0x2c4689824703fe) (w 0x131c222807d011a 0xd2c2a08862813f 0x27c0588725009e 0xd0403e89cb011a)) (q (w 0x21ca027c4c7088a 0xf841fe86450582 0x13c4ff85210e4a 0xd04405886f023e) (w 0x1f5c42481e906fa 0x1bc125826304be 0x37ec33b802110e2 0xc050886b0de2))))) (q (q (q (q (w 0x1f42001c02f10f2 0x241a017cdfb09ce 0x2d6458e8117024a 0x15ac2be88790e56) (w 0x12bc3eb85a10266 0x219419a88170b4a 0x2546fd8003005e 0xbe6fd84e710d6)) (q (w 0x13e2af85610fa1 0x2f6402b89c5124d 0x37ec2a5804f1a76 0x32fc027c00310ca) (w 0x37ec5ec838910f2 0x37445fd406f805e 0x19dc1fe8d2310f2 0x37ec6128a7a812b))) (q (q (w 0x254027886f00de 0x37ec037844f0de6 0x2ff2037c02110e2 0xff4691887913fe) (w 0x111433b802110e2 0x256027886f1bf6 0x21bc6fd802f16ad 0xbe0378095009e)) (q (w 0x2194017872b14f5 0xbe027886f0006 0x21e439589ff1319 0x2c5c561864512c2) (w 0x13fc43986d50b6e 0x19dc0108871081e 0x13c437800310ca 0x13c385406f9bf6)))) (q (q (q (w 0xb0c01d8ce8812b 0x110c0778341021a 0x15ac2bd83e916b2 0x21945728b17012a) (w 0xbc292886b0006 0x21e4027886f1bf6 0x2561748b048077 0x2c14304807d1031)) (q (w 0x127c3eb879f012a 0x2b9458b85a3138e 0xec2be814510c6 0x13c437800310ca) (w 0x37ec017852510d6 0x3674437400380de 0x167429d859a805f 0xbc3848dfb07ee))) (q (q (w 0x1c2a01dcdfb07ee 0x15ac01d88790b22 0x2dcc53d403b9bf6 0xc43b892f0c8a) (w 0xff443986d507c2 0xec017802110e2 0x21ba01dcdfb07ee 0x2a2434b404f8ab6)) (q (w 0x262c712824b0f2e 0x28ea037c6d31156 0x2e4c24b83b10156 0x327c31286890fae) (w 0x2194705835300de 0x21244398cdb0b6e 0x2fdc3fb86110c0a 0x163c2ab855f10d6)))))) (q (q (q (q (q (w 0x13fc0278bd908e6 0x845658871081e 0x2f542678c090076 0x149c00188771506) (w 0xba010cdfb10de 0x21bc01088790366 0x1f42010c00310ee 0x159c310403b9c8e)) (q (w 0x15f4010403b8076 0x1be4a389a8809f 0x2dca04ac2871a79 0x13c43c409f8cc2) (w 0xc43b803b013e 0x844ff80210b42 0x19842cb8b728007 0x13e2ff81b68077))) (q (q (w 0x167a04fc0410219 0x2ae2bc80a18936 0x21942368cfd0b95 0x16ec3018d54822f) (w 0x4964b885b2823f 0x1cd45a988250d51 0x70667284f8836f 0x7a6153810305bd)) (q (w 0x7fe03a83fb15b1 0x49210ac00310d1 0x32fa092c5910e62 0x81c1c042418aae) (w 0xd345988c37048f 0xb065ef85a08517 0x2fea16ac0ef10c5 0x1cbc5d342d78dee)))) (q (q (q (w 0xe041038b3085b3 0xbde1a580ef06fa 0x82217dc2450ce5 0x212194c3cf1ada) (w 0x24c05380a5094e 0x2df45d78d20810b 0x1d12049c6d50b6e 0xb6a052c5bb0c06)) (q (w 0x140a1dfc7250d7e 0x85c11c43cb88ea 0x13bc08342398602 0xfa62c885191516) (w 0x17ec2fe85bb0c35 0x19f41f081bd0302 0x6bc20784510836 0x6046be442f80da))) (q (q (w 0x1b4c198870c8867 0x112636b8cac8663 0x21a2230ca4710d9 0x368a231c0d51b36) (w 0x43412a80e701da 0x353a23cc37d0706 0x1004347449b81ce 0x129e27886fa8803)) (q (w 0xb3c4b982fb0bed 0x12be14f84f3056e 0x1e8c26bc24505c5 0x2ad425745038346) (w 0x123c18080190816 0xa7c2dd85f905c6 0x1af40fa80170022 0x13c406184ef09d6))))) (q (q (q (q (w 0xc0416782b683eb 0xc9c27942cf853e 0x13bc27586bd0b76 0xb3c0fa85f68603) (w 0x16ec4ce85bb0602 0x50c10041f5853e 0x7d400b85bb0346 0x175c11182ba859f)) (q (w 0x1bcc00c422382e6 0x30c20586c71332 0x88c10085030206 0xb3c2fc85f7091e) (w 0x16ec008801703ea 0x35dc2ea40c3853e 0x101c28186730c62 0x6942fc85f700a6))) (q (q (w 0x7d62dd829f0802 0x7d43d980390f8d 0x264c15d41f58186 0x5dc51e8503059f) (w 0x210a0fac29f03ea 0xc060a487f31c0e 0xe446941f583ea 0xaec1938200880f)) (q (w 0x6941d581770446 0x17dc2fa87a30296 0x12be061829f0b76 0x25cc0628993198d) (w 0x7d45f586f10cd2 0x12bc14f85bb0286 0xa7c2dd8222818b 0x31618080c48287)))) (q (q (q (w 0x1fcc4218e2d063d 0x38ac29b801483eb 0xb8c18386c709d2 0xa7c2f9840b00a6) (w 0x16ec5aa8c530402 0xc0632e80c503ea 0x5dc3d88b950f55 0xc7e0d2818102a2)) (q (w 0x12be2ec8a0d0751 0x6942578d01063d 0x16ec06183010bf2 0x12ba180c0c503ea) (w 0x17d40d283ab02ee 0x7d406185bb0bee 0x35ec3e1431f818a 0x13ce257817709e3))) (q (q (w 0xb8c528822312e5 0x6942fc80530a06 0x30c14f85bb09e6 0x7d618f80c503ea) (w 0x7d418083cd1269 0x3162dd80c5063e 0x1134476831b0b35 0x149459084f308a6)) (q (w 0x36b41fe83cd1b7e 0x13fc06185bb0802 0x6045ca41f5818a 0x1eac1d587b1151a) (w 0x13cc0a8816d02ee 0x7d42dd80c3095e 0x275c2e187aa8447 0x17dc34583e10762)))))))) (q (q (q (q (q (q (q (w 0x385c6de88270bb2 0x5240a587f31086 0x16ec0618223001a 0x102434741f583ea) (w 0x1ebc19382ba8447 0x1e7431887c28603 0xc042ec85d502ee 0x36f40d181430402)) (q (w 0x88c061829f0bf2 0x1b1a0a1c5bb018a 0xaec00784ed0dfe 0x5dc2ec85d707aa) (w 0x88c061829f0756 0x3140a184030b76 0x52450d8ca48187 0x50c1fe80c3001a))) (q (q (w 0x16ec062822303ea 0x3163f988428187 0x23f4507855b0a61 0x40c3798beb0032) (w 0x1b1c14f84ef0682 0xeac08184ef05c6 0x17c4062829f0b76 0x18042ff84030812)) (q (w 0x13b44db41438186 0x3c1ea863c83eb 0x50c0bb81f50603 0x50e201829f0b76) (w 0x452180c1770601 0x1b1c183874d0ace 0x40c277801905c6 0x16ec0fa83010f3a)))) (q (q (q (w 0x102406185f1053e 0x224a0a1c1430806 0x27ec183c8510732 0x42416f431b821a) (w 0xc7e14f82e5149e 0x1dc43f584e10a11 0x128c24e87890f22 0x14045da8027090e)) (q (w 0xf5636b825f13ae 0xb9416d89f71845 0xf8414f83d5112a 0x16fc42988b7118e) (w 0x17fc06286030c02 0xf560a180c30be2 0x25bc257c0391809 0x14c08444e18286))) (q (q (w 0x215428088b88213 0x215444b825f0072 0x13ce30186010072 0x13cc0a88e6b0575) (w 0x1b1c084800b07b2 0x102c222844f186a 0x180414f85bb00a6 0x138417281430186)) (q (w 0x275c45c410987aa 0x2aa446f43d990aa 0x25cc01c8855112e 0x180c25782bb066e) (w 0xb940a185ff018a 0x42417183d509c2 0x42614f80c30be2 0xb94084815109e5))))) (q (q (q (q (w 0x50c06183d509c2 0xf5601c88dc8213 0x17fc0a1810911a2 0x346442f41098186) (w 0x18042ff88c30c06 0xcbc4ad41438186 0x237218fc2e5063e 0x50e06185ff0286)) (q (w 0x2ba205c0f50211 0x83470d44af8122 0x1a0c0b182330cb2 0x1e3c312879b0ece) (w 0x121c2ed87890f22 0x2ed40a88027093a 0x97c1d88a290a02 0x102c42a88b907b2))) (q (q (w 0xab42dd85df0b7e 0x13d41f086030c02 0xf660a180c30212 0xf140008027119d) (w 0x1dd43b887690f12 0x2ed4251849d1a2a 0x225c03686d713ae 0x50c1ec884d1126)) (q (w 0x177c2df82bf063e 0x17c41f086030c02 0x608484f50186 0x161c29e846f001d) (w 0x151c2b181148287 0x40c68183091cd2 0x139c36381430756 0x42400084090806)))) (q (q (q (w 0x17fc062829f0b76 0x159408a40018186 0x40c68183090a8e 0x16ec14f84e70d8e) (w 0x50e3ce87c28213 0xbea18fc6fd0b0d 0x17f417184930e32 0xf1608281a50a42)) (q (w 0xf1418f81090285 0xa7c2dd84e70d8e 0x42600080c30bfe 0x50e0b983390575) (w 0x80465881a309ad 0x30c2ff80c5053e 0x28643f6431f8002 0x4521e2c85f1142))) (q (q (w 0xc7c0b982bb066e 0xa7c68183090a8e 0xf1208ac5bb1426 0x2a5465843098636) (w 0x256c4fb83030402 0x30c2ff80c5053e 0xc6e2dd8a130002 0xf163798e150031)) (q (w 0xf6644b8cfb1145 0x314100866b0789 0x45400082d30bfa 0x284c18180c30bfe) (w 0xc0e18d82b30b76 0x2c405685b10279 0xc0c19b82170442 0x17f42a1800b0102)))))) (q (q (q (q (q (w 0x42dd831b05a6 0x3945c583090022 0x18042ff8603022a 0x16ac25740ad8186) (w 0x14bc2d785550ab2 0x2b415d817306fe 0x4242ff829f0612 0x45404080e509d6)) (q (w 0x30c30080110c06 0x432056cb8b0016 0x16ac04880af19aa 0x14bc2d785550ab2) (w 0xc3c15d817306fe 0x4242ff829f015a 0x45404080e509d6 0x30c30080110c06))) (q (q (w 0x43a008cb8b0016 0x32c4100866b0ac2 0x1bcc37a814301ea 0x406185ff018a) (w 0x16ec14f86c70212 0xc0470a89228103 0x24627480c50566 0x5dc1d685610029)) (q (w 0x2a5433580910576 0xa7c2dd8cb10402 0x406185ff018a 0x24604084e90022) (w 0x21543fa80fd189d 0x2b61c1825f060e 0x237442f8d191185 0x2b436b8854815f)))) (q (q (q (w 0xd3c10280af04be 0xc3c192837d0706 0x2b617981510576 0x97c28080f51171) (w 0x3f407a885481fb 0x180414f80ad015e 0x42406185ff0c06 0x206048808109b2)) (q (w 0x1804040828d112d 0x20608480c30c06 0x2b642a889f11b9 0x204057c1730c81) (w 0x2065c585bb07a6 0x308c19781731669 0x5451182fa81fb 0x23f407588c4822b))) (q (q (w 0x2b2075c8df10c2 0x1b40f9876b032a 0x215445c88dd0c56 0x18438786e901ea) (w 0x199c056c44901d6 0x3f46dd811508e6 0x177c2df82bf0682 0x314301829f055a)) (q (w 0x191401a80810bfe 0x42dd81a50bfa 0x45606186010212 0x11cc07583530159) (w 0x2b632282ad0ce6 0x2b40f881fb0121 0x17fc2ef85bf057e 0x16ec2fe80350c06))))) (q (q (q (q (w 0x30c30081090002 0x17f432283d9034a 0xb9408480010b76 0x69414f811505b6) (w 0x199c5118014806b 0x40d285fd006a 0xd62dd829f0102 0xaec31f83270121)) (q (w 0xd427881770b0e 0x30c2ff829f0b76 0x41454740118022 0x27dc4548a90806b) (w 0x2bec45b4081853e 0x68c1698cd28123 0x17f433582ce815b 0x13c40bb8301015a))) (q (q (w 0xa7c2dd81f5020a 0x406185ff018a 0x140419d8b3e815b 0x237445c880304be) (w 0x231a075c03901ae 0xa7c07588b71a32 0x42601c885481d7 0x36ec075811590a6)) (q (w 0x17fc30080ad01d7 0x2e2c00880c30c06 0x2b408180ea815b 0x30c30185ff0c02) (w 0x2ba056cb8b0022 0x163c18f801908d2 0x1b1c29085310dea 0x3ac0fa84ef148a)))) (q (q (q (w 0x40088b8b015a 0x30c30085ff0c06 0xb8a057c5bb053e 0x13c40d285fd05f6) (w 0x2b407581f50602 0x180c00080111716 0xa7c06186010bfe 0x22b209ec0af0b76)) (q (w 0x16b4383419582e6 0x7cc2e782ba83e7 0x31414f866b1326 0x163c28f85210d7a) (w 0x2e2c05680eb027a 0x430085ff0022 0x2af20f9c0c30c06 0x5dc15d42179542))) (q (q (w 0x68c0d2899309e2 0x3140f982218bfa 0xa7c06185ff0002 0x8820f9c0af0b76) (w 0x4f40f985311ce2 0x2e2c05680eb018a 0x17fc30180010022 0x16ec14f80c30c02)) (q (w 0x1c6c171413d815e 0xc0427881a50bfa 0x2b407581f50b2e 0x180c00080111716) (w 0xa7c06186010bfe 0x2be09e80af0b76 0x14c4405814312e5 0x3ac09e80af0a3e))))))) (q (q (q (q (q (q (w 0x40088b8b015a 0x18042ff8603018a 0x1752000c29f0186 0xedc49f40119c56) (w 0xb8414f82f0815b 0xc6459840af85c6 0x365c70840c386fa 0x4dc64b40eb91a6)) (q (w 0x2c445b58e06827b 0x323440941a58c62 0x5244908d79102e 0x3bc3f988430296) (w 0x210c0a78bad1076 0x204a0f9c6d90fe6 0x24846bc88170452 0x204a110c0ef0db2))) (q (q (w 0x20ec6f9860715f6 0x1c240f988270442 0x7ce07787f31086 0x196c2fe83e113bd) (w 0x53c0a582211076 0x7cc41787f31086 0xda4483881b0682 0x5c7048af88297)) (q (w 0x175a0f9c013001a 0x53c0a486310c16 0x37720a7c7f31086 0x336449741f383e6) (w 0x1d92110c6d5154e 0x346a02ec05d1ca6 0xe1c522422985d2 0x21ca146c9590206)))) (q (q (q (w 0x19dc322842f0bca 0xb3e5b187dc8567 0xbee43881511c81 0x1bb43698b6106f5) (w 0x1d1c32c84dd068e 0x1d743cd85b90ee2 0x11e20b1c6cb02c6 0x1a0c1198163041a)) (q (w 0x28a443985bb05f6 0x30fc438825f0a02 0x106c1dc83b30762 0x58e036841d093a) (w 0x19142c8894f077d 0x189454f868310f2 0x35d430c88630bba 0xec443781630bbe))) (q (q (w 0x30fc20d89eb10e2 0x13d45028677081e 0x28a40c0806d035e 0x58e12f850102a2) (w 0x1a0c34384110565 0x8cc10782ce8467 0xbc4514850102c6 0x58e0d7837504be)) (q (w 0x262c12f825303b5 0x171463886290046 0xedc69286ad0dd6 0x29820edc24110d6) (w 0x17144f8819d0b6a 0x97c33d867d1092 0x25844c58645076e 0x349433b81db0e1e))))) (q (q (q (q (w 0x21a4120886b0da6 0x861a9859d0042 0x110424e862f0d01 0x25541d984f883b7) (w 0x94c4248d0f03b6 0x1ba44c5825f04b6 0x349433b86af0dd6 0x76e438824110d6)) (q (w 0x312119cdf30189 0x1cac70042b39c5a 0xc062ab8e1085f7 0x399a0ebc55703ad) (w 0x182c620430389da 0xc26293862c860f 0x36d218dc6df1c89 0x1c9c665431f8e6a))) (q (q (w 0xcde3958a7e864b 0x8f21a3c6cf18d9 0x115c600423d8c16 0xdfe00686a086f7) (w 0x121c3c6e10795 0x2a40404005876e 0x2a63718d3e8103 0x2c7a1dcc73518e5)) (q (w 0x1b423c43c58dc6 0x17dc11b81a68797 0x1bdc72c43d98d2a 0x25cc560440b8e5a) (w 0x11064b98810885f 0x17da224c1f312e5 0x8de35d89c1046e 0x13c223cc4bd092d)))) (q (q (q (w 0xf241bd44a3801e 0x177c184804f1486 0xe446543098cee 0x171a26bc8d7095f) (w 0x36e444a44dd840a 0x18041e885d889c3 0x16ec300893a89e7 0xc2e2c8830a8a07)) (q (w 0x5dc0b6842107b1 0x2c4462c85bb0bea 0x3d446643d98bfe 0xb8a210c8d90072) (w 0x3d44294509820a 0x8c411a85ec8a1b 0x1074243841a8463 0x143e33489c0890f))) (q (q (w 0x2fda289c6bb1ac9 0xfd2297c43508d2 0x62448745379c9a 0x1cbc5c8453d8daa) (w 0x151e14f82de8a87 0x1b722acc35f1239 0xa2c079896912fe 0x3bc145456f986e)) (q (w 0x161e1fd843c8517 0x2bfa2cfc6c91725 0xccc63545ab86be 0x16c60ce89428b5b) (w 0x6ec49588750819 0x147441f8c990436 0x21a4298806d02c6 0x167416e86c50006)))))) (q (q (q (q (q (w 0x6041ba81af05e2 0x147210dc5bf09ea 0x86c52b82fd019e 0x68c11f81a110e6) (w 0x5441798b190402 0x35c4e581bb03de 0xc434853100da 0x13d40c088170b3a)) (q (w 0x9541258c9f0fae 0x21dc1be830f049a 0x6bc178838104be 0x2afc61f40cf86ea) (w 0xc434853100da 0xb7410d86c510e2 0x167427a80cf0682 0x33e1ba81af05e2))) (q (q (w 0x21a44f58b7310ed 0x14845b783e1188a 0x90443c85a10ad6 0x6bc067886b09ce) (w 0x11dc6a78538819f 0x275c012852d0b4a 0x2ec273852107c2 0x16842b58b6f10d2)) (q (w 0x6da012c86b01ca 0x1694254887713fe 0x90443c81a1902e 0x21a20dbc00310d2) (w 0x142a0d0c0030342 0x38e420e421b87ce 0x1efc3e0877500c6 0x1b408042dd8cae)))) (q (q (q (w 0x21a2080c00310d2 0x12a459b42f182c6 0xc4348c5d10de 0x10760db8b0e85fb) (w 0x10744328101161d 0x24c2080c2fd10d6 0x73439142fd96c6 0x21e44e28a9c839b)) (q (w 0x107612084e70a46 0x9ca285c0f10a09 0x1234146427384fe 0x25643fe8a451a82) (w 0x321c014898684ff 0x2e74071428d8d82 0x16e60b38cee8a73 0x21bc615802110c9))) (q (q (w 0x76c387402198a2 0x21920edc6d306a6 0x34b432281db1856 0x3144437802110e2) (w 0x21e4001886910ee 0x12644ed85c48043 0x76e4c584190496 0x34ac6a2851104fd)) (q (w 0x76c43282e90506 0xf841fe886913b2 0x17dc4b689150b6a 0x674120886b1a4a) (w 0x329a0edc5bf0c0e 0x35143fe81050812 0x674174828303d2 0x2dec017427f8c0e))))) (q (q (q (q (w 0x21940ed86450cba 0x2794171402f84fe 0x8042778103054e 0x205c0b781690ffa) (w 0x16ec08f8d6b1c0e 0x84303802f10e2 0x21e4702886d033a 0x21c400181a48043)) (q (w 0x263c437402f8482 0x21940a88c2b0bb2 0x21a403681630376 0x21240c085ef0006) (w 0x21ac01088770b76 0xcc20edc8790482 0xecc12782570afa 0x12a45708d330d02))) (q (q (w 0x1b4120886b10de 0x58c4328c2b10d2 0x21dc0ed850310d2 0x9044358645005e) (w 0x212443c8e0510da 0x21ba017c8710042 0x58c4328c2b18a2 0x7b4434884910ee)) (q (w 0x9044358871005e 0x8443c8e0510da 0x6ec0a88e0683b7 0x76c2ff85f70302) (w 0xbc0f6886900da 0x381443688710b76 0xfd2017c0211092 0x2f243cf8795013e)))) (q (q (q (w 0x1b44eb894708ea 0xc43489d91292 0x84424802f0b7e 0x3814120886b1a4a) (w 0x1482010c8790bbe 0x1eea017ce490e36 0xbc20487fd00ee 0x92c13187d71bf6)) (q (w 0x25ec40b802d0702 0xb841a082a70d86 0x2b3466e886510ee 0xbe0ce802105be) (w 0x1de0ce85b912d5 0xb403b80a5005d 0x5d2016c021102e 0x8641cd807f0056))) (q (q (w 0x5a40ef8cd104ee 0x340430180531bf2 0x9dc6cd402b833a 0xb4072819d03ba) (w 0xb443480e50596 0x7a40828534805f 0x4146fd40539bf6 0x219467982a70ffa)) (q (w 0x398c4b3887700a6 0xb40ce802f02ce 0x30bc392402f8042 0xa941008a3f0cd2) (w 0x25cc65b86bf0d86 0x6740108817005e 0x15c60e402f805a 0x21941a0810d0702))))))))) (q (q (q (q (q (q (q (q (w 0x1ff41538a77196e 0x18244228df90b72 0xb4072802b005e 0xae0ce8021102e) (w 0x1c92016c9bb10dd 0x1274343402f9baa 0x24c41a786590c52 0x177c24d83810f82)) (q (w 0xba443280210e12 0x14e00188690056 0x21bc03bc94f1015 0x219401080531a66) (w 0xc434802b05d2 0x1594002886a80a7 0x1fdc03fc00310d2 0x1d741be815f1c4a))) (q (q (w 0x126c39e87491262 0x96c0d780ed01ce 0x21c400e805304a6 0x21dc01582e910ca) (w 0x27e50b802c80a7 0x17400e815f00fd 0x27c43589cb021a 0x21a4438887700a6)) (q (w 0x45c01081af0006 0x2b2c04f886b13b2 0x84174800310d2 0x76015887110ee) (w 0xe0c343820d14c9 0xb2029c25b0c52 0x21dc00e82d11016 0x84015800310d2)))) (q (q (q (w 0x1e6423a83f4803b 0x42c674841b083e 0x1fc4e5402d81da 0x74606809f10d6) (w 0xc434802110e2 0x14c0af407f90ee 0xb4086805d00fe 0x21c427f85df01b6)) (q (w 0x27c43589d91596 0x21a443b801d181a 0x6bc01582e910ca 0x8456880030042) (w 0x26b428a82e2803b 0x1bc44b98df713d2 0x16ec68086030e8a 0x6740108817003a))) (q (q (w 0x27044d6401d9bf6 0x9457d402b8402 0x1b427a841d10de 0x37442628bf4804b) (w 0x2dd4302852507fa 0x40443b802510d2 0x9642482a910e2 0xb661581a110dd)) (q (w 0x21ac10a816310ca 0x21dc0108dfb004a 0x840e3801d1092 0x14e0e38020804b) (w 0x21a439286451a65 0x219412f80030de2 0x149c178405d90ee 0x205c5ff805d10de))))) (q (q (q (q (w 0x37ec0128c0d0042 0x21dc432801d1092 0x312410a405d80a6 0x1742b5859110de) (w 0x14c43b8dfb0042 0x2ba016c021005a 0x21bc0db8865019e 0x3034016886b142e)) (q (w 0x21240108dfb004a 0x25c434b4025803a 0x21dc32d87270c72 0x21241c0824b04be) (w 0xd04224836910ca 0x76010801d004a 0x18c08680ed19d1 0x2c5c06684430f3e))) (q (q (w 0x21a4010c2610a5a 0x3174012c86f0006 0xb4120886a805b 0x21dc01d8e4680a7) (w 0x21e4436805d9376 0x21ac437821500a6 0x21bc10a821b005a 0x17b200ec01d10e6)) (q (w 0x8c41c0822b045e 0x22cc00e402d8daa 0x19140c0802e803b 0x34e2017c5e70bd6) (w 0x9443540538e6a 0x90402e8878804b 0x940018dfb10d2 0x181c2a1400390de)))) (q (q (q (w 0x62461440258506 0x79c02481ac80bb 0x9e4306816903be 0x1fdc5f484628093) (w 0x3bc09a81371b4a 0xc291812509ce 0x1fe43c801d10c6 0x1f4204fc44f05ad)) (q (w 0x218a03fcdfb00fe 0x1fc432801d0186 0x37ec40583410fee 0xc2af88790006) (w 0x1fc00e82d480ff 0x904043886a803b 0x157c001401d803a 0x2352001c01d0fee))) (q (q (w 0x2bdc5af401d8b42 0x35e446c407f865e 0x16ec2ff81a6810f 0x28046ba40a58cb6) (w 0xa057c24b050e 0x29404340c3865e 0x291a043c88310aa 0xc1400140a5866a)) (q (w 0x1bc42d48c82819f 0xf1407c874881cf 0x1d943a38299058e 0x814013815f0eba) (w 0x4062db85c70b8a 0x43a08bc0a50185 0xb02092c58d0b26 0x273c31541638a5a)))))) (q (q (q (q (q (w 0x16ec2ff8c5282eb 0x69e0c480a88343 0x6de27f81470105 0x58c06989dd15f5) (w 0x76e07a84ae82c7 0x24dc153810305c5 0x10ea08fc603023e 0xd6c6ca42158652)) (q (w 0x90614d8d268463 0x6b2127c595013d 0x34dc3494257847e 0x156c4b1427f8d36) (w 0x2342154c54b1872 0x258a16ac0f50072 0x165466742d788de 0x237439b82a885e3))) (q (q (w 0x2372154c8c305aa 0xfec21a42d585aa 0x155c4fa88d0860b 0xb5a154c2a9026a) (w 0x312c58e88eb0a76 0x3141ba8ba30de2 0x239c0a288fd065e 0xb5e68680030552)) (q (w 0x23f40628ba50749 0x20c42f8375028a 0x239c686800305ae 0xb5e16a84ff0552) (w 0x239c0a2882311f9 0xcc61548d0d0006 0xe6e0998a4d0fd9 0x217c06b81b711a1)))) (q (q (q (w 0x6de42f839b101a 0xcbc58e8ae90579 0xb5c19881b6865f 0xc15488e705aa) (w 0x23f20dbc8c31a1a 0x26d2154c5a10afa 0x223415482d593fe 0x13c2154c8e7036e)) (q (w 0xb9400142d7854e 0x41408184f08663 0xfd6615888c8737 0x27420dbc1b70552) (w 0xb2c6b042a98ef2 0x18141fe8bf487f7 0xfdc2c784968837 0x1b5c36a88d8883b))) (q (q (w 0x10ee13e884e886b 0x237a231c0dd118d 0xe44004475880e 0x12cc1ff44af9006) (w 0x12ce2938103148a 0x41418189270029 0x18ec6f543038a4e 0xd8c611836716be)) (q (w 0x2bf44624511888a 0x15f65a780028a2b 0x22ea2dcc3690a29 0x2ccc5c245c395fa) (w 0xb9445e800302ae 0x22fc154885114fa 0x71c41283370de2 0x16e441385c3118a))))) (q (q (q (q (w 0x2572172c7351176 0xb940db433785d2 0xe446442e59856 0x181428845b991aa) (w 0x14461b484c5109e 0xb7a2e1cb8b0005 0x13f40d58525147a 0xc60be80310012)) (q (w 0x1182044c0890275 0x172e0d5844d03d2 0x23522e7c10508c1 0x173c5b785d9998a) (w 0x1a5c33a84930b96 0x89c044808f09a6 0x14441b386050062 0x1af41b18b5f1846))) (q (q (w 0x134c09d40318d7e 0x2cb453580310d36 0x1c1c1b18b5f06ce 0x308c31c856501ea) (w 0x149428e40318e6a 0xc416885d907fe 0xd8c5af851101ea 0x18e438386f30d7a)) (q (w 0x3952018c7351846 0x1482044c59b0972 0x3314555408f87fe 0xb44047859b8bb2) (w 0x1c3c14788608b97 0x351c0d582df01ca 0x3c34b87530c8a 0x89c0be80091122)))) (q (q (q (w 0x172c53583210246 0x1bcc0188d430112 0x1c1c35e86bf0dce 0x14441b38b2d0682) (w 0x308c31c836316be 0xab461840318e6a 0x30ac01840899192 0x6dc17285c3055a)) (q (w 0x17e4688813a8063 0x134c2d8819d085a 0x18442f083b904fe 0x2d7c31c803105d2) (w 0x1cd41728c2b1846 0xc61b38363036e 0x9fe4198afd108d 0xd9c13f8ab70061))) (q (q (w 0x2d7c34b40319856 0x1b1c24986f50dfa 0x32641fb82cd0a32 0x139c29281d70972) (w 0xaa457e80890e6a 0xc419b831f0b7a 0x30ac17285c30e6a 0x1e3c6c0428f836e)) (q (w 0x3740ec83c108aa 0x2e1422f8baf01b2 0x23dc4d381570b6e 0x1b34147886111e2) (w 0xc419b8d470b86 0x6dc172831f0e6a 0xa3e55588d483b3 0x76661581d90b35))))))) (q (q (q (q (q (q (w 0x2b1c5c0845f17dd 0x215446b8d2f134e 0x2eac23142a98d9a 0xab470286050d16) (w 0x214c6b788ca859b 0xe8c16685b501ba 0xc7c36685690242 0x189429f8735066e)) (q (w 0x2fc08941218c6e 0x2fe29f82090aca 0x1cd405f81210e0d 0x118c2b28460817f) (w 0xab47028323017e 0x89c007817c817f 0x134c09d81230aa6 0x1d4c31c843b0d36))) (q (q (w 0x2fc5af80530402 0x1cd419b831f055a 0x273469a40bf8c0a 0x2d7c31c843b0d36) (w 0x1bd43798dcd18fe 0x76430280bf0d76 0x1cd401885c31856 0x27205fc1b705ca)) (q (w 0x1a64171804d09a6 0x68c3a986c30492 0x1363028b550cbe 0x215c47081a911c5) (w 0x30ac366875f15fa 0x2bf43af409d8b86 0x4840eb80888243 0x27431286970cca)))) (q (q (q (w 0x170c61584d3012a 0xcdc1728271009a 0x1360db87350062 0x2bf404ec0dd11a5) (w 0x4ec2b280890243 0x14c2e18c2b009a 0xc7c01880bf03f6 0x201a026c1b705ca)) (q (w 0x2b1c5b8405381aa 0x3542e3880908be 0x21f435a829701ba 0x1fd205fc15715aa) (w 0x14c36680bf01aa 0x291a029c335061e 0x68c70285fb07fa 0xab402986050cbe))) (q (q (w 0x1a5a029cab7066a 0x76c46b40bf905a 0x13402982e48247 0x291a029c5c3036e) (w 0x153c6a5417d954a 0x40c1d7800f0353 0x1b0c171817d0a12 0xc1c6e981d31b92)) (q (w 0xb94029860b0c62 0xc439a85c3055a 0x2adc13883350666 0x4ea018c1b7009a) (w 0xba42f0819707e6 0x13419a8ab70062 0x6dc39a82e51856 0x2dc2018cc2b04fe))))) (q (q (q (q (w 0x129c00c404d88be 0x4ee169851e80a7 0x16b20bec03911a9 0x20c00141d386d2) (w 0x7ee2a98e4283b3 0x1e12124ce051171 0x100c2fd427f9cde 0x90416142978cba)) (q (w 0x14d468e4241858e 0x155c00780150032 0x30f451842cd8ab6 0x2a0454d42df946a) (w 0x21441db885285cb 0xc8e0078e5c8643 0x128a199c08310a9 0xccc46a4337802a))) (q (q (w 0x2384041885886c7 0x36242a683368107 0x6419b43b98aba 0x199c2cb898c866f) (w 0xc8e00a83228783 0x159c19b405380a6 0x158419b43f38aa6 0x2aec086442d8a9e)) (q (w 0x115626183368877 0x38da230c1810f49 0x2f1c2c344a38ee2 0xcb400144a7866e) (w 0x5cc19582b4865b 0x2434247898c8987 0x139c6ff85098b2e 0x218439580f510aa)))) (q (q (q (w 0x144406b88528a23 0x35c28688548a23 0x18c58b879e8a6b 0x3bc130810d0192) (w 0x14d429288510a5a 0x98628880d710a6 0x19146c381010d05 0xd0442c898d0b6e)) (q (w 0x23ac2cb885b10be 0x2e1c1e0803b1b52 0x2e5c2a986250ace 0x1cac36c8813055a) (w 0x159408a88530d96 0x4561a08c9a8203 0x159c2a98b871b52 0x1b6408080030e56))) (q (q (w 0x4cc1438cc28203 0x98408087f4850f 0xb54425410190c2 0xade15b800284c3) (w 0x406430810104c1 0xe428642619052 0x406080873a8a1b 0x404288cddf10a5)) (q (w 0xaf4001410184c2 0xaf657e885684c3 0x1eaa29acafd0201 0x204c1cd808f09de) (w 0xe242f18b86811f 0x149461284e70a4a 0x198c659871e8713 0x15ce2b980a08a7f)))))) (q (q (q (q (q (w 0x13ee227859509f5 0x1a12151c2a30005 0xe022c3c64f0f1a 0x365c180459b8ce2) (w 0x3ae48480ea8b5b 0xa0b8c1710005 0xab4155416582ca 0xad615a80028557)) (q (w 0xa15cc2b90005 0xaec001432b8656 0xbae17580028577 0xa0b5c16b0005) (w 0xa7c00142e785ce 0xa861508002853f 0xa193c3270005 0x5cc001416d82da))) (q (q (w 0x5de0bb800282e7 0x5fa176c2ad05d9 0xcec001417f855a 0xce619c80028677) (w 0xa2d8c96f0005 0x29e400145cb93c6 0x17664fb80028b9f 0xa2f0c9930005)) (q (w 0x2a6400145e3955a 0x17a654980028bcf 0xa2f5ca870005 0x229c00145ed8f42) (w 0x17c65ae80028bdf 0xa2f9cb990005 0x2d9c00146199676 0x188e5b480028c43)))) (q (q (q (w 0xa177c2ef0005 0x298c00146279706 0x18b64d080028c57 0xa31ec2ad190d) (w 0x72c001464199c6 0x193e6b180028397 0xa32cccbb0005 0x29a4001452b8a56)) (q (w 0x19ae15689ca8cc3 0xa336cc6f0005 0xe9400145818b02 0x5060a08002874b) (w 0xa337c8230005 0x345c001467198ca 0x19d66d680028ce7 0xa19fc2ad067d))) (q (q (w 0x8f4001467b9bda 0x19f647c8002847b 0xa268c4d10005 0x184c001456d8ada) (w 0x1a066c280028c27 0xa1bfc37f0005 0x395c001461f8c3e 0x3f607e80028d0f)) (q (w 0xa040c0810005 0x65400141438286 0x60008002832b 0xa1ecc3d90005) (w 0xab414645478a8e 0x1a2e1568a36851b 0xa03fc07f0005 0xab4124468f972e))))) (q (q (q (q (w 0x6860d080028493 0xa156c32f0005 0xb7c001432f98aa 0xcce199800285bf) (w 0xa1b1c3630005 0x130c00140838106 0x25fc712837c8007 0x225a261c34d12d2)) (q (w 0x732350c133181e 0x7360c480a90c8a 0x157c25780d7118d 0x13ce2dd84f2895f) (w 0x2362354c0ef1105 0x1dda057caaf015e 0xd563a4835506b6 0x1a021adc5e5090d))) (q (q (w 0x15c57389850486 0x32a408680d51172 0x200c07782830e72 0x237409b81350fc6) (w 0xe9a340cc2b1106 0xa0c39c8681022e 0x454175468191ba 0x30ac64988830d02)) (q (w 0x45408b83a2822b 0x215446e82830e72 0x45409a8a46822b 0x45642a868105d6) (w 0xd1a08bc2890fc5 0x1c92340c7070c4a 0x49c2fd46ab8de2 0x199c4b686bb0d82)))) (q (q (q (w 0x49e20185971aae 0x23ac4a0833f0bc1 0x129c21b83df0b9a 0x16441f48009008e) (w 0x123c25b84450a96 0x1ca4293855f050a 0x202c7098245018a 0x1be415086c6808f)) (q (w 0xcfe25b8454850b 0x27a22ac52717a5 0x16cc63c833f1486 0x1a94213409f8b22) (w 0x347c5138724884f 0x147c64086670c12 0xff428c86c10d7a 0x15d42a28748894f))) (q (q (w 0x151633386aa896f 0xdee1bd8677066d 0xffa2bac1b71141 0x231a2e6c54b0ab6) (w 0x3ac46646a59212 0x82e10584dc81d7 0x234a26ecc33118d 0x30ac44089090cde)) (q (w 0x137626e88c71192 0x1b4411682f3173d 0x232c62682011ae6 0x29f446686630d1e) (w 0x71c4128a090c6e 0x2344397882b0de2 0x16542cb8cf508b2 0x23444158b531296)))))))) (q (q (q (q (q (q (w 0x165438e466f91a6 0x1afc15d46af8dee 0x1ae6061873514fa 0x2254368c0dd03b1) (w 0x12645fa8cf10c02 0xe6c4e987db1352 0x2252370c0e509fe 0x1b8444c8557129a)) (q (w 0x26a444c46e1909a 0x1b8420d8499099e 0x106e08281030f6e 0x41a370c00103b1) (w 0x2bec42646e98016 0x15542a4811c8ddb 0x1bce27385230ba6 0x1be62c7858b1ad1))) (q (q (w 0x237dc1cf03d9 0x30fc44d86ff81ba 0x10c33f8a288e17 0x12742da85370b8a) (w 0x186c59b8c3f1cc2 0x1b2c2ef889b1372 0x213403688a1081e 0x225438484ff0dfe)) (q (w 0xf84385449d8de6 0x2254426806d093a 0x363408f449d8de6 0x180c6968d0719ee) (w 0xada08fc19d0b76 0x1c40b581dd0472 0x19b417381030736 0x1f6c06e829f09a2)))) (q (q (q (w 0x67408f89b914ce 0x103c384881f093a 0x47e45086f3112a 0x14dc02085ed0dd9) (w 0x13fc2f6884d13ae 0x103c00089b90bbe 0xeb2020c6f3112a 0x186c36084ef0446)) (q (w 0x1041cd866d0a42 0x103c37c881f0002 0x37408f840308e6 0x24e2020c6f3112a) (w 0x147c360841b035e 0x224c1fe85270a32 0x1be42ef84ff0082 0xfec1cd4041857e))) (q (q (w 0x129c545811d01ca 0x224c1fe85271486 0x47e02088a30df2 0xdfa1fdc0e515f6) (w 0x32a43ed807101ba 0x40c07286f3112a 0xe6c08f83fb109a 0x371a038c0411146)) (q (w 0x104451861b024e 0x1060d7811f081e 0x1bcc08fc0dd1129 0x19b2020c0410002) (w 0x1c4020884d01ba 0xd52020c6f3112a 0x1adc26f82c5078a 0x74e39581d280e3))))) (q (q (q (q (w 0x222a0e4c1870391 0x182c2ea435582a6 0x2e6a1bfc3c90c66 0x2d221e2c2830e5e) (w 0x9c41cf43c9862e 0x224421f42718e5e 0x8e434943fb8c16 0x2bf446a42399412)) (q (w 0x291c35081168837 0x45e44182931926 0x325408b80a50745 0x19c464988830526) (w 0x2374141872f1172 0xe7c0b2814a822f 0x1cbc17580c30c3e 0x32c026443f8506))) (q (q (w 0x1b2406e85c712ea 0x1204053404d8b6e 0x1e641328c131836 0x2e43a4874b0efe) (w 0x1f403a87e30f8e 0x5740f0805700f6 0x10fc026815102b6 0x63c08b840f0c22)) (q (w 0x9a44978181031a 0x6bc4418c930b6e 0x236432288970506 0x38a2053c8dd0cb6) (w 0x802052c8dd014a 0x29417580cf0092 0x196c33180a711ae 0x12646e8897105e)))) (q (q (q (w 0x1a62052c67111b9 0x2e630880a7905a 0x29e391856b014d 0x88408689dd0f81) (w 0x9c5c48411082e 0x1c242db859f170a 0x1a5c31288831926 0x15ac2d188dd1062)) (q (w 0x183446b40278e46 0x29c30388d9004e 0x1c8c2b580b91172 0x23540528293192a) (w 0x6bc1418049022a 0x324c46e88970e5e 0x27fc39140279106 0xa4c19940498e5e))) (q (q (w 0x1240a58c950c6a 0x1cbc44186971926 0x1f8c09b827a8093 0x494077847113a6) (w 0x220c34b88550e46 0x12602488d50e5e 0x90446b8b230b8d 0x18d435186b501de)) (q (w 0xd040a58c950406 0x21544418c930092 0x12639786970c4a 0x20c446a84c90249) (w 0x21c1b140a58e46 0x274c3f184d51936 0x2941a0836b01de 0x21544418c930e5e)))))) (q (q (q (q (w 0x220c41780ae810f 0x21c02440a590aa 0x3bc0544049814a 0x191432d88d90312) (w 0x220c01388550092 0x2ada013c8dd112e 0x21e7148049905e 0x2963f18a530551)) (q (w 0x21c0528095148d 0x196c46c81cb0092 0xda462383690e5e 0x198c479408791aa) (w 0x2374397808703e2 0x21e01388971856 0x1243318ab90451 0x9c1b48087078a))) (q (q (w 0x9e46e88970e5e 0x42024c3c9112d 0x153c008cdf50c62 0x3d40a38a46810f) (w 0x2962ab828e812b 0xf3403d828d1915 0xeb425c81fe814f 0xacc27583230c7a)) (q (w 0xc12054c60b079a 0x322a057c0150972 0x2542b185510152 0x2a405383fa8153) (w 0x182c1e680950aa2 0x111c2268010812b 0xf340e2860b0566 0x2bc262804a8023)))) (q (q (q (w 0x19d436089288097 0xf340258010814f 0x463058095014e 0x322a025c0f10d51) (w 0xa3a008c01109d2 0x442948525139a 0x29e292828e812b 0x1aec37b837f1a69)) (q (w 0x4429480a68153 0x1a4424980868023 0x18c42b080fb0e4e 0x247a053c60b079a) (w 0x2bf406340af879a 0x4600884f5015e 0x29a057c6450a65 0x300a008c011012a))) (w 0x958e5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127008962437172),(1,8449478081654073696308),(2,55531042054180),(3,220453289377796),(7,119860593524869),(8,132506520821961),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,123159664377942),(16,6510256201),(18,9408924972109620846761),(19,1148535560240545856),(21,77077359874610465344946338),(22,56629546983471),(23,5172564151739347282579289988153414),(24,1144020420506026056),(25,7231862353554427674757),(26,8523364137141049639047),(28,712789),(29,140203907539151),(32,72544072586067930839965760),(35,631421964071236519983316541622),(36,7896165835827206135861),(37,14362787863),(38,3800484182332507717638),(39,1085494519158989007),(41,68312352539015470499979442),(42,77077913371533560258347208),(46,56629211357225),(48,572022031244599355),(49,218257957208073),(53,328798509677707281),(55,572012684523511885),(56,2393579378500808799242358870032388),(59,1148541614466539568),(63,8892199939423035736116),(64,864792295807041588),(65,8412724196293774852148),(66,5435965562736259444524163035881476),(67,8892375604549931090124),(68,123159530176565),(71,326707962743081625815902785433946595295272),(72,954873077802803222),(73,31133566358615309953417220),(74,9408965510002818662575),(78,139652204838965),(79,77380661308242536896733344),(80,53332622827593),(82,14363041888),(84,631425289023086849181066272864),(85,69825498570825),(86,59380406591561),(87,8892393620597371691057),(94,19608202276109288196864828273848401939),(95,77380144857966260683284574),(97,12953559092),(98,1966243),(99,139649050722388),(113,3099287206958198734852),(115,9445881516150925041825),(117,8301989652371232948279),(122,1744983),(126,8449478085502699847732),(128,106114147401768),(132,117659019157544),(135,981902380337037398),(141,30829748429675369062522886),(142,981897982156210240),(143,116561117970485),(144,139652204601397),(145,15302574180),(146,9408852910117939150934),(147,9408884439713444389047),(148,6375858184),(150,77380661420770396583018518),(157,67103352950434545674936487),(158,77379554463065167384551569),(159,292763116058779656),(160,1013416030373150772),(161,125906028175412),(162,8523620407),(163,125908511531209),(165,140200686117036),(167,15369576611),(172,14905478154053029838877),(175,10773132750418941878276),(176,10773348923201055662084),(177,4685909884021946785821),(178,95119098552372),(181,92919806599220),(182,125905424130100),(184,95118829854772),(185,125905692565556),(186,21103786568223535939442643953273323524),(187,125905155432500),(188,103908144218140),(189,1026915284316102788),(190,123159664394325),(191,1026915284114505781),(200,17531416839961858464342022),(201,1044962122512515238),(202,1031448572636536884),(208,1085494519158644788),(210,1085494519158964424),(211,495452587550908438),(212,14698119221),(213,1035923583082487942),(214,1035927981531652230),(217,140203907621071),(218,1026940575633997924),(219,131954348261448),(224,287229293081465383518948442118),(226,118761551593619),(227,140203907670206),(228,531454995955261447),(230,77380661294669604868923414),(231,76775645059170552631640265),(232,314472437570318808775186169892),(233,1148524020201087149),(235,14295875680),(236,1026874047126208553),(237,15301640279),(244,968375087236694163),(245,8523538497),(246,1071983720276877513),(247,2250764014361342476316),(249,2089123),(250,124259512541362),(251,722992045518114597826852093956),(253,116562058256468),(254,1819524072808636460),(256,102266259734690),(260,1040449725718405270),(261,522473088689250349),(265,123159128023136),(266,38552297649236088443385209427043041416),(267,1080969473349263401),(269,56631359103049),(270,125355601207437),(273,8560329705974398378119),(274,9445881515601101832366),(280,252558810625198520023753236484),(281,127558852305022),(283,631425288912419899384035377314),(284,633902378027517763355500060834),(285,19647295310230786880356356),(286,77077913362517014281994292),(288,35665599322618872151064580),(291,35738289152045),(292,117661166534709),(295,9445881515601102069975),(296,4362461201),(299,1035932929870848134),(300,35738154803217),(304,103366442385460),(307,98530627489892762130653190),(311,255033179546553315131432206340),(312,77077913200375332196516015),(313,1085469776657268881),(319,2068986535140217422234470829850628),(322,1148542163887808564),(323,72845455400660107969831048),(324,4899397649),(325,8523358263),(327,15034138720),(331,8892375605649576943782),(334,125351037239324),(335,12282388532),(336,12550823988),(337,12013690932),(341,837769598262722613),(342,9408920466859719327796),(346,846777896962129972),(347,103366442500148),(348,101167016476724),(349,103366039732276),(350,123156577640488),(352,217711825920076),(353,34088551759894),(357,1122326),(358,1013429776751140929),(359,382841705675980841),(362,140200686051425),(363,1080964527896445060),(364,9408924972110560370878),(366,2555860942179922658159066190561298),(367,633902376256387097212742672436),(370,70126220951342822947627143),(371,101717107875892),(373,106115288604724),(374,105565532897333),(375,864794493823778868),(376,1148538315999994006),(379,532535),(380,274745968568901640),(381,140201625657527),(382,382841706682613801),(383,4169459609948582846505),(384,15101182036),(385,8302003219252859297927),(387,9445818459157327061168),(388,8892371100951109099721),(389,9408852906269715611783),(397,69826370822199),(398,125358620573724),(399,8892362078356543864994),(400,7822320299544079278120),(402,9408924958914206163106),(403,12685107252),(404,69823399142073764716929186),(405,106115557072948),(406,106115556941876),(407,6936804489577269633076),(408,106115288719412),(411,131956026753228),(412,12684992564),(413,12684861492),(414,9408924949018198687901),(415,1080987620258488521),(419,486445391383535689),(424,69824827367479),(426,490921499461754888),(429,6571775565405392154013883672100868),(439,77380661335251488196714671),(444,4169256924873794756614),(445,68010121102126211715899494),(450,819750800968704151),(451,56630687965263),(452,77076954059761539832152104),(454,508942496182009901),(455,19647184611749197334495236),(456,287232618106990083076927111196),(457,454899299512557576),(459,454917444138770437),(460,62126769537065),(461,1080982120351064196),(462,58337681405931764137042065),(466,77380661164101506740518964),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(474,292764215100547078),(476,131956496515229),(479,77077802650515278864507046),(480,1153061707843297487),(481,302093037177455999925646581810),(484,7896165777551680577589),(485,328798510952816644),(490,131955757547605),(492,596759038729724023150413791284),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(497,9408915961055632162844),(498,4353895526038445301828),(500,77077323008161509486805126),(505,16107815069),(506,1080987618579972150),(508,1085494517682479270),(511,8043748802220925706402),(512,8560329705973458854023),(515,139652204838999),(517,1148550411634614491),(518,1035941177416278150),(521,7933045769745772126249),(525,123159664648278),(526,71939388270291888180371598),(528,15436791910),(530,100066095005750),(531,67627347927078),(533,382837857251065897),(534,16107872462),(535,77380661380303427321823394),(536,53332152950839),(537,1044962122310475815),(538,15436791927),(541,954873081829687318),(544,77075920911479125554020514),(545,224306412503116),(547,923326993851793540),(548,140200551833772),(549,405370700942639145),(550,932334193106534532),(552,43985364615209),(553,986377388634980484),(554,70126220946838673564442760),(555,119860593524899),(560,9408924972660920205351),(561,117661971955765),(565,348489191426497603892315798599155198771376),(566,7315398701),(570,139652339761278),(572,72846562295392469364818062),(573,53332622827535),(579,97926681115942210632744964),(581,7637744768020833730696),(584,495452588758982663),(589,26642407428),(593,30226466282644251840389124),(595,77077544396112542662516937),(598,62129789599789),(599,123709421158486),(601,68010010372119423368839315),(602,4899397639),(603,8214556646256115929675977248096260),(609,1819524072808570909),(619,125358688600164),(621,77077323003650213278130359),(622,7896161332782904803380),(624,117661972824128),(626,14757823148216879308818),(632,131951194325124),(633,1040457421494190213),(635,139652271947829),(637,9408875425917187055816),(640,40135395975204),(641,1040457422434017446),(642,51682885550102),(643,292188910518474554870438731817),(644,9445881502405955829967),(645,6308945990),(646,11275001896),(647,9408970012505484394658),(648,116559508111400),(649,1130534363857469479),(650,139651399295048),(651,71939609680768615469858967),(661,9445881505702946955316),(662,6510190665),(663,70126110225840185393356998),(666,106114147164200),(668,292180146507294648007045201924),(670,463909248217456662),(671,77380661420846272885686447),(672,67708074096648892068585638),(673,77077913376038258994585776),(674,1148544913472348350),(675,828762947891413044),(684,572022030170775574),(694,9408690758538101014580),(695,69823350890525),(697,53332153065545),(698,131948912115776),(702,77380476912842898412945460),(703,572013783632502857),(704,1031427681043161140),(707,4686022498755535306799),(717,4685981953712290537520),(719,59380540940356),(725,69826907660338),(726,140203236532308),(728,101167351963700),(732,123159665344608),(734,15436906723),(737,12953509940),(741,846777897297674292),(742,1013428127148859554),(743,846777894210412596),(744,58337460022479383659036822),(745,8523409190731657134287),(748,101167016550452),(752,103915527094324),(753,77380661146095355977547828),(755,828762948495392820),(756,1031425481684066356),(757,1022420481855488052),(758,100616656429108),(759,64986477986644278412492852),(760,869299193969295412),(761,106115154346036),(777,4665449443192504893208307923222580),(780,9408924967160140546100),(782,508950742452011053),(784,140203907194932),(785,77378373745326066140307508),(787,131404324462644),(789,9408924951217289052212),(790,9408924951217758814260),(791,4021840609816753848364),(800,101167352021044),(801,1080994217999302828),(805,35738289086493),(807,1144015472704012340),(812,1008912425845964852),(816,633902377621486702609304911924),(821,10469679157),(823,4361243009698783186267561357926441),(825,101165607051316),(829,9408924972107942871092),(830,77380144655278989490069556),(832,77380476674106483530178633),(835,1148542163887775796),(837,100061262823477),(839,1153061708178661428),(846,4362469423),(847,7121271975400583823510),(850,963886877013344311),(851,77380661380308926490812592),(853,140203706269886),(855,1153061708313092311),(860,1085493417231024180),(872,1026874047126478889),(878,292767513970974726),(880,8523219974117707382825),(882,572017629976780822),(884,100065692663941),(887,88255274414892394825711620),(889,8523409190181766955072),(892,1013432526134837312),(893,76775645023141755612676297),(896,454917444139032612),(904,1013431976379195590),(905,69826371108926),(926,213856219611140),(927,8523276326),(928,216055242866692),(929,572022031244574779),(932,222652312633348),(933,224851335888900),(935,21762140573662811898560516),(938,3318029),(939,2751774725),(940,55531847458893),(941,3318043),(944,3252517),(945,3221561349),(947,3350821),(949,3252519),(951,216057927548972),(953,217707194990636),(955,222105241501740),(957,522476937181208581),(958,4686004449718382747689),(960,222657145061452),(961,123707272380444),(963,62128782958640),(966,572024230804594735),(967,3318085),(970,3252551),(971,3318087),(975,217709342736460),(979,64874877435942),(982,47153641555681391724101660),(983,108312969494662),(984,900800198816596040),(985,954843394345042004),(986,4161200181),(987,864771401797632064),(988,77077913376038260135559344),(990,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(998,1008886589873487968),(1001,657604719426961424),(1016,140203706032311),(1029,140202833797310),(1034,572010484829003831),(1038,34088551882790),(1040,572019281996062758),(1042,1148550409084182690),(1044,92369513611304),(1050,1085495068646285488),(1051,126458132217884),(1052,1153061708514181295),(1054,1148543812014432418),(1056,68916815426303685291212965),(1070,69826907979835),(1075,4280099526050402705444),(1086,454900949786730537),(1096,1085487370991116421),(1106,463918595274448951),(1109,8523358268),(1111,69823350874141),(1112,15302557813),(1114,77380661380311127124476073),(1120,5838807047),(1133,69823350923293),(1138,572022030170824763),(1141,9445881509552244400290),(1142,1148550411634647238),(1143,1819489987478298665),(1151,4362567735),(1152,113262583849024),(1153,8523620439),(1154,131955690438684),(1155,1148524020670759074),(1156,8523538487),(1160,9408924972111030313161),(1161,8818399451779626819734),(1163,1144031958868172860),(1164,1153061708313116883),(1165,67624126308374),(1168,531458844581601302),(1170,117662039932992),(1171,1013428127551529110),(1174,1067469667436363860),(1175,531485236082286662),(1176,217707664891948),(1177,123707943723072),(1182,76775091548746555648524420),(1183,59380406591556),(1184,140754603049148),(1187,55531042119757),(1192,140753327587507),(1193,69827176415294),(1194,3320765255823988736044),(1195,141303418191936),(1199,9445881505702947012790),(1202,14966071376),(1209,1148522920622260386),(1210,522474188402360356),(1211,117660629762112),(1212,8191322758101015797768),(1214,572019281996005438),(1215,69822679752751),(1216,1144046255203950665),(1217,572019281996062790),(1219,8560320698775009566884),(1220,35737148137501),(1221,8523358256),(1222,140754603065566),(1224,7971279163146842526344248188829734),(1226,522450545815232548),(1227,30226466255621554296102916),(1228,1044961022799618249),(1229,16778936483),(1231,124258908332179),(1233,531458844581601318),(1234,571992890495377446),(1237,495452589698629654),(1240,11879309377),(1241,981897982155915292),(1242,140202632290487),(1244,8412616123095850721344),(1245,7584096329),(1246,9445818464106941382829),(1247,62126769553449),(1249,712712),(1250,1237000),(1252,55531042127945),(1255,218254266122244),(1257,2751643665),(1258,1017933926738911410),(1259,40136872591401),(1262,218256749289476),(1263,47833453936695),(1264,139650191073343),(1267,9408866420359413891126),(1270,9408965510005369061569),(1271,141295700672576),(1273,109961632456776),(1274,131951865233493),(1276,71333560125763489279221905),(1278,104465954168995),(1279,1826913),(1284,140754603065534),(1285,4353823453049633685526),(1288,454903698095939622),(1290,531460493849042982),(1292,35738154770449),(1294,118761685950660),(1295,572024230804963393),(1298,9445818464106941358256),(1300,40135395975206),(1301,106115221446708),(1302,69825901289545),(1305,100066027806774),(1308,2555860939762476901350322098241609),(1313,1040455223679312073),(1314,972895730301067411),(1315,117658213859381),(1316,109960826789897),(1317,531485236082286630),(1322,9445881521098123124919),(1324,62126769553425),(1325,12684615745),(1326,140754267111533),(1327,77380144799408473029337248),(1334,8523251547150365376687),(1335,596757224935094164644416766128),(1336,77380661380308927966355521),(1337,495452588557656105),(1338,77077913371520365246292130),(1339,9408708773487305965734),(1342,1153058959735431356),(1346,77380661366797577248817318),(1350,1085494519158849702),(1355,9445881484811622039727),(1359,572019282331623472),(1361,828762948696850495),(1363,56631627399206),(1364,69826572197929),(1365,15033172055),(1367,9408924972108614082722),(1368,27179327494),(1369,531481385576587302),(1376,77380661380303427791585442),(1378,27447959558),(1379,56627600588807),(1380,900819985864597567),(1385,62125158727697),(1386,454896551270432809),(1389,98414210039863),(1390,80273342496855),(1393,218257957208068),(1394,7584096333),(1397,19276098101260002734855728285442482217),(1398,31131979875570177766735876),(1399,140754602934462),(1400,140203706294494),(1401,55530236723205),(1402,8523595831),(1405,4899282966),(1406,1040481),(1407,64875347238962),(1408,139652204601428),(1409,140203907334241),(1411,7584096335),(1412,7584096273),(1413,954842293423841364),(1414,9371914363979785339006),(1416,1085497268072390852),(1417,463926292258414633),(1418,69823350833199),(1419,794715),(1421,4353895502397200211990),(1422,140203571814588),(1424,1040453574143418569),(1426,5192893616968061177324143782051902),(1427,105563585945664),(1428,1753251),(1429,64875347238931),(1431,8523620443),(1435,454910296977907753),(1436,131957302001836),(1438,60480052543558),(1440,4362526768),(1442,139652271947804),(1443,117110202613788),(1444,117662039064604),(1445,1144034165945630846),(1446,450568),(1448,62871559003799854209179781),(1449,9408924967160811716770),(1452,140202632290494),(1453,463924642386993193),(1455,1085473625552068770),(1457,26642915369),(1458,495452590638030889),(1462,4132561614353581309996),(1463,999917329072070806),(1465,140203907727582),(1467,1148548762098712766),(1468,4899397673),(1471,140203907596478),(1472,522476937315917860),(1474,59380540940324),(1475,981897982156013608),(1476,531481387456012367),(1478,7969961829224622252167),(1479,860252403705200678),(1488,69825297129531),(1490,141295700803648),(1492,56630687899667),(1494,9408924972110828986569),(1495,531481387657347079),(1496,1022380894336098340),(1497,12684107838),(1498,43985364631593),(1499,3099287206958534279172),(1500,463918595274473513),(1501,463910897484898340),(1502,8892398121995291893892),(1503,3691323399),(1504,125354795368533),(1505,999917329072046230),(1506,91820294217736),(1508,63777782014020),(1509,77078245444448234050519202),(1510,40136872099845),(1511,8191322758101015797801),(1515,1153054011127464123),(1517,123709420126292),(1518,1824027674583752780),(1519,1783495277937418316),(1520,1842007985816510510),(1522,53332622778385),(1523,1819489987813892140),(1524,1013428127752904905),(1526,999917328869679127),(1528,118211795820677),(1529,628941550078075305860471005377),(1530,8560262142083443769477),(1531,574473094970082798742581878982),(1532,981897982156128310),(1534,9445881515601102094542),(1539,1819489987679658030),(1541,531481387657076783),(1543,64875548565554),(1544,98531217821736868141146180),(1545,807172572984494191654445105224),(1546,463906499438460975),(1547,1085493417231130786),(1548,30829305680793252013326340),(1551,64877494984723),(1552,10846928735012546469897),(1553,869299743725289634),(1555,508942496181968945),(1556,4362526758),(1557,15101075639),(1558,1076486768202145926),(1561,794711),(1563,69823350931511),(1564,9445746393866841956512),(1565,531481387455291399),(1569,1148538315932745878),(1572,62128917299273),(1573,9408965503407695077538),(1576,69826572460105),(1579,6510272592),(1581,972895731307823254),(1583,51682885427238),(1584,9445818464107209556049),(1585,139653077254229),(1587,69825901027369),(1588,4132561614353581309989),(1595,6510305367),(1597,34088551882774),(1598,9445881516150320775343),(1599,1085494518957596873),(1600,9408884439714182586569),(1601,9445881521099398504670),(1602,62126769496111),(1604,4686004479958308077606),(1607,17047142519),(1608,1153058959399592109),(1613,64875347238965),(1614,118761551708365),(1615,35738288988177),(1616,8523276341),(1617,1085495068914892964),(1620,4899127313),(1621,77380144848943670346965168),(1623,1130525566757953671),(1628,1153061706366836926),(1630,571992890495377430),(1632,508967236401635369),(1636,569519521424225367597751271558),(1638,12818325564),(1643,3800484189480675614761),(1647,572019281996062765),(1648,572024230805119023),(1651,3763428559650096996358),(1652,27448221702),(1653,62127776063527),(1654,1335381),(1658,981901280825409620),(1663,727944410211952903635519995910),(1666,4686022498755535159343),(1668,423386197889835030),(1669,1153054011127783612),(1670,16107044917),(1674,7919591511),(1678,981902380739707084),(1684,277332120254906584634660798468),(1688,8892402627796626940069),(1690,1008926177124515936),(1699,17047535735),(1700,116558702215221),(1701,14228357173),(1702,4503229787095005882048728666259588),(1704,12819243073),(1705,76775645027646455489609894),(1707,9408884439714182652111),(1708,139648446742613),(1709,123155772080213),(1710,1071983720074371111),(1715,100065692762245),(1718,7932987261437885997188),(1720,1013428127551529107),(1721,463904850171043881),(1724,56629010030633),(1727,405370700942639110),(1729,572022031244574771),(1733,180229),(1735,999917878962077875),(1736,21762140668239504054755332),(1737,62129655373872),(1739,140203236532431),(1740,67103352950414751847989380),(1743,1035927981732978822),(1744,1148543812953972898),(1748,140754602811582),(1749,4706083592785844875715963922743428),(1751,9408924975409699152034),(1752,69826572197943),(1753,117661972742198),(1755,1148544911526043810),(1760,981897982156275784),(1761,5192893616968946868773949726392482),(1762,1017936126030790834),(1765,77380144848956864553672879),(1767,1819516376227233845),(1771,1085493419445919940),(1772,508967235126427693),(1773,140754602795196),(1775,92369446412328),(1776,819740899793092661),(1777,1035913683047981109),(1778,1026906483659022389),(1779,126454307012693),(1780,1842034374364053553),(1786,124809201172684),(1790,117111410720796),(1791,117111814160424),(1793,101167352012950),(1795,132506655170724),(1796,140202162692259),(1797,69823350825001),(1798,141303418437728),(1799,1819524076029878325),(1801,140203706294487),(1804,14295875612),(1805,1819524076029878332),(1806,2353036843121386543772753092526116),(1808,123709285892124),(1809,15100182556),(1810,1819489987679600669),(1812,140203907653820),(1815,712757),(1816,123159597285404),(1817,14294974492),(1818,123159530102868),(1822,117110874046528),(1823,116554675683356),(1829,123159597285429),(1831,950363987329343654),(1832,76775681952652651998339198),(1833,27179786246),(1837,954843394345041973),(1839,11953981098307493601284),(1847,4899266567),(1848,1076479072627450006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1782053c9730e3d 0x17c205cc7031b96 0x230456240cf8736 0x45601e874a81f7) (w 0x37fa08bcafd10c1 0x26ec42f415d8076 0x2144286885502ba 0x215c08b855710ae)) (q (w 0x155c15e415d8aae 0x72e2a783fe831b 0x5742b088130712 0x21820aec50d10aa) (w 0x215a0aec15d031a 0xd04355418d8042 0x2ac426141f194b2 0x161c675842683ff))) (q (q (w 0x1062110c6470db6 0xdf2114c3b30942 0x16242214247848e 0x1e4c60942658b06) (w 0x1d0c387876f0d5a 0x8ac21342698db6 0x1c3a13dc6db0f1a 0x1442057c381015e)) (q (w 0x1acc61d428d82ba 0x265c24d84f9021a 0x110c3cf80db19d2 0xaea154c6d50d96) (w 0xfc49042b382ee 0x157c146403f9346 0x574429818d051b 0x28c6c8418d90a2)))) (q (q (q (w 0x36c5a68c291682 0x212c0c6840f019a 0x28e2d2815d10a6 0xaf60ae80dd10a5) (w 0x217c57285710551 0x103c2df8813047a 0x16842d28477031a 0x442d815d10a6)) (q (w 0x28c57e8861057a 0x28c29a884c8147 0x28c14688568147 0x6362b38b868147) (w 0x632146c6571825 0x21840c6c5530076 0x14ba154c82915fa 0xee41ff84a70c2a))) (q (q (w 0x574409855d0a9a 0x164429382a90146 0xaf42a5833e857b 0x169442b42bd8552) (w 0x2e02182c499057a 0x1e640a88c130cf2 0x169406e8ce905de 0x16dc36a8baf0d9e)) (q (w 0x28c42c815d10a6 0xc8e239840f09fe 0x8041778171011d 0x25545f082f306e2) (w 0x25c1298b170886 0xdf41c087d50132 0xd040f88497048e 0xc8c42d85450cce))))) (q (q (q (q (w 0x217c57283051026 0x213415e88570552 0x113c22287090202 0xcea047c3f708e6) (w 0x574429808f01ba 0x215c4ff82a907e6 0x23e4148117057a 0x21442af89bb10ad)) (q (w 0x63442f4101811e 0xf439e41178202 0x251c114875d083e 0x137c5b6815f02e3) (w 0x144e482110046 0x1b3c5e4893f0156 0x57c157800482bf 0x2ac0378b6c82bf))) (q (q (w 0x2f24433815b127e 0x214c05188590d9e 0x5c40fb406f82ba 0x17045b6802309be) (w 0x2f2449f80ab1392 0x2b4002820f0d9e 0x2164190815f00de 0x214c42881010146)) (q (w 0x23c08b886102ba 0x57442981091052 0x27542ad80528047 0x196c4af85bd050a) (w 0x6cc70986190a56 0x8c6ef40538b22 0xb32011c15d10a6 0x199c19b406f8a96)))) (q (q (q (w 0x155c70980470ab6 0x30e42ad8b4a811f 0x4d46ac40a38a96 0x1cdc051c8d30146) (w 0x3c6cc40ab8aae 0x156c00c8457002a 0x152c05585910076 0x23c05140ab8a4e)) (q (w 0xafc2ab854b0156 0x3d4469408f8e6e 0x28e04788df0072 0x13d4055c039095d) (w 0x4062ab84ae815b 0x352c26e81cd0045 0x1cdc2af83010b26 0x2b407a80eb01ee))) (q (q (w 0x23e04780a30202 0x1c1c35e85a90a31 0x3ae36f85aa8147 0x359a084c54b17e5) (w 0x35c449e400b8016 0x156c08489270016 0x4260478709057e 0x23c08bc909095d)) (q (w 0x1482047c5570212 0x157c6a541098806 0x2bec011415d8aae 0x4dc21d415f916e) (w 0x23c0ae815f0282 0x26ca0afc55701de 0x57c2c7817181ae 0x6362ad855f0a96)))))) (q (q (q (q (q (w 0x6422b81071a99 0xaea0e6c015001e 0x526226814d0292 0x53653e8bbd0e0d) (w 0x53437e8cab0a31 0xadc15d82eb072a 0x57415184ef0186 0x6340e68a5f097a)) (q (w 0xafc047854b0ab6 0xbac0a641f18e6e 0x10146c782b70576 0x30c0f88149195e) (w 0x156c0c681cd02ba 0xafc04787370a96 0x1fe1ca807e829b 0x5ac2e782570c25))) (q (q (w 0x18c430b82eb0cfa 0x100c03f86990d2e 0x24005851f1ce2 0x12f452f814d001a) (w 0x23c15f818d039a 0x1cdc2a5815d0186 0x32a43e7400b8ab6 0x53606b807f81de)) (q (w 0x2c19b813d13e6 0x1cdc2a5855f0ab6 0x502005c08f02be 0x4f6005815d0b5e) (w 0x5c00680130291 0x5264e48bc08283 0x3940c481091bcd 0x1adc26c82c7058a)))) (q (q (q (w 0xd044f981098292 0x2c2d3855f0046 0x23c0af813d0db2 0x73625b8776831b) (w 0x7345e081550009 0x35643b1835d06ae 0x27cc0a4810909be 0x63440583a30496)) (q (w 0x23c0ae80c30e6e 0x57c36c813d0046 0x2c2d385af0abe 0x23ac1af8d588017) (w 0x57c2af81410016 0x4260ae87370186 0x1adc0c385830381 0x3bc16382c30ab2))) (q (q (w 0x356408486d90d96 0x23ac239813d0046 0x57c2af81410016 0x33439b815d0186) (w 0x157c4f9400b82be 0x5c40af808f0016 0x57c2af855b0a96 0x234a005c15f015a)) (q (w 0x12d40ff408f86a2 0x4f645284208213 0x25dc07a85ad011d 0x25dc09e800b0072) (w 0x1c1a047c0390016 0x1604011413d9672 0x18142698d308293 0x106400f811482ab))))) (q (q (q (q (w 0x3cc39e401f883e 0x277416040f381d2 0x57e2b28a46822b 0x118a0b8cda907e5) (w 0x18ac156418d82be 0x73644884368383 0xada0f3c1e70045 0x11bc58e41f18186)) (q (w 0x1b0c15b41ff8186 0x5b60b68022841f 0x2322114c2a10619 0xe9433042a38aee) (w 0x78c01142a98e62 0x2abc242869883c7 0x1cbc476865b00aa 0x119434b40558bfe))) (q (q (w 0x355c35d89ec857b 0x119c69a82c18b2e 0x2abc45a80250c0e 0x196c39786af1066) (w 0x14841c285fc804b 0x24641b583690d76 0x165c20182d913da 0x1f92166c72f0cb6)) (q (w 0x221434b84cd0512 0x2d4c182c3690c76 0x29d445d8aaf05b2 0x1abc01282cd1a6a) (w 0xc36419865b0e5e 0xc860118b791109 0xc8e19880c3073d 0xb8a199c63b0579)))) (q (q (q (w 0xccc01581a30a2e 0xc8435d86bd0d7e 0x29d445d8aaf0e3e 0x1abc01282cd1a6a) (w 0xc34419865b0e5e 0xc34182814a861b 0xb3469a8a751176 0x1cbc32d80250d5e)) (q (w 0xb0a012c833155e 0x15ac1f089ed0a26 0xd0432d8d0913be 0x221401288d501fe) (w 0x320405440ff86d2 0x9441985ff00aa 0x196c07f871f0d76 0x32e469a40558e5e))) (q (q (w 0x20cc5578a250a86 0x196c07f871f0dee 0x284419140a98e5e 0x2a140c08c5f110a) (w 0x15ac4198aaf091a 0x1cbc32d80ff05b2 0x2a430288bb11c2 0x154011802511aa)) (q (w 0x1c7c37b82d90b32 0x94397865b01fe 0x282a02ac0a90c0e 0x17d42fb83e10302) (w 0xf8423040a981ee 0x2ddc1a089df0586 0x2a632d80f70152 0x3fe38f8d511449))))))) (q (q (q (q (q (q (w 0xb3606e8e4b1191 0x34d20e5c5610395 0x18e464843058c6e 0xc8622e862e861b) (w 0x43e29d846f021d 0x2e844a986ad0721 0xb9c15b43238d92 0x22ac5864333853e)) (q (w 0xd4618785ed0ada 0x7e44fe81f306e5 0x17841a885e683f3 0xdd4199832703f2) (w 0x3d423a41f985ce 0xcce48b832783d6 0x7e4594830f0ada 0x7e614f82e7056e))) (q (q (w 0x36a429d86371a39 0x112439386191282 0x2ca407a83270c42 0x25046d4810e864f) (w 0x2ca422487270c32 0xd46080828e821f 0xd7646f835795fa 0xd74087c621021d)) (q (w 0x1c9c41c4327864e 0x1784199835d8892 0x2ca4193830f0672 0x440ec88e8864f) (w 0xf2a199c4ff0aae 0xccc462836381a6 0xcce19d880f061e 0x203c19980d711a5)))) (q (q (q (w 0x7e419380231156 0x266a199c33b061e 0x202c31385e10a82 0x1c9c5bf8a0906ba) (w 0xccc01d86f10892 0xc12199c3270672 0x202c2ca830583b2 0x1c9c5bf8e291282)) (q (w 0x13fc310803b0892 0x1c1c53e830486bb 0x8406382ee860b 0x2f141714371918a) (w 0x1b408680e505de 0x8c1ba829f06e7 0x554179820086ff 0x125404c81ef0356))) (q (q (w 0x16c05886dd012e 0x8c0c081bb00ae 0xc8a058c1510982 0x117c36e8b6d0b06) (w 0x238c5c08975158e 0x54410e80b107f2 0x20cc33b837505de 0x93412a824b06a6)) (q (w 0x1b244c5825d0fca 0x22ec04184730046 0x20e27f802303b2 0x2e842c485830f3d) (w 0x15844648b630ee6 0xdfc0418d3508b2 0x22ac4c58255049a 0xd7427f81d911d2))))) (q (q (q (q (w 0x2ba041c023064e 0x2d8c26987730dd6 0x95412e824d0fca 0x4430588c91316) (w 0xdcc45d40af86a6 0xdd414f88e9015e 0x2be0008d470046 0x2c61ba8afd06e1)) (q (w 0x159c1008e510d29 0x23bc3f782f309a6 0x6ec0dc80670496 0x2c3472982e30302) (w 0xbbc0a88177158e 0xdd414f8d590286 0x182c0a786310046 0x44469800111ee))) (q (q (w 0xc9c011835d0162 0x20c31880af15fa 0x20e011832706ba 0x154c57e8d5911a5) (w 0x13fc0ec80b10022 0x2be011832706ba 0x153c189842b1191 0x9541268553100a)) (q (w 0x2bc47488ab1316 0xc9c199835d0106 0x22da041c1f90046 0x43403680af93e6) (w 0x2fa4201852101ca 0x1b046fa855f0b1e 0x16bc05b40b18046 0x17f434681a30136)))) (q (q (q (w 0x163c32e85f508f2 0xa4004800f097a 0x18e4000821d02f6 0x4ec2fe40098c6e) (w 0x100c2c7865d0012 0xadc177817b001e 0x18e4000829f0a96 0x31fc1bd40098c6e)) (q (w 0x2c4004409b8bbe 0x152c2ab83750c6e 0x260fc83270666 0x100c29082d30bf9) (w 0x3702058c58f0cba 0x2c467a81b5000a 0x26c15b82ef02a2 0x1c1c2ad86bb0d7a))) (q (q (w 0x155c1ba80010012 0xc9c19987330a96 0x2c92002c29f03f2 0xdfc1258dc1099e) (w 0x156c5a583531316 0xd746a387330a96 0x2102004c023064e 0x26e31c86370c62)) (q (w 0x26c38386e70011 0x2ba004c7330a96 0x1af45f4809b86fe 0x26a057c7070abe) (w 0x7e419985570abe 0x15f404c841c8137 0x50409c86890452 0x1af42af852f0226)))))) (q (q (q (q (q (w 0x2fa41fb8a450146 0xdd404d8c390a4e 0xccc399854b0aae 0x2ba04dc4bd064e) (w 0x155c399809b0c62 0x26e0fc83270666 0x1404d80090575 0x1614f81f90666)) (q (w 0x1c944aa86451bb1 0x12942d0856b0ae2 0x36ca004c5a5093e 0xcda04dc88301ea) (w 0x22051c5950b2e 0xd14057c34f06ee 0x202c442888d0de2 0x27841a583410136))) (q (q (w 0xd1458b89548163 0x16941be849f094a 0x2202089c25b04a6 0x154c5fc41398042) (w 0x15940fd413b8ace 0x55667687b28283 0x163c22b417b8aae 0x156c1ef41a38b16)) (q (w 0x6d61d4814f0aae 0x13c41d787af1945 0x275c1f0871083f3 0x8c1d883d30346) (w 0x13c41d481f90c1a 0x1f220d1c1b50f62 0x5520fccc2b0016 0xf6a0aac3a90346)))) (q (q (q (w 0x6d40aa83dd0aaa 0x55456e87c682ab 0x1ecc67683a882ab 0x382457e87bc8347) (w 0x1f341d481a31652 0x2bf43e6415582aa 0x7cc3de817b0347 0x80406a828482f7)) (q (w 0xc3400d8907012a 0xeb41d786f10aca 0x6d6278873502f6 0x6d43de81f90345) (w 0x1f1c0aa8a1c8347 0xeac29041b581ea 0xa144af41f3875a 0x2f7c3de87270c32))) (q (q (w 0x7cc072810d00c6 0x169425085a10ad6 0x155c3e684f1075e 0x6d429287b10346) (w 0x1f1c2b2801b0192 0x68e0bd83ad01ea 0x68c0dac0d51c31 0x396c0d1c17b089a)) (q (w 0x7ee308802283e7 0x7cc27882d10009 0xcfa002c1f90f6e 0x5c0bd421d899e) (w 0x4962c8812482f7 0xc7a114c72b0d1d 0x1b7c3be414f829e 0x5e00b84b285a7))))) (q (q (q (q (w 0x27a143c4cd050d 0xdac138409f8a4e 0x2561b5809484e3 0x8f2177ca2b0c55) (w 0x1bc4625423d8022 0xc7e70185d0861b 0x29ba01fc6d9007d 0x1ca407343238aae)) (q (w 0x8be117827a81cf 0x8e20e0ca2b0381 0x1c1405c42398e4e 0x14e39480528173) (w 0x8a13dc5b7175d 0x9dc011427584ea 0x9e613c802284ef 0x8a0b3c1670045))) (q (q (w 0x9ac011416582ca 0xa06140802284d7 0x8a141c2830045 0x180c01143278c1a) (w 0xcfe30780228667 0x8a1b5c6070045 0xba401143718c12 0xbae175802285d3)) (q (w 0x8a136c26d0045 0x1d4011407d80fa 0x5ae0b5802280eb 0x8a173c2e70045) (w 0x6640114197832e 0x67e0cf80228333 0x8a0cec19d0045 0x5bc011416982d2)))) (q (q (q (w 0x1ee03d802282df 0x8a0e1c1c30045 0x66c01141d583aa 0x77e0ef80228337) (w 0x8a0eec1dd0045 0x78401141e583ca 0x6ae0d781aa8047 0x2c920d7c1af0c29)) (q (w 0x303c3db41e18da6 0x1b1c2be8291012a 0x1ef43788727050a 0x7cc27883af028a) (w 0x25636c817b075a 0x14c3db828b0f79 0x13c404a87cd0016 0x11342298d1d03e6))) (q (q (w 0x14e0d1817b088e 0x1f3400d80050b61 0x1ecc2908afd01ae 0x11342298d1d0756) (w 0x1a1c3de84470346 0x1f240bd83ad075e 0x287a002c1f300a6 0x1b1c37380050ad6)) (q (w 0x1a1c3de86d3053e 0xeb41d780530f92 0x1eda002c1f302f6 0x14c3e480050b86) (w 0x188c083400583e6 0x2f5c29882010a3a 0x1cd406181f9182e 0x114c68e83ad0756)))))))) (q (q (q (q (q (q (q (w 0x5ec22381a3089a 0xebc0aa8dd7032a 0xe3a00dc4f103e6 0xb0c16280f90532) (w 0x6ec032805f0696 0x375c3d881890372 0x6c3db85db02a2 0x2c443e586d5064e)) (q (w 0x55427886310baa 0x782029c005075e 0xd4c3e6873309aa 0x1b9c37a827315fa) (w 0x1a1c14f86c70f7a 0x1ac3e980530f92 0xc9c0a8801b0f6e 0x375c2ea85db0f62))) (q (q (w 0x5541d780050c62 0x5ec1d681f309e2 0x6e14181e4800b 0x17d2029c19d0bf1) (w 0x13c432d82330756 0x13c41b587bd075e 0x7540f4800480bf 0xba400d40298052)) (q (w 0xb6c0b38c228037 0x146a032c2e903c6 0xe7a035c5210846 0x9b4100409585d6) (w 0xba453b410784f2 0xba416d4155833a 0x2dc02280b2832b 0x1c8c2878720808b)))) (q (q (q (w 0x2de07a88b68167 0xe320d1c549066d 0x39463d41d5862a 0x7e6379889c83e7) (w 0x12241728bf50009 0x7b430085bb039e 0x7143e641cf87fa 0x37141ff41c597e2)) (q (w 0x1f3462d85bd054e 0xf1c6b6832900d6 0x139c5c68833079e 0x3740a388c880d7) (w 0x1ad45c787248467 0x1b8c5398b5b0c8a 0xff410a426d8312 0xda4067421586e2))) (q (q (w 0xd7c6c18afe819f 0x1ae03581c4850b 0x5fc10082a500c9 0x7940f1827504d6) (w 0x8ea032c371033a 0x51c03540f981f2 0x78a035c4e7171a 0x19020bfc1e71b3e)) (q (w 0x2acc15841c582da 0x674199819283c7 0x226401288e28327 0x356a012c8e711d2) (w 0x2b6c15a41e58aa6 0x191407781a705d6 0x52c4c68885043e 0x36a42cb82fb0682))))) (q (q (q (q (w 0x8a40ff80c31a6a 0x98210fc6d5051e 0xbac04a814b02ca 0x362c5df8740854b) (w 0x8d414d86570f7e 0x69c16482c308fe 0x62436a86770a7a 0x1440d5423581de)) (q (w 0x2d7c13e8441063e 0xda41cf82710506 0xcec6ad88c880a3 0x2aac69a83050ac2) (w 0x6ae147803b0de2 0x10bc32281a71109 0x20cc0d585950d5e 0x6aa13ec621051e))) (q (q (w 0x9f4471865b0d5e 0x112404141ab851e 0x18840d580ef110a 0x1784232853e8107) (w 0x6ae37886371bb6 0x2322041c0831131 0x1abc1f180df0a9e 0x232213ec28f0cee)) (q (w 0x9f469a856101be 0x201214dc28f0076 0x9f469a829b0ace 0x20e147803b0106) (w 0xa3c01d82131009 0x75e01d81d68427 0x75c46480df0425 0x198c35741d7851e)))) (q (q (q (w 0xec0d585e1023a 0x37c44a4213904a 0x24043fd854f04fb 0x38a410988250076) (w 0x4742b0827c8537 0xec48087fb0536 0xa6e7148213104a 0x36006801302f5)) (q (w 0x2252009c53109f5 0x24043fd854f01ae 0x158413e81aa82f7 0x1fec006817b023a) (w 0x1fea0bdc03b1202 0x6ac44a80df0ace 0xba4028427d8ac2 0x344128dda80a3))) (q (q (w 0x10a462142c382f6 0x154c0d442c585e2 0x642ca8aef0c5a 0xec002817b0586) (w 0x209458e41a9801a 0x3c2b0811f0c6e 0x8a08fc03b0b2a 0x7ec5a9828302ce)) (q (w 0x5440bf42c380f6 0x226c44e82ed009a 0x7ec03d803f0586 0x14c428f404d881e) (w 0x23320bfc40d1786 0x13440e818901ba 0xd0412b817f16de 0xa6c01d811f15de)))))) (q (q (q (q (q (w 0x25d41f28c68809b 0xaf208fc5b7068e 0x5431b827d155e 0x5fe01d865b0d5e) (w 0x378a12bc7b51101 0x39462183e1125e 0x378414986d9058e 0x19143788a5502fe)) (q (w 0x2bbc31683410d5e 0x95c6f285950aa6 0x18b41a086f114aa 0x16542a7855315de) (w 0x95e0b2814a82ff 0x69213ec16503bd 0x17fc3188dc3029e 0xbac15a42bd982e))) (q (q (w 0x52c0ec86c502ca 0x30c6d48da10a12 0xb0e1e0842c856b 0x3c00a80190009) (w 0x562ad854b001f 0x6644d800b13cd 0xb1e0058c2b10fd 0x22540058c2b1101)) (q (w 0xb966858ca28593 0xc9c31a82790d35 0xc9c0b685dc85db 0x16441858cc885e3) (w 0x1ee44de823685f7 0x4dc16f42378cb6 0x68e64e81a285bf 0x150c51284bd001d)))) (q (q (q (w 0x196c205836b0506 0x132431d8696860b 0x16cc2a4821c863f 0x163400743738a52) (w 0xdce2aa83730b26 0x1b14390838b0bb1 0x149c2c8830b195e 0x9dc113430b813e)) (q (w 0x175a113c1690116 0x172a0b4c63f02d2 0x5ac15c427782ca 0x221409c887e86f7) (w 0xdfe4dd88d08273 0x224a1c2c0dd116e 0xe2e44a83898042 0x231a044c3850111))) (q (q (w 0x151a1c2c8b90042 0x66e173819b020a 0x9de173833904ed 0xb6c0cb85e1056d) (w 0xb9c14f82770892 0x31409c80890673 0x9dc0a4813c8113 0xb9c06286f10bc6)) (q (w 0x5266f48442827b 0x2221c6c2070c39 0xd2c613438f85ee 0xe3c1c543919682) (w 0x32bc61685188717 0xe3e39087230d7a 0xe2c1cac2f71131 0x2f2408f40898112))))) (q (q (q (q (w 0x1c9c1938a708717 0xe2e1db838a874b 0x3c01085670ffd 0xe41c2803b09f6) (w 0xea6298808901be 0x13ec1d5c1ab001d 0xeb600687270076 0xe94296838b0245)) (q (w 0xeb421a88d91172 0x1b2c04486770752 0x28e21c5c0390a62 0x15cc0ed852d18ee) (w 0x76e33b8709074a 0x3c06a85671001 0xe9627d803b075a 0x2221d4c2f71101))) (q (q (w 0xe961c58531074a 0x23341d281db118d 0x76e044838b116e 0x47c22c80130239) (w 0xa6c4dc889b1792 0x22433b87270076 0x138436a86cb103e 0x76c4498895113a)) (q (w 0x14c40eb83ac8027 0x4c464803911aa 0x19ac2af80138112 0x4762af88088113) (w 0x28ca08fcccd1015 0x1ca409e81db8abe 0x5b429582ba8717 0x18941a380d7053a)))) (q (q (q (w 0x167439486f10e0e 0xbdc1c543478b22 0x47c18783468717 0xe942af8de6874b) (w 0x2b60448013015a 0x2d40468097066d 0x17841a34045808a 0x3144058e13048a)) (q (w 0x4c05684e1113a 0xe2c449408d8112 0x2260098089011a 0x47c046c3171c41) (w 0x22408f8894812f 0x94c0ac40ad8026 0x220424886831562 0x4f43228e230c4a))) (q (q (w 0x1ca43788e130e0e 0x25c056830f11a2 0x233444a88b70026 0x157c6a440978112) (w 0x23c09e8880815b 0x25c05688c70e52 0x2260098089116e 0x52047c3410c95)) (q (w 0x4c04480978366 0x1bc4078812c8027 0xb42c282dc8113 0x3c42858d151356) (w 0xb65d483e70daa 0x2b613a814b0741 0x374010872b043d 0x37415a83f2816b))))))) (q (q (q (q (q (q (w 0x22ec06b872b0ffe 0x13ec06284ff016a 0x238c01088be816b 0x2d62988013016a) (w 0x30c067816b04c1 0x3741d640cf85d2 0x1a2a05ac0b50a62 0x1a0400c412d9856)) (q (w 0x1bc4405883d0186 0x16441ba80cf1112 0xe9a00cc731001a 0x1cc409a832d015a) (w 0x4b400c40ad85d6 0x2b416f814c8033 0x3400c80dd05d6 0xb1c00980b50e62))) (q (q (w 0x2d404b80b50026 0x2b62b58b588033 0x232400983691892 0x2d600c88d1116e) (w 0x2bfc62483410159 0x234405a88810526 0x1b5445b88c90026 0x142056c019119a)) (q (w 0x1cbc4158051904a 0xa1c2cb800e816b 0xd046a58057071e 0x3bc57f87e1021a) (w 0xa4c29884fb0512 0x2b439780b51102 0x22dc46686d50026 0xdfc46440ad8032)))) (q (q (q (w 0x33e00c80b5916e 0xa9419589ff16a5 0x2b406782830e5e 0x6441580131192) (w 0x6400983750592 0x6401c83848033 0x2b600c803911aa 0x2334463821b1191)) (q (w 0x2b600c80ad116e 0x2b425780390591 0x4e00c801306ea 0x662a98567001d) (w 0x2e940bd40ad8076 0x78a067c6770e12 0x4340b08c21007a 0x3643a4849b0126))) (q (q (w 0x1ddc3b0876b0196 0x1b5436683451262 0xdf41c1825b045a 0x44201ec8cd11a2) (w 0xdc098812b0ae2 0x1d6c3a480ed021a 0xd3c00440939b9e 0x24c1a080ae8013)) (q (w 0xf418880cb01b2 0x232406a88d10de2 0x9ba01ec0dd112a 0xdf41c1834304b6) (w 0x24e06c8c850526 0x24c18a831104dd 0xf41498c8501b2 0x374466889511a2))))) (q (q (q (q (w 0x24e0568800807b 0xf606e803d01aa 0x23406e8895023e 0xf601e80dd112a) (w 0x2f843cb87c50519 0x16dc6058b89180e 0x2be54b8224811b 0xca08fc63f044d)) (q (w 0x38d4463403387a2 0x4c601e80dd025b 0x301c1be82591261 0x1d3c4e7874904a2) (w 0x3c44e18d8b0196 0x103c394808907de 0x225446388cd0026 0xf6098803d01ba))) (q (q (w 0x1c92044c1130705 0x80411f82430146 0x5b40118567023e 0x8e03e86f1067e) (w 0x16dc13d83f119fd 0xbcc3fc8023110e 0x92c12981491c4a 0x22418780b10702)) (q (w 0x1e043cf876d0f2a 0x2b9458b8b070fb2 0xe420788851612 0xf400983390cee) (w 0xce44444023801a 0x31401e80230113 0x1b5404440238cee 0xf433b80c50046)))) (q (q (q (w 0x3419c888c8047 0x165429581f48113 0x8f40d585bd001e 0x224058c03b0e4e) (w 0x8c01e8013001a 0x22640f83388047 0x21ea089c0b11141 0x8e01e80230112)) (q (w 0xa443d3408985ee 0x1e7c4e782bb031e 0x2c5c58380cd1b16 0x5e436c8ae501de) (w 0x47e0b6889901ae 0x9ec5c48b171afd 0x16dc44c86d915ca 0x44c44e811f1136))) (q (q (w 0x4c0118089103e 0xf419c4023807a 0x2260118039105e 0x138404482f71b65) (w 0xce402340238046 0xaea023c00d0026 0x11a044c5d70d86 0x3401e80130162)) (q (w 0x8e01180ab0046 0x2342023c2e70389 0x2254089c8810722 0x20ac01e83390046) (w 0xf400980b10046 0x307a058c0231056 0x362c07184e3017a 0x2f636a827b01e2)))))) (q (q (q (q (q (w 0x2252071c431118d 0xfb429c411f8752 0x46407880bd1b16 0x232c46386d504f6) (w 0xdf41058930817b 0x34c36e89cf0706 0x302c05e88010192 0x22c446585b704f6)) (q (w 0x1b54058811f008e 0xf40118895119a 0xf62ca800e8047 0x36841278ddb001d) (w 0x122a058c0c50e56 0x22c2b3833700fa 0xa0409983a30296 0xe72045c3350e56))) (q (q (w 0x30c05840bd8502 0xa0403e81e681e3 0x1b5436c88888233 0x8c06e80f0823f) (w 0x5940a580bc8263 0xbac09881c0817b 0x1f8a098c02301ba 0x46401c813d9612)) (q (w 0x374175816d067e 0x8c0db813102fa 0x4c40558013081e 0x4c417582ac8263) (w 0x2c2a098c02301ba 0x8c0db85530116 0x35240988013081e 0xdd416481311192)))) (q (q (q (w 0x702045c1310046 0x22c078c2eb01e2 0xb24098812d0046 0x22e098802306ea) (w 0xbb41a081f30589 0x165437b8b530e42 0xa0c3538307001e 0x4c6006872f03f6)) (q (w 0x79c0ef80750359 0x52614181fb04e2 0x5fc0d486e90099 0x1cbc1ba8567001e) (w 0x1a9c6a58131001a 0x1cbc00981fb0506 0x37444080230116 0xdd416480dd025a))) (q (q (w 0x3402880dd0046 0x136011808b0e5e 0xa0c04a82570291 0x30c2e182eb0e5e) (w 0x4c011808b009a 0x8e6cb806e8027 0x267c02f816f09e5 0x5a4007820109da)) (q (w 0x67c2dd83711332 0x3a026c5030332 0xec39386af01fe 0x8e44a040518de2) (w 0x22e32d87271b5e 0x8dc6ab84c9001d 0x1cb42c88c830d76 0x9e418f40958816))))) (q (q (q (q (w 0x1aec38e80a7024a 0xdac32d819d0bee 0xfcc2b440a78e5a 0x36dc1868ddb0b2a) (w 0x3fe39583c1001a 0x393c36181d30055 0xba40ce815506de 0x3a098c72b06d2)) (q (w 0x196c39786af0582 0x5366cb80148293 0x37400683390271 0x16ec640804c82b3) (w 0xfca026c3710e12 0xfca0b0c3711902 0xaec0e185fb0cce 0xcec0b086c3041e))) (q (q (w 0x37400683391466 0x4c0ac83fd06e2 0x6ac357800e82b3 0x196c0b4c03b0e4e) (w 0x4c006815902f7 0xbdc1c4415981ba 0xfca0bfc159072a 0x54415d418f8976)) (q (w 0x63c21c83b10b92 0x1f40b086c30b6a 0x5fc1fe83710d96 0x58606e833b0026) (w 0x17e03a807b00bd 0x1f6a0c7c2f702b1 0x35c3fd81611612 0x1340c788a11136)))) (q (q (q (w 0xe54006801302fe 0x340bd404d82b2 0x136009804d01ba 0x67413b844905b5) (w 0x26a0acc29f05ce 0xe444b815905ee 0x13602680dd0026 0x4a0acc2f71109)) (q (w 0x9820b0c04d01fe 0x5fe175816d0186 0x70205ec0bd0231 0x13406e82eb02c2) (w 0xdac512814882c3 0x526141872f0cb6 0x586009804d02c2 0x2f619682eb0179))) (q (q (w 0x22e446b80c3065d 0x134175817f0072 0x4f20bfc16101ba 0xe406b8803017a) (w 0x5fc2078371036e 0x58400980dd009a 0xbac177816102fa 0x4c0a680dd009a)) (q (w 0x1cb40d983aa809b 0x2d209ec40b017b 0x50440040b5809a 0x2d41b8812701aa) (w 0x22541d4804d0026 0x38bc46340b5809a 0x2d602680b5024f 0x4c098c00d0261))))))))) (q (q (q (q (q (q (q (q (w 0x43406582308283 0x326c07787a71b16 0x1b6400985df02c3 0x2d40a088810526) (w 0x1b640b040b5809a 0x14444a41418526 0xdac32d804d0292 0x1340938013016a)) (q (w 0x4c01182c880a3 0x8e02688d100a2 0x8c1b58095024d 0x134006801300a2) (w 0x8c00683388047 0xa92028c04d0226 0x30c07f86430432 0x225439581ff0452))) (q (q (w 0x134009802300a2 0x254026812c812b 0x2d616581dc812b 0x13404a80510591) (w 0x4c011817b00a3 0x41c13e4095801a 0x67416d836d12e6 0x41e1b5829f05ce)) (q (w 0x41c440809501c5 0x34009802300a2 0x14409e804d1192 0x44e00680130046) (w 0x126446489650151 0xa0c3978543060a 0x1b5c1b58113112a 0x41c4408095118e)))) (q (q (q (w 0x34009802300a2 0x12245fb4013809a 0x26340d7844507ee 0x1cac006830d17fa) (w 0x136005889c8047 0x60c63d80f90a0d 0xa4c0e48a150696 0xd3c0f740518db2)) (q (w 0x1c9432286830422 0xe641c0834105ea 0x1bc406e801304be 0x2544c482ce812b) (w 0x12c204ac01304be 0x1ea456985011b26 0x2d8c1c6820d0422 0x16841cc825f059e))) (q (q (w 0x2542b580a308b2 0x2c5c22540958026 0x4c054cae5160e 0x27bc127821e81f3) (w 0x41e38488e31132 0x44e06e809501f2 0xe041a082f50011 0xf040f2800e8013)) (q (w 0x25444c89ef03fe 0x44c06e870901f2 0x3e612f8b40812b 0x4343cc864904cd) (w 0x3bc3a5853d034e 0x44e06d8bbf019a 0x21ea093c55f0129 0x52c05940418082))))) (q (q (q (q (w 0x1de12f80768167 0x4f604a8013164e 0x3409e82a91465 0x534093809501ba) (w 0x44c4044149812a 0x52400984ff01ae 0xa844ea4113824e 0x2540a68112824f)) (q (w 0x2542af813c8227 0x27cc03f87ac827b 0x292408680e501ae 0x4f41ba8135026e) (w 0x4c04a80dd0e12 0xd04405407f8226 0x4d618583e88227 0x149c2c880230025))) (q (q (w 0x2cc26d81348047 0x1cc4293859107fa 0x25403f813d0046 0x230a011c0dd001a) (w 0xb3a03fc8e70042 0x85c50c806705f2 0xe6a04ac8a10fda 0x6e40c082e30566)) (q (w 0xb3c1c0820d0682 0x13fc0ec829f0706 0x2f2c48982008167 0x18fc4fc41358892) (w 0x28a09ec33b02e6 0x1e401941498ace 0x4d41cd803382ee 0x95409e877305e6)))) (q (q (q (w 0x254059824b049a 0x228414f800d16c6 0x8c47384ff03b2 0x37419d86f10026) (w 0x27d4011807f0292 0x228417b8023111a 0x840db407f8046 0x1fe01188e700fe)) (q (w 0x8c03f855f13e9 0x1fe17b88a08047 0x2a446a4095911a 0x2ac00980390046) (w 0x8e01183d50046 0x2ce12f80090705 0x32c09f805b139d 0xc5406c83811262))) (q (q (w 0x241cc41358706 0x4c468825f1192 0x352a004c0230de2 0x23220a4c72b02e2) (w 0x2444a802305aa 0xb22004c0231102 0x4c468800900ee 0x3e446840098046)) (q (w 0x1de01180090026 0x3e664d83410291 0x30c0ec80ff0161 0x2436c84ff01f2) (w 0x1dc44a88c90026 0x1d7437740778046 0x2c63ab80f30216 0x1cc409b809f0121)))))) (q (q (q (q (q (w 0xbdc4e988950fc2 0x4c004807701de 0x26011812d0046 0xe041a08da900dd) (w 0x24164825f0e52 0x26009802311a2 0x2212011c1350025 0x38a40ec88d506ba)) (q (w 0xe40048383061e 0x9a011c0230026 0x1be01c8677019e 0xd7203bc29b03b1) (w 0x4c00685ef0426 0x1c245d28039004e 0x374048c0090cee 0xf2011c023013f))) (q (q (w 0x1c9c5bf803b0356 0x8e1a58022807b 0xe401380dd0079 0xd040048677001a) (w 0x75c01e40238046 0x24006803911aa 0x3ce17e8012819f 0x2433b8113004d)) (q (w 0x3ce01180f30072 0x3e639685911581 0x163405e85670cd5 0x80c396842f024a) (w 0x24011803901e6 0xd2c6d940bd801a 0x80c07c8027017a 0xd04011803901e6)))) (q (q (q (w 0x8e0048677001a 0x2b433540bd8702 0x33a079c0090122 0x1fe207cc0091606) (w 0x1bc06f83690276 0x2f404880090076 0x1c9c041406f81f2 0x4c00680768107)) (q (w 0x2433b8709174a 0x2f403bc03901ba 0x3fe6b9862c8123 0x2f40488899004a) (w 0x3438480f900de 0x8c00486770026 0x941c08026804b 0xe401180090cee))) (q (q (w 0x19dc03b80268047 0x22012c0390012 0x8e011806f812e 0xbf203bc9110349) (w 0xc44215409184aa 0x93412a809106fa 0x4ba048c0130046 0xf204bc57b08f6)) (q (w 0xf60048091001a 0xf41a08bb31c51 0x201a01ec0f30012 0xef470e4091815a) (w 0x2b5443e86b5052a 0x1d643c040bd82ae 0x1d6c58b8111012e 0xc441bb80df01a2))))) (q (q (q (q (w 0x19dc36580bd180e 0x8c009824d0012 0x76400480df0122 0xe400480130106) (w 0xf60798375007a 0x37c2d0856b0c31 0x232048c009001a 0x43c12680bd19ae)) (q (w 0x200c19e8e2909ae 0x8c00687090122 0xe40048677004e 0x235421a86cb0026) (w 0xe401e8db311b2 0x1b2c0708050807b 0x1782046c01300a3 0x24671481690cc6))) (q (q (w 0x25e004800d011a 0x4c04b808d03b1 0xd0463e408d8072 0x178400e837d0ad6) (w 0x34714830f01ba 0x25e00487270072 0xe5c3df80711321 0x2c4c5b285b70cae)) (q (w 0x23640c4809711ae 0x93412a8083011a 0x2433b870906ea 0xf436586d90046) (w 0x8e01280390026 0x20c067834101fd 0x24006802311c6 0x22011c013007a)))) (q (q (q (w 0x36ca01ec02300ee 0x342ff803d0116 0x4a038c0230012 0x20c03880390da2) (w 0x24009809f06ea 0x3c31b80be80e3 0xec5b986af0ad6 0x1de32d824b0e4e)) (q (w 0xe401e805103b1 0x7201ec01300e2 0x1bc43938c830ad6 0xe40118009007a) (w 0x154041401d804a 0x8c0048013003a 0x1c2411a401d80de 0x23c40040238012))) (q (q (w 0x34056861916fe 0x27fc00e88810012 0x4a012c01d1192 0x74466802500ba) (w 0x3182012c01d025a 0x18e43f08c5704e6 0xdb438d8973193e 0xf6393800d0682)) (q (w 0xf4463864b0125 0x19ec0e3898d0682 0x4c32d800d0e4e 0x220400480251192) (w 0x1dc5a0403d803a 0x9400e88c90012 0x7446480e3007a 0x6cc1804025807a))))))) (q (q (q (q (q (q (w 0x24012801d007b 0x240568d4a804b 0x7401288950b86 0x4a028c01d025a) (w 0x233402888810046 0x13343f04023803a 0x18ec45b869717ca 0x15ac2cb800f14ea)) (q (w 0x196c357800d155e 0x2de445b40518e5e 0x1cbc64186bb175a 0x220433780511102) (w 0x232400986770e12 0x2401288950046 0x9444a87f1003a 0x24011865b003a))) (q (q (w 0xd041518d088027 0x220400988c701ee 0x35742824051803a 0x1c7c2b586bb18be) (w 0x220407b805105b2 0x196c01288950e5e 0x4c46380090046 0x8c32d87f1003a)) (q (w 0x7401288950012 0x26ec43f401380de 0x2f0a00ec88d110a 0x8e1f08415138a) (w 0x224a012c2f70039 0x2264028c8a11376 0x2232012c02500ab 0x72c28c405d85ee)))) (q (q (q (w 0x31427385610146 0x4c012806f8a4a 0x1c606a8dfc804b 0x4c06283391376) (w 0x1dc06a890480ef 0x9406280130672 0x314725833880ef 0x9603b80250026)) (q (w 0x9203bc5610025 0x3a012c01300de 0x158401d80838a9e 0x2361028be68077) (w 0x25e45db80231799 0x4c27384f5021a 0xa7c173837a811f 0x1cac5fe40938736))) (q (q (w 0x1c442478af0812f 0x139c012852305f6 0x27e04b80258026 0x1b1c29080c10555) (w 0x26342de8365091e 0x1bc46d0872b16b2 0x27c051c00d09ce 0x9204fc0250026)) (q (w 0x94078809f136a 0x79a012c01300de 0x27e03d833f02de 0x177c4dd814110fd) (w 0x9404a80131642 0x2b60ac8898812b 0x1cac1614095812a 0x4c0128095017b))))) (q (q (q (q (w 0x148c2e98014812b 0x25401284e7017f 0xa9c00240958026 0xe6c29082e30812) (w 0x10b400940c1833a 0x92c02b81dc818b 0x392c0288381021a 0xb44072839b02ce)) (q (w 0x1aac290834112e6 0x139c06286670806 0x4c012819d1642 0x2d2028c00d012a) (w 0x394015827502ce 0xefc17086c30cd2 0xda417481550182 0x940ce84e700a2))) (q (q (w 0x2fc0068013012a 0xae00984e7004a 0x5644dd839110fd 0x17400980251642) (w 0x4c0128b2100aa 0x4c05e802480a3 0x24c2a3405180a2 0x68a02ac19d05ce)) (q (w 0x14427385230ba6 0x4c012802b00aa 0xba012c0130076 0x2fb4136402b8daa) (w 0xbfc44e402f9636 0x191401788f5117e 0x139c378801d0e4a 0x146012811f0026)))) (q (q (q (w 0xd0447a89bf1139 0x1bc400e8051005e 0x9408f801309ce 0x238c378802e803b) (w 0x28c04b402f910a 0x4c273802f003a 0x2f3a00ec025023e 0x223443f802f8952)) (q (w 0x4c037801c80a3 0x1462738050803b 0x9400984e7005d 0x1541c8889280ab) (w 0x940098b2100a2 0x7400980bd003a 0x15405e807e80ab 0x4c00e8b2100a2))) (q (q (w 0x2f40564055804a 0x76009801d00aa 0x224c02ac6f10165 0x9400984e7005e) (w 0x15e686801d136a 0x4fa049c06f0025 0x26d444c825f00da 0x24c02b88e71176)) (q (w 0x4c01d801d004a 0x2efc1da808e803b 0x228202bc02500da 0x139c0288057005e) (w 0xec012801d0026 0x2b241c040518026 0x224c01d88c304be 0x146012801300a2)))))) (q (q (q (q (q (w 0x3940a184490055 0x16d45e7810d0046 0x1b8401788f50d0e 0x139c27f81d900da) (w 0xec012829f0026 0x2cc46140238026 0x8c44986f10c32 0x3400e802500a2)) (q (w 0x8c18681d88047 0x3400e802509fe 0x8c0a381d88047 0x74012801309fe) (w 0x61c1da88048047 0x226412f8a290aca 0x2f4083402b910a 0x239c45d802b06ea))) (q (q (w 0x94009803b00de 0x22ea015c023003a 0x39bc673402f96f2 0x2ec17a820d15da) (w 0x28a428083810ec6 0x239c12f8399021a 0x1b44da86191132 0x9400e802b001a)) (q (w 0x1494035401d8046 0x8c015801d1176 0x7600985570026 0x165c2ca8077001d) (w 0x84580801d803a 0x9600e85148047 0xfc11d40238046 0x1b64366834d0a0e)))) (q (q (q (w 0x157c471402b85a6 0x12fc265800e8077 0x15e006820080a3 0xffa037c00d0bc1) (w 0x346114077801a 0x24e006883c811f 0x35b204ac00d0649 0x3407e4097801a)) (q (w 0x2ce0068c168147 0x173205ac00d0651 0x3405c40bd801a 0x22e006808a8173) (w 0x19205fc00d0429 0x3415e4065801a 0x29e00680a68183 0xc8a006c00d0121))) (q (q (w 0x2462a5883500ee 0x6f205ec0bd0a5d 0x2202062c185045e 0x27c16b40cf81ba) (w 0x354c1b3826b14da 0x6741b885bb0802 0xba402f8064813f 0x67419985f680bf)) (q (w 0x12ec00740d18b76 0x1ec03a800481bf 0x38a404a808680eb 0xfc08d40878ac2) (w 0x38e1038dd881c3 0x3c65f2856b12f1 0x1dca079cafd1301 0x94c06c80cb15c6))))) (q (q (q (q (w 0x22ac4c581d50622 0x3cc16640f786a6 0x2bec296811481e7 0x159401140f981b2) (w 0x304400f879881fb 0x26ec71788dc803f 0x63207fc0f3003a 0x3fc147410781ea)) (q (w 0x155c079c0f3003a 0x106020889c81ff 0x3cc085c0dd0591 0x3dc469410f81fe) (w 0x3de07f810f01ba 0xae65e80e90055 0x374074c55711a5 0x2c615888e821f))) (q (q (w 0x4562ab82c88227 0x3de07b80ff0011 0x234207fc00b07e9 0x3cc08dc0dd0aae) (w 0x12ac07840f381ee 0x232401188c681e3 0x47e57e888481ef 0x155c06741259942)) (q (w 0x2362092c1251942 0x237a096c8f7003a 0x8c46f4027804e 0x223a097c01311d2) (w 0x50409ac883003a 0x238a092c125026f 0x1b0c01a413b95fa 0x6c0ef80290446)))) (q (q (q (w 0x6741b5828305d2 0xa657e88988037 0xdac0ce82970369 0x494079813b006b) (w 0x3de06e80f68277 0x4ee20d840f0276 0x47461588af1139 0x4fe14b8014823b)) (q (w 0x474079836b033a 0x4ec08081250276 0xd404588de823b 0x103c096812f06d6) (w 0x67409f88de806b 0xd4096836b014e 0x38bc0798125023a 0x35407e8808806b))) (q (q (w 0x238a045c8d9081e 0x2a32045c08b02ba 0x6ec4eb818107c2 0x381c58881510762) (w 0x2d1a053c06d0c62 0x33a07ec0d51942 0xd416680fd01f2 0x1b406c827e819f)) (q (w 0xc740ab80cb1422 0x35415f80f3014e 0x33c166840f0046 0x5740c6808b006a) (w 0x4bc00e84f6806b 0x4bc0af840f006a 0x43a045c035081e 0x37401e40cf803a)))))))) (q (q (q (q (q (q (w 0xd404580cf11be 0x225a01ace2f01e6 0x3c201ec8a3003a 0x74474406980d2) (w 0xc9c172408b91aa 0x2bf472580f681e3 0x155c08540f7881e 0x13dc09740f781ee)) (q (w 0xf4013801d0226 0x3cc33b840f01ee 0xfac13d848681ef 0x1dcc3c7874900c6) (w 0x1d241f5848680c7 0x18c3bb40f98f1e 0x8bc58a40638daa 0x22ac188806301fb))) (q (q (w 0x42e06580d901ba 0x42c087c3151155 0x23a2085c03501ee 0x2341be411d83ae) (w 0x1d2460389950706 0x1b341498c15096a 0x8b41a28062811b 0x2d12092c38306fa)) (q (w 0x4941e4813b803a 0x103c2ce812f01ba 0x49606a80d90196 0x237c0918327010d) (w 0xe0c1028b850276 0x4bc092831508da 0x4d406a840f0b3a 0x21e06c80cb011a)))) (q (q (q (w 0x21c08e80cf17b5 0x3cc07b810b01ba 0x3d41644087806a 0xb401c8aab011b) (w 0x28b433b802d8436 0x21e01a80f3010e 0x21743a184e50785 0x1b341f5800706b2)) (q (w 0x1e37582950daa 0x3b442e8ac504c9 0x1c5da89d708b6 0x37436a810d00c6) (w 0x1b406280cb01b2 0x1ddc50880f8800f 0x36406e806d15da 0x4a438640c58196))) (q (q (w 0x1ac424385e50e1e 0x81c56282b10f22 0x140456381bb1702 0x1b34003815306aa) (w 0x1b406c80dd0daa 0x7427b88d2800f 0x3de06e8677004e 0x9340de40f9800e)) (q (w 0x36403680c515da 0x33c08e40c58196 0x31418883ca819f 0x3da062c0d901f2) (w 0x3140a9850104aa 0x21c01a80f3000e 0x15fc07d8442800f 0x2ed41c38bb908b6))))) (q (q (q (q (w 0x1c33b802d07ce 0x1e0798035010e 0x2cbc5ee80a10f01 0xa9c34f402d8a5a) (w 0x158404140358206 0x220c0f688868107 0x1f9a043c87f1112 0x1f7c3f187e903da)) (q (w 0x31661588e08143 0x1d0a01dc03b1011 0xfc60c40f386b2 0xdc086403f903a) (w 0x232201bc49b0256 0x35471980f78592 0x3ee57e80f981ba 0x237c462850311e1))) (q (q (w 0x4b409b8131033a 0x23140f4805e8217 0xba4098819d11be 0x203c2b288d280bf) (w 0x44e08988e88247 0x4da092c351003a 0x4b408585bf00be 0x225202fc00701f6)) (q (w 0x3543fd80dd0aca 0x10f4277807481f7 0x290c10e86f90a32 0x42e1fe83710a4e) (w 0x269202fc05f01f5 0x1152070c34d01c2 0x23841b88a43043a 0x21c06888d7117a)))) (q (q (q (w 0x34403e88bc81f7 0x1f604380fb0142 0x21e3ff8565116d 0x21201fc34d007d) (w 0x44202cc26300b2 0x74401bc0370b06 0xd4c18882af0ee6 0x1d2402c807d1156)) (q (w 0x1b3470787550eb6 0x1b4c06a8afd0076 0xfe06c80cb007e 0x1841a980370e25) (w 0x1d6c3a486d30c8a 0x191403087770ee6 0x35406c80cb007e 0x745a440378da6))) (q (q (w 0x35406e81230012 0x1a72004c677006e 0x1c02f800904a6 0x224c00d887e8013) (w 0x225c0188882806f 0x22740188888807f 0x226400d888480b3 0xa0c399846a80bf)) (q (w 0x155c267810b0612 0xdc1fe805f0a4e 0xd44650805906d6 0x1c2ba870915fa) (w 0x6c09b40378012 0xdc0968027007a 0x6e00480070aea 0x239a01bc9ff1641)))))) (q (q (q (q (q (w 0x25fc1c040598236 0xd341be831101c2 0x1f606e88b680bf 0x62042c8bb0aae) (w 0x2214402819d052e 0xdac4c5824b0122 0x6602c80d5010a 0x64401855f11a9)) (q (w 0x35457e803b00be 0x6600d8009000e 0x16646e801d11f9 0x231402fc0370139) (w 0xdf2042c12d003a 0x4c0e383410092 0x4b41ba808511be 0x4c07383728093))) (q (q (w 0x383406788b911be 0x4b402c8049023a 0x24003801b0032 0x35457e803a8013) (w 0x6e0c988808033 0xc644a80311101 0x2200dc01b1195 0x20dc46640099c5e)) (q (w 0x231201dc0dd01aa 0x126003801d1942 0x30ac45d80710045 0x2314087887f1126) (w 0x1c0048049003a 0x35465081228047 0x1fe2024c01d01ba 0x35450e8565016a)))) (q (q (q (w 0x23c0ca40718a4a 0x201461587fa810b 0x56c5d88052811f 0xc400d88810c52) (w 0xdc400e86cd01ba 0x1c4087803b07fa 0x1c004803b0046 0x1ec586401b8092)) (q (w 0x2741048525017e 0x8c024801b026a 0x6e01d801d09fe 0x27c153807500c9) (w 0xfc17480850cee 0x43c441819d112e 0x38bc10180070e12 0xc5412d83828047))) (q (q (w 0x4c40e3889711ba 0x220c01188df0892 0x241018e2f0282 0x6c21080070492) (w 0x2c0a288ba8013 0x74462801b9126 0x3640154023800e 0x2400e88c50046)) (q (w 0x17c0924009800e 0xbdc27f801d1146 0x2601d80091942 0x35427a8007010d) (w 0x37a011c00700fa 0xdc725402b898e 0x382c21540318aae 0x2bf406e8e3e806f))))) (q (q (q (q (w 0x64011803101aa 0x149405a84fc8033 0x231409a809d09ce 0x6427f801d025a) (w 0x632004c009000e 0x22e2004c0091c5e 0x2bf427b4019804a 0x8e00e8121003a)) (q (w 0x41c012c01308e9 0x22ea011c02315fa 0x232018c893058e 0xa3c1a8803b8072) (w 0x6141b08c88807f 0xf2024c6d50ca6 0x1e1c1344053824a 0x238202fc64712fa))) (q (q (w 0x22bc71188bb0466 0x397c2e3406581f2 0x301c157878f12ea 0x36445585b70d9a) (w 0x2401180f900ca 0x3e407e80dd000e 0x388a003c0090046 0x37407c828f115e)) (q (w 0x22da003c023000e 0x2dc45c40098aae 0x7407488e880cb 0x1c4052802480e3) (w 0x203c2af88e880e3 0x1c427a80d50026 0x112003c023000e 0x8e5a8800500e6)))) (w 0x11645c801d1189 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127008962437172),(1,8449478081654073696308),(2,9798992004),(3,53),(4,123708480585800),(5,15101075511),(6,1148550411500314676),(7,14631420108),(8,132506520821961),(9,2089172),(10,1843406),(11,8302003219252859297939),(12,109957673041992),(13,900789749294825527),(14,2089175),(15,30830781600484578040512530),(16,6510256201),(17,4868318109605088331347050535993489),(18,14363033726),(19,963839597006733376),(20,123158188253248),(21,119860794826897),(22,222659628245065),(23,1008916274136670249),(24,109957605818432),(25,8449514095605470765108),(26,7932969247590541787283),(27,4685855836428573179945),(28,712789),(29,15100207168),(30,105561572687936),(31,14362083392),(32,72543851180090399627149366),(34,109959619199048),(35,125906362728488),(36,69825900961833),(37,14362787863),(38,1035951616198967351),(39,1085494519158989007),(40,123709689569425),(41,69275675705408),(42,1148480033896538153),(43,12483674284),(44,131949851967574),(46,131953610063937),(47,2576145825245653659134068659699756),(48,572022031244599355),(49,255041038228486112673590820868),(50,117661166633032),(52,968389375115730961),(53,67707815860250107673239648),(55,12685000756),(58,110510717607976),(59,981902929958609095),(63,131954281152567),(64,864792295807041588),(65,1745102),(68,8707908163811157508148),(69,123153758814294),(71,824244500158742556),(72,8892375602351042011312),(73,140203102052543),(74,1148550410023706807),(75,968382234062151812),(77,14362787894),(81,1031430430359216180),(82,14363041888),(83,1085494519157825577),(84,62128917225513),(85,123709421158485),(86,123158188703840),(87,633902377990588221119073280178),(88,3689596541311469797399),(89,132506520658097),(92,8892375593004656205876),(94,574473095302142210316690915529),(96,9445818460258449391809),(97,12953559092),(98,1026926830194294880),(99,139649050722388),(113,62129789444141),(117,8523276338),(120,9445818459156185907240),(121,69826908110907),(122,1744983),(123,116554675683392),(127,131956496408688),(128,15101247574),(132,571997289212993565),(133,69823768085962437826183208),(137,139650929770592),(138,15100182592),(139,1013427578130653239),(140,70125113998062017532010536),(143,123157517164598),(147,1017933926738911284),(150,126452293746774),(154,100064014549046),(156,1008922878186799158),(158,8449401514411684929588),(162,8523620407),(163,125908511531209),(167,1085493417768132796),(172,123157516910657),(177,4685909884021946785821),(178,95118829191208),(181,90718635196456),(182,125905154768936),(185,125905692565556),(186,21103786568223535939442643953273323524),(187,125905155432500),(188,103908144218140),(200,17531416839961858464342022),(203,100617059360808),(205,968374534258720808),(208,1085494519158644788),(215,1080992019110461481),(230,596752993362621062023832731781),(231,628946084029577262529404018834),(236,1026874047126208553),(237,123707272634422),(240,633898146602546530435076145214),(243,8560118009300698333224),(245,8523538497),(247,2250764014361342476316),(248,106115221569588),(250,124259512541362),(251,722992045518114597826852093956),(252,8302003224200056979520),(253,132506789158952),(254,1819524072808636460),(267,1080969473349263401),(270,123709689569481),(272,572019281995890735),(288,35665599322618872151064580),(291,4362584109),(304,103366442385460),(317,64878099079175),(320,106114751537192),(321,132504104607784),(322,69826908110903),(325,8523358263),(334,125351037239324),(335,12282388532),(342,9408920466859719327796),(347,103366442500148),(348,101167016476724),(349,103366039732276),(356,123709285892160),(359,382841705675980841),(371,101717106917416),(373,106115287646248),(376,8892393618947298459688),(379,532535),(382,382841706682613801),(385,8302003219252859297927),(397,69826370822199),(400,4021840612565532917804),(403,132506789388328),(406,106115556941876),(408,106115288719412),(409,128108608659496),(413,12684861492),(415,128108474212392),(427,14362337366),(429,6571775565405392154013883672100868),(433,328798510952816669),(444,4169256924873794756614),(457,454899299512557576),(460,62126769537065),(461,1080982120351064196),(492,596759038729724023150413791284),(515,139652204838999),(521,7933045769745772126249),(525,123159664648278),(528,15436791910),(530,100066095005750),(537,1044962122310475815),(552,43985364615209),(570,139652339761278),(593,30226466282644251840389124),(598,62129789599789),(602,4899397639),(641,1040457422434017446),(663,70126110225840185393356998),(675,828762947891413044),(695,69823350890525),(717,4685981953712290537520),(719,59380540940356),(728,101167351963700),(732,123159665344608),(734,15436906723),(737,12953509940),(755,828762948495392820),(756,1031425481684066356),(757,1022420481855488052),(760,869299193969295412),(761,106115154346036),(785,77378373745326066140307508),(791,4021840609816753848364),(807,1144015472704012340),(812,1008912425845964852),(825,101165607051316),(850,963886877013344311),(860,1085493417231024180),(878,292767513970974726),(882,572017629976780822),(887,88255274414892394825711620),(893,76775645023141755612676297),(896,454917444139032612),(927,8523276326),(932,222652312633348),(933,224851335888900),(944,3252517),(947,3350821),(953,217707194990636),(955,222105241501740),(957,522476937181208581),(961,123707272380444),(975,217709342736460),(1034,572010484829003831),(1040,572019281996062758),(1109,8523358268),(1133,69823350923293),(1138,572022030170824763),(1143,1819489987478298665),(1151,4362567735),(1153,8523620439),(1154,131955690438684),(1161,8818399451779626819734),(1165,67624126308374),(1170,117662039932992),(1174,1067469667436363860),(1176,217707664891948),(1177,123707943723072),(1187,55531042119757),(1192,140753327587507),(1195,141303418191936),(1211,117660629762112),(1217,572019281996062790),(1219,8560320698775009566884),(1220,35737148137501),(1221,8523358256),(1240,11879309377),(1245,7584096329),(1252,55531042127945),(1259,40136872591401),(1294,118761685950660),(1305,100066027806774),(1314,972895730301067411),(1317,531485236082286630),(1325,12684615745),(1326,140754267111533),(1359,572019282331623472),(1361,828762948696850495),(1363,56631627399206),(1364,69826572197929),(1365,15033172055),(1394,7584096333),(1397,19276098101260002734855728285442482217),(1401,55530236723205),(1402,8523595831),(1405,4899282966),(1406,1040481),(1407,64875347238962),(1412,7584096273),(1414,9371914363979785339006),(1416,1085497268072390852),(1424,1040453574143418569),(1429,64875347238931),(1431,8523620443),(1435,454910296977907753),(1438,60480052543558),(1444,117662039064604),(1457,26642915369),(1462,4132561614353581309996),(1468,4899397673),(1488,69825297129531),(1497,12684107838),(1499,3099287206958534279172),(1501,463910897484898340),(1503,3691323399),(1515,1153054011127464123),(1524,1013428127752904905),(1530,8560262142083443769477),(1557,15101075639),(1561,794711),(1563,69823350931511),(1572,62128917299273),(1576,69826572460105),(1585,139653077254229),(1587,69825901027369),(1607,17047142519),(1615,35738288988177),(1617,1085495068914892964),(1632,508967236401635369),(1647,572019281996062765),(1648,572024230805119023),(1666,4686022498755535159343),(1684,277332120254906584634660798468),(1690,1008926177124515936),(1699,17047535735),(1709,123155772080213),(1720,1013428127551529107),(1724,56629010030633),(1733,180229),(1748,140754602811582),(1749,4706083592785844875715963922743428),(1752,69826572197943),(1797,69823350825001),(1805,1819524076029878332),(1810,1819489987679600669),(1812,140203907653820),(1816,123159597285404),(1817,14294974492),(1822,117110874046528),(1833,27179786246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c6407801d1005 0x225a03dc01311a5 0x101a03ec89d0216 0xac01140858026) (w 0x1bec6b881ce8047 0x1c093402b8a4e 0x2363238284810f 0xb43bb409d8da6)) (q (w 0x191c110831b095a 0x15bc3ff409f8952 0x51c07a80450aca 0x51c07a80450036) (w 0x28600382ba8037 0x155c61b81451131 0x1b0c05080c3061e 0x1c0b683271946))) (q (q (w 0x2d447f803c816b 0x1b0c050830f0186 0x5b407a83271946 0x128c00f40b5800e) (w 0x312406980c90af2 0x1fec572809f165e 0x13d445084a90aca 0xbac130401f81ea)) (q (w 0x16fc00f809f8186 0x226200fc00702da 0x2de003816d013e 0x2c0fc808d1141) (w 0x2d436c801f016e 0xf200dc2f70036 0x3d417b801b013e 0x179a00dc00702da)))) (q (q (q (w 0x7e00382e7012e 0x1bc00f811f0269 0xbc436183d70142 0x155c31883271946) (w 0x7e003816d01ea 0x386a04bc007008d 0x1fe4129802d1c4a 0x12a42d185650b36)) (q (w 0x155c44240b7911a 0x2de07a8135016e 0x4d42ab8c511109 0x7c04b887f111a) (w 0x6e07a81470036 0x25dc06182eb0bd5 0x19419f898705ee 0x1c00d816d09ea))) (q (q (w 0xbdc4dd803e803f 0x3d400f80b511ba 0x11c04d401f8036 0x6e003801b003e) (w 0x2445d80f50031 0x18ba004c14709ea 0xe6454f84a501c6 0x97c0308cc11c16)) (q (w 0x202200cc6470da6 0x58c2b280b10312 0x7e2df800715f6 0x62400380b115f5) (w 0x7e2df801f11ee 0x262471281fd06f9 0x1f62016ce0b005a 0x199431186970982))))) (q (q (q (q (w 0x1a415d817300ae 0x30c5eb89510106 0x18c427387350166 0xd8c038403f800e) (w 0xa7c15d830f0676 0x2bf4063888f007a 0x13d4053801f007e 0x6c004801d01ea)) (q (w 0x104c482401f800e 0x228201fc4e7005a 0x2232023c4e70826 0xfc02385c318a2) (w 0x16201fc007028a 0x3d400f803f1376 0x38c200fc01b0012 0x254415d403f8212))) (q (q (w 0xfc44c89570186 0x1c3188bbb02a2 0x262446d8062807f 0x2ec2b2880501a6) (w 0x23a403684f5021a 0x155c05388e3003a 0xcc4051839e808f 0x255c034c0b30186)) (q (w 0xfc44280471132 0x29c47488e30092 0x6c004801f0aae 0x2201fc007003a) (w 0xe62023c01b16f2 0x239c05d80630626 0x43470580d311c6 0x2dc4c480010aae)))) (q (q (q (w 0x38f4003806d09ea 0x1c32c40a79c66 0x11c05385570163 0xfc00d8009003e) (w 0x242ab808a8013 0x2d22004c0f5003e 0x1a200fc0f5005a 0x26c00f89770e6a)) (q (w 0x13d4032801b028a 0x7e00380090022 0x20c57d80950095 0x19400f88df1c52) (w 0x2400d84f50022 0x170c4bb401181ea 0x16fc00084210032 0x6c00888dd09ea))) (q (q (w 0x6600380f50012 0x2400c81450135 0x200c1a483788033 0x97c2b28bbf0702) (w 0x7e07a84f512ee 0x1cac0498da90105 0x6c00888dd003e 0x2407a801911be)) (q (w 0x3d402a88de803f 0x28c39580ae805b 0xa7c01689770662 0x237c00f809b0002) (w 0x13d400888dd0032 0x1c00480f50036 0x225a004c009014a 0x1c04f401183f2)))))) (q (q (q (q (q (w 0x14942ab806a8033 0x7e00380888037 0x4d2016c6311766 0x30c0a7403f95fa) (w 0x18c419d801e808f 0x7e003832702da 0xe4009881511a5 0x12c481888e8097)) (q (w 0x514469404b8026 0xfa02ac0090026 0xfe004804b05ee 0x3040228bbb0259) (w 0x1ae439a814f02a2 0x203c1968039003e 0x1540a288a301ae 0x1c01f80090026))) (q (q (w 0x53c010887e803f 0x7c440887b0186 0x7e003803f0012 0x5b40a2809f1145) (w 0x12e00380090026 0x12c0a280a911f9 0xfc004801300aa 0x2c243ec404b803e)) (q (w 0x5b419f82eb0232 0x167400f8139111a 0x24025803f10f6 0x7c44680a9000e) (w 0x7e02580091102 0xca01fc007008d 0x1e40024033800e 0x1c15c404780e6)))) (q (q (q (w 0x15600382b68097 0xa7a032c0070661 0x1c0b94069800e 0x1ce003817680d7) (w 0x16c203cc0070185 0x1c0374083800e 0x22600385e880df 0x170a049c0070be1)) (q (w 0x1c2f94095800e 0x27e00381ee8137 0x762052c007176d 0x1c37740a7800e) (w 0x2ce0038178815f 0x19ca05ac0070c9d 0x1c05140b7800e 0x20600380808147))) (q (q (w 0x205dc00703ed 0x1c1ec4001800e 0x3060038546817f 0xab2061c0070341) (w 0x1c00140cb800e 0x33e00386b88007 0x5b205cc0070171 0x1c17540d1800e)) (q (w 0x36600381f081ab 0xb9a06ec00702d5 0x1c0b240df800e 0x39e003819a81c3) (w 0x4f2006c0070019 0x197c02b4007800e 0x2fe00480c3017e 0x7c009828b11d1))))) (q (q (q (q (w 0x2eec45d40c38012 0x33c01f815101a2 0x239c00f80c31132 0x11a4007403f803e) (w 0x13c58880bf010e 0x232401c88d50c62 0x238c2dd8009003e 0xfe00f88e7007e)) (q (w 0x3c400a84bd0171 0xfc19380d10e66 0x60c2c48d28809f 0x36c3728b2b030e) (w 0x3bc1af873f15ea 0x3dc029808798ce 0x13c27f82f7003e 0x13e0048013191e))) (q (q (w 0x24009811708e9 0x1fc027c03f009e 0x2c450407f86ea 0xfe027803f00fe) (w 0x24027c1db1101 0xfe00f803f110a 0x1d9c3a5818b015d 0x2e600f815880ff)) (q (w 0x34405c80191131 0x140c47140b9803e 0x2e439f81810312 0xa640ba40bf803e) (w 0x36c59581870906 0x2bd457f82850b06 0x30e36f835f0e7e 0x2fc45d80091192)))) (q (q (q (w 0x16e400f80b9007e 0xfa05cc01f0012 0x36c401f409d813a 0x2e404e804d017f) (w 0xa14219873e809b 0x1342dd83330dbe 0xc400480f70186 0x1c24026802b017e)) (q (w 0x7c01f86770172 0x2ac00486a48057 0xae01580b90012 0xac00f82f700a5) (w 0x13600988de807f 0xac03d8039007d 0x7c212402b8012 0x244408a330056))) (q (q (w 0xae04b801f8056 0x344698afd1191 0xd6c030403f8012 0x54403187910376) (w 0x284705898900fe 0x22dc03680d30192 0x1c1c00a86bd17d2 0x234c36d80690b7e)) (q (w 0x4466802b001a 0x157c4008733003e 0x24b452d8009007e 0x234400688d30b7e) (w 0x38c190400d8012 0x382c0308685153e 0x351c12f85bf0732 0x24009801f0002))))))) (q (q (q (q (q (q (w 0x3403d86470056 0x7c0008009119a 0x22ec1d989d6801b 0x1a5424b860b07c2) (w 0x116469a84c10132 0x19443cf40158056 0x1c02b801511c6 0x19142b585830aa6)) (q (w 0xc4c0308ba1100a 0x2d8c01b863105e6 0x95457e88e70fca 0x22ac4c58c9f0496) (w 0x1c240008d4706a6 0x1e015801f001a 0x394c3b0805b015d 0x16fc12a88ef0ee6))) (q (q (w 0x394a00ac00d0056 0xac47780150316 0x9144894015801a 0x1cc34a8057161a) (w 0xbcc01684d300d6 0x97400a89310fde 0x1a4125824d04aa 0x182c318801f0056)) (q (w 0xb8c0198b0c802b 0x6e403381810fde 0xc641068071037e 0xe041c182cf0682) (w 0x4b40348b63002a 0x4c00080db09fe 0x7c015800d0012 0x401080448003)))) (q (q (q (w 0x1c045800d00b2 0x1b9c0f0400189fe 0x78402887ce800f 0x1dcc37583130a96) (w 0x2d8c1238c9f0496 0x341a9898b1156 0x382c31887330abe 0x157c40640158056)) (q (w 0x22ac12380370626 0x54006802b06a6 0x4c63140158002 0x54000800d0012) (w 0x4554802a8003 0xb6054802a802b 0x13fc18c855f00e1 0xbf4015825f0706))) (q (q (w 0x13fc1c0802d0116 0xac000825f001a 0x240424001802a 0x40f58356801b) (w 0x54006804c802b 0x12000c0010012 0xd404981050112 0xe05180650006)) (q (w 0x1a40048895118e 0xa200ac001003e 0xae00f80950002 0x7c2af80d7011d) (w 0x54015859d0002 0x2404a8894802b 0x5401c8001003e 0x134001803c802b))))) (q (q (q (q (w 0x54000801f00d2 0x600a800d0012 0x12a001cafd0159 0x40c040400981ba) (w 0x37c0738009000a 0x160c5b6400d80d2 0x239423e845108ba 0x27c57983bb0ef6)) (q (w 0x22ac07686dd014a 0xe4c364810d1c16 0x3400ac6d300da 0x232446a801b1176) (w 0x40018afd11c2 0x225c053800c803f 0x4001801f1132 0xc554800c803f))) (q (q (w 0x29c44c401f803e 0x4001800d003e 0x37c041400d8836 0x91c01b401f9ab6) (w 0xb65d0802b86a6 0x6c43cc83f1154d 0x9ec2e48b370e96 0x19541de89470b6e)) (q (w 0x160c3e0879f01e6 0x3345b1802b0b12 0x1b2c3698aa91316 0xae0168e0b01b6) (w 0xc57e801f11c2 0xe0148001001a 0x3606a806901b1 0x38406e80350009)))) (q (q (q (w 0x36200fc0e701aa 0xa606a80eb0522 0xc57e800d110a 0xb600080a7001b) (w 0x15ac4718b21005d 0x23241af8af51af2 0x2d2017c00d005a 0x22ec036810d01ca)) (q (w 0xbc44280650036 0x1c24006802d1192 0x12e46d5400d8006 0x79c03b800f01ba) (w 0xa0c0fd85670aa6 0x406a80b700ea 0x6e0148002801f 0x6c442801f0135))) (q (q (w 0x29a00dc00315fa 0x1b4c043401f8002 0x1ad414c8aea8053 0x246c682864d0b06) (w 0x2bd457f80db0482 0x1b2c077835f050a 0x2384014802d8da6 0x4006801b003e)) (q (w 0xc00d801f0162 0x3648180038836 0xe0068aab0005 0x149c26781fb0179) (w 0x242006c0010aae 0xa7200dc1fb1362 0x16742ab88cb01ae 0x14ba00fc0010006)))))) (q (q (q (q (q (w 0x149c26783fd0c0a 0x1c383402f8002 0xa003c0030e66 0xec40e6401b8036) (w 0x1dc2cf8005008e 0x156c3128303002e 0x92c3f0830f000e 0xd4c4c58c9f1156)) (q (w 0x155c01788cd099e 0x6c00185270a96 0x1600185571102 0x16002802b0035) (w 0x1e03480df00a9 0x22ac1878557009e 0x22da00bc2f70006 0xc2ab802b002a))) (q (q (w 0x5c00f82f7000a 0xc014800c800b 0xc2ab80050592 0x1d941d880ba801b) (w 0x1ad40368749143a 0x3ac6c5810d1656 0x148c36980ef06be 0x3dc36484b50006)) (q (w 0x272200ac0030b3a 0x5400bc0eb0d6e 0x14001859d0062 0x2252006c00d003e) (w 0x45400140118022 0x24cc0014015800a 0x35c61587828037 0x3400280030036)))) (q (q (q (w 0x1a002c357002a 0x1402e400d94b6 0xac4684015801a 0x1400180150aae) (w 0x3fc4504015803e 0x160018005002a 0xec001401583d6 0xa002c015000a)) (q (w 0x76c00140158aae 0xbdc00a88810037 0x14554800c802b 0x2c443400d802a) (w 0x42ce889b018a 0x7e0468004802b 0x8ac3738a5d153d 0x1cdc079819119c2))) (q (q (w 0x10c00f887b00f2 0x191c66f89831496 0x14001800d002a 0x4400b8030803f) (w 0x1674006801500fa 0x2c00140118006 0x452005c01f0022 0x1b4c005855f1466)) (q (w 0xe6a005c003001a 0x1433b80c10012 0x12004c0df00d2 0x30ac02040119042) (w 0x240c08011002f 0x1433b800b057e 0x340018101002a 0x2401681148013))))) (q (q (q (q (w 0xc0068015000a 0x2c00d81148017 0x17a005c003001a 0x11c17182170682) (w 0x10f45fa8a450736 0xc2078527043a 0x6e03480050cee 0x54406b80b30141)) (q (w 0x45400d80310e02 0x16dc080806903ea 0x16f466f859d0092 0x1433b85df035e) (w 0x54008818107c2 0x30ac0008003001a 0x2c32385b7167a 0x3400a80050012))) (q (q (w 0x1433b80170006 0xc080800b057e 0x7ac01d4005801a 0x4d2001c0050006) (w 0x1607a800305ee 0x1400982f7111d 0x65c55140058006 0x1c187806f06fa)) (q (w 0x1600280df00d2 0x1445180c70031 0x3c01240078006 0xc27a80051146) (w 0xc47e80d7101e 0x2e01088c48013 0x8a004c0030012 0x1fbc14081330aa6)))) (q (q (q (w 0x203c06a80b71612 0x19dc00288a301ae 0x1c00580030012 0x1445181130006) (w 0x3d401340078006 0x1403d8007003a 0x1449240098006 0xc003801d00f6)) (q (w 0x1c33b80ca800b 0x14004800101aa 0x26555808a800b 0x1c00284f50025) (w 0x1461980a6800b 0x1e00180090002 0x1400080a70115 0x62ab80f50006))) (q (w 0x318a002c00300f6 0x4c00380050006 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3950,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1801,Z2676⟩,⟨⟨(R Z191 u76 76),Z4054,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1225,(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z532,(R u85 Z1475 85),Z2188,(R u126 (R u110 Z3198 110) 126)⟩,⟨Z936,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),Z1845,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,(R u121 Z1268 121),Z2022,(R u57 Z2917 57)⟩,⟨(R u110 Z701 110),Z1529,(R Z2222 u123 123),(R Z3260 u123 123)⟩,⟨Z979,Z1655,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u37 Z1873 37),Z2798⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1358,Z2047,(R u121 Z2942 121)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R u101 Z2313 101),Z3319⟩,⟨Z1016,(R Z1734 u33 33),Z2548,Z3821⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4033,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1201,(R u37 Z1912 37),Z2840⟩,⟨⟨(R u10 Z479 10),Z4133,(R u10 Z479 10),(R u10 Z479 10)⟩,(R Z1392 u123 123),(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨Z906,(R u15 Z1573 15),(R u126 (R u110 Z2372 110) 126),Z3491⟩,⟨Z1038,Z1765,Z2606,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1079 21),Z1811,Z2683⟩,⟨⟨Z285,Z4058,Z285,Z285⟩,Z1229,(R u101 Z1987 101),Z2886⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1490 85),(R (R Z2194 u44 44) u171 171),Z3211⟩,⟨Z945,Z1637,(R u15 Z2402 15),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z1849,Z2766⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4084,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u121 Z1280 121),Z2028,(R u57 Z2921 57)⟩,⟨(R u15 Z743 15),(R u126 Z1536 126),Z2260,(R u126 Z3293 126)⟩,⟨Z984,(R u101 (R u65 Z1692 65) 101),(R u110 Z2465 110),Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u101 Z1891 101),Z2812⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4115,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R (R Z1365 u28 28) u155 155),Z2051,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1558,(R u110 Z2356 110),Z3325⟩,⟨Z1020,Z1750,(R (R Z2565 u52 52) u178 178),Z3866⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4038,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1206,(R u110 (R u101 Z1936 101) 110),Z2850⟩,⟨⟨(R u12 Z515 12),Z4140,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1425,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z922,Z1586,(R u110 Z2377 110),Z3500⟩,⟨(R u21 Z1044 21),Z1774,(R (R Z2616 u52 52) u179 179),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z1819,Z2692⟩,⟨⟨(R Z298 u69 69),Z4066,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,(R u101 Z1997 101),Z2906⟩,⟨(R Z643 u5 5),Z1501,Z2205,(R (R Z3234 u64 64) u191 191)⟩,⟨Z957,Z1643,Z2414,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z1854,(R u126 Z2790 126)⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,(R (R Z1310 u28 28) u154 154),Z2033,(R u57 Z2925 57)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1540,(R (R Z2275 u76 76) u124 124),Z3300⟩,⟨Z990,Z1712,(R u110 Z2476 110),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u101 Z1896 101),Z2823⟩,⟨⟨(R u10 Z469 10),Z4120,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1373,Z2055,(R u57 Z2955 57)⟩,⟨Z883,Z1562,(R u110 Z2362 110),Z3352⟩,⟨Z1026,Z1754,Z2583,Z3898⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,Z1217,(R u101 Z1941 101),Z2855⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4147,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R (R Z1446 u76 76) u124 124),(R u121 Z2109 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z926,(R Z1600 u79 79),(R u15 Z2386 15),Z3519⟩,⟨(R u85 Z1060 85),(R Z1787 u33 33),Z2630,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2698 u124 124)⟩,⟨⟨Z336,Z4070,Z336,Z336⟩,(R u57 Z1248 57),Z2011,Z2910⟩,⟨Z671,Z1514,(R Z2217 u123 123),Z3251⟩,⟨Z969,Z1651,(R Z2430 u79 79),Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),Z1867,(R u126 Z2794 126)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R (R Z1338 u74 74) u122 122),Z2043,(R (R u57 Z2929 57) u185 185)⟩,⟨(R (R Z824 u76 76) u79 79),(R u126 Z1544 126),(R u37 Z2291 37),Z3310⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1727,(R (R Z2511 u33 33) u53 53),Z3816⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4026,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1196,Z1905,(R Z2832 u53 53)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4126,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,Z1384,Z2064,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z899,(R u15 Z1569 15),(R u110 Z2368 110),Z3417⟩,⟨Z1032,Z1760,(R Z2591 u122 122),Z3902⟩⟩,⟨⟨⟨Z180,Z4049,Z180,Z180⟩,Z1221,(R u37 Z1961 37),Z2862⟩,⟨⟨(R u15 Z524 15),Z4155,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u21 Z1455 21),(R (R (R Z2138 u44 44) u46 46) u170 170),(R u121 Z3144 121)⟩,⟨Z930,(R (R (R Z1627 u16 16) u28 28) u160 160),Z2390,Z3525⟩,⟨(R u85 Z1065 85),Z1797,(R Z2644 u123 123),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,Z1808,Z2677⟩,⟨⟨(R Z270 u5 5),Z4055,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1226,(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z554,(R u85 Z1482 85),(R (R Z2191 u44 44) u171 171),(R u126 (R u110 Z3200 110) 126)⟩,⟨Z941,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3598⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3992,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1111 85),Z1846,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z372,Z4078,Z372,Z372⟩,(R u121 Z1271 121),Z2023,(R u57 Z2918 57)⟩,⟨(R u110 Z712 110),(R u126 Z1530 126),Z2250,(R Z3262 u123 123)⟩,⟨Z980,Z1656,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2802⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1362 u28 28) u155 155),Z2048,(R u121 Z2943 121)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,(R u101 Z2316 101),Z3321⟩,⟨Z1017,(R Z1735 u33 33),Z2560,Z3823⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4034,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1202,(R u101 Z1932 101),Z2841⟩,⟨⟨(R u10 Z484 10),Z4134,(R u10 Z484 10),(R u10 Z484 10)⟩,(R Z1393 u123 123),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨Z908,Z1580,(R u110 Z2373 110),Z3493⟩,⟨Z1039,Z1770,Z2610,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z1813,Z2685⟩,⟨⟨Z287,Z4060,Z287,Z287⟩,Z1230,(R u101 Z1988 101),Z2889⟩,⟨(R u12 (R u10 Z567 10) 12),(R u85 Z1493 85),(R (R Z2195 u44 44) u171 171),Z3231⟩,⟨Z946,Z1638,Z2409,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z1850,Z2769⟩,⟨⟨Z384,Z4086,Z384,Z384⟩,Z1282,Z2029,(R u57 Z2922 57)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1537,(R (R Z2272 u76 76) u124 124),(R u126 Z3294 126)⟩,⟨Z985,(R u101 (R u65 Z1698 65) 101),(R u110 Z2472 110),Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u101 Z1892 101),Z2813⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4116,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R (R Z1366 u28 28) u155 155),Z2052,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u15 Z1559 15),(R u126 (R u110 Z2358 110) 126),Z3327⟩,⟨Z1021,Z1751,(R (R Z2567 u52 52) u178 178),Z3868⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,Z1213,(R u101 Z1937 101),Z2851⟩,⟨⟨(R u12 Z516 12),Z4141,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1431,(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨Z923,Z1588,Z2382,Z3501⟩,⟨(R u21 Z1045 21),Z1775,(R (R Z2618 u52 52) u179 179),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1102 u150 150),Z1822,(R Z2694 u124 124)⟩,⟨⟨(R u15 Z305 15),Z4067,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u57 Z1239 57),(R u101 Z1998 101),Z2907⟩,⟨(R (R Z666 u69 69) u79 79),Z1503,Z2209,(R (R Z3235 u64 64) u191 191)⟩,⟨Z959,Z1647,Z2416,Z3644⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4000,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1142 21),Z1858,Z2791⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,Z1325,Z2034,(R u57 Z2926 57)⟩,⟨Z817,(R u126 Z1541 126),Z2276,(R u126 Z3304 126)⟩,⟨Z992,Z1723,Z2486,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u101 Z1898 101),Z2824⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4123,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1375,Z2056,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z894,(R u15 Z1563 15),(R u126 (R u110 Z2365 110) 126),Z3375⟩,⟨Z1028,Z1755,Z2586,Z3899⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,Z1218,Z1958,Z2856⟩,⟨⟨(R u12 Z520 12),Z4149,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1447,Z2112,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z927,(R Z1603 u79 79),Z2387,Z3521⟩,⟨(R u85 Z1061 85),(R Z1788 u33 33),Z2639,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2699 u124 124)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4071,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u57 Z1251 57),Z2016,Z2911⟩,⟨(R u10 Z688 10),(R Z1523 u62 62),(R Z2219 u123 123),Z3257⟩,⟨Z970,Z1652,(R Z2432 u79 79),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z1868,Z2795⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4105,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R Z1339 u74 74) u122 122),Z2044,(R u121 Z2939 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R u126 Z1545 126),(R u110 (R u101 Z2304 101) 110),(R Z3315 u124 124)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1728,(R u121 Z2516 121),Z3817⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4027,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1197,(R u37 Z1906 37),Z2837⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4128,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R Z1389 u123 123),(R u57 Z2067 57),(R u57 Z3010 57)⟩,⟨Z901,(R u15 Z1570 15),(R u126 (R u110 Z2369 110) 126),Z3447⟩,⟨Z1033,Z1761,(R Z2592 u122 122),Z3903⟩⟩,⟨⟨⟨Z183,Z4050,Z183,Z183⟩,Z1222,(R u37 Z1962 37),Z2863⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,(R u21 Z1456 21),(R u110 Z2154 110),(R u121 Z3150 121)⟩,⟨Z932,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2391 15),Z3545⟩,⟨(R u85 Z1066 85),Z1798,(R Z2645 u123 123),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3952,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),Z1809,Z2679⟩,⟨⟨(R Z272 u5 5),Z4056,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1227,(R u101 Z1985 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z558,(R u85 Z1487 85),(R (R Z2192 u44 44) u171 171),(R u126 (R u110 Z3204 110) 126)⟩,⟨Z943,Z1634,(R u15 Z2400 15),Z3602⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3993,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1112 85),Z1847,Z2753⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4080,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,(R u121 Z1274 121),Z2025,(R u57 Z2919 57)⟩,⟨(R Z718 u74 74),Z1532,Z2251,(R Z3263 u123 123)⟩,⟨Z982,Z1657,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u155 155),Z2049,(R u121 Z2944 121)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1556 15),(R u101 Z2320 101),Z3322⟩,⟨Z1018,(R Z1737 u33 33),(R (R Z2562 u52 52) u178 178),Z3825⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z1204,(R u110 (R u101 Z1933 101) 110),Z2842⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1421,(R Z2086 u33 33),(R u57 Z3015 57)⟩,⟨Z920,Z1583,(R u126 (R u110 Z2374 110) 126),Z3495⟩,⟨Z1040,Z1771,Z2613,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z1814,Z2686⟩,⟨⟨Z288,Z4061,Z288,Z288⟩,Z1231,(R u101 Z1995 101),Z2898⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1496,Z2200,(R (R Z3232 u64 64) u191 191)⟩,⟨Z954,Z1639,Z2411,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z1851,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,Z1288,Z2030,(R u57 Z2923 57)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1538,(R (R Z2273 u76 76) u124 124),Z3298⟩,⟨Z988,(R u101 (R u65 Z1703 65) 101),(R u110 Z2473 110),Z3696⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,(R u101 Z1894 101),Z2814⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4117,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1370,Z2053,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1560,(R u110 Z2359 110),Z3328⟩,⟨Z1022,Z1752,Z2579,Z3872⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4040,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1215,(R u101 Z1938 101),Z2852⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4143,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R (R Z1443 u76 76) u124 124),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨Z924,Z1592,Z2383,Z3505⟩,⟨(R u21 Z1049 21),Z1782,(R (R Z2619 u52 52) u179 179),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z1825,(R Z2695 u124 124)⟩,⟨⟨(R Z323 u5 5),Z4068,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1242 57),(R u101 Z2000 101),Z2908⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,Z2211,(R (R Z3236 u64 64) u191 191)⟩,⟨Z962,Z1649,Z2420,Z3645⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,(R u21 Z1144 21),Z1865,Z2792⟩,⟨⟨Z404,Z4102,Z404,Z404⟩,(R Z1336 u122 122),Z2035,(R u57 Z2927 57)⟩,⟨Z819,(R u126 Z1542 126),(R u37 Z2287 37),(R u126 Z3305 126)⟩,⟨Z995,Z1724,Z2488,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1193,(R u101 Z1901 101),(R Z2829 u53 53)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4124,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,Z1379,Z2057,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z896,(R u15 Z1565 15),(R u110 Z2366 110),Z3378⟩,⟨Z1029,Z1757,(R Z2588 u122 122),Z3900⟩⟩,⟨⟨⟨Z177,Z4045,Z177,Z177⟩,Z1219,(R u37 Z1959 37),Z2858⟩,⟨⟨(R u12 Z521 12),Z4150,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1449 21),Z2117,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z928,Z1606,Z2388,Z3522⟩,⟨(R u85 Z1062 85),(R Z1791 u33 33),(R Z2641 u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u85 Z1108 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4072,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1256,Z2017,(R u57 Z2914 57)⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R Z1525 u62 62),(R Z2220 u123 123),(R Z3258 u123 123)⟩,⟨Z971,Z1653,Z2435,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z1869,(R u126 Z2796 126)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4106,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R (R Z1340 u74 74) u122 122),Z2045,(R u121 Z2940 121)⟩,⟨(R (R Z826 u76 76) u79 79),(R u126 Z1546 126),(R u110 (R u101 Z2310 101) 110),Z3317⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1729,Z2537,Z3818⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4029,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1199,(R u37 Z1908 37),Z2838⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4129,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R Z1390 u123 123),(R u57 Z2070 57),(R u57 Z3011 57)⟩,⟨Z903,Z1571,(R u110 Z2370 110),Z3488⟩,⟨Z1036,Z1762,(R Z2593 u122 122),Z3905⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,Z1223,(R u37 Z1969 37),Z2869⟩,⟨⟨(R u15 Z530 15),Z4164,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1458 21),(R (R Z2167 u74 74) u122 122),(R u126 (R u110 Z3192 110) 126)⟩,⟨Z933,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u15 Z2392 15),Z3546⟩,⟨(R u85 Z1068 85),Z1799,(R Z2646 u123 123),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3953,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1078 21),Z1810,Z2680⟩,⟨⟨Z284,Z4057,Z284,Z284⟩,Z1228,(R u101 Z1986 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R Z559 u76 76) u79 79),(R u85 Z1488 85),(R (R Z2193 u44 44) u171 171),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z944,Z1636,(R u15 Z2401 15),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z1848,Z2765⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4082,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u121 Z1277 121),Z2027,(R u57 Z2920 57)⟩,⟨(R u15 Z740 15),(R u126 Z1533 126),Z2254,(R u126 Z3292 126)⟩,⟨Z983,Z1658,(R u110 Z2462 110),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u101 Z1890 101),Z2811⟩,⟨⟨(R Z455 u74 74),Z4114,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1364 u28 28) u155 155),Z2050,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1557,(R u101 Z2322 101),Z3323⟩,⟨Z1019,Z1749,(R (R Z2563 u52 52) u178 178),Z3854⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4037,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1205,(R u101 Z1934 101),Z2849⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4137,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1422,(R u121 Z2093 121),Z3105⟩,⟨Z921,Z1584,(R u126 (R u110 Z2375 110) 126),Z3496⟩,⟨Z1041,Z1773,(R (R Z2615 u52 52) u179 179),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z1818,Z2689⟩,⟨⟨(R Z295 u69 69),Z4064,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1232,(R u101 Z1996 101),Z2903⟩,⟨Z618,Z1500,Z2203,(R (R Z3233 u64 64) u191 191)⟩,⟨Z956,Z1641,Z2413,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z1852,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,(R u10 Z1305 10),Z2031,(R u57 Z2924 57)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u126 Z1539 126),(R (R Z2274 u76 76) u124 124),Z3299⟩,⟨Z989,(R u101 (R u65 Z1704 65) 101),(R u110 Z2474 110),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u101 Z1895 101),Z2815⟩,⟨⟨(R u10 Z465 10),Z4119,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1372,Z2054,(R u57 Z2954 57)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u15 Z1561 15),(R u126 (R u110 Z2361 110) 126),Z3351⟩,⟨Z1023,Z1753,Z2580,Z3896⟩⟩,⟨⟨⟨Z164,Z4041,Z164,Z164⟩,Z1216,(R u110 (R u101 Z1939 101) 110),Z2853⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4144,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R (R Z1445 u76 76) u124 124),(R u121 Z2106 121),(R (R Z3129 u53 53) u62 62)⟩,⟨Z925,Z1597,Z2385,Z3517⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1785,Z2627,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),Z1831,(R Z2697 u124 124)⟩,⟨⟨Z333,Z4069,Z333,Z333⟩,(R u57 Z1245 57),Z2009,Z2909⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,Z2214,Z3246⟩,⟨Z967,Z1650,Z2425,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1156 85),Z1866,(R u126 Z2793 126)⟩,⟨⟨Z405,Z4103,Z405,Z405⟩,(R (R Z1337 u74 74) u122 122),Z2042,(R u57 Z2928 57)⟩,⟨Z823,Z1543,(R u37 Z2290 37),(R u126 Z3306 126)⟩,⟨Z1001,Z1726,(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z1195,(R u101 (R Z1904 u69 69) 101),(R Z2830 u53 53)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4125,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,Z1381,Z2059,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z898,Z1566,(R u126 (R u110 Z2367 110) 126),Z3385⟩,⟨Z1030,Z1758,(R Z2589 u122 122),Z3901⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z1220,(R u37 Z1960 37),Z2859⟩,⟨⟨(R u12 Z522 12),Z4153,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1452 21),(R u10 Z2126 10),(R u121 Z3143 121)⟩,⟨Z929,Z1608,(R u15 Z2389 15),Z3524⟩,⟨(R u85 Z1064 85),Z1796,(R Z2642 u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3988,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1109 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4074,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1265 121),Z2019,(R u57 Z2915 57)⟩,⟨Z699,Z1527,(R Z2221 u123 123),(R Z3259 u123 123)⟩,⟨Z972,Z1654,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z1870,(R u126 Z2797 126)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2046,(R u121 Z2941 121)⟩,⟨Z830,Z1547,(R u110 (R u101 Z2311 101) 110),Z3318⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1732,Z2541,Z3820⟩⟩,⟨⟨⟨Z151,Z4030,Z151,Z151⟩,Z1200,(R u37 Z1911 37),Z2839⟩,⟨⟨(R u10 Z478 10),Z4132,(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1391 u123 123),(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨Z904,(R u15 Z1572 15),(R u126 (R u110 Z2371 110) 126),Z3489⟩,⟨Z1037,Z1763,Z2594,Z3906⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4053,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1224,(R u37 Z1970 37),Z2875⟩,⟨(R u15 Z531 15),(R u21 Z1462 21),Z2170,(R u126 Z3193 126)⟩,⟨Z934,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2394,Z3550⟩,⟨(R u85 Z1073 85),Z1800,Z2674,Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
