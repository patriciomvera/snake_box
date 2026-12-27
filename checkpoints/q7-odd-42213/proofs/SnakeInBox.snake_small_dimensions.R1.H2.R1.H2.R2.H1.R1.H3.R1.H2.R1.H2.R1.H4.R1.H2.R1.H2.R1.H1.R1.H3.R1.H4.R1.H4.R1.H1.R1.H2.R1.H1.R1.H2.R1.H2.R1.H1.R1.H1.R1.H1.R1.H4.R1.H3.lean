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
private def s2755309 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607919) (lf 1827035) (lf 13087506460)) (node (lf 86321394720901) (lf 106115557138605) (lf 60480052543558) (lf 117659958689846)) (node (lf 32987295203348) (lf 117111478853765) (lf 958515) (lf 32987295203348)) (node (lf 128105521160329) (lf 7449862223) (lf 3309863) (lf 128105521160329))) (node (node (lf 2483101701) (lf 1482805) (lf 69825498701915) (lf 12885426211)) (node (lf 3422724115) (lf 69823350956079) (lf 1080992019110461608) (lf 139650862661696)) (node (lf 1351843) (lf 12027736546106405347334) (lf 2089143) (lf 1351843)) (node (lf 1532067) (lf 62128917192777) (lf 3227973) (lf 1532067))) (node (node (lf 2617319431) (lf 30239925518358) (lf 123710025162959) (lf 1925155)) (node (lf 99516339626131) (lf 35738289143856) (lf 8855504637150434525356) (lf 139651399532616)) (node (lf 125906229469349) (lf 128107668906121) (lf 1153061708313116862) (lf 125906229469349)) (node (lf 15906218149) (lf 132505178546321) (lf 3342673) (lf 15906218149))) (node (node (lf 4899020805) (lf 104466222637210) (lf 522476937181675588) (lf 15771959336)) (node (lf 47832446984211) (lf 9445602264933595480224) (lf 140203773255855) (lf 15772418144)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 3260675) (lf 88859811120685952352403462)) (node (lf 35737416622121) (lf 14295802005) (lf 9663963152) (lf 35737416622121)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 1794205) (lf 123155772080156)) (node (lf 113809185431687) (lf 12953559213) (lf 1071984270166769830) (lf 15772074038)) (node (lf 6375858203) (lf 8412634141899923931268) (lf 811091) (lf 6375858203)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 3260715) (lf 8560118005452542083208))) (node (node (lf 4630814725) (lf 522450545680990228) (lf 6510338135) (lf 13422362659)) (node (lf 3556941843) (lf 8523341883) (lf 1958123) (lf 15033983072)) (node (lf 55528357437477) (lf 118210990497927) (lf 8523833435) (lf 55528357437477)) (node (lf 3288703013) (lf 101553901283135817486237712) (lf 3227975) (lf 3288703013))) (node (node (lf 4765048839) (lf 106115288719541) (lf 6510329936) (lf 17046683683)) (node (lf 810733704834072708) (lf 4362584112) (lf 62129856897071) (lf 126458065109076)) (node (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 141304358904033) (lf 8412490009117514285188)) (node (lf 7449485359) (lf 6107603027) (lf 3195245) (lf 7449485359))) (node (node (lf 4899282953) (lf 33539064504349) (lf 130307766132933) (lf 116560312827956)) (node (lf 118209782145159) (lf 1630403) (lf 62129789829200) (lf 15772450916)) (node (lf 8486322024707295297670) (lf 1679557) (lf 3178761) (lf 8486322024707295297670)) (node (lf 35737416605737) (lf 51682885648454) (lf 109960827043856) (lf 35737416605737)))) (node (node (node (lf 1335431) (lf 132504104607889) (lf 1843405) (lf 131951865233436)) (node (lf 360314359609671688) (lf 1564735) (lf 132506789404873) (lf 109964048269376)) (node (lf 123708011454621) (lf 47834058006599) (lf 958565) (lf 123708011454621)) (node (lf 368675) (lf 62127843434569) (lf 3211569) (lf 368675))) (node (node (lf 11074084997) (lf 103366442524820) (lf 69825364451415) (lf 14362001443)) (node (lf 1946329093) (lf 8523341871) (lf 1639371844329504812) (lf 17047249022)) (node (lf 55528894341157) (lf 1646665) (lf 1941693) (lf 55528894341157)) (node (lf 4094009381) (lf 114912858284177) (lf 3195211) (lf 4094009381))) (node (node (lf 13355786375) (lf 105565532897448) (lf 794704) (lf 105564391079976)) (node (lf 3691175955) (lf 141300197744817) (lf 69826438291503) (lf 123159664394326)) (node (lf 56628003282983) (lf 1679555) (lf 17248821441) (lf 56628003282983)) (node (lf 4228243471) (lf 12470404365078758055954) (lf 3244399) (lf 4228243471))) (node (node (lf 110510650499205) (lf 33538661785629) (lf 129757943210148) (lf 126455917625396)) (node (lf 1476558856) (lf 46734143692805) (lf 9445818464107210014928) (lf 139653412798566)) (node (lf 26940786663433) (lf 15906480269) (lf 3277077) (lf 26940786663433)) (node (lf 35737416572945) (lf 999917878962077846) (lf 15771762704) (lf 35737416572945)))) (node (node (node (lf 873787397950718084) (lf 3557187603) (lf 1679517) (lf 12080021539)) (node (lf 7674638256168252850312) (lf 35738356211759) (lf 132506789388457) (lf 125357211287616)) (node (lf 303139) (lf 56629748359175) (lf 7852564533) (lf 303139)) (node (lf 1532077) (lf 53331750395977) (lf 3277117) (lf 1532077))) (node (node (lf 11074183301) (lf 1499191) (lf 8523604055) (lf 15301640227)) (node (lf 5704425477) (lf 140200686117047) (lf 16175177933) (lf 125357748158536)) (node (lf 88255274414894044026257412) (lf 43985364631620) (lf 69827176546398) (lf 88255274414894044026257412)) (node (lf 12685025453) (lf 114912724066449) (lf 3178833) (lf 12685025453))) (node (node (lf 4899020807) (lf 4094124059) (lf 9445746397715736690848) (lf 117659019165736)) (node (lf 712727) (lf 141300197695665) (lf 132507192058063) (lf 131955757547606)) (node (lf 56628540203047) (lf 1794243) (lf 3187075) (lf 56628540203047)) (node (lf 16040468655) (lf 522464291522641940) (lf 3187075) (lf 16040468655))) (node (node (lf 15944059559941) (lf 106115557187765) (lf 1892455) (lf 105565330604086)) (node (lf 163848) (lf 11953868503918762827780) (lf 9445818464106941382832) (lf 163848)) (node (lf 26391030841352) (lf 7449747535) (lf 3309861) (lf 26391030841352)) (node (lf 91882494582086001678942224) (lf 123159866687688) (lf 92369446043676) (lf 91882494582086001678942224))))) (node (node (node (node (lf 155655) (lf 106114751766697) (lf 15101288661) (lf 109961632350236)) (node (lf 112710479126669) (lf 106115557138589) (lf 60480052543526) (lf 123157516910646)) (node (lf 32987295203340) (lf 125908377247941) (lf 1007715) (lf 32987295203340)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3162411) (lf 6789194545579406164104))) (node (node (lf 4630585349) (lf 33538661720085) (lf 6510338139) (lf 12886237248)) (node (lf 10134659219) (lf 8523358271) (lf 1049465172316979368) (lf 13423370312)) (node (lf 1368227) (lf 12027736550504854511622) (lf 1892567) (lf 1368227)) (node (lf 1925307) (lf 53331750363153) (lf 3293509) (lf 1925307))) (node (node (lf 4764803079) (lf 34088551759894) (lf 140202833862863) (lf 1925283)) (node (lf 117110136283283) (lf 35738289143856) (lf 1957999) (lf 117661971955796)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 17249067249) (lf 125906229502117)) (node (lf 1433647) (lf 132506252353681) (lf 3277139) (lf 1433647))) (node (node (lf 2751602697) (lf 1548349) (lf 522476937181675556) (lf 139649252048936)) (node (lf 5838921751) (lf 9445602264933327044768) (lf 1974385) (lf 131956428636256)) (node (lf 100617059377319) (lf 7315529805) (lf 3293443) (lf 100617059377319)) (node (lf 62125695688745) (lf 118761551593620) (lf 10939924496) (lf 62125695688745)))) (node (node (node (lf 1335429) (lf 106114751733905) (lf 15101239501) (lf 125354795368476)) (node (lf 113811198713999) (lf 12953559197) (lf 132506789404901) (lf 131953610063926)) (node (lf 6375858199) (lf 8412670170696942895236) (lf 811059) (lf 6375858199)) (node (lf 8560118009301034123400) (lf 14966972559) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 2508919334607006007301) (lf 522446697188851732) (lf 69825498701903) (lf 13423108168)) (node (lf 5704425491) (lf 4228309039) (lf 1941613) (lf 15302418532)) (node (lf 29139809902597) (lf 127008023109831) (lf 8523833403) (lf 29139809902597)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 3293511) (lf 4094042157))) (node (node (lf 9597689991) (lf 101717107974313) (lf 6510329936) (lf 17046986878)) (node (lf 954848892909928580) (lf 4362567728) (lf 69826572574799) (lf 15772319828)) (node (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 141304358904001) (lf 8412526037914533249156)) (node (lf 4228243495) (lf 5704933395) (lf 3309933) (lf 4228243495))) (node (node (lf 79791760605864921497911300) (lf 35738221977645) (lf 128108474179749) (lf 117659824472116)) (node (lf 100065692762246) (lf 1613893) (lf 62129789829168) (lf 139653278580836)) (node (lf 1384489) (lf 15906480325) (lf 3244301) (lf 1384489)) (node (lf 62125695672361) (lf 51682885648406) (lf 116557896908816) (lf 62125695672361)))) (node (node (node (lf 1597575) (lf 8855234388183685070992) (lf 1843357) (lf 139648446742556)) (node (lf 360314359609655304) (lf 35738356244535) (lf 132506789404841) (lf 116561118134336)) (node (lf 123708011454609) (lf 56630151028807) (lf 958549) (lf 123708011454609)) (node (lf 385059) (lf 44535523123217) (lf 3309873) (lf 385059))) (node (node (lf 13221568645) (lf 101167217803412) (lf 6376087639) (lf 14362632278)) (node (lf 3557007381) (lf 106115691405495) (lf 1639370194458083372) (lf 116561655005256)) (node (lf 55528894275589) (lf 44535120453701) (lf 17181802684) (lf 55528894275589)) (node (lf 7315234853) (lf 132506252353743) (lf 3244363) (lf 7315234853))) (node (node (lf 1122313) (lf 1531963) (lf 15101321377) (lf 13087604776)) (node (lf 5838659603) (lf 106115557171377) (lf 13503521126143398363182) (lf 125358687682646)) (node (lf 30239321546759) (lf 1925325) (lf 141303419248833) (lf 30239321546759)) (node (lf 7449600047) (lf 1744981) (lf 3285391) (lf 7449600047))) (node (node (lf 110512261111941) (lf 11658630518499585720348) (lf 127558718357668) (lf 15772057652)) (node (lf 180244) (lf 55530236715013) (lf 9445818464107210014896) (lf 16108052592)) (node (lf 26940786647049) (lf 1695823) (lf 3178789) (lf 26940786647049)) (node (lf 62126769446953) (lf 123709622509781) (lf 139647641436176) (lf 62126769446953)))) (node (node (node (lf 1089541) (lf 3959873587) (lf 1008926177527169180) (lf 12080930868)) (node (lf 7674638256168252833928) (lf 4362592311) (lf 128108474212521) (lf 126456722931776)) (node (lf 319523) (lf 56630687948871) (lf 7852433461) (lf 319523)) (node (lf 1925293) (lf 62127843418185) (lf 3350935) (lf 1925293))) (node (node (lf 13221666949) (lf 34638307581975) (lf 8523604047) (lf 15302156388)) (node (lf 5704687637) (lf 140200686117039) (lf 16175177901) (lf 126457259802696)) (node (lf 99517413531813) (lf 40136872591368) (lf 69827176546366) (lf 99517413531813)) (node (lf 15906250925) (lf 132506252353741) (lf 3211601) (lf 15906250925))) (node (node (lf 40134925950983) (lf 4228341811) (lf 6913040483) (lf 123156577386536)) (node (lf 3691175943) (lf 7121298999747529801888) (lf 140203907735759) (lf 139652339056726)) (node (lf 56628540137479) (lf 1925339) (lf 3195139) (lf 56628540137479)) (node (lf 12819226791) (lf 63777379221524) (lf 3219847) (lf 12819226791))) (node (node (lf 42333143965709) (lf 106115557187741) (lf 61029808365639) (lf 13087719478)) (node (lf 119857237680274) (lf 11953940561512800755716) (lf 9445818463007429755056) (lf 119857237680274)) (node (lf 26391030824968) (lf 6375989319) (lf 3326245) (lf 26391030824968)) (node (lf 91882494649641645491191824) (lf 6376087635) (lf 98966515908636) (lf 91882494649641645491191824))))) (node (node (node (node (lf 1161947396767268868) (lf 132503030833321) (lf 1843419) (lf 116558702215196)) (node (lf 918828892453707908) (lf 12953559221) (lf 56631426072614) (lf 125356540198966)) (node (lf 32987295154188) (lf 125908377182341) (lf 1007699) (lf 32987295154188)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 3195179) (lf 8560118009301034123428))) (node (node (lf 2483200005) (lf 270245118056103956) (lf 53332690001999) (lf 1597475)) (node (lf 1220629) (lf 4228341815) (lf 1080992019110232232) (lf 14228676692)) (node (lf 1351717) (lf 118211393167559) (lf 1892535) (lf 1351717)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 3342661) (lf 1053944579064430754))) (node (node (lf 2617434119) (lf 12282290327) (lf 1008928926708973774) (lf 16107044899)) (node (lf 99516339626117) (lf 4362584124) (lf 69826572574823) (lf 123159530176596)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 17249067233) (lf 125906229436549)) (node (lf 3288719399) (lf 8265082710607389065360) (lf 3318163) (lf 3288719399))) (node (node (lf 4899086345) (lf 35738222026805) (lf 522473088689405988) (lf 100067638165556)) (node (lf 47832446984199) (lf 9445602263833815416992) (lf 62129856716849) (lf 139653010145376)) (node (lf 127005875314855) (lf 7315497029) (lf 3326211) (lf 127005875314855)) (node (lf 62126769446959) (lf 1761367) (lf 100065222246416) (lf 62126769446959)))) (node (node (node (lf 1597573) (lf 132504104607913) (lf 1843413) (lf 126454307012636)) (node (lf 1187857) (lf 12685058221) (lf 128108608659657) (lf 139650191573046)) (node (lf 34086605471758) (lf 8412670172895966150788) (lf 679987) (lf 34086605471758)) (node (lf 8560118009301034107016) (lf 1712209) (lf 3326251) (lf 8560118009301034107016))) (node (node (lf 9463472261) (lf 522450545680875540) (lf 6510338127) (lf 14227767331)) (node (lf 29139004465171) (lf 69823216672815) (lf 62129722662989) (lf 15436636262)) (node (lf 55528894308389) (lf 118211393151111) (lf 1702429936633724986) (lf 55528894308389)) (node (lf 3288702989) (lf 123709085573321) (lf 3342663) (lf 3288702989))) (node (node (lf 10134560903) (lf 106115288719529) (lf 794718) (lf 98967321215016)) (node (lf 1237015) (lf 106115691421873) (lf 69826572574767) (lf 131955623329876)) (node (lf 1368103) (lf 8560262142083443753096) (lf 17248952545) (lf 1368103)) (node (lf 3154436111) (lf 6107619411) (lf 3342701) (lf 3154436111))) (node (node (lf 110510650499207) (lf 35738221977629) (lf 130307497435301) (lf 123157382692916)) (node (lf 1543675913) (lf 46734412161093) (lf 62129789599792) (lf 15772467302)) (node (lf 26940786663461) (lf 13758931085) (lf 3326221) (lf 26940786663461)) (node (lf 62126769446957) (lf 47834259308566) (lf 117657408552976) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 3691421747) (lf 1745101) (lf 11274616867)) (node (lf 7674638247921714299016) (lf 4362592315) (lf 128108608430249) (lf 117660629778496)) (node (lf 123156108116112) (lf 56630687899719) (lf 958517) (lf 123156108116112)) (node (lf 1342104577880981538) (lf 62128917192783) (lf 3309875) (lf 1342104577880981538))) (node (node (lf 11074117765) (lf 103366241058964) (lf 8523604059) (lf 15033172003)) (node (lf 5704491029) (lf 140200686117051) (lf 16175177957) (lf 117661166649416)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 2089087) (lf 88253503491431971867082756)) (node (lf 7315365933) (lf 123709085573265) (lf 3293515) (lf 7315365933))) (node (node (lf 1140924423) (lf 4228358203) (lf 15101272273) (lf 109962437656616)) (node (lf 188423) (lf 141300197728433) (lf 13503584177088541343790) (lf 126458199326806)) (node (lf 56628540153895) (lf 1695939) (lf 1157564758318907584) (lf 56628540153895)) (node (lf 4058562945784431820814) (lf 63777379336260) (lf 3342703) (lf 4058562945784431820814))) (node (node (lf 110512261177481) (lf 11658630518499585654812) (lf 129757741613220) (lf 131953475846196)) (node (lf 1476558856) (lf 55531042086981) (lf 8892402629997261095088) (lf 17047576702)) (node (lf 26391030841380) (lf 5436465223) (lf 3227941) (lf 26391030841380)) (node (lf 62125695639569) (lf 119311441764553) (lf 10469269532) (lf 62125695639569)))) (node (node (node (lf 872488965) (lf 3691405331) (lf 1826911) (lf 12214255651)) (node (lf 1204243) (lf 69823350956087) (lf 132506789159081) (lf 15772155968)) (node (lf 417827) (lf 56630687883271) (lf 2089191) (lf 417827)) (node (lf 1433763) (lf 44535388905489) (lf 3178821) (lf 1433763))) (node (node (lf 13221798021) (lf 34088551858214) (lf 123710025195735) (lf 15435874339)) (node (lf 46732801187861) (lf 1144019321196298414) (lf 15906676941) (lf 15772221512)) (node (lf 125905692598437) (lf 43985364631560) (lf 69827176415294) (lf 125905692598437)) (node (lf 12684992677) (lf 132506252353737) (lf 3244369) (lf 12684992677))) (node (node (lf 1140924421) (lf 8254906427) (lf 1876069) (lf 125355600674856)) (node (lf 5838659591) (lf 9445602264933595545776) (lf 140203907735727) (lf 125359358771296)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 3227907) (lf 88858040197222780681601030)) (node (lf 8781505959783715618958) (lf 14564368581) (lf 3342715) (lf 8781505959783715618958))) (node (node (lf 9887797121270329483268) (lf 12953559227) (lf 56631493189671) (lf 109963377180726)) (node (lf 1286173) (lf 11953940565911115702276) (lf 1007733) (lf 1286173)) (node (lf 128104984289445) (lf 7449731143) (lf 3211559) (lf 128104984289445)) (node (lf 106114751783081) (lf 8255168603) (lf 100066027552796) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 1794261) (lf 117658213859356)) (node (lf 9961593105863934074886) (lf 106115557073053) (lf 60480052314150) (lf 126456051843126)) (node (lf 10805813397) (lf 7822338331541218279556) (lf 1007667) (lf 10805813397)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 3244331) (lf 8560081976655523119240))) (node (node (lf 4630683653) (lf 522450545680990244) (lf 69825498701911) (lf 1597603)) (node (lf 1946329107) (lf 69823216705591) (lf 1941739) (lf 14362894422)) (node (lf 29140078370853) (lf 113812943986823) (lf 1761463) (lf 29140078370853)) (node (lf 1417261) (lf 101553310987325458780586000) (lf 3211591) (lf 1417261))) (node (node (lf 4764917767) (lf 855785096552431766) (lf 1843297) (lf 16107462768)) (node (lf 117110136283269) (lf 35738289143856) (lf 62129856897103) (lf 125358553464916)) (node (lf 6641602578041397330052) (lf 8560226109437932765320) (lf 17249067201) (lf 6641602578041397330052)) (node (lf 4228259887) (lf 5839167571) (lf 3178861) (lf 4228259887))) (node (node (lf 40134926016521) (lf 35738222026781) (lf 522476937181429796) (lf 13087703092)) (node (lf 118209782145171) (lf 1614019) (lf 62129722499121) (lf 126459138850916)) (node (lf 8486322021408760414342) (lf 5167947789) (lf 3350935) (lf 8486322021408760414342)) (node (lf 62125695688721) (lf 52232641372183) (lf 13087408144) (lf 62125695688721)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 15101239453) (lf 15771861020)) (node (lf 44533509398537) (lf 12685058205) (lf 128108608659625) (lf 13087801408)) (node (lf 106113677893777) (lf 1630279) (lf 549502932790951986) (lf 106113677893777)) (node (lf 385069) (lf 53331750412361) (lf 3178801) (lf 385069))) (node (node (lf 10000343173) (lf 103366442524836) (lf 8523620447) (lf 14228414548)) (node (lf 46732801122323) (lf 8523341879) (lf 62129722662957) (lf 16107724912)) (node (lf 55528088969221) (lf 8486430125394151096454) (lf 2105581) (lf 55528088969221)) (node (lf 7315267629) (lf 132505178595529) (lf 3162443) (lf 7315267629))) (node (node (lf 11208302727) (lf 106115288703145) (lf 6510329936) (lf 100066832859176)) (node (lf 188435) (lf 106115691421857) (lf 69826438291535) (lf 139652204838996)) (node (lf 30239724216359) (lf 181425459019852) (lf 17248952513) (lf 30239724216359)) (node (lf 7449468967) (lf 5839151123) (lf 3211631) (lf 7449468967))) (node (node (lf 110512261111943) (lf 35738221912093) (lf 129757943210180) (lf 125356405981236)) (node (lf 1476558856) (lf 55531042054213) (lf 62129655382064) (lf 131956831289446)) (node (lf 22542605918217) (lf 1941709) (lf 3244303) (lf 22542605918217)) (node (lf 62125695672337) (lf 51682885550102) (lf 123154966773776) (lf 62125695672337)))) (node (node (node (lf 1597587) (lf 3959857203) (lf 1745053) (lf 11275624488)) (node (lf 7674638256168252850316) (lf 69823350956091) (lf 132506789388489) (lf 123158187999296)) (node (lf 1335331) (lf 47833655336967) (lf 7852564565) (lf 1335331)) (node (lf 1433773) (lf 62127843434513) (lf 3178813) (lf 1433773))) (node (node (lf 13221601413) (lf 846777897163456660) (lf 6376054863) (lf 15033720928)) (node (lf 3556941829) (lf 106115691372719) (lf 132507057823917) (lf 123158724870216)) (node (lf 88255274378863047984037892) (lf 44535120437257) (lf 69826438225983) (lf 88255274378863047984037892)) (node (lf 3984766962290204639244) (lf 123709085556937) (lf 3342667) (lf 3984766962290204639244))) (node (node (lf 2751537159) (lf 4094124083) (lf 15101272225) (lf 116559507521576)) (node (lf 450583) (lf 106115288670369) (lf 140203907735783) (lf 15772336214)) (node (lf 56627600613383) (lf 1925327) (lf 3162371) (lf 56627600613383)) (node (lf 12819243183) (lf 63777379336212) (lf 3252619) (lf 12819243183))) (node (node (lf 756683911430455428) (lf 11658617006051033448476) (lf 1062977070777794724) (lf 139650057355316)) (node (lf 180232) (lf 55531042021381) (lf 9445818464107209818288) (lf 139654083887216)) (node (lf 22542538801160) (lf 6376005711) (lf 3260709) (lf 22542538801160)) (node (lf 91882494649641645491191848) (lf 123709622509769) (lf 10940022812) (lf 91882494649641645491191848)))) (node (node (node (lf 1409359877) (lf 92484965266054652776169490) (lf 53332690034775) (lf 12215148598)) (node (lf 1543675923) (lf 4362592303) (lf 1080992019110461640) (lf 131954281152576)) (node (lf 811043) (lf 12027664488512367419398) (lf 2089175) (lf 811043)) (node (lf 1925295) (lf 62128917192781) (lf 3195205) (lf 1925295))) (node (node (lf 1543577607) (lf 34088551858198) (lf 140202833862875) (lf 15436374118)) (node (lf 83418980840616371454885892) (lf 1581121) (lf 15906676909) (lf 131954818023496)) (node (lf 99517145063557) (lf 43985364615176) (lf 69826371108926) (lf 99517145063557)) (node (lf 11611185293) (lf 123709085524113) (lf 3293521) (lf 11611185293))) (node (node (lf 2751537157) (lf 12819341499) (lf 59930162274341) (lf 126455112319016)) (node (lf 5838921751) (lf 9445602264933595545760) (lf 132507191861423) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 3252619) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 14564368533) (lf 85771570872336) (lf 1450033))) (node (node (lf 9887797121271134814221) (lf 12685107381) (lf 61029808136231) (lf 116560447045686)) (node (lf 33537050976269) (lf 125908377215173) (lf 958563) (lf 33537050976269)) (node (lf 128104984289417) (lf 5302181903) (lf 3227943) (lf 128104984289417)) (node (lf 106114751783057) (lf 6376087579) (lf 105563585773596) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa237cc29b0589 0x2ec07946fb862a 0x1bfe1e383ea8dfb 0xad615a82bb0349) (w 0xfba380c5050a79 0x2ec11447038852 0x1c1e10a851b0e0b 0x1c26242850b0481)) (q (w 0x1c2e02b805f0009 0x654156814f0479 0x157c2b98587026e 0x142ab855d0ab2) (w 0x1c3e06f80f28e1b 0x252388c4c50a75 0x1c4e1ae80850112 0x14f438ac507047d))) (q (q (w 0x1c6628683ea8e2f 0x38c38dc215047d 0x1c7e1e383d68e3b 0xfc2390c0e307d9) (w 0xf8a391c441064a 0x8a2180c0c70602 0x36438147258166 0x19d425a866e8e07)) (q (w 0x19d622d84808cdf 0x11ba393c50908c9 0x148c34d4729896a 0x8aa396c6950e57) (w 0x141429c472f842a 0xf6e28983da8e63 0x4ec0a086e90349 0xa7429e47338242)))) (q (q (q (w 0x80e10181a48e6b 0x7c397c5150e5d 0x73411e47378042 0x83417241cd83a2) (w 0x8b4280822483a3 0x162c2e285b4844b 0x8c2116c195069e 0x83416e47398186)) (q (w 0x6542b3858c8e77 0x1cf61e383d88b1b 0xb2239fc50b08c9 0xa3c1184741853a) (w 0x1d160b182468e87 0x1cf23a3c45b08c9 0x14a429e473d8a26 0x1d2e25a84f08e93))) (q (q (w 0x6523a6c50d07b1 0x131429f458b8b16 0x116c26284808e9f 0x1d4e38083ea8ea3) (w 0x11ca3aac5270c3d 0x1434114475785fe 0x1d6e15182c88eb3 0x161c3aec5d70ab9)) (q (w 0xa340d2475f800a 0x1d742d9476184fe 0x89a3aec34f000a 0x140c2314763842a) (w 0xb1e13182c68ecb 0x11923b3c2150479 0x10bc2274769825a 0x15962b385648ed7))))) (q (q (q (q (w 0x159e1ea850908c1 0x1d9a3b6c0c10461 0x14241ec476f853a 0x1a6417786908ee3) (w 0x1dd61d084508ee7 0x3da3bbc0d901ed 0xbbc1ea4779819a 0x1df605a85fa8ef7)) (q (w 0x123bfc38d08a1 0xf5a3c0c55f0aba 0x1e1611587838a1a 0xcea3c3c06301ed) (w 0x334079478980d2 0x1a14177867c8f17 0x1d7e3af81948f1b 0x8f22c3c5870329))) (q (q (w 0x16cc1a7478f8a16 0x1e4613c81a48b67 0x8aa3c9c05301f1 0x2d430147958e9a) (w 0x1e6605a86108f2f 0x8aa0dec1bd0461 0x1bf23cdc51b0176 0x2ec3be46fd81ae)) (q (w 0x157c2ae870a8efb 0x157e06b82428abb 0x155e2ac85570009 0x1e6a2acc2af0abd) (w 0x1132385c119023a 0x18c2f6479d883a 0x1e8606d80f68f3f 0x90a3d1c0a501e5)))) (q (q (q (w 0x141c29c47a58536 0x1ea603080f88f4f 0x1eae1f6850d0481 0x5da3d6c0b701f1) (w 0x1e423d7c069025a 0x10e41f742818502 0x14242404791862a 0x2d42fe47b187da)) (q (w 0x1ed60dd85328f67 0x12823dbc4c50a71 0xfdc1a28349077a 0xbbc39383d88f73) (w 0x18c2f447bb8a2e 0xa1c0d245e980d2 0xbac23a427b84f6 0x1ef628b83d8850f))) (q (q (w 0x167a3dfc45b0905 0x1f062dd859f8bb6 0x1f0e0cc8149045d 0x120a3e2c5090909) (w 0xadc13d47c7898a 0x12023e4c2e305ca 0x12ac29947cb8a06 0xecc22084588f9b)) (q (w 0x1f4618a84848f9f 0x1f141f647d388b6 0x1f5615981a48f8b 0x1f5e0178031046d) (w 0x123ecc4b50a65 0x7d42f945658aca 0x6f411947db8dee 0x5341488246837b)))))) (q (q (q (q (q (w 0x1f7e26284ea8fbb 0x6923f0c45b0909 0x8c23f1c28904fa 0x38c34347e5850a) (w 0xd40df81488fcf 0x48c0b340358242 0x6fe174832e82cf 0xc1a186c2e70619)) (q (w 0xb9c184430785ce 0xc2e173830a8613 0x5a2197c3f70e45 0x129c26041698246) (w 0x52609081488983 0x52a0a3c121028d 0x46c0ae414b8242 0x58608d816082bb))) (q (q (w 0x87a0afc11b02bd 0x46409a421f823a 0x4de08c8136826b 0x1da209cc1190271) (w 0x3643c847238a32 0x1e4607187a48ed3 0x1f0a3d2c28d0f69 0x4c38947b58342)) (q (w 0x1c3608c870c8e27 0x122b1c5630009 0x1584002455b8ab6 0x15862c18194800b) (w 0x6522c1c5850329 0x165410f41958b12 0x16162d7834e843f 0xd3a2c4c5b1069d)))) (q (q (q (w 0x16dc1a745958b6a 0xf462e183d0869f 0x1582296c5dd0a59 0x17642c245618bb2) (w 0x16be2ed85c88b0b 0x160a2adc5db0ab5 0x176c2c445838bb6 0x15d62eb85748b13)) (q (w 0x16822bfc5d70afd 0x175c2d445a18bae 0x15de2e985768b53 0x652002c5d30009) (w 0x17142d141958ba6 0x16ae2e285aa8b47 0x158a2d8c5c50b7d 0x17142ca45638b8a))) (q (q (w 0x15ee2cd857a8b2b 0x622b6c59b0ad9 0xb9c00c435586aa 0x166e312801885cf) (w 0x62174c2e90031 0xd6400c435186a2 0x16d6329801886b3 0x622dbc6ab0031)) (q (w 0x1a9400c45bf8d46 0x171634780188b87 0x622e4c6b10031 0x1a9c00c45d38d5e) (w 0x176633d80188baf 0x622edc6ad0031 0x199c00c45dd8d52 0x179e2f380188c4b))))) (q (q (q (q (w 0xd7200cc6010031 0x189c1ae4017802e 0x36006835c8c03 0x1802009c01306b9) (w 0x45c2cd435d8c86 0x16d630b85b48b37 0x16fa2dbc63b0b6d 0x18bc2e145bf8c56)) (q (w 0x171631185c48b87 0x174a2e4c64b0b91 0x18cc2eb45d38c8e 0x176630f85d88baf) (w 0x17722edc63f0bb5 0x186c31245dd8c6e 0x178e2f185e68c03 0x1c4a00cc5f70031))) (q (q (w 0x142c11545e7800e 0x189e14d871c8c4b 0x18ee10c82170ebd 0x190e11282290256) (w 0x8cc0de80310291 0x6f613682ca8063 0xb12329c2150451 0x19ee13686678546)) (q (w 0x1a3e28985110d8d 0x11940d783650459 0xbbc36046a388c6 0xa6c34646a58dd6) (w 0x9b437c46a78546 0x4b428c82268d53 0x7fc10387d48d57 0xb8a356c2e505be)))) (q (q (q (w 0x1f8c0ff82e3856e 0xfd41f146af8d5a 0x1c4e01c822e8d63 0x75c0d2871d8f6a) (w 0x1f9417282df0f4a 0xf2c1e4875c8f6b 0x1fa605a83da8f87 0x11423f5c3a1067d)) (q (w 0x70426047ed873e 0x1fc602b87c28fdf 0x8bc3f7c36f0fdd 0x1d3411447f38a66) (w 0x5440ab875e8e9b 0xb2c13187f28feb 0x1ed23fbc4e303e6 0xa143f947b5850a))) (q (q (w 0x1fde27187f70d26 0xafc3fcc51f0aa9 0x8c23fdc4e3088e 0x7fc0d2471d8e3a) (w 0x14c04d41ff840e 0x1ff60688780840f 0x8fa3ffc42f0899 0x1d9429d480181ae)) (q (w 0x200e3ff86ce8ecb 0x1fdc3fd86930a8e 0x1fee06b80f28fef 0x116c26281550905) (w 0x4a42c548058d92 0xab411d82a702ea 0x1d262108748900f 0x20261ca839f069d))))))) (q (q (q (q (q (q (w 0x13bc21584ad069d 0x201c3a48809089e 0x15c06885650ac6 0x12b607c80f300be) (w 0x14e2403c3a508a1 0x139440484210a52 0x14ec295858c9017 0x20363a484e51012)) (q (w 0x1efa407c0b101f1 0x148c402481182aa 0x108c22648058d9e 0x94240ac8091027) (w 0x201436348178a4e 0x20163fb82490cfe 0x8ee07b823b02f1 0x1c5a402c51f1009))) (q (q (w 0x10bc40cc2af01ae 0x207610380f69037 0x205a40fc1f30eb5 0x1b0c3fb816b100a) (w 0x20160f982ca8fef 0x205e08d811902e9 0x3e41eb805f0fe1 0x43c2fe4821816a)) (q (w 0x3ca411c8210bca 0x209e06b8825816a 0x20a62ca85cb0965 0x2e405580db0ac9) (w 0x3ca415c0f901ee 0x1592416c0d10156 0x20ac417c05f00ae 0x2024228482b905a)))) (q (q (q (w 0x86c068823e905b 0x54c0a7858d0aca 0x5ec0bc812f0252 0x34410e823e9063) (w 0x20cc41788309067 0x2ac06a8564905f 0x20c607c80f70172 0x20d605580cf01e5)) (q (w 0x17c02b88378aca 0x205422848319062 0x20ee210844c9073 0x205241ec82b1029) (w 0x8ba418c4511062 0x205c418483f8492 0x49411a48318fee 0x210e25784ea9083))) (q (q (w 0x1662416c83b1059 0x202213bc277032a 0x184a41bc813106e 0x105c3034845882e) (w 0x15c60028570908f 0xa9c29b88430b19 0x10841a7882f055a 0x11443f6844d072a)) (q (w 0x210e20b86130c16 0x29c2b2883b1011 0x12b602b805f095a 0x3cc05385651029) (w 0x205602b805f01ae 0x3da1b6c36d0109 0x114440a884981ae 0x1ffc34648159086))))) (q (q (q (q (w 0x118c09782f89087 0x210a425c51108c2 0x20c42938817102a 0xa6c16448158a3e) (w 0x213613782ca9087 0x213e06880a701e5 0xa6411d855d0b0d 0xb2c13782c90526)) (q (w 0x9da2aec84f102e 0x554242484f836a 0xabc217853e90a3 0xd3c11d882e90a7) (w 0xe7c423883b095a 0x11443698817072a 0x108c404423b8db6 0x10742a08291105e))) (q (q (w 0x12ac275844d0986 0x8ec2a3853308a2 0x1a5211dc6d3102e 0xd3211dc23b1086) (w 0x12841c683df07c2 0x1a435a852508a2 0x8c4092817b00a6 0x1a04271816b045e)) (q (w 0xd3640a88310476 0x92434a875b0db5 0x205411d8681069a 0xc9c1a2434d9062) (w 0x1a04290834c864f 0x8ee41888150476 0x11421a6c0a70ac5 0x1fb441084ad872a)))) (q (q (q (w 0x4c00b85c4902b 0x147c350482f801a 0xb2c34a87ff1063 0x8ee11d828504c6) (w 0xcfa421c5070479 0x172242ac06905de 0x215e37a800d0026 0x1c604080710135)) (q (w 0xb6c2c682490c39 0x14fc2958291105a 0x77c22784e50a72 0x7ac0f18081885e) (w 0x216e154853c90b3 0x20b42c6852b085e 0x78c0f988590c42 0x147c346485983d6))) (q (q (w 0x1f6c10380f890bb 0x8c401a8547014a 0x2174124822f05ca 0x138c0b58451071a) (w 0xaa01ac85903be 0x4bc02f80b905ee 0x81e06a80f68057 0xac41b87db80ae)) (q (w 0x2024410856d00fe 0x204c2288395073e 0xd4015c6990c42 0x1a3c0f581f303ea) (w 0x1fe30e8822806b 0x1dac1ca839f0a4e 0x118c375456d83ea 0x2941eb85090a42)))))) (q (q (q (q (q (w 0x9241178231024a 0xe541cf84e700fe 0x1fe0fa856d08a2 0x1dac2b6c2a91019) (w 0x78c404c82d0b1a 0x20360f9862103d6 0x7d401a807f0055 0xae34781eb03e6)) (q (w 0x46408f84630c71 0x1144273883d006b 0x2086415883880ff 0x1fdc11d807f0055) (w 0x20436d402b8d1e 0x1a0412486ad0a8e 0x78c41086330dae 0x7cc34a863103d6))) (q (q (w 0x181a03fc1f50bda 0x17b403f810f102a 0x7d401586310d2a 0x1a3c3fb823b03e6) (w 0xd9c1ca87f08057 0x3e41eb83db003a 0x17fc05a810508a2 0x98c142828f0c42)) (q (w 0x7cc3fb868f0056 0x36c3fe401d8476 0x1fe03480f68057 0x202c01a856d0b19) (w 0x149c346408189ce 0x1bc22b6c51f03eb 0x147c29186eb1022 0x20c2347c45109ca)))) (q (q (q (w 0x14e2356c1f3101a 0x139404084fd085e 0x2060f581e30ed6 0x206040868f0ada) (w 0x212c22d851d0da9 0xe7c21185b30b42 0x114422683a1072a 0x1b6c2a385330956)) (q (w 0x18c436986951012 0x7ac0f181f30102 0x7600e83d30476 0x7414286ad0d29) (w 0x113a00ec23b03e6 0xa7c1644081885a 0x13240a884828477 0x71c0e4853a872b))) (q (q (w 0x71c0e4853e885b 0x13f62a3853289cb 0x5dc08d80450aad 0x2e4055845f01ee) (w 0xea41eb83d500c6 0x172c2c285b10792 0xd8c1bb84b10b8e 0x6bc22fc451089a)) (q (w 0x13da2b6c3310a22 0x16122d0c53b0986 0x16e61d485b91026 0x204c347c0d50eb9) (w 0x18c07c80f70156 0xddc17b82f50b72 0x1fc605280f88d5b 0x1ab23fbc5890b75))))) (q (q (q (q (w 0x15b42b380350662 0x742888451089a 0x1ff63fb83a88adb 0x16422dcc1f10b71) (w 0xd8c0fd84b10b5e 0x171c2584809835e 0x6bc1b185c78b0a 0x159c17786ac9017)) (q (w 0x11342288511006a 0x20ec35283d48d5b 0x12ac40584fd0792 0x1ab4228844d06ee) (w 0x1dea352c511050a 0x6bc405845f0792 0x117e228844d06ee 0xbd435285b90ee5))) (q (q (w 0xbbc228844d06ee 0x15b4288845f0ace 0x210c216445f803a 0x163a2b6c1c7038a) (w 0x119a0fdc1fb0ac2 0x6bc25845b9804e 0xddc21187fc8d4b 0x29411a46ad8662)) (q (w 0x119c092817301f2 0x1444356836106c6 0x5c1734773850a 0xfc42038329064a) (w 0xfd4180841507c6 0x203633f86890c3e 0x9c17c85650b49 0x20861248230902b)))) (q (q (q (w 0x33441080d71019 0x18c07c80f7014a 0x113420e82850ee6 0x148c343477388a2) (w 0x118422d8527101b 0x1444356836106c6 0x3dc0b882408d5b 0x119c01380f89047)) (q (w 0x36c2ad812f00be 0x212c285882301a2 0x167c2d786a5006a 0x167e28883a90b76) (w 0x142c2d7c0d71045 0x167c1b0836308c2 0xcc41bb85110d5a 0x16ec0f888308b77))) (q (q (w 0x117c00e8773085e 0x1ff22ddc44d08a2 0x202c233806906c2 0x294211812501f2) (w 0x21741248821045e 0x1ab614283770a22 0x167c3b9c0691091 0x147c360459f86ee)) (q (w 0x1ab42cf83991017 0x167c1d1880a8b3f 0x167e2268451085e 0x1ab60d784230b8d) (w 0x49423382f30eb9 0x3541628263046a 0xd441884230216 0x3dc052809f0d5a)))))))) (q (q (q (q (q (q (q (w 0x202c034839901f2 0x10bc1bb8511003a 0x117c00e85bb0b3e 0x1a3a22fc451089a) (w 0x714121459f8846 0x1f041d445bb838e 0x2fe2b880be8d1f 0x1efa2b8c0470909)) (q (w 0x3e2356c1c9038a 0x118a3e0c05f0172 0x20de288882d88b6 0xf5c1ed82f50f85) (w 0xe061c084809073 0xa14410483d86f6 0x15c602285709087 0x5cc285880908c5))) (q (q (w 0x5ce07b88230b76 0x13e2425c36105f1 0x116c230485989ae 0x2186034817690bf) (w 0x14ca2dcc12f0b71 0xa141174863850a 0x18c0b948658492 0xa5c295853c82e7)) (q (w 0x21a622d857090cf 0x2fa435c0690679 0xf4173486d813e 0x21c603480f890df) (w 0x522439c3a3067d 0x15c3d048758976 0xc061fa830090ef 0x3e40aa802502ed)))) (q (q (q (w 0x158c291805f0dce 0x21e643b863901a2 0x3dc10e805f0ac5 0x18e42c588791046) (w 0x86c2d7487990ee 0x784293868510f2 0x2d430545af83d2 0x148421786ea90f3)) (q (w 0x40a43dc685089a 0x90c0d681ab0212 0x18c0b880bf03f6 0x3cc10d821d00be) (w 0x35c2dd882301ee 0x18e41108877089a 0x117c00e85af10f6 0x4262938684817f))) (q (q (w 0xd3c286836107a9 0x20ac06b88131046 0x113422883770212 0x117c05f85130c72) (w 0x4bc02f817a817f 0x3e4022886c8213 0x5c640b817901ee 0x21020d6c0a50ff5)) (q (w 0x7ee07c817b014a 0xfc222fc12110dd 0x40a2d7c0cd083a 0xd3c2b583ff00fa) (w 0xe3c1d187810aca 0x11404f81290732 0x5ec0bc8451089a 0x1a407b80f90212))))) (q (q (q (q (w 0x40e34e882e80fb 0x15ae3c084230b65 0xea405587810b79 0x208e02b80631072) (w 0x20be1b083630acd 0x17fa411c5111045 0x98c165886f851e 0x208e3e0882303f6)) (q (w 0x18c3c085bd0751 0x3e41e5805710f7 0x20bc41180b507ae 0x1f04228844d06ee) (w 0x208e288801d102e 0x5e41ea80450f85 0xcfc417838f01ee 0x46407c80b90a22))) (q (q (w 0x21f603482ef02f6 0x1a3e42583610d1d 0x5d423381cb109d 0x582425c255102e) (w 0x161c22d857f0aba 0x205c0ba84650396 0x119c42581b50592 0x2943478235024a)) (q (w 0x42c0fd80f300c6 0xb2c164829504c6 0xddc08485110442 0x7421788310fb6) (w 0x15762268451017e 0x7ec0b8826300f9 0x205c110855d00d2 0x1ff203ec0bf0212)))) (q (q (q (w 0x14ac29d417180c6 0x157606b824083f7 0x5bc2ae88651019 0x119c285845b024a) (w 0x1a3c0b8836308c2 0x21720b8c51100c6 0x5ec06b812510ca 0x10bc211817101ee)) (q (w 0x114422683770212 0x11404f856a82e3 0xe6407b80f902f2 0xddc03e817100d2) (w 0x205c0848451089a 0x5d203ec0bf003a 0x1fc442141719082 0x15ae43e882288cf))) (q (q (w 0x1a3e14684bb0a65 0x15ae03e80bf0ad5 0x119c3ed883510f5 0x2122233c7c110ba) (w 0x20ac2e083a900c6 0x1fc421784668fe3 0x1144226882f06ee 0x2fc00e887d102e)) (q (w 0x1f62b5807d0a22 0x1d7205fc01705d1 0x1f0440987db106a 0x147c3ff86ea85d3) (w 0xe64174407d80fa 0xb22174c855071e 0x174426a81e103a6 0x1f841be831f0b52)))))) (q (q (q (q (q (w 0x1a0443b81551022 0x14d428e85210daa 0x7840f4858a88cf 0x16a615082c88ad7) (w 0x3e404f80b10b3d 0x1ad4034839901ee 0x119c19883770c62 0x114400e84170c0e)) (q (w 0x1f43698695089a 0x1b0c17484668b3f 0x1a54318801d0b3e 0x1b6a174c07d0da6) (w 0x1f417484678ffe 0x130c40886d485d3 0x175a2cfc5410a3a 0x1b5c00b800d0026))) (q (q (w 0x35c0b980f68fe3 0x1a042cf841d0896 0x14440ef82dd0492 0x152c34782b5057e) (w 0xa1436b86330db2 0x3cc052817082e7 0x1b54340815501ae 0xa140b9851d0a42)) (q (w 0xadc16e41718da6 0x5c423341738492 0x7603e801d05d2 0x1cd203ec3c907a9) (w 0xcea0b8c23f0a0e 0x5540bb42e985e6 0x20441be84848897 0xc7a2cfc15508b6)))) (q (q (q (w 0xda418447358b5a 0x1ff600480c307c6 0x1e02411c3770899 0x1f6e3ed88350f82) (w 0x20ae21584210b29 0x20c621584210b65 0x212e37a801710ad 0x692085c10b01ed)) (q (w 0x8ba104c2090402 0x1a3c15a484f8242 0x41e08380ca8d1f 0x2fa42bc8310a71) (w 0x174a05fc3250652 0x21ee37980170026 0xd0a0b8c29d02e1 0xd0a019c34b0066))) (q (q (w 0x1c4c118487d861a 0x21fe0aa81748e27 0x8ba440c3730fe1 0x220e299871310ea) (w 0xb22439c06510e5 0x221614d85bb8b76 0x35c08d811d0481 0x222635682c8910f)) (q (w 0x8fa445c3130701 0x202446c0d70536 0x1641914081871e 0x113a191c33f0672) (w 0x12418f483d907a 0x208e4118450911f 0x8f2448c053030d 0x902449c29902b2))))) (q (q (q (q (w 0x158c015889582b6 0x120244bc58b0b0e 0x20f41bcc37906ea 0x222614f8888907b) (w 0xf6a44cc1b30269 0x120a44dc2f70172 0x10a4226489d8986 0x2640168084913f)) (q (w 0xa74162402d812e 0x228e06682469143 0xcea452c3ad08b1 0x12ac23048a785de) (w 0xe8422748a988b6 0x220e44187f29157 0x22b62ab859d05f5 0x1dea457c42f1155))) (q (q (w 0x30c2da477b8a2e 0xbbc3f448b1818e 0x22d62ba85b29167 0x1aba45bc3bd09f5) (w 0xfec1eb46af8226 0xb740b987d49173 0x74612781d082e7 0x15023eac0b301e5)) (q (w 0x9b411448bb89ba 0x5041278236917b 0x230617f83e2917f 0x12e443ec03310f9) (w 0x230e45b83bd07ee 0x8fa462c2890a65 0x2312463c0d70522 0x85444648c5897e)))) (q (q (q (w 0xed61da84589193 0xf8a22cc2151001 0xabc22c48cb86d2 0xcb619683f0919b) (w 0x3da467c4b508e1 0x33441248d180ca 0x235613186f891a7 0xb0a46bc06301f1)) (q (w 0xe142a048d9853a 0xa7411f43838706 0x7cc2764385842a 0x85428a872491b7) (w 0x237609284768e4b 0x135246fc38309ed 0x50411948e1839e 0xa3c11a48e38496))) (q (q (w 0xcc1b5830c91cb 0x1c6412040338686 0x3400b85c291cf 0x8ba474c6cb0026) (w 0x7f410148eb8282 0x23b61e383ec8407 0xf8601d83e10619 0x23be15382ad0459)) (q (w 0x120424281cf02b9 0xeb41db801291e3 0x37c38c823e91e7 0x184420b86cc91eb) (w 0x21ea47bc0b30176 0x8a243dc6f3001a 0x3641f5463b8c76 0xa8c3a948f9878e))))))) (q (q (q (q (q (q (w 0x1a43bb48fb8872 0x47c08d87d091fb 0x23fe3e3863c8fa3 0x125c24689018c8a) (w 0x2182246c11f0236 0x1912430c1190236 0x126448047c78f8e 0x18a44308615091e)) (q (w 0x123608f811b091a 0x23fa480c3e50039 0x192247fc629092a 0xc4c29085c71076) (w 0xd4232848506ca 0x18e4314863d0a22 0x138c24c849d0926 0x64408f81190236))) (q (q (w 0x23fc45786449207 0x1924322811f0236 0x192247fc9030a42 0x98c33349038a42) (w 0x16c441e83a8920b 0x12c424885cb0c7a 0x47c0f9844f0c8a 0x218431488170322)) (q (w 0x46408d817700c6 0x138c404844e8323 0x139c22441938326 0xd940c881930c8a) (w 0x1194231842700c6 0x7440b81770a22 0x1484324848d0c72 0x46408d88ff0c2a)))) (q (q (q (w 0x5f40b94191823e 0x92432081170276 0x64431a8551050a 0x18c0bb417390ca) (w 0x1abc2f081190236 0x5f632081170aa2 0x18d412481730c2a 0x227427b41738322)) (q (w 0x118c24884ab0c7a 0x218431c86290a22 0x47c08c811b091a 0x19141de854d1206) (w 0x21840ef81f30c52 0x18840c88635102e 0x149c318417382e6 0x18a431e87d30323))) (q (q (w 0x126424e84930c72 0x123448141938236 0xcc4292849e8753 0x5cc30a83a90326) (w 0x120c26286488753 0x18a424a863d0a42 0x46c0c986450752 0x5ce0b98615023e)) (q (w 0xbe09f802f0311 0x23ec310820d0f8d 0xbc2cd804d0316 0x46c06680a3048a) (w 0x19241258173023e 0x18c4292863d0a42 0x109c227402f8a4e 0x13d41c683bd0c6a))))) (q (q (q (q (w 0x130c2628645041a 0x1f4424184ab0c52 0x144408f811b006a 0x5cc0a0818b8c72) (w 0x149c31885210c92 0x1d120c9c5250c7a 0x64c1178281056e 0xbc1258641022e)) (q (w 0x45e06c88fa805f 0x1924318802f0c42 0x240a017c5210a4e 0x19220c9c191022e) (w 0x1484318863d0316 0x64c31085270a4a 0xbe0b9802f11c6 0x12ac25a88370c71))) (q (q (w 0x64e25a86388317 0x17841e0818b09e9 0x7cc0f884c30c8a 0x46c40b848303be) (w 0x1c7a08fc11f0232 0x1cc41f5418b8a26 0xa06213844c848b 0x135c32483a98c6a)) (q (w 0x18c2f083c109ea 0x77c08c811b02ee 0x18f440b81f30c8a 0x21843148621023e) (w 0x15340b9802f0c2a 0x7cc32283c109f6 0x205c0ef81730c42 0x18c2f088610c52)))) (q (q (q (w 0x185408c811b02ee 0x5f41d4411b805e 0x47e12485210c92 0x46e01786150236) (w 0x47e017811f0c29 0x64a01ac4b50069 0x7cc32280350a22 0x46c255811f0c42)) (q (w 0x6440178615102e 0x10442608532805f 0xbc443861c806b 0x46e1578716805f) (w 0xc1a08fc3f51181 0x9e4475417386d6 0x1c2c30c417d849e 0xe342274191805e))) (q (q (w 0x17d213cc41d0327 0x47411580b3082e 0x14540c8862d0232 0x1302017c02f0c32) (w 0xf418341198376 0x12e41dd84fa823b 0x6ee1b483e08323 0x1d321b5c5471189)) (q (w 0x145c2b343a98a36 0x123628b882e87c3 0x1aba24ac54b0d1d 0x153446144b18aa2) (w 0x139e28a86528973 0x21922b3c12d0e5d 0x3c083459b8276 0x116c3914107800e)))))) (q (q (q (q (q (w 0xbc058834c8b63 0x172e28a8228869b 0x95404f85710ebd 0x5d41158227038e) (w 0x55410a87670482 0x6ac11345e1805e 0x55410a85e102ea 0x178400f822a8bc3)) (q (w 0x13522fac177042a 0xbc2e88587095e 0x1866099822a8c2b 0x18760ab805702ed) (w 0x902310c02f1159 0x104c2ff462982aa 0x18c61b4811c8c5b 0xc541e780d307d9))) (q (q (w 0x95412b823c8c6b 0x71c3c784828c73 0x11ac184463d8392 0x1202235c8cb007a) (w 0x191622d8641862a 0xf5a324c0df01e9 0x1892329c50909fe 0xc6c3ae44ff89fe)) (q (w 0xbc37f83e901a6 0x38410e82408c4b 0x1abe0d481388d1f 0x1b6a385c0df11cd) (w 0x113438bc42f0852 0x10e415787528e3f 0x5c2f1473181c6 0x1d362f88013001a)))) (q (q (q (w 0x1d4e0e281cf09d9 0xfc21e8c3fb07a1 0x8b2028c04d00a2 0x11942318365095e) (w 0x10e4122422d805e 0x10cc1f543fb81b2 0x1c5429d475d81b2 0x1e3e2d683208ebf)) (q (w 0x3cc02180b90aca 0x1c84017883501ee 0x1c123e3c0d9078e 0xbc3214705842e) (w 0x1f4601787f48c87 0x155a351c02f0d45 0xbc0024557805e 0x156e017855a800b))) (q (q (w 0x15923e1c02f0f85 0xbc3c04565805e 0x158e01785628f03 0x16322c5c02f0b15) (w 0xbc2c3458d805e 0x158601785608b0f 0x6522c1c02f0b05 0xbc41c4195805e)) (q (w 0x15ae017856a8feb 0x1f6a13bc02f04ed 0xbc43647db805e 0x205601788149013) (w 0x225a015c02f0055 0xbc4774817805e 0xbe017863a905f 0x18ee2b1858102bd))))) (q (q (q (q (w 0x174241cc5630b15 0x1962430c4d30f02 0x15a2436c6d3025a 0x15e2035c06b0aae) (w 0x5722b4c1370ac6 0x13b22bfc5870afe 0x4c2ee48878742 0x225e3708017001a)) (q (w 0x15aa44ec565069d 0x22b616282cb0526 0x120a460c10f05c1 0x554461c2410a16) (w 0x232e096822a918b 0x238e05d80b30c09 0x6fe29181bf07e1 0x1e02473c0d901e5))) (q (q (w 0x92c11748ef81aa 0x109420f85b291f7 0x240e176889c91ff 0x129c25483bd09e1) (w 0x24262538532920f 0xd4c237811d08e1 0xb44484411d894e 0x19c0bd42cd859a)) (q (w 0x242e0aa87d285a3 0x5e2486c1550479 0x854486490f82aa 0x244603280f8921b) (w 0x1a222afc1550abd 0x10bc44b49138ff6 0xb4616886bc922b 0xd5c108874d03be)))) (q (q (q (w 0x11c4092835306b6 0x114444b4917894e 0x24661ad835306ae 0xe3448b8907920e) (w 0x198425384a909e2 0xcfc0928286922f 0x19ca143c4a702f6 0x246e253851510c6)) (q (w 0x5543448779048d 0x1af40338179029a 0xb340ef8917092e 0xd5c108874d0cc2) (w 0x1a223bcc35306b6 0x153c3bc487f90fe 0x4741c689068ef3 0x241e25384a909e2))) (q (q (w 0x20841ec80bb0ce5 0x5540ab86890f86 0xa1c1c9839d02f2 0xc1c033801b0076) (w 0xbac48384970d7a 0xd6c1ab874d0cc2 0xa1e365891b06a6 0x11d424b812505a1)) (q (w 0x129c14382d188de 0xd6c1ab874d0cc2 0x77c168428786a6 0xd5c108874d094e) (w 0x1fc2168c35306b6 0xc541c9c6890a4e 0xd4c0bc833b02aa 0x1af4033835b06ae))))))))) (q (q (q (q (q (q (q (q (w 0xa1c16882eb05fe 0x77c3bc82d905a6 0xd5c108874d0cc2 0x3d2033c35306b6) (w 0x131c39a42878176 0xf2c24184850aca 0x1cf402b83d90a12 0x8dc33942d18a26)) (q (w 0x1b2c16880a50176 0x11e4252833105fe 0x11d417586f30cc2 0x5e4092802108e2) (w 0xb4633084a702ea 0x1b5c1cec4c507f5 0x1a2429085270dea 0xb44379866102aa))) (q (q (w 0xb54374806703be 0xa2c20d42d185b2 0xd6c1a984471212 0xfee293868885ab) (w 0x2f40c584e70725 0xa2c142860f0ce6 0x98c1ad835706a6 0xb54370811305be)) (q (w 0xb4c48440bd8d96 0x66c10982cd017a 0xb443748067033e 0x11d417f84a4817b) (w 0x21fa109c4a708e2 0x1e0442b42d58a42 0x55c0568507073e 0x5d4112822709da)))) (q (q (q (w 0x51c206801b112e 0xa14131860f0ce6 0xd4c0cd89090516 0x246c330835b06ae) (w 0xb5437a84c5024a 0x77c05e8213024a 0x1ba403386f308f2 0x1c2a00dc2d10cc2)) (q (w 0x1b5c344806782aa 0x150428f8521083a 0x151c25482cd0cc2 0x4242f083fa815b) (w 0x77c00e8673025a 0x1fc4330845b08ba 0x14441a9835706b6 0xc3c3a840bd8036))) (q (q (w 0xefc37984a10696 0x1a42f886bd0422 0x198423c805300c6 0x2b437a801b08ba) (w 0x149c48786888427 0x1af41fb821285a3 0x1b84168866100d2 0x1fc433081df017a)) (q (w 0x2f61a9835706b6 0xa1443287130291 0x84e00d845d0336 0x37c40885370485) (w 0x84c344815500ce 0x2f405686f50cc2 0xf3c40a42138036 0x1c641f583150456))))) (q (q (q (q (w 0x33421c86ff07de 0x5d40a68157048e 0x77c2d8883706ca 0x2f405686f5059a) (w 0x198400d812d0a32 0x4b443f82130ce6 0x6c0ef82130ce6 0xb64484401b8cc2)) (q (w 0x183a00dc01b05a6 0x854056c5cb0166 0x14cc34482630516 0x2f625385470a42) (w 0x84e14285471211 0x8a205ec0bd0ce6 0x19cc30780b30f4e 0x14cc13182850516))) (q (q (w 0x225a123c4a71236 0x1d341238551100e 0xd4c1ad83570416 0x6c10686f3098a) (w 0x13b2123c0bd0dea 0x77c2a88897074a 0xd6c1ab820b0e9a 0x83437984c506a6)) (q (w 0xb3605e86f50036 0x12042d980490f01 0x1e41ff83970906 0x13b4285821900f6) (w 0x2cc11481050202 0xa1414586730c1e 0x246c253853304c6 0x1d340ef8247059a)))) (q (q (q (w 0xd4c1ad83570416 0x6c10686f3098a 0x1a2200dc0bd0dea 0x1bd429186d70e62) (w 0x1e600d86ed0a3a 0x1e203dc40d0d95 0x6e00d86ed0a4a 0x148c36b84270e15)) (q (w 0x1e62548489029a 0x1e3a05ec5250d11 0xbbc03d41018aca 0x91e29186ec820b) (w 0x1eaa166c4170c1d 0xa1448442d181be 0x38607083ea85a7 0x5c621380e302e1))) (q (q (w 0x1a7416ac1df0eb5 0xddc44e42d98036 0x1ba4399847086b7 0x67e25381a3033e) (w 0x68e290829b0d11 0x6c34e82d90dea 0x6c34e81df0592 0xb6613682cc8037)) (q (w 0xf6a1c9c0bb0751 0xa8c37a43978446 0x1f841f3824287ff 0x6c40da846287cf) (w 0x85c10c87d088f3 0xc7407287c48943 0x131e0d882ca81cb 0xf9e0aa83e700cd)))))) (q (q (q (q (q (w 0x228a2f0c06902f5 0xe8c228470b8522 0x1c4e209860e8747 0x2b238cc12d1059) (w 0x1a22056c2630516 0x242405682150a42 0x1cce2a582d30ce6 0x198239ac2910abd)) (q (w 0x124c35e80bd0ee6 0x1bcc25484f30922 0x205a05ec01b094e 0x1d3605b873d8152) (w 0x1bd41c6876b0dc1 0x129c25484f70e66 0x1cce379869d0036 0x1ba23b5c0651091))) (q (q (w 0x1af42798499020a 0x129c25484f7077a 0xe40a347798036 0x66c1f9847507c6) (w 0x2ec07c4147894e 0x1de425181470d96 0xcfc18a82eb0dae 0x1941698673067a)) (q (w 0xef41e186bd0be2 0xe3405e86ed0e66 0x129c25484f309ee 0x2f6379869d0036) (w 0x11820a3c0d101e5 0x22720cdc4651132 0x1f0c1eb47338152 0x1eb23bcc2ed05e2)))) (q (q (q (w 0x153c05e478f80be 0xea205ec6f30d3a 0x5ea1d4c0bb05de 0xeaa3d3c12903d2) (w 0xbdc23247c58fee 0xc743f047f7825e 0xe64228484982ae 0x150c3ff86f490af)) (q (w 0x21fe379854d0dc2 0xa8411180ff04ed 0x5ec04982550362 0x7c416582c901f2) (w 0x68c16389088127 0x17a40f880930dea 0x19841de83c30be2 0x21fc27b80bd071a))) (q (q (w 0x1bcc00d84a70952 0x21fc27b838d1232 0x1bcc00d84a70952 0x12743bf84f48127) (w 0x6c25384a90d7a 0xbcc012846481ff 0x3e4434809f0f02 0x27e22d851101ee)) (q (w 0x1f0c17780ab07b1 0xac1fd42c78a22 0x3cc05382cc8cc3 0x1e0416386cb0cc2) (w 0x20c404f806100b2 0x215c22684270dae 0xfea04fc45b107a 0x109c16286d7053a))))) (q (q (q (q (w 0xe34339844f05b2 0x126427a819f023a 0x6c25384a90dd2 0x1642ad8590823b) (w 0x6ac19e81f900c2 0xb14419830f0ada 0xa7403c808d0592 0x13d4344838d078a)) (q (w 0x27c37684930a4a 0x12a407f8331023a 0x6c253835706a6 0x1b842a186f502d6) (w 0xcfa03cc6f30a9a 0xf0c2f88065020a 0x1af43748919071a 0x13dc24e8499071a))) (q (q (w 0x2f4049807909e6 0x6c25384a90de6 0x1e614b81fa8037 0x16ca046c7db0b0d) (w 0x17c2b140938fb6 0x1a419f409f81f2 0x161c0a98780817b 0x34c06e856481ff)) (q (w 0x103447c86ca820b 0x149c1578688823b 0xf5a0cfc51f0dea 0x68c1ff42c78e02) (w 0x14fc26282468347 0x147c37a81a30036 0x2ec0cf82c68347 0x246c20686730d96)))) (q (q (q (w 0x68c34e855105a6 0x47436b851f0dea 0x7b4161411d8dc2 0x13b40d784e8833f) (w 0x476226811c8347 0x1c4a123c215118d 0x10e437a42c7816a 0x1c3a166c11d0a42)) (q (w 0xb3434486e1058e 0x1b5a166c6e100f6 0x244c16682d38a4e 0x1b8403d86e1058e) (w 0x47421482d280f7 0x2e40218780858f 0x1c3c39080f70156 0x4741e388ff01be))) (q (q (w 0x129c3fc8532859b 0x98c15f844709c6 0x1a24169c29b058a 0x1a2416686d70036) (w 0xb3600d87ed058e 0x8fa16cc42f0de9 0x10ac418882f0056 0x84c16c4353823a)) (q (w 0x19ca16cc11d0427 0xb1c34482d90dfa 0xb1e03d82cd0d3a 0x37c02180410f55) (w 0x1ec214811c859b 0xb4e169801a85b3 0x1a2416982130d39 0x47416c86d70a4e))))))) (q (q (q (q (q (q (w 0x10a436b421380f6 0x841a942d9823a 0x3e4397839f04e2 0x2cc210845109ce) (w 0x105c27e860f0dea 0xb4c10a869d015a 0x19cc16c85270d12 0x1ec16386cb0426)) (q (w 0x6e08e801b094e 0x162a03dc0a511cd 0x1c42056c2a1052e 0x1e4208ec4c50f96) (w 0x140c241421382aa 0xb1e26287b70543 0x120a072c15b01c9 0x1c8a169c1cb03a6))) (q (q (w 0xb6609682ef09fe 0x13ba1a9c38d0689 0x116c2fa4357836a 0xbbc39343c5825a) (w 0x10c024817887f7 0x162a210c32107ff 0x158c0e582550362 0xb24165817902f6)) (q (w 0x4e2213c0ed01ba 0xfb2253c175098e 0x12a60828565063a 0xc740bc803f11d9) (w 0x95c161415782ae 0xf5210fc21f04b6 0xff42d9825785ea 0x109c37f83ed06f6)))) (q (q (q (w 0x2ac05c83c70a26 0x158c3c0821f0a1e 0x2ac05c83c70a26 0x13520abc45b02ae) (w 0x5b43df87e106fa 0x17342ea86a5106e 0x10c4433425b8d5a 0x1efc267858b069e)) (q (w 0x96c352883702da 0x7a425485630b9a 0xe0212dc84903c2 0x1e042d986250636) (w 0x7cc12d42c3878e 0xf1c289825702ae 0x2ac05c822102af 0xffc1f6425b91ce))) (q (q (w 0xc8218dc1050aca 0x1082190c3ed06f6 0xf1c37f83ed06f6 0xf1c18d85ad084e) (w 0x1dec1c0c0ab0172 0x36419043fd878e 0xf1c2b285ad11f2 0x1dda190c0ab0172)) (q (w 0xc8619083ff80ae 0xc442b285c10755 0xbbc2468789062e 0x2ac05c832110aa) (w 0xc861fe81f109c6 0x21021d5c3c70ef5 0x1243088177051e 0xe0408081f300ae))))) (q (q (q (q (w 0x3641f6837b0756 0x2ac05c80a5078e 0x96c19080b511f2 0x2e40ab425b91ce) (w 0x123422841578156 0x3743c0844d11fe 0xe0603481008643 0xfb407b842500ae)) (q (w 0x55c1e383210dfe 0x2ac05c822104b6 0x1d741a7415791ce 0xff6209865a84b7) (w 0x109e47380b50bf2 0x95c1a7415782ae 0x10c212841f0aca 0xc8407b86ff07da))) (q (q (w 0x239c05c80ab02ae 0xf5a0abc3c70a26 0x4a441b43218a26 0xa6414e86150b0e) (w 0xf9c40887810526 0xeac08043e79092 0xeae05580b906f6 0x2e405583e710ee)) (q (w 0xf1c390837b0316 0xff21f3c0df0dfe 0xc7412b878111fe 0x1bfc1e387210a26) (w 0x17e405580b901be 0x55c1f3870f016a 0xdec3bd810087cf 0x37c37f83c70e42)))) (q (q (q (w 0x55c38780ab0172 0xc5c3e343fd87ce 0xdec1f383fd098f 0x55c06f87210dfe) (w 0xa144374157878e 0x5ec0e2816087cf 0x34c079416182ee 0x23e445c82c301a7)) (q (w 0x116c12b87f71092 0xb0a1fec513078e 0x95c1fe80ab0eba 0x144c22d88490fee) (w 0x15c07a42c3878e 0xfb4024817687fb 0x582274c0dd00ae 0x156c1f6857d01da))) (q (q (w 0x2e41e384e90756 0xf9c11a44ff8156 0x13fc09280b5014a 0x23e416181570316) (w 0x12a412b825a8587 0xf1c390837b0a26 0x2ac05c80df0dfe 0x131c1d542578316)) (q (w 0x1c841bd818b04ae 0x37c37f83c704af 0x294421425b8586 0x55c328864f0316) (w 0x10a432d415784b6 0x1c3c05a85f90826 0x96c0ab80df0dfe 0x159435784e882af)))))) (q (q (q (q (q (w 0x43212dc57b0636 0x21c14a82c504b2 0x1082043c1e10ad6 0x15dc18e84e90d5e) (w 0x16b42cb85990aae 0x18b434b410d84b6 0x11f4296850e84b3 0xb24253821f04aa)) (q (w 0x18c3ae80870596 0x15e412d87db0ade 0xfb402b81010ac6 0x144c05580b9078e) (w 0x84c3bb80690442 0x1ddc03480570202 0x55c214843904b2 0x62c05580b9016a))) (q (q (w 0xf1c06c83ed06f6 0x104c341408791f2 0x2084161c5fd043f 0x21040db431b850a) (w 0x13540f5828504e6 0xa94285858b0906 0x157c2b182410556 0xc6c3e3831d02aa)) (q (w 0xbec086836506ce 0x96c2ea85a507da 0xf1c1ea82bf0442 0xbb41a7410d8a26) (w 0x10e43ae83d5021a 0xfb41bd80b5014a 0x2e4055851304b6 0x21c21483c70442)))) (q (q (q (w 0x55c47c818b01b2 0x36437f8429084e 0x4361368224810f 0x55e13a81950b31) (w 0x2ec3be84130cd9 0x21e4738087032b 0x21e043842911f1 0x6de13581310449)) (q (w 0x13ea12dc47b0a1d 0x2272139c4b5092e 0xb9217dc2f10622 0x1d3a188c2850aa2) (w 0x5ea163c2c70fba 0x17f218dc01f004a 0x15f40b0431d8826 0xd9e295885a82c3))) (q (q (w 0x1c321d5c1af02f5 0xf9e0968215024e 0x108629582550a79 0x78e0f581e30b0d) (w 0x7ae14a829f0b0d 0x143a14ac1e91099 0xbea12ec23d04ba 0x11ba14fc2ed062e)) (q (w 0x1a5a17dc4b5092e 0x1a1218bc54d0a9e 0x154437244278a42 0x151c2a2869688f7) (w 0x11f423d86a088fb 0x49c138822488f7 0x1a5c432866c88fb 0x122c23744a78d06))))) (q (q (q (q (w 0xad600d82b4898f 0x179a0d2c01b0349 0x6c13d44e98036 0x13fe00d87c884f7) (w 0x1d82287c01b0fc5 0x6c006452d8036 0x14f600d87b4801b 0x4a0ffc01b03fd)) (q (w 0x6c00b40138036 0x82600d8208802f 0x2fa24ac01b0929 0x6c25840bf8036) (w 0x80e00d82028963 0x97200dc01b11e5 0x34300425d8436 0x15be14c858a8a8b))) (q (q (w 0x15de00680170bb1 0xede1db83ad1095 0x3400b80130bb5 0x5c00985448af7) (w 0x166624a873a8a8b 0x170600680170b69 0xa1442785470b31 0x80c0be80348b33)) (q (w 0xa1418881d10f4a 0xb7c1598202806b 0x80c17141d185ca 0xb8e0e8827d0a1e) (w 0x3dc2b2804307d9 0xc461e380ab020a 0xd3a2eac24b010d 0x9c228831106c2)))) (q (q (q (w 0x62c28983c707aa 0x994135858a8317 0x109420f818a8623 0x2d412b82c28317) (w 0x62c28983c707ae 0x18240a088e484af 0x504239441f8dba 0x104c301860b0936)) (q (w 0xf5c052829f083e 0x144c1e383d505d6 0x62c16187210866 0xf1c1eb80ab016a) (w 0x21e04382570a26 0x2d43a185210c25 0x21c2ea83d7014a 0x8ca043c513078e))) (q (q (w 0x62c0ca42578242 0xf1c289808707ae 0x62e06c87d4810f 0xd4a0cac14111f5) (w 0xa7e07c844f00a6 0x3400b80130031 0x21e04388f88587 0x15da1a9c0130b81)) (q (w 0xacc0d243c78026 0xa640f282c88567 0x57e0e5815e883f 0xd2043c439010d) (w 0x21c47c40358aa2 0x10960298182810f 0xd2159c2b70565 0xbc44814035909e)))))))) (q (q (q (q (q (q (q (w 0x2ac05c8564856f 0x10ce0d482ca85e3 0x4da2bbc4cd0a75 0x9ea2e0c2290362) (w 0x7460e884ff03fa 0x11c20fec0b50c25 0xb6a13dc4b50932 0xec0b942db821e)) (q (w 0x14ea01dc47308e2 0x56424141738a0e 0x18ea27fc4c908e7 0x4440e845d58082) (w 0x1006200841a83a3 0x37420dc05901e9 0x7ae3c081ea8bcf 0x7422f8c2630e0d))) (q (q (w 0x9ac09b41d1849a 0x15ba2fac2290456 0xa8c3a7456f8526 0x189601082248c1f) (w 0xb72330c1b102ad 0x93410684bb0566 0xf1e20883c68ce7 0xb1a1f3c12b07cd)) (q (w 0xad21f5c3eb019a 0x11f4321468986d6 0xd1e18683468c87 0x9ea34ec4bb0569) (w 0x166c159427b8282 0x1a961de82728b37 0x1ab637187d90db9 0x11c2357c1c30c85)))) (q (q (q (w 0x158c18846bd8916 0x1b5e29b84ec8d97 0x5e2370c1e50621 0xdc1b6405b80b6) (w 0x6462a68190806f 0x16621b6c24f0fc9 0x15343524599849e 0x1ba61e6875c8d4b)) (q (w 0x1c1230cc5190c31 0x145c3fb46ed8a36 0xd612780348de7 0x1e12171c24d05c5) (w 0x153c33946f58a36 0x12e635284b88ce7 0x1fd231ec1590c79 0xa3c3b646ff8a2e))) (q (q (w 0xd614280348e03 0x1ef2382c5190e31 0x137c27c470d85de 0x46417244df875e) (w 0x6d427541198a66 0x1c66095822a8e27 0x2042390c0b50bed 0x2d42fc47238986)) (q (w 0x1cee05a860c8e4f 0x192a310c3610c41 0xcd422747438a3a 0x1d8610c822a8ebb) (w 0x170a357c6af0a1d 0x2c00885f7082e 0xdf4080476d802a 0x1dfe0f085a88eef))))) (q (q (q (q (w 0x1e162a685430dc9 0x1b8616286e10591 0x1e46202841111d1 0x1eae0d981a909dd) (w 0x13ea0ebc1d70349 0xb0a3dac20d0ce6 0x105c3dec407082a 0x1f260f680ac8f8f)) (q (w 0x1f2e20684130c09 0x1f76133826f0b15 0x1f2616287c90595 0x1f8e13482710b15) (w 0x4cc30c82f30e7d 0x9ac21982248c33 0x146628c88ca8867 0xd74009801705cd))) (q (q (w 0xc5a182c3050606 0x1f2c304473f822e 0x18223f2c417010e 0x2cc3f247f5882e) (w 0x156c0b047e591ce 0x1f9644f87e482c3 0x1f2c3fbc89f0d89 0x239c05980870fca)) (q (w 0x1fe63fa86c48fcb 0xcea2cec59d05f9 0x15c3bb482186c2 0x3dc1f7824500d2) (w 0x21c2068668848b 0xb1414b856a8eef 0x103434b42978596 0x20be3e586c48ad7)))) (q (q (q (w 0x19b23bbc7e50eed 0x1dde3f28777113e 0x8d2070c3cf01c1 0x88c07941498292) (w 0x13f430584ab106e 0x13ca1e7c2630fb2 0x12d424c87bd09b6 0xa94098881689e7)) (q (w 0x116c47a822705a6 0x2dc05484f30c16 0x62c21483cf01e6 0x36420b82150a2a) (w 0x62c30643cf841a 0x62c1e785f889e7 0x15721e7c41709e6 0x13cc305c21502aa))) (q (q (w 0xb721e7c417079e 0x17fa279c4fd0d3a 0xf3e1e7818b082e 0x105c290818b0bf9) (w 0x14c446f84448d3b 0x1a723dec541080e 0x83427943cf879e 0x184415f83ce89e7)) (q (w 0xf3e28e84170316 0x8240d284dd0f79 0xa2413e861b056a 0xf942238611850a) (w 0xf9419883f88d3b 0x77427481668f7b 0x137c1c5849d0682 0x150408a84450782)))))) (q (q (q (q (q (w 0x59e10084dd05c2 0x3dc106849d1121 0x20dc09282350c9a 0x16640a441dd80ce) (w 0x19ba0a4c4fd0976 0x3c0b4814903ba 0x69413080fb0012 0xad41fc80d902ce)) (q (w 0x12ac3ec83e50a3a 0x111c11c84fd0976 0x2c0a4861a83bb 0x69407d82608683) (w 0x1aec0a481670012 0x14743de81dd0ce2 0x1f641a082b50a42 0xf9422384fd0976))) (q (q (w 0x8d4092883681f7 0x52633286870d0a 0x14840a4842901f5 0x1f6420383df0956) (w 0x105420b869d09fa 0xdc1f140fb8a3a 0x6040798095014a 0x13cc17084f9022a)) (q (w 0xe2c033864d041a 0x38c26d83830a82 0xad420a84170a8a 0x184420384fd0976) (w 0x8d201bc3e5088e 0x36441b81250f46 0x254033865c812b 0x12ac3ec80370b32)))) (q (q (q (w 0xf94223861109fa 0x166403388b0806f 0xdc008861b0682 0xf9422386110fb2) (w 0x3842dc8380806f 0x21dc07980f707de 0x166428883730cbe 0x19c43f386e70af6)) (q (w 0x1f6428e8415006e 0x184427e84ab080e 0x10a411c83e5088e 0x148403d8148806f) (w 0x13f425587d90a3a 0xf9407d8611006e 0x93c16e4037888e 0x66415e4095841a))) (q (q (w 0x2cc07c40e1832e 0xba07dc06901c7 0x62c30441158bce 0x59e3368149882e) (w 0x19e2a0841d00cd 0x1b7c44b868309b6 0x125428e84070a42 0x65e20a865b0c6e)) (q (w 0x242c0ccc51d0dbd 0x124410986de83bb 0x77435b83af09e2 0x1a0c2038531112e) (w 0x18dc29684dd0a42 0x94444141dd882a 0x65c34b81dd0a42 0x210a0cbc6dd0cb6))))) (q (q (q (q (w 0xa14356407b80f6 0x1a0a0eec45d09c6 0x1c3c34142138e62 0x98633685210166) (w 0x86c35181a90b15 0x223437482c10a16 0xdcc0e187dd0536 0x49441b81988387)) (q (w 0x14b429984ab046a 0x3dc166834d0386 0x37c28880f3014a 0x70e31b85210d06) (w 0xb062038415112d 0x89409886190229 0xa14127822e822b 0x86c41c42cd8242))) (q (q (w 0x90434780e509fe 0x55422d8837025e 0x230c2618066825f 0x147436f815501be) (w 0x1a2429086830cb6 0x19e34b86e50c6e 0xd06142824f11d5 0x19fa097c0df025d)) (q (w 0x5541e243818a42 0xbe61b282f88707 0xe2e27183cf0cb5 0x147427183cf0dbd) (w 0x73c44586148783 0x1e0432287d30df6 0x28410b8027102a 0x98c35582250a1a)))) (q (q (q (w 0x118c1b284ab09fa 0x116c09688490b62 0xf1628a8535010e 0xf041e283cf0db9) (w 0x19b21c5c4e30716 0xe2c01b8197832e 0x148433c403789c6 0x194434c85150706)) (q (w 0xe0c28e869a8707 0xe0e3138037806e 0x13521c5c5210c9d 0x1bec2e781511116) (w 0x20542ad87d30c8a 0x89428680a1004e 0x12ac29982630d56 0x21242d8883706ca))) (q (q (w 0x116c29a8087025a 0xe0c21384e30716 0x147429086868143 0xde01b80a10c4e) (w 0xde01b889f032d 0xb22050c7dd1159 0x286050829903c2 0x1b7a1c1c1170dc9)) (q (w 0x196c28e8197078a 0x227c0a441978dba 0x84e03d82128293 0x1b940a4838b8cda) (w 0x65e44f8697032e 0x27e1a680d3013d 0x65a122c0dd0489 0x227c01b86e5022e))))))) (q (q (q (q (q (q (w 0xdc0ee8166806f 0x23543414167913e 0xdc25a85330a42 0x65e44f81670d2e) (w 0x1b940b389050d2d 0xdc3ec889f032e 0x7fc045802c806f 0xb6144827d0a1e)) (q (w 0x22e3db850507d5 0x59e3db85050df5 0x1824142818b0cd9 0x196a0cbc89f0516) (w 0x98c0cb8697100a 0x65e44f80370dc6 0x1b74096882d0331 0x7cc0de41dd8956))) (q (q (w 0x196c28a81dd00ce 0x182429980370dc6 0x227c0cb86e5082e 0x129c097819883bb) (w 0x148412887f2825f 0x69c0e0812f057e 0x1b8c32d86dd0982 0x14cc1b784ab006e)) (q (w 0x4be44f866d032e 0x5d42ba80210271 0x13240aa890f0b0e 0x1be413782670332) (w 0x7cc27585210d06 0x774097845d00ce 0x12ac01b86e30cb6 0x1b9420b86090a66)))) (q (q (q (w 0xe2a033c89f032e 0x227c34b80670316 0x912097c89f0fea 0x14dc04f80030002) (w 0xb2c27587df0fba 0x7cc25582c90efe 0x4bc03381970a66 0x227c32d80370dc6)) (q (w 0x15ba01bc89f0fea 0x19e16582c503da 0x203a097c05f0209 0x12a4080419780be) (w 0x3cc07b80a700ae 0x4060cb810507da 0x1654033841f0fb9 0x19e3ee8066820b))) (q (q (w 0x1592082c7ed0209 0x2520ccc0b70152 0x706142859b0a9e 0x21920eec49b0ead) (w 0xa423041ff8282 0x86406e8568848b 0x8a40798433044a 0x37628a826d0166)) (q (w 0x37413ec62501f1 0x1e2206ec26d0166 0x34c2b14289862a 0x1cfc3c240d3869a) (w 0xe2e206889f006e 0xdc23d843902cd 0x1a0a0b3c89f0d6e 0x1b7448583c18a42))))) (q (q (q (q (w 0x14bc23b43c58dbe 0xa240bd82eb024a 0x7cc2aa83c500d2 0x1b8c35b8167057e) (w 0x227c36f80370cb6 0x59e206838b094a 0x196a0bdc34d0fb9 0x11ea1e2c89f081a)) (q (w 0x34c2c543cf873a 0xb24133826f05a6 0x42420b86090596 0x116c42483cf03e6) (w 0x227c37180370dba 0x27a069c38b078a 0x161c2ba81390c3a 0x1b8a04fc4c90fba))) (q (q (w 0x4042e64109879e 0xd8c41484b3079a 0xb2c13788db09d6 0x99c137809f03e6) (w 0x7cc0de81970596 0xb0430483730212 0x1b8c069845d082e 0x59c198889f006e)) (q (w 0x27e20683c50716 0x27c069c40d0dbd 0x164071409f913e 0x9a4138870f0afe) (w 0x14440b580b3022a 0x1a0c39886e48203 0x42631b81c10b32 0x19043e981cf0201)))) (q (q (q (w 0x1ed4341410188b6 0xebc27d85310e1e 0x2cc08086b7093a 0xb0430481090cda) (w 0x1b7434b820d082e 0x227c18b809f0c6e 0x19dc0e0868c8203 0x40620681008213)) (q (w 0xdb208ac39d0dc9 0x52433681398f46 0x4520b3c89f01be 0x27c0b386830a42) (w 0x1034080889f0dc6 0x40444f856a8203 0x45613682c48203 0x9820b3c1a90fbd))) (q (q (w 0x105c16086090386 0x227c36e87850dca 0x6f6080840d022e 0x19a0e1c06105d1) (w 0x394033c0f3069a 0x116c27f87f501be 0x1b8c37283c1113e 0x4040de840d113e)) (q (w 0x6f420686dc837b 0x4060808117113e 0xb44324814d0849 0x2940ee86b7062a) (w 0x93c2538203117e 0x19b40a0817d050a 0x227c31b86970292 0x117406e87f48293)))))) (q (q (q (q (q (w 0x37644f816b0292 0xb440ac80670fe9 0xc5444f80df01ca 0x6f40ee86b6837b) (w 0x9ec37185210d06 0x37433681410292 0x227c0a48383113e 0x27e04f8101081a)) (q (w 0x27e04f889f01a5 0xdc23d82130eed 0x1a5a01bc89f0d2e 0x149434180df0272) (w 0x227c04f80370eee 0x27c28e86e4806f 0x103401b8117113e 0xd343d48562806f))) (q (q (w 0x34e1668622813f 0x3fa06ec75907ad 0x14241f440ff829e 0xba080c37906ee) (w 0x79c2b181398fc6 0x3e4277803f00ba 0x1fec34041498faa 0x77601b8694837b)) (q (w 0x62c30242138d26 0x98601f80f88317 0x19aa13dc8d70bd9 0x62c160c669010e) (w 0x1aca0c5c087006e 0x170a168c5eb00ca 0x18cc169c037010e 0xba600a800b0022)))) (q (q (q (w 0x62a18bc2630d5d 0x14f20c5c3e50442 0x19a21bbc2e30492 0x104c0c54383806e) (w 0x15441bb818b8706 0x50c15982de86ef 0x62c4328249050a 0x18ba0c5c55106ee)) (q (w 0x7043f942df806e 0xe0a1bbc2850492 0x444302807b0faa 0xdc16f818b01b2) (w 0x62e29386c280f7 0x1b0a03dc07b081a 0x1d1428742df881a 0x3c2167c24d059e))) (q (q (w 0xa8429d40f180a6 0x7fe0ff83768707 0x52436a808f0fbd 0x12ac33986d90a4a) (w 0x1b6c3ea80cf0c66 0x104444086fe811f 0x101407c805d00aa 0x2d412684b10bda)) (q (w 0x154431981d10c0e 0x7bc2754055810e 0x14cc26284ab011e 0x1b6407c85250daa) (w 0x144c02a86d30fb2 0x12c42f685210db6 0x19ac30380b5049a 0x154431981d103fe))))) (q (q (w 0x156293807b010e 0x2d402a878b059d 0x18cc0e882e30c0e 0x1ec04385510a4e) (w 0x2ec421866a80ab 0x9ea047c087014a 0x196431982490962 0x1ec043808f00aa)) (w 0x74610882728293 0x104c30383170a65 0x154432c866b0c66 0x3df)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1013429776953188487),(14,1026920227353051177),(21,218256749289476),(22,4219253766398149690442777055428753),(23,287220224957064504800886964228),(24,8412544059460069523593),(25,586853704731496090487578239174),(26,1013416031178530976),(27,1744983),(29,8560320691077555454101),(40,999917878961578119),(42,123708011634857),(45,328789163828887559),(51,34154552728566126646312966),(53,21762140573662811898560516),(56,62871559003799854209179781),(60,69826370871355),(61,123708011634772),(62,63777782014020),(63,4899282966),(64,6510207049),(67,712789),(69,55617339782623201728381015),(70,382837857251065897),(71,963876435410984981),(73,405370700942639145),(74,77380144655278989490167977),(79,1823997983205769222),(80,1819489987276906525),(86,1819524072808636460),(94,43985364615209),(95,65894390187793823386845316),(105,99517145047104),(110,522464290046124052),(112,139650796011693),(113,3557007368),(114,56630687752199),(120,9194094612),(125,40135731519517),(127,17531453724441157293981700),(128,463918595811434566),(129,981897982156210240),(130,34155733477830425617817629),(131,116559038292103),(132,628946384858809370914341699636),(133,6375858184),(134,292763115253374996),(138,35738289086493),(139,8523538497),(140,633897844075925716549863145632),(141,69825297047574),(142,572019281995808830),(143,1031442526463664276),(151,1842020079101992969),(154,10773132750418941878276),(155,10773348923201055662084),(156,8194380697984353468021411825106948),(163,3691151379),(164,1013427576856043701),(165,1026919682362613892),(171,2361457992901016780828),(174,10846928735012546469894),(175,10847144917140509089798),(176,252556090025577527100190015492),(179,4685981960860659458085),(180,1035927981531652230),(184,572010484829003831),(185,69826370846771),(189,2398351474450225078278),(190,1031430430090764457),(197,116560514170964),(200,1085495068646285488),(201,14026547294),(202,1031427681043259561),(203,2751700997),(204,224853684822022),(205,722992045518114597826852093956),(207,508942496182009901),(209,62129789599789),(210,102266259734690),(214,1220663),(219,454899300049461268),(221,15302434965),(222,117659958689812),(223,67103352950438944727810182),(224,8892199938873548415138),(225,55530236723205),(230,30239925592079),(232,77380144817418472552669329),(235,860289795288826018),(238,117662039932992),(241,1783487578738401321),(245,2398360480549229871108),(247,39216789947712514003031394974597021702),(250,139652406165558),(253,69826370846779),(254,1144000075715485717),(257,869296994543542434),(259,65543),(260,1085473625552068770),(265,117660629762112),(271,100066095005750),(274,32988905898004),(278,2353039319001465177594693394219044),(285,4362469423),(290,4280131069392286162949),(291,12818243637),(299,101167217795220),(300,105559559241756),(301,36876517642827479434977330),(302,4280086022948034895910),(304,1543667719),(315,2250764014361342476316),(316,14966988897),(318,32988905766917),(320,8523620439),(323,46732801130504),(324,463918595274473513),(330,35737148137501),(331,1819524072808611881),(335,65289410742128091543093268),(336,67627347927078),(345,869299743725289634),(346,1148524020670759074),(347,27203967239142594794635270),(352,117661972725812),(353,981897982155915292),(355,55617339886213690410459230),(358,106115020169379),(360,954873081829687305),(361,80273342496855),(362,11879309377),(364,3726625148993387438100),(365,58337681405931764137042065),(367,123709420126292),(371,887298196832829572),(372,1753251),(376,224855832305670),(380,11953981098307493601284),(381,132506520723652),(384,968391031363379333),(386,1031444175731146949),(387,954875284611965060),(388,1026932878649892996),(389,1026937276696404100),(390,1026937276964839556),(392,1819489987679658030),(397,26391030702085),(398,123707272380444),(400,5704925204),(401,98531217821736868141146180),(403,65289669037080275546341511),(406,8191327264457945694343),(407,1013428127551529110),(416,125907034874025),(419,4706083592785844875715963922743428),(422,222653050953734),(423,224306412503116),(424,923326993851793540),(425,981897982156013608),(426,932334193106534532),(427,508950742452011053),(428,986377388634980484),(429,28715308994614063085436932),(430,119860593524899),(435,8523595835),(437,140203102052525),(438,106115020169364),(444,56631426162767),(448,140201960308790),(449,572017632728301606),(450,571992890495377430),(457,46733808074805),(458,508963389318750249),(459,382843355815911461),(465,6510157841),(468,454910296508039221),(469,490917101146767368),(474,77379554490087314904318097),(475,9371959419221405409406),(483,1013429776751706166),(488,14757823148216879308818),(493,5704810516),(496,59380406591556),(499,314454301432251563378183651334),(509,4280099535397795209252),(510,22541464928263),(511,5838807047),(512,1008928926306238620),(525,40133650972679),(528,69825297096763),(534,69827176046639),(537,35737685041172),(549,463901000940683272),(556,4161200181),(559,108312969494662),(563,139652338819158),(565,70427898945368676967424148),(569,495452590436704303),(572,522473088689348653),(574,238715522013962260),(582,55531042119757),(592,31131795439656287464644612),(598,7584096335),(604,596757224935094164644416766128),(608,1080994217999302828),(611,1085497268072390852),(626,69825296998447),(627,32989040254996),(638,140203571814588),(647,106115557081250),(652,454892702778335252),(662,103915996954786),(683,213856219611140),(684,8523276326),(685,216055242866692),(686,3691397158),(687,56629010030633),(688,213858904293420),(689,222652312633348),(690,224851335888900),(691,454893802491289620),(694,69822679752751),(695,1819489987813892140),(696,56631425687559),(699,572024230469156911),(703,17531416839961858464342022),(705,216057927548972),(706,213861052039244),(707,217707194990636),(708,216060075294796),(709,222105241501740),(710,224854020571180),(714,222657145061452),(716,1148550409084117161),(718,14315123807345938309124),(719,463926292258414633),(720,633898146602546530435076145214),(721,3318085),(724,69823350833199),(725,3318087),(727,972895730300346391),(728,463926291520200745),(729,217709342736460),(730,756685010740740136),(731,1026900988382969956),(732,4280131069388460826629),(733,292768064330915862),(735,900800198816596040),(736,5922750836580503042455890636734468),(737,954843394345042004),(738,864771401797632064),(739,4132561614353581309996),(740,1143994578694602878),(741,32988906012692),(745,1080944183911415920),(746,30829305680793252013350916),(747,963850593599782998),(748,819735405523927094),(749,1035908187637710950),(750,1008886589873487968),(752,40135395975204),(753,657604719426961424),(756,109960826789897),(760,103909553528885),(762,5922750836580945777829956307550212),(768,810728206269186100),(773,56628540252201),(775,572019281996005441),(782,56627600588807),(784,30226134187202777844858884),(788,463901001544704022),(790,123707943551004),(792,116561655931045),(794,56630687899667),(796,33539064520742),(797,30829305680793252013326340),(798,56628540219439),(801,287220224957064503152223617030),(809,6644473876),(816,2361457992901016723484),(819,8523358268),(826,60480052568134),(829,69823350874141),(836,1148543812014432418),(850,1085493419378811056),(851,139650191073343),(852,35737819324445),(856,968391031363502228),(862,1085497268072390820),(869,19647295310230786880356356),(875,4685981953712290521136),(880,1819516376227233845),(884,745559),(886,46733271195701),(889,454917444138770437),(890,46732801245204),(892,4362567735),(893,463922444504809545),(894,5704704053),(895,3726625151739951628292),(896,101167217746067),(897,6510272582),(898,486445391383273513),(899,46733271162933),(900,463909248217432086),(901,828762947890700311),(902,454910297112125460),(903,5838921748),(904,572024230469492798),(905,508967235126427693),(906,67624126308374),(907,139652338819167),(908,4279883343371408932869),(909,34088551882774),(910,8412562077158187901096),(911,17047404641),(912,89620667342869),(913,1076416942568824873),(914,32989040255005),(915,756690505009790997),(916,132506722279620),(917,118210385723456),(918,105559962075200),(919,30240126828564),(920,8523538487),(921,27203708975707365268570116),(922,105010273116201),(923,30240126607365),(924,959370087072440467),(925,1035913683047981077),(926,2089231806845364757556692634476548),(928,69823350890544),(929,15503483006),(931,522474188402360356),(932,69825498669118),(933,9445818464106941554896),(934,255033179546553315131432206357),(935,572019281996005438),(936,572019281996062790),(937,62127776063527),(938,14429741110),(939,1044961021927170212),(941,8523358256),(942,436900845800972297),(943,572017629976780822),(944,522446696249196563),(945,522450545815232548),(946,38387674912844916330053668),(947,34088551882790),(948,69825901289545),(949,4899397649),(950,10939432988),(951,571992890495377446),(952,522471988305362964),(953,4899397673),(954,7584096329),(956,35061985066637684430241798),(957,55531042127945),(958,98966516178965),(959,69823350825001),(960,218254266122244),(961,63777379082260),(963,2751643665),(964,40136872591401),(965,1237012),(966,8412616117598292582454),(967,3557105669),(968,123709286891604),(969,1122324),(970,4280027468455894876180),(971,900805693085909013),(972,1080949679992774677),(973,46732801359908),(974,1826913),(975,963849490866184201),(976,3691053063),(977,1220630),(978,140749636509869),(979,454899299512557576),(981,62127776047141),(982,3556835333),(983,454903698095939622),(984,495452589698629654),(985,819740899793092629),(988,4665518777507808689520197888180360),(989,454910296507842580),(991,60480052568102),(992,5704589317),(993,3136320334185749331972),(994,33853465129440271045066768),(995,14295875612),(996,1819524076029878332),(997,15100182556),(998,17181409389),(999,77380144799408473029337248),(1000,31131979875570177766735876),(1002,3557007382),(1003,846777897163235461),(1004,140753663467708),(1005,26642915369),(1006,1819489987679600669),(1007,572019282331623472),(1008,56631627399206),(1010,712757),(1012,5704810525),(1013,508960089106317320),(1014,7584096333),(1015,131957302001829),(1016,981902380337037398),(1019,123159530102868),(1020,123151745450012),(1021,450580),(1022,8412688192242479177875),(1023,1040481),(1024,4161200178),(1025,139652204601428),(1026,62126769537065),(1027,7584096273),(1028,25389360799404313821626372),(1029,118210922790984),(1030,118209714634806),(1032,495452590638030889),(1033,794715),(1034,25390246441303524251942918),(1035,255033179546539802133392408580),(1036,8523595831),(1037,8523620407),(1038,7674638256168252833814),(1039,69826572197929),(1040,364833905914200072),(1041,794703),(1042,5704491030),(1043,5704704029),(1045,1824027674583752780),(1046,522476937315917860),(1047,116554675683356),(1048,1783495277937418316),(1049,4161200147),(1050,696339),(1051,59380540940324),(1052,2140029502323630850052),(1053,8523620443),(1054,56631426293839),(1055,869298094457921700),(1057,106115154485396),(1058,139652271947804),(1059,117662039064604),(1061,1144034165945630846),(1064,463924642386993193),(1065,69826371133495),(1066,454910296977907753),(1067,6510190665),(1068,77380661380308928101482672),(1070,118209714831414),(1071,522476937315917892),(1072,277332120254906584634660798468),(1073,140753327628469),(1074,106115154485412),(1075,69825297129531),(1076,56631627014151),(1077,43985364631593),(1078,8412679160296561352741),(1080,4899282964),(1081,53331213451281),(1082,8892398121995291893892),(1083,3691323399),(1084,1026906483659022357),(1085,1080983771162443888),(1086,574473094970082798742581878982),(1089,9445759889820773425320),(1090,35737819275286),(1091,508967237542551600),(1092,56631627358255),(1094,4362526770),(1095,12027664488512367419431),(1097,463906499438460975),(1098,463901001544548359),(1099,1008926177124515936),(1101,6778691589),(1104,69823350931511),(1106,77379554490087314904653984),(1107,454910296508121096),(1108,1067416890274259012),(1109,62128917299273),(1111,69826572460105),(1113,55531042054173),(1114,161084493905996),(1115,77380144848956865694474416),(1117,9445881516150320775343),(1118,4279937388216808874004),(1120,77378373754336014173970577),(1121,495452587550883862),(1122,495452587550908438),(1123,12818243634),(1124,4362526773),(1126,8523276341),(1127,132506722279588),(1128,4899127313),(1129,10134134813),(1131,2751627281),(1132,571992890830938160),(1133,508967236401635369),(1134,1062977070777794597),(1136,13503584177088541343783),(1137,116558701961237),(1138,99516809453716),(1140,981901280825409620),(1143,218254601764868),(1144,88859848212345678522023942),(1147,131948911960085),(1150,5839069225),(1152,1026938924687958057),(1154,12684615745),(1158,463904850171043881),(1159,463901001410486280),(1160,4899110929),(1162,8265123243004034801759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755309,get4 s2755309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a016c28b0059 0x77c27783db06c2 0x1f6c2de802d05c2 0x12f415987f106e6) (w 0x1b640f784ab097e 0x146c202844703a2 0x44c079803f0cd6 0x1a435a83bf0c66)) (q (w 0x52407c80630bda 0x21c02a8659011e 0x1bd2016c55100f6 0x154016886d011e) (w 0x1ec04381490cd6 0xac42bb402d8a4e 0xfdc22088a480ab 0x1fc404388e880c7))) (q (q (w 0x23e10a862880f7 0x17620a4c4410769 0xd20e8c02d119a 0xabc2af835308a6) (w 0x7be01685d9080a 0x7bc0ffc0eb07e1 0x176c1fb81d10c02 0x17241aa802d0a46)) (q (w 0x1f2a0e8c405017e 0x7be20686690e4a 0x7bc139c77d01e5 0xe4c33241ef8826) (w 0x103401681ef0cfe 0x11a4299828504c6 0xd141a582eb061a 0xcbc2068051019a)))) (q (q (q (w 0x74400d80130882 0x15441fb8405017e 0xd74075832e8037 0x1014016801b0022) (w 0x5c006801b8822 0x7463c5832e80a3 0x14fa0f7c00701d5 0xb9a13dc42b0996)) (q (w 0x3ca073c0e901ce 0x1bfa074c0f7003e 0x226c07980f9007e 0x1040218484859f) (w 0x20e2171c86901ee 0x3a407b821b0082 0x20cc2dd823f0486 0xdde28f85c8862f))) (q (q (w 0x21c33f438b853a 0x21c34a43938d02 0x12ca1d3c213073b 0x1bea1dac58d0b9a) (w 0x1b121dfc3cd0862 0x127a1e0c087006e 0x624106820302fa 0x18ca0c1c24f0306)) (q (w 0xdc16041898a46 0x9742c142038cd6 0xc7c3e185a704bb 0x20b40d781748583) (w 0x86c2c141758252 0x13542b885cf0482 0x6be04385130582 0x1f62160c4b50d79))))) (q (q (q (q (w 0x12d423a43c58a86 0xf2c1eb43cd8242 0xfa615381fa879f 0x214a16cc0bb05b1) (w 0x149c2ec43eb898a 0xb4c2eb83eb07db 0x192c00880150016 0x1c84472861a87d7)) (q (w 0xfe609080a50176 0x107e241888f0901 0xb4c2eb851f07d5 0xfae00880150016) (w 0xfac31f82d30311 0xfae008800b002a 0x5411a840d0195 0x192a212c1210016))) (q (q (w 0xb4c2eb851f0cce 0x98c00880150016 0x10961f58637084a 0x6c213c8710b7d) (w 0x16d411a80a50a3e 0x109431180d3050a 0x175c1f586370242 0x4400a800b05a6)) (q (w 0xfac2098636884b 0x2c1694425884a 0x175a218c011002a 0x4421884398a3e) (w 0x17da218c0150016 0x10407a44458826 0x10c4466864a88a7 0x5400584250c02)))) (q (q (q (w 0xb42ec44758022 0x2c1f5863708ea 0x111223ac011002a 0xfac31b82a3022a) (w 0x1804218864b0b8a 0x540058475084a 0x35c18b43eb8022 0x109614e82c903da)) (q (w 0xfb61f6851f0b92 0x158a222c2af0bb1 0x111223ac0ab0172 0xd541f68103005a) (w 0x11161f5835106b2 0xd641a88355122a 0x111444b844d07d6 0xfac1ac835106aa))) (q (q (w 0x11de0348286888b 0x2d41eb850d1001 0x170c28984130032 0x40c016840d0bb2) (w 0xd441ac835507da 0xd4448a844507d6 0x40e1f5835906aa 0x40c3a785230bb5)) (q (w 0x1fc2081c377088a 0xd441aa810305a6 0xf52081c3eb06b2 0xf8a1f6c51707f6) (w 0x38c42243fb88d6 0x11ae059872e888b 0x28c293804d01d5 0x212c1db832f068a)))))) (q (q (q (q (q (w 0x192c2058403017e 0x16bc079404d87ea 0x1cbc0fa40a3853e 0x28a14fc0a503eb) (w 0x19dc06185c90652 0x49402686e5053e 0xe405282ff07ea 0x1b02026c6cf023e)) (q (w 0x504331804d10e2 0x7d433b429f814a 0xa7e14f8125014a 0x5043c080a90ced) (w 0xe6421186630b66 0x1144226806900b2 0x1b0407980f701d2 0x198a1dbc0cd009a))) (q (q (w 0x19dc07b814100d2 0x494207861308d6 0x1b9404083b6881f 0x192c073868d081e) (w 0xf402686c1019a 0x39e367829f07c6 0x13d4034820f0cc5 0xfc418783870676)) (q (w 0x1dd41c6841d0dee 0x101c1828451089a 0xc1617588730be6 0xe1e1c3838907e1) (w 0xfec23683050d81 0xa7c1f180e7009a 0x103437240e78d9e 0x112a073c6cf01ce)))) (q (q (q (w 0xf74073429f80d2 0x16410343058d9e 0x11407b42078f02 0xc14394438980b2) (w 0xe363ba86f6860b 0x1b9402686c1060a 0xc1636780e707e6 0xa7c33184990719)) (q (w 0x148c29386f10d1a 0x1b9402686c1024a 0x1b3c18280e707e6 0xf8c1758746809b) (w 0x1bac28881250f46 0xfcc29186f1019a 0x105c3ea861281cf 0x198c48080cd0cee))) (q (q (w 0x52a073c0e70dca 0x1d1c378429f803a 0x198c1f2829e860b 0xf41f1429f809a) (w 0x1a4222403d8072 0x19dc01e83f50d82 0x134331829f1202 0xe41f1403d8d9e)) (q (w 0xcb21dbc3f3053f 0x30c42585c90882 0x52c1f1840b0806 0xc120a5c3f3076e) (w 0x1bac28881250a46 0x1b940a5830585d6 0x1b3c02680e7007a 0x39e0268304807b))))) (q (q (q (q (w 0x105437280bf0145 0xf8c052840d080e 0x1b3c073864b053e 0x10343ba86e48147) (w 0x1fec084414b8dee 0x4940fa80a50c96 0xcb2084c03d014a 0x3cc20e85c9019a)) (q (w 0x43433b844d0ffa 0x184c42581090d42 0x29401c8417082a 0x103420383e30dca) (w 0x28c360814b024a 0xe6367804d01ce 0xc5a051c33708a1 0x1be4353850b08f2))) (q (q (w 0x1a34288888d01ae 0x39e293804d0dd6 0x1192084c0590f41 0x160a051c5110146) (w 0x72c0af857d054a 0x28c285845b0482 0x35c084816b01ee 0x1b9409286eb0d82)) (q (w 0xfd4293868d07e6 0x134367803d0072 0x149c06b868c821b 0x3dc28580a28297) (w 0x494086814b047e 0xfcc37283f50d82 0x1b3c02686eb0072 0xb6a086c5270d1a)))) (q (q (q (w 0x19dc309824f0506 0xa4431d80a9014e 0x116c105823f0482 0x19405185f30a16) (w 0x5ac07480f301ee 0x4340c780d70212 0x1b941fa86c1024a 0xf4375803907e6)) (q (w 0x149c34686cf009a 0x1b6a01cc0e70d42 0xe63678039006e 0x61201ec36105f9) (w 0x892026c24f041a 0x2162032c1ab0352 0xc9400640a38a92 0x4a411640bf817e))) (q (q (w 0x4360aa855881cf 0x12bc3ef81a91059 0x86c07f414b8a22 0x80428787d882bf) (w 0x18402c8780831f 0x8b62b8889483eb 0x19b20c7c54f031d 0x147c10142838ffe)) (q (w 0x19da16dc677053f 0x80a14fc29f0506 0x84446042038a4e 0xc161c7844885fb) (w 0xadc1ea432d8856 0xa0e2068282871f 0x22841dbc1ab0591 0x11321eac29d062e))))))) (q (q (q (q (q (q (w 0x35c33243dd9062 0xb240d5831687f7 0xc5e14d80d7058a 0x75a080c3750201) (w 0x1eb20dcc25f0372 0x2cc30341d78e6e 0x33c06a81ea84bf 0xb2c07b81e903d7)) (q (w 0x33c4774403858a 0x108e04386ce881f 0x191a222c1030ba5 0x21c36c444987d6) (w 0x50c14682348897 0xa140a1883e851b 0x31422241438566 0x147436740c18182))) (q (q (w 0x5260898148818b 0x12d426386310581 0x93c3d182568567 0x1c6c2af861b0c2e) (w 0x1d0c31f425781ae 0x187c148853504ae 0x11c212bc2b9056a 0x191c09084b5092e)) (q (w 0x238433a42b587d6 0xf2c38642b98fc2 0x15cc2bc855708ea 0x1122160c05900c2) (w 0x10343c843cd879a 0x70616681c087d7 0xfb2166c54f0fb1 0x2a43b043ed85de)))) (q (q (q (w 0x100e03484028893 0x612051c3bd0145 0x1112235c20d049a 0x21c363446d801a) (w 0x1a4a23dc6d308eb 0x2e407a439d873a 0xdc364405f80be 0x195a24ac6d5010e)) (q (w 0x74c243449f806e 0xf419d41cb8396 0xda443e403d867a 0x55438443438686) (w 0x12963bc83da86d3 0x2842b1834d028d 0x9ec08240a1832e 0x163c07c805d03f2))) (q (q (w 0x1f742b08563069a 0x3443a087490ada 0xf54133826f01b6 0x286050829d1142) (w 0x282082c0d707a9 0x217a050c3d501b6 0xabc40041478a22 0x9ee209860684cf)) (q (w 0x743688871016a 0xb6622e82d90cd6 0x4be079812f01f1 0xcf21a6c3150e05) (w 0x17442c481f51042 0x150219ec4d50b9e 0x3641f743d58e6a 0xb04284819a87df))))) (q (q (q (q (w 0xb0607c870d00c2 0x3e407b80d505e1 0x20d41a785b303ea 0x20604088571026) (w 0xb240e281c9090d 0x6b408f41cb8396 0x634027816885e3 0x81424c813d030a)) (q (w 0x129406d841a809f 0x9cc10183fa827b 0xb6c141866901fa 0x17ec209829e8407) (w 0x1f0c1ec42038406 0x9ce22686d0840b 0xa140c7871d0411 0x15343a54209841a))) (q (q (w 0x15040dc84f68507 0x1fc422184db0766 0x12d43ec84050822 0xa9439e41b98c66) (w 0xb6e2af86d4853f 0x77c108879f121d 0xfee14282028423 0x1a0432c851d05b5)) (q (w 0xa143ec801c85b7 0xa2c12f84e68837 0x121e016868104c6 0x80a20dc41b0405) (w 0x121c1fd417d82fa 0x10fc22187f0890f 0x3b60768176887f 0x11d2253c0d1102d)))) (q (q (q (w 0xaac2ea4475806e 0x57e10e815e8953 0x1cba0edc1db02d1 0x34406d83e701da) (w 0x5543b3808f054e 0x56431e81d481db 0x73615681cd09a2 0x21ea0eac1d70055)) (q (w 0xf9e20280630822 0x12be01b80870d99 0x12bc36c855107cd 0x12bc36c43e78d7e) (w 0x1b343cc80f28963 0xf9c08880d7081a 0xd8406d835a87cf 0x3e41e583c90046))) (q (q (w 0x1fa422680f308a2 0xb3a1adc0b50642 0x147c37b42cf9046 0x1b8c258881b0967) (w 0x1fbc11b43e787ce 0x1bda25dc28509fa 0x1a2c290844d085e 0x80a217c6e307ce)) (q (w 0xb434544bd8492 0xf9e1f3842f097f 0x1b6a217c0bb0de9 0xbac46e44c78846) (w 0x181c043860489b7 0x1b5404386c889bf 0x13be3ff86c089d3 0x13c636880870d89)))))) (q (q (q (q (q (w 0x70414282cd1105 0xf9c10182490a9e 0x92638f86d08383 0x926124871f0781) (w 0x922142c3c10da1 0x1b4a124c02d0a4e 0xd9440a447588ea 0x13d605b873289e7)) (q (w 0xa5a27fc2650dd9 0x1b4214bc77f0622 0x74101450f810e 0x5861c481608a5f) (w 0xe2626c832b0911 0x57e11f815f0485 0x11b200ec01d0cb1 0x3da236c0170026))) (q (q (w 0x16142ce42d185a2 0x136628f86628913 0x196424fc087093d 0x13b226cc7ff09b2) (w 0x28a272c4cd09ca 0x10b427640a38922 0x1b5c1644491899a 0x31639880c4899b)) (q (w 0x10ca29bc1b30fbd 0x4ec101453d8166 0x8be11782028277 0x80a119c2330405) (w 0x8d410142318462 0x8de11b8202846b 0x80a064c2210191 0x31c10140c38186)))) (q (q (q (w 0x8861278202818f 0x80a09fc13f0405 0x9fc101424b8496 0x5060a08202849f) (w 0x80a0a2c1450405 0x1f5c101427f851e 0x15163d28202851f 0x80a296c52d0405)) (q (w 0x210c10140318062 0x157e43282028aab 0x80a180c3010405 0xd41014195832a) (w 0xdb61b68202806b 0x80a2b4c5990405 0xd04101456b8e02 0x25604a82028683))) (q (q (w 0x80a069c0d30405 0x13410141838306 0x15b639c8202809b 0x80a0a1c1430405) (w 0x304101428d851a 0x82610482028183 0x80a2bac8630405 0x7410144bb8976)) (q (w 0x8c0108794803b 0x43c44686948043 0x230c26183d48047 0x2d40de420382aa) (w 0x137c01686c307ab 0x36c1fe457b8826 0xf561ea84de87fb 0x1b522c2c0d70d01))))) (q (q (q (q (w 0x162a108c51d0422 0xa962b182a50556 0x3cc3ea80a506d9 0x1a04088860701ae) (w 0x121c17242ab805a 0x1b6410685530556 0xaac12382208557 0xb82123c02d0d02)) (q (w 0x8342a98247090e 0x6f2123c6590db2 0x91c08881bd84be 0xb432c82ab0442) (w 0xaae3b585ec848f 0x8a2243c0b70e31 0x154e131828b04be 0x162607f805b0ac5))) (q (q (w 0x2fa2c6c3e70d3d 0x1b0a2c7c4050822 0x142c42845998e62 0x314364459b847a) (w 0x3643d1836c818b 0xfec166436d8d86 0x8f411682a4859b 0x166a116c50d0796)) (q (w 0x156435042a582aa 0x3722cdc1550a3e 0x49c1d540dd8a36 0x16760aa876e8757) (w 0x8062a5820105b9 0x73e0e781d30ecd 0xaaa2d7c7ff0da1 0x8543fd825f0046)))) (q (q (q (w 0x154c17040238d02 0x1a0410a88c70046 0x8342a586b50ad2 0x95a011c5110db2) (w 0xfec02682dd0276 0x136106854b0442 0x1cbc3a380a909e5 0x116c288879b08c6)) (q (w 0xdfc04842ab842a 0x16b40fb841f06f2 0x2742b185650b26 0x1d403785ed0bae) (w 0x4cc0c3805300e6 0x13415581250262 0x56c0118331093a 0x1efc33a814d02b2))) (q (q (w 0x8340b5868108b6 0x135c36a84c30d2a 0x8542a940238db2 0x1a0428a86d9078a) (w 0x5f402781a4809b 0x8c369804d0442 0x1a5431984d709ba 0x15a436c40238db2)) (q (w 0x13e0c984f8809b 0x10740274091893a 0xac2e8404f8a82 0xccc19b82b901ee) (w 0x51c41b8029107a 0x12ac340853508b6 0x113c36c827909ee 0x1b4a04ec541083a)))))))) (q (q (q (q (q (q (q (w 0x124c36a809d0932 0x107404886b5009e 0x13410a88c70a82 0x83401182470da2) (w 0x1b6434a854b02d6 0x1e742a040238d02 0x85400e404d8a96 0x13412b88c7096e)) (q (w 0x762a5868109ee 0x1e1c2f681131039 0x150421f80d706e2 0x152c34084f70cb2) (w 0x118a00ec01d0da2 0x35c0af86d3048a 0x69c25b85010a16 0x741488257118e))) (q (q (w 0x13dc25586590d02 0xeec21f401d8a96 0x1362a082790da2 0x152c026829105b5) (w 0x19641088680809b 0x13c026801c809f 0x55406b88c2803b 0x7426184d70daa)) (q (w 0x1a5434080230cb2 0xc9a00ec5210db2 0x103414240238762 0x13e06c8584809b) (w 0x8a048c2ff05f5 0x30c222402380da 0x276048811f0602 0x30e09783ff0331)))) (q (q (q (w 0x4be0b784a10455 0x196a099c0430ac9 0x22f20a3c40d09b2 0x1242bf414d8a2a) (w 0x56e040865a82b3 0x1e520b7c1a90ec5 0x11bc23882eb024a 0x1d4c150417d8176)) (q (w 0xce20c9c4c50922 0xb120d3c2ed0732 0x10ec1a741f7876e 0x169c20f4211886a) (w 0x7ec29d85830a06 0x10b40e282a0848b 0x9e622f8470848f 0x3cc07c803f0949))) (q (q (w 0x51c32b87270a26 0x1044202835306e6 0xbb445a42b98caa 0xf6c01481370792) (w 0x4de05d842f07ae 0x1163b380450e35 0x195c0ad84130571 0xcba0adc655028e)) (q (w 0x10142fc835311a6 0x51c32b84130822 0x136432d849f0cb2 0x10c2ab414782b6) (w 0x12340d38573067e 0x941e585c7026a 0xcb41f6877b036a 0xf6c28b807d07c2))))) (q (q (q (q (w 0x1f41cb83ec80fb 0xcfc1ba88a680fb 0x145c05a82c0826b 0x209406b83c682b7) (w 0x69e202802d03a2 0x6d63fd88710cf9 0x1014252837308d9 0x69c0da42b98822)) (q (w 0x212a0d3c02d028e 0xb0620280630822 0xb0408881fd01e5 0x10342a886cf01ae) (w 0xdc36742c18a3e 0xb6e16086db010e 0xf4c176c0870af5 0xc9e206857a8603))) (q (q (w 0x3ca196c8e309cd 0x80c0a3433391c6 0xfac221833306da 0x31406f85510826) (w 0xb6c1938301006e 0x101402840c58582 0x130407082dc80a3 0x1dc24e818102fe)) (q (w 0x6c186800f068a 0xcc2a885310292 0xfdc02883ad064a 0x240f74033881a) (w 0x238c078834a8013 0xd2a070c3410936 0x38403b834508d2 0x2400d8033001e)))) (q (q (q (w 0x18c0a480cd0222 0x14419283ad065e 0x14d42a882390822 0x3e1fb840d018a) (w 0x14cc131832d07f5 0x3c209840d0aa2 0x314398857a801f 0x238a007c40d001e)) (q (w 0x6e20687fb0826 0xce359807f028d 0xcc01a811305a1 0x103406b800f0036) (w 0x110441382c28067 0x104420984050066 0x5c07581be80ef 0x21d429940c58026))) (q (q (w 0x8c411a82210fb2 0x154400d81ad07f6 0x3ae16b820881c3 0x4fc14781db0305) (w 0x12d42518221012a 0xcac07584f909ee 0x1c00483f1070e 0xecc3e780e10016)) (q (w 0x3c11c8077018a 0x1544202801b07f6 0x23442ef40078822 0x1fec3cb80b501ae) (w 0x1044003846d0292 0xcc2a884050826 0x115c01a4007801e 0xf5a004c0070036)))))) (q (q (q (q (q (w 0x1cea01ac77b10f2 0x54c25280778a46 0xd4286823d02aa 0x1e5c0da409586e6) (w 0x51c11c8291012a 0xcc00485130826 0xff437f40c5801e 0x38635c87971136)) (q (w 0xfb2075c5890b15 0xa9c07588790252 0x4f40fe831b055a 0x38401a80950796) (w 0x31428f82e103be 0x3c00d83fb0aa2 0xcc2898009028e 0xdcc00384570826))) (q (q (w 0x147c15781fc806b 0xe3a04ac0330826 0x46c2868153086a 0x144c06b823f0486) (w 0x240a381fd012a 0xcc209851f06e6 0x12940a9805a812b 0xcc1b98513012a)) (q (w 0x4f202dc009028e 0x129204ac0330a26 0xdcc02d80030156 0x17a2001c0330a26) (w 0x5dc04280530136 0x8d41468125028a 0x16c0aa807680b7 0xc0ef8095014a)))) (q (q (q (w 0x1c22a84570822 0x240a383fb006a 0x3c00d841306e6 0x1e5c0d340038066) (w 0x3c00184130c06 0x6d2001c0090066 0x101400182c3016a 0x3c11c84130822)) (q (w 0xc040198009028e 0x104c26f40038066 0x1e36182ef02b6 0x424442817b0df1) (w 0x21c06f87cb0e1e 0x10341ce847b000e 0xe9a003c16b0006 0x1e00380031192))) (q (q (w 0x1e0038773028d 0x263c78563052d 0x3e26282a10e21 0x4ca019c195028d) (w 0x7e19f8339003e 0xd606880db0aad 0x215c030802b07b9 0x1a0202dc0f901e6)) (q (w 0x98c27380778a42 0x6f2042c28b04be 0x120a04ac4170a42 0x130c340849501fe) (w 0x10042a085210a3a 0x9a434484fd06de 0x14241e5812b10da 0xc8423e86f501ba))))) (q (q (q (q (w 0x151c0b586330c0e 0xc9c04a86c3010a 0x55431c8156810b 0x142428e8495072a) (w 0x139c397812707ae 0x7404a86c30a2a 0x1a0404280fd057e 0x25436180bb0a42)) (q (w 0xc9c3338694810b 0x98c2a681b90db6 0x51a04ac54d0fb2 0xfec11840ab831a) (w 0xfec1b784fc818b 0x3ae0a0814681c3 0x7ea078c4290d89 0x142c23c40ff84aa))) (q (q (w 0x44e33081570456 0xb1429e81c7005d 0x3e407982cb007e 0xfe059826d0a2a) (w 0x17aa08dc2d90d69 0x137a094c5ed010e 0x1b6a095c607006e 0x125c14141338a42)) (q (w 0x2c4201413d877a 0xdc1c9414190e2 0x20433f41458d02 0xd9405d88148293) (w 0x16c439780d101b6 0x14bc0968705011e 0x104c065803081b7 0x103411c82510f72)))) (q (q (q (w 0xc2cd838b121a 0xf9419880db0bba 0xc60a385b70bb6 0xe2c018830f0549) (w 0x36c2ee80030b36 0x16dc19883e50bb6 0xfe43fd4031828e 0xb9c2ee840d0b86)) (q (w 0x51c2db803101b6 0x148c2ed833107ca 0x125c13c82fa8063 0xc62228031096a) (w 0x7fc21e844106b9 0x32e11c83f30606 0xad420684110619 0x117c46740db85ce))) (q (q (w 0x32c2ec416b888a 0xbac3c4830f0a4e 0xb9c0b58499028e 0x32e06d85bf088a) (w 0x24441ec83c90f89 0xc2ec417f87f2 0xdd40bf4181805a 0x144c1af80bd0676)) (q (w 0x1a406585c3060e 0x11140b58499028e 0x111c17382eb0206 0xc22065c0db0b7e) (w 0x36c065830b0816 0x32c16985d68197 0x36e3c981868197 0xba428f87ff0b91))))))) (q (q (q (q (q (q (w 0x32e06585dd05ce 0xf4c03480e30ed9 0xf9420685dd0a5e 0x1d52071c0cb079a) (w 0x51c071862b0062 0xfe4213403185d2 0x1014208835c81c7 0xb3c2ee416b83a2)) (q (w 0xfe42eb80e302d6 0x51c01885c3010e 0xc606583cd0b6e 0x161c293802b0bb1) (w 0x178c23c825500ba 0x77c10782cb0592 0x3cc07c8053030e 0x18ba071c511088a))) (q (q (w 0x5ae05283f90d62 0x5ac22d888901c5 0x11140c4849d0bb6 0xf342db81230242) (w 0x1682071c3e50196 0x11841e1820f0956 0x244428285090bc6 0x170c1fc82ef0e1a)) (q (w 0x1114206854d0546 0x38c21885c90b7e 0x32c1e685b70a22 0x5ae3ff85dc81c7) (w 0xc421885c901c6 0x16a018c2e90c46 0x1762071c0190166 0x484091846b1036)))) (q (q (q (w 0x5fe0c085dd088a 0xb9417e824d0579 0x6840ce828b021e 0x1d520c1c20d0a9e) (w 0xe8c2f1818301c6 0xba40bf849d0b7e 0x177415f844501a6 0x38e29a80310302)) (q (w 0xdc29780fb028d 0x17740a380cb079a 0x92430f417f8302 0x324358862a8307) (w 0xdc174852f02fe 0x6042ee80cb079a 0x18bc3b680fd028e 0x60a064c03101c6))) (q (q (w 0xfe429a852f0ace 0xbbc03e83a881c7 0x18ac24e80da80fb 0x51c069820d00fa) (w 0x32404383f901c6 0x48c0908103088a 0xafc06583cd0b6e 0xc601881810bba)) (q (w 0xc601884310c95 0x5aa03ec0370871 0x1f603e85c90302 0x172429380a10bb1) (w 0x171420685dd0a3e 0x175c20b801900fa 0x2cc3e34019806e 0x32624e814680fb))))) (q (q (q (q (w 0x15d200ac0150061 0xaec10040318a8e 0x34e20684b88197 0x106a06dc1c9048d) (w 0x2e401040e38a9e 0x2e622d82e28043 0x51a081c13b028d 0x8340a341218416)) (q (w 0x4ee24c81468247 0x51a0b5c48f028d 0x124c0a3417f8936 0x60e11081468303) (w 0x51a0c4c20f028d 0x1bc0a3407580ea 0x4fe09f814680df 0x51a0c6c24b028d))) (q (q (w 0x5940a3416382c6 0x1ce039814682cb 0x51a0c2c185028d 0x2d41674147830e) (w 0x1ec40d8376830f 0xd4400c835506b2 0x4142e44195802a 0x1774001851f0b8a)) (q (w 0xd541ac807b032a 0x65600c801506a2 0xd541ac852700f5 0x6542ec83510032) (w 0x73c2394019802a 0x65628983ce80f7 0x6240b28181028d 0x21a40208286828f)))) (q (q (q (w 0x9b413e803e8313 0x60c16e403f8166 0x3be2b880ee833b 0x12e04d804b012d) (w 0x1aca04bc0870b31 0x9ac0cf409b806e 0x6862938682833f 0x11c07a41a7881a)) (q (w 0x47c36240438086 0x322023c0a50176 0x6b627d84f70e46 0x5ce15781731001) (w 0x1cba0dac0eb0465 0xa12013c029004e 0x21dc2ad41b98a3e 0x87426a85cf01d2))) (q (q (w 0x904121837d03a6 0x5542718369118a 0x4400a41bd81ae 0x40c12b400b8016) (w 0x5605988448023 0x3400980170031 0x4e2088405001b 0x15c200bc02d0d0d)) (q (w 0xf5c25284770a12 0xb433e4103826e 0x19fa0e3c003037f 0x74e3498003005a) (w 0x37413888b30205 0x4da081c0b50a26 0x144c06e88b304e2 0x76e46b85e4826f)))))) (q (q (q (q (q (w 0x52634181490cf9 0x7be0f585630dc1 0x7f635a80810d85 0xd5a0ffc50b0be9) (w 0x147c0fe42018356 0x10cc25341fd810e 0x826209860c8407 0x11b2105c51f0739)) (q (w 0x12c04c80830112 0x20e29083928097 0x20a003c095000d 0xcf2044c51f062e) (w 0x1ba43d881cb086e 0x18d418a80d907de 0x226044820a8133 0x9e01387370fd5))) (q (q (w 0x147c04381fd0da1 0x1b0c1a686c48397 0x147c0e586b30d92 0x15ec04381d28397) (w 0x147c04482bf0396 0x7560ea80f28397 0x23c20fec7f70d85 0x82e22d80b9063e)) (q (w 0x836290841307a9 0x19a027c521009d 0xe0406f80e5110a 0x147c37e839281bf) (w 0x1d405540e58a42 0x201c2f640758242 0x3ac0bf8075010e 0x147c28780e50306)))) (q (q (q (w 0x72c198808907ce 0x83e044851f05da 0x181c08c81070181 0x151c07083fb0976) (w 0x143c0c1839306b6 0x147c107808705da 0x306290808901ca 0x854400829f0ff5)) (q (w 0x46628f81fc820f 0x22415f81d30182 0x1bc0b440c18182 0x32406580ab030a) (w 0x39408c40cb8246 0x39404482bf03a6 0x67400880ca81cb 0x7040c1854b0246))) (q (q (w 0x3941fd833109c6 0x14740e580890182 0x22618b86828023 0xec060c3fb046d) (w 0x32e0c1816b01d6 0x3a407b80a90951 0x1fec22c80d70aba 0xac03340e5842a)) (q (w 0x136c1ed40678b0e 0x21434a41698456 0x2be0578194810b 0x24a0c2c0030d35) (w 0x24e3f684ad1026 0x21c20cac1b90022 0x72e33e819d8f66 0x1b420fec3170d3d))))) (q (q (q (q (w 0x8340ca420f8126 0x147c225851f010e 0x13a208cc119032b 0x104c302851d01be) (w 0x4640e9851f0d86 0x7206fc1950d9a 0x37c27181198a3e 0x1bcc0d74195810e)) (q (w 0x167c22d87e102ea 0x5d628981551022 0x74290829b0725 0x37c27180870a3e) (w 0x20a0d7c1950592 0xa4445d40838a3e 0x14b413982c5083a 0x2c1e282630be2))) (q (q (w 0x83606f8543010e 0x1bcc2e7822d04b9 0x167c408845b09aa 0x1b540aa820d0da6) (w 0x14d40f081e90a3e 0x144c0d780df09c6 0x65404380110106 0xbd445441958a3a)) (q (w 0x28c2748175035a 0x1c23d83c30d6a 0x78428f8129012a 0x144c271853503e2) (w 0x152404381af03be 0x20c008819501be 0x37c29a81bc8107 0x138c04181188147)))) (q (q (q (w 0x42041c08701be 0x1b24290867f0146 0x3ca008c51d0106 0x20e10a88930406) (w 0xba051c3170d15 0x33c03085630622 0x10cc07980f901aa 0x33c0f741198a2a)) (q (w 0x184094c43301e6 0x5d607980f901aa 0x20a0cac4070019 0x20e0eb84e704ca) (w 0x1a5a0d6c1a90add 0x23dc43841af8112 0x7be19b8204837b 0x7c6040851f1005))) (q (q (w 0x7c4101c51f09dd 0x81621086ec83e3 0x9d207fc0ff02ad 0x836114822b024e) (w 0x146c24584b502f9 0x87620986de82fb 0x13d20f3c1e709d9 0x692110c3130632)) (q (w 0x2c29641a58016 0x2fe00580be8457 0x50a116c00b0d11 0x2c0c741438016) (w 0x2e005858e831f 0x10140c880bf01a5 0x2e005834281a7 0x6460a880db02f1))))))))) (q (q (q (q (q (q (q (q (w 0x32119c07902b1 0x32011c4070046 0x1bc00c423d8762 0x244375407380e6) (w 0x2334372423f8d82 0x90e01381068483 0x73e0e7863d110d 0x14543b187ab0485)) (q (w 0x41a121c1cf0742 0x9c0e782430402 0x9e40d86f70742 0x2a440b81b302cd) (w 0x14543b18229004a 0x6ac3894025842a 0x394013824082cf 0x6ce3ff838c804f))) (q (q (w 0x2dc05482070b0d 0x5d40cf826503ca 0x67e15186670eb6 0x6cc34185270509) (w 0x1dd40de4027804e 0x105c0f841b3804e 0x2ec05987f8837b 0x9e0d9802710e2)) (q (w 0x7e191801f0b59 0x147c3ba87e50db1 0xdc30341b3804e 0x147c01b8084839f) (w 0x147c0d98284810b 0x6ce2068027804e 0x81e00188cd0d41 0x80610087ab0449)))) (q (q (q (w 0x80410284e50b0d 0xadc19142018176 0x16b4100843b086a 0x1a3441a840f0aca) (w 0x18402c80f3005a 0x7ba100c0bb01f2 0x18410083910736 0x74c05d80f900b2)) (q (w 0x81c39580270a2a 0x1b3a0f7c1b3004e 0x2ec0ba4201833e 0x5d60d981ef0402) (w 0x1a520f7c02d0d41 0x5d436d8327033e 0xc9c34a4175804e 0x80610081d2840b))) (q (q (w 0x354030809f0271 0x2cc3ea80f9019e 0x184017409f8a2a 0xbe28a80f900b2) (w 0x4e603285370449 0x120419a822101f1 0x1541cd85030a52 0xba02ac4c50326)) (q (w 0x27c10080ff0176 0x1540cf84c5081a 0x4e405d8200805f 0x13140178167081a) (w 0x120a017c175004e 0x1b3a02ac48102b2 0x4e605d809f881a 0x1fec09481ef0d19))))) (q (q (q (q (w 0x4e407c805900c2 0xc016868c8253 0x9c017812882b3 0x4a620681d2805f) (w 0x1f9401781b301bd 0x37e00184be805f 0x5d601785230ddd 0x67e05d840d0d99)) (q (w 0x5d601781750961 0x6ce3ad80db0231 0x1a7c28f86f7033e 0x5d401386d901be) (w 0x9e01784af005e 0xbe46687ff0d05 0x2ec159878d07b5 0x2334343840d0cfe))) (q (q (w 0xbe0138331005e 0x5d6378851f0da9 0x1b6a00ec01d0db5 0x67e00886e503e2) (w 0x3940f7c85d0d01 0x1ffc36f402f805e 0x16bc293802e81cb 0xb433d869a83e3)) (q (w 0xe2400942018412 0x7c42928200840f 0x14c0a341f1805e 0x1f448880f90be6) (w 0x60428f83890072 0x1b6a029c3d302ca 0x67c029807d8a3a 0x1b6a029c33102ea)))) (q (q (q (w 0x60428e8165040e 0xbc0f8805302ea 0x1832017c7e5004e 0xbc19880fb037a) (w 0x6c34340538daa 0x6e02986df0402 0x1ebc034878f02c1 0x14e28a812d0892)) (q (w 0x1b0a0a3c5230035 0x14a0b0c17d082e 0x181c0b086d3119a 0xbc013814701f6) (w 0x148c0ba401b8036 0x211a0a3c01b00a7 0xbc0cf814701f6 0x1b6a017c01b0662))) (q (q (w 0xbc291800700ee 0x1f94013801b02ea 0x1a8428f8694800f 0x1b4428f86e48037) (w 0x10a43ae80f6805f 0x233a03bc0d90e06 0x68436840d98276 0x4da07dc8cd0ffe)) (q (w 0x104c00985fd06e6 0xb420681d30176 0x40a09bc0fb119a 0x111c009825906e6) (w 0x1c07d81370252 0x40e29381ee81f7 0x67c00a80f301ae 0x6c00e851f02b2)))))) (q (q (q (q (q (w 0x9c271833101f6 0x4de10a874c81f7 0x4ee13282170b95 0x51e00381b301f5) (w 0x7d418c80b90079 0x5862c385a30ac6 0xa7402286cb0589 0x2a405b8215039a)) (q (w 0x158c18c803c82cb 0x5842c541758b46 0x36e06d85a882c3 0x2ec333826502c2) (w 0x199a0bec0a9016e 0x3ec0a3817d04d6 0x7fc2414147800e 0x158c0e281c90af2))) (q (q (w 0x85444984a682fb 0x22240be82c88303 0x18408c81eb019e 0x145407980f900b2) (w 0x1860dc86e480b3 0x3ec003843300b1 0xb2c0d682c480b3 0x4242b183110ec6)) (q (w 0x33e28a82151126 0x67c099851f1089 0x7bc01f8331088e 0x33e05b80a9019e) (w 0x18416f851f0271 0x51c02c80bb019e 0x74a02cc00701f6 0x21c1e080cf806e)))) (q (q (q (w 0x138c04cc34d0132 0x1c01380590ed2 0x96a07dc87100b3 0xaa41b381fb07a2) (w 0x85c28a8319000a 0x66410840058a56 0x1e241b080d506ce 0x3dc0b0800510d6)) (q (w 0x64405480b70176 0x1ebc0ba400580d2 0x2ec03487d10b16 0x14e208cc0a9016e) (w 0xf423f853b0216 0x66411385a50a0e 0x18740bb882d0356 0x1409383ab0bc2))) (q (q (w 0x1a405b80bb0a2a 0x147c00a86ce800b 0x5605d84e3003a 0x7840bc403d800a) (w 0x2dc03481190fa2 0x99420140a98152 0xf605b803d0152 0x49c2f081e90029)) (q (w 0x9c07d8005007a 0xd3a002c059000e 0xa241b083bf0186 0x26418a886b0202) (w 0x1c02c800509c6 0xc142ca4005804e 0x1e42b883b1056 0x5627381b10e5d))))) (q (q (q (q (w 0x9ac28a816f11b1 0xf620a8194804f 0x18a02cc02d0db9 0x17f402885510222) (w 0x14633e86830d02 0x7ea031c21d0c19 0x9a411440998552 0x1132054c515042e)) (q (w 0x1fb4054858b1056 0x35407940c38166 0x2cc13087d481f7 0x42e20686b68203) (w 0x1b12088c2050da1 0xe940f3411983a6 0x184c20b86ce8273 0x5660ac86e4828f))) (q (q (w 0x8ea0b0c1110a3e 0x924340416f83ca 0xa431041758d2a 0x40437a8451015e) (w 0xa605d81870fd2 0x5a0bbc4b30db1 0x1ffc03140178006 0x92433f4063807e)) (q (w 0x1bf436741798d26 0x1a6c00b80e482fb 0xc40d86b6802f 0x18c00b40e58d22) (w 0x20d407d8008802f 0xee411e40098176 0x2363bf808c80c7 0x20ba00bc523002d)))) (q (q (q (w 0x14a08ac2a3022a 0x1a6200bc01707ca 0x442029c6850492 0x61e00b87e50ffe) (w 0x1ffc368803f04f5 0x61e00b87e5030e 0x12540c387e500f9 0x30c07f4017802e)) (q (w 0x13141f4802502ce 0x1ad2012c215039a 0x132409c407d8406 0x3440eb806b0b0e) (w 0x2a400a80f903aa 0x5605987d50202 0xf4c28f8025028e 0x4c403d8106804b))) (q (q (w 0x75c05c845b0556 0x942c688cd047e 0x1ffc08140258a3e 0x1400b802500d7) (w 0x147c466817c804b 0x2ec0b44025804a 0x9240f7407b8a2a 0x94061c7ff0036)) (q (w 0x5430340258a3e 0x5640d801d082e 0x5434087ff0265 0x560128005002e) (w 0x440ba86fd0d85 0x5e200ac025002a 0xdc00884c70e62 0x5600a83e5010e))))))) (q (q (q (q (q (q (w 0x54305803700d5 0xdc0428467002e 0x9541064025802a 0x2ec01487070b2e) (w 0x3b424386cf006a 0x145410a890d011e 0xf9406140298022 0x5401280290022)) (q (w 0x51201ac005002e 0xa401a839d0492 0x1400a80250022 0x9940c04015802e) (w 0xa741c28027058a 0x20c05d8146804b 0x147c35481d7004a 0x9ac1328136804b))) (q (q (w 0x4da013c2151126 0xb143b181a90526 0x145404180270596 0x73a013c2151126) (w 0x131a014c03f082e 0xa601480358022 0xa41f280250205 0x5600b80150ffe)) (q (w 0x9634881c70d6d 0x1a5c46682490d05 0x1e6a014c535081a 0x2ec28a87830b82) (w 0x14fc158815c80d7 0x82c267843b0f7e 0x15e42c085a700d6 0x8441a85630ab6)))) (q (q (q (w 0x2ec28a80f901f6 0xa408c88cd07ca 0x10c0c487e08043 0x21c06740298176) (w 0xa14041c11100d7 0x682010c021010b 0x120a047c40d01da 0x158c284858b09a2)) (q (w 0x1e3c09780af07ae 0x2a423e80f901f6 0x23c08c85150176 0x372054c021010a) (w 0xe0a057c0bb02ae 0x30e26881510562 0x14c24b84b500f5 0xaa429d84c50b1a))) (q (q (w 0x49c05782170a56 0x30c29a8025085e 0x23c08c80ed0152 0x44a029c021010a) (w 0x4b428c8225042e 0x46405d80a900a6 0x14540618085011e 0x58400d40218042)) (q (w 0x2141f2802100a7 0xc440eb85628043 0x139c0e68833008a 0x8410a829d02ca) (w 0x1d6c00781f8808b 0x17607c805d0546 0x15447884cf063d 0x42bf805c80f7))))) (q (q (q (q (w 0x609d85830b22 0x10c2b884530909 0x17d428582190ac6 0x162c2b085730002) (w 0x1d6a000c5150276 0x1ea000c00100ca 0x160c2be858b0b56 0x84022800080bb)) (q (w 0x1adc02386dc80cb 0x8433d80650f96 0x3d402087e0808f 0x6dc02e88690086) (w 0x116c01083e50276 0x1d1c17c84628083 0x145418882230b46 0x10405b866708b6))) (q (q (w 0x540108045008e 0x172020c005002e 0x116c0148045836e 0x2ec27f80270002) (w 0x841f280db0082 0x10600b8005002a 0x11622d813b0089 0x84142867b0f95)) (q (w 0x40148044808f 0x21c05d802701b6 0x540108041008e 0x1b62000c005002e) (w 0x15c0774027812a 0x9b40a686430a16 0x1aca014c5150166 0x103408a4041881a)))) (q (q (q (w 0x24010859d0342 0x26c35a40098042 0xa4209812a808b 0x2414280210186) (w 0x1400b80150002 0x147c04f86e48003 0x2402680348013 0x184c20986e48013)) (q (w 0x241e9803f0022 0x1400a80210002 0x1b40254001802e 0x1ad2002c0710032) (w 0x147c30340099016 0x4436740158c26 0x860df8690802f 0x108a014c57b0d29))) (q (q (w 0x18c002403f8022 0x11e2628172800b 0x5fc194806f0691 0x417f809d07ea) (w 0x68c003858a8097 0xe84262819307d2 0x105c050860280af 0x12c01b80090d6e)) (q (w 0xdc00480e5081a 0x3ac06c405d8096 0x122400f40638002 0x22ac05880a70856) (w 0x1fb402d80571076 0x1a7c1d084170bfe 0x16a00fc03707a6 0xfec0c18237014a)))))) (q (q (q (q (q (w 0x4075845d003e 0xfec0c1822e803f 0x4075869700af 0x1cac023869e80b7) (w 0x18c00f805b0006 0x6a00fc31700ba 0xdc18b801f00ae 0x1f2200fc00101d6)) (q (w 0x17f40f280070fba 0xe842278417099a 0x103434140578d16 0x15e01b81ef00ae) (w 0x7bc20688af0d05 0x18c293867d0d16 0x7e01b804b003e 0xf4c022817f0ead))) (q (q (w 0x12e000801f01d6 0x1b6418b87750109 0x7c01b804b00c6 0xb1438580f28097) (w 0x98c11580a502c6 0x63401981b50426 0x7c02581450abe 0x7e00083d301d6)) (q (w 0xdc178881b0011 0x8c46b85ee8013 0xbfc04e83f5014a 0x4206811f082a) (w 0x2600f80090216 0x294293802303b5 0x105417f809d07ea 0x1f2025c001023e)))) (q (q (q (w 0xf4c02086b7006e 0x2600f80090096 0x1f7c1cf81670769 0x1e446d877f100a) (w 0xb12020c4c503e6 0x1c14a87dd015a 0x416640078efe 0x9fc0a080148097)) (q (w 0x21c4052823504c6 0x12c3ff80390036 0x2428f803707a6 0x15a00ac001003e) (w 0x19e200dc81b0a4e 0x22bc34540578a4e 0x15c43880a50aaa 0x6e000881b0036))) (q (q (w 0x5400d877502ed 0x5600f8009006e 0xfec25e814305b9 0x1dcc004401b831e) (w 0x2600a81a7003e 0x1e01b8007108d 0x1c109854f0035 0x11400f881b028a)) (q (w 0x4004809107a6 0x1b6c027807e800f 0xf4c0488045000e 0x1e01b8009003e) (w 0x3cc0668717058d 0x84c2aa84bd014a 0x117429284950082 0x7c00386d907a6))))) (q (q (q (q (w 0x429a80370012 0x5440d8144802b 0x65c03340158012 0x181c12a826f0532) (w 0x105c40288770592 0xdc1e9821303e6 0xac12981e28037 0x138446284eb034a)) (q (w 0x14742a084950986 0xf40cb844d083a 0x8b41b584ab0c0e 0x6c0188547082e) (w 0x1b6c00f80070db2 0x40048037002a 0x1c2908144800f 0x2401b80150db6))) (q (q (w 0x1f62003c009009a 0x302004c001049e 0x560c187fb014a 0x1ffc0f7401b8002) (w 0x440b886ce803f 0xa04346402b810e 0x1b3a015c0110056 0xc600380111036)) (q (w 0x1c0158317003d 0x206c16686a0803f 0x400f80070022 0xac16686788057) (w 0x1a82015c001003e 0x44075881b002a 0x1bda00ac001000e 0xc400a881b0126)))) (q (q (q (w 0xac00f80070022 0x1d440385e4802b 0x1a2c075817f0306 0x19e4223802b0292) (w 0x40038015003e 0x19fc015868b0126 0x8ba00ac015000e 0x4118401f8002)) (q (w 0xc600084bc8057 0x8da01ec0010469 0x406340418002 0x13600083fa808b) (w 0x157a027c0010a89 0x413b40578002 0x176000880880b7 0x15aa032c0010a5d))) (q (q (w 0x42b640678002 0x1be000819a80db 0x702038c00101c5 0x425d40758002) (w 0x1f600080ea80f7 0x60a03fc00101c1 0x406240858002 0x246000813e811f)) (q (w 0x56a049c0010319 0x401940958002 0x600080ca8067 0x5400881050dc9) (w 0x12c34b409b800e 0x5437180150136 0x13c0ec81a48097 0x1534004813d0d4a)))))))) (q (q (q (q (q (q (q (w 0x53c21d88608013 0x17c3af883302a6 0x35c15785591032 0x464029804f821a) (w 0x18c1f28317002a 0x25c014409b800e 0x26c0038011098e 0x7f404bc04b062e)) (q (w 0xc34f409b857e 0x12e04b804b0136 0x18e02580630d15 0x19fc20980090395) (w 0x12c341868b000e 0x222004c063002a 0x21400f404b802a 0x12c34b8063809a))) (q (q (w 0x1b7a025c01500fa 0x2262ac81550a46 0x1c27880150096 0x11c004404b802a) (w 0x6142128008812f 0x25e291804b012e 0xa204dc0070b31 0x1c04d8087020a)) (q (w 0x14a025c0970096 0x25e0258015062e 0x25a04dc0110db5 0x1c0258017010e) (w 0x7b40f282448097 0x183c3ad82a30876 0x1f40314097898a 0x18c04b867880c7)))) (q (q (q (w 0x2419885230d0e 0x18e02583e503de 0x131408e8233001d 0x5ac01d803c801f) (w 0x794131800f0d0e 0x1d6c151866703da 0x12c003800900fa 0x12c00a821e801f)) (q (w 0x194c18c84808077 0x131401d87b30572 0x3c33c80010d0e 0x138c28980150d06) (w 0x19f4003867f0012 0x12c0f780630096 0x207c004400187ca 0x12c0f740098002))) (q (q (w 0x26004800f87ca 0xcc407e841100a1 0x744009403b8d06 0xee01d87b30027) (w 0x3c01ec53507ca 0x2433c80070cfe 0x2600a804b0d06 0x1a0c00084130339)) (q (w 0x19fc004867d002a 0x12c1c980070096 0x262938001800e 0x98c00386670069) (w 0x3e00480010066 0x400380570739 0x3e004800f00fa 0x16ba00ac007007d))))) (q (q (q (q (w 0x9e0048117004e 0x1c01380150135 0xd4007881f0012 0x62a013c009000e) (w 0x1b62019c001000e 0x149c34a86d100e2 0xfe013800f0002 0x3c01f8527041d)) (q (w 0xa2019c0330002 0xcc01380070012 0x23f404580748013 0x1b2434980f10062) (w 0x9c0008525000e 0x3e0048087001e 0x3c1ce802d0001 0x9c003800907ca))) (q (q (w 0x400a80088003 0x1e3ff81ae8003 0x2f41b184350b8d 0xbcc2dc842106f6) (w 0x5ec02e805b0386 0x1dfc438866701aa 0x1a43d3851101ee 0x1ffc29386d08013)) (q (w 0x7dc0464007800e 0x56433800f8546 0x5b42d6831f0fc1 0x2e423288550aca) (w 0x134c17a848d08b6 0x10d42e885b30132 0x20d43ed800f0876 0x1f04289881f0eb6)))) (q (q (q (w 0x102007c0150efe 0x5600c80450122 0x35c07980a5011d 0x662938683010a) (w 0x6200ac06d0029 0x194003c0070ffe 0x1c04480198002 0xd1a003c0190342)) (q (w 0x2fc0068091075e 0x32420c84090156 0x21403380730246 0x86c073400d8002) (w 0x15dc26584350a16 0x200402f815f0e2a 0x35c15781731032 0x1dc437940198a26))) (q (q (w 0x1c2d7402785ee 0x11d2014c281000f 0xf0400340318002 0x32400540078052) (w 0x420683f7077a 0xc18b86988017 0x34a014c001000e 0x4a019c0c905aa)) (q (w 0x149c3694013816a 0xa600080290d0a 0xa601483e50061 0x19fa018c033000d) (w 0xce003840d0a4e 0xc6019800f0061 0x19f4019c0950639 0x1034293867f0f1a)))))) (q (q (q (q (q (w 0xc40008029000e 0x1aca01fc029062e 0x1c206800f0012 0xfc01483170062) (w 0x1c027800a8063 0x1c206803103a6 0x15e4175806e8017 0x294034856307c6)) (q (w 0x3a407b88330a16 0x35c15782670ff6 0x1444084800707e6 0xfe00384470232) (w 0xfc133850d0ef5 0xc40038447004a 0x1a005c00b0052 0x18b201fc0310252))) (q (q (w 0x18b2009c0070026 0xa400980211166 0xb401d4013800e 0x4c00384470a6a) (w 0xee018800b007e 0x84459802d0639 0xc400380130076 0x2e01f80290016)) (q (w 0x4e00583170d29 0x4c010c2bf0221 0x4e0058007088e 0x12ac26181250ec9) (w 0x98c45b84f9003e 0xa8c3ad866703be 0x144400383bd0a9a 0xb7a016c0930192)))) (q (q (q (w 0x1a040168007001e 0x2943dd82de801f 0x24c00f802b024a 0x1ad40038681120a) (w 0xa40058013001e 0x7c08d8008803f 0x4c014800f0d6a 0x8400586950016)) (q (w 0x2600384470016 0x2436c85270146 0x2c06f869e8017 0x45c004c0070012) (w 0x2403580068017 0x109434240098016 0x22005c0010012 0x3e4068331012e))) (q (q (w 0x52c03c816f00a9 0x1a009c4c508b6 0xcc003401f881a 0x19f400f867f0f1a) (w 0x40058317001e 0x22005c009103e 0x149c005400f8026 0x2c18b86808017)) (q (w 0x3c29286d48027 0x4c11c800b0da6 0x2e004881f0002 0x1a6402c80030d09) (w 0x22007c001088e 0x1f343ef4013808e 0x154404c857f038a 0x1240098679009a))))) (q (q (q (q (w 0x13140a587510f7e 0x24003800b001e 0x7e005872c8027 0x4c00f8003000d) (w 0x2c1028013101a 0x1c1028527000e 0x6409440038016 0x2c00780090006)) (q (w 0x111c01e4013800e 0x1a00cc679000e 0x10c3e1401f8826 0x7c3d9870d004e) (w 0x21543c481350736 0x64012878d00d2 0x111c28880130252 0x3c0048003040a))) (q (q (w 0xe00080070016 0x1c00585270409 0x45c03540038006 0x7ba001c003000e) (w 0x1e01b8003062e 0x1c00883170d19 0xc09940078006 0x260038527006e)) (q (w 0x4404385270db5 0x1c00480170017 0xe400d40078006 0xc00386a10d1a) (w 0x1a8400680348013 0x184c00183d3000e 0x3600186f706b6 0x34007c0810d81)))) (q (q (q (w 0x12006c0030d1a 0x17cc090810f0812 0x184c0428067100e 0x1c350868d06b6) (w 0x3c001800d09c6 0x1a840ac80030012 0x15a002c003000e 0x1400386a10072)) (q (w 0x2c00240098006 0x16001800907a6 0x1428f80370039 0x260018007002e) (w 0x147c00b800703b9 0x17b2005c003000a 0xf7c0dd88070046 0x13403d807f002a))) (q (q (w 0x214002851f09c6 0x2400b86b50002 0xc00580050a3e 0x260018017006e) (w 0x147c00380770039 0x243ba8003000a 0x2400180608013 0x147c00480070106)) (q (w 0xf4c0084009800a 0xba002c0050012 0xc002800100ca 0xc00b840d006e) (w 0x21c03280528013 0x400180050012 0xe 0x0))))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h110 h122 h123 h126 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2755309 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1217,(R u110 (R u101 Z2304 101) 110),Z3948⟩,⟨Z284,Z1537,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4055⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),Z1753,(R u57 Z2918 57),(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨Z1035,(R u37 Z1972 37),Z3505,Z1035⟩⟩,⟨⟨(R u1 Z38 1),Z1288,Z2385,Z3987⟩,⟨(R u1 Z414 1),Z1562,(R Z2695 u124 124),Z4078⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1788 u33 33),(R u123 (R u121 Z3038 121) 123),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1069 85),Z2028,Z3635,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2413,Z4006⟩,⟨Z491,(R (R (R Z1627 u16 16) u28 28) u160 160),Z2802,Z4113⟩,⟨Z924,Z1864,(R Z3261 u125 125),Z924⟩,⟨(R u85 Z1109 85),Z2056,Z3696,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1496 u89 89) u125 125),(R (R Z2562 u52 52) u178 178),Z4029⟩,⟨Z528,Z1656,Z2852,Z4136⟩,⟨Z962,(R u37 Z1906 37),Z3323,Z962⟩,⟨Z1187,(R u110 Z2161 110),Z3898,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1223,(R u126 (R u110 Z2365 110) 126),Z3952⟩,⟨Z333,(R u126 Z1541 126),(R Z2643 u113 113),Z4060⟩,⟨(R u15 Z740 15),Z1761,(R u57 Z2926 57),(R u15 Z740 15)⟩,⟨Z1039,(R u101 Z1998 101),Z3522,Z1039⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1311 u28 28) u154 154),(R u15 Z2389 15),Z3993⟩,⟨(R u12 Z462 12),(R u15 Z1569 15),(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨Z896,Z1800,(R u57 Z3117 57),Z896⟩,⟨(R u21 Z1077 21),Z2034,Z3645,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1421,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4015⟩,⟨(R Z506 u76 76),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2813,Z4117⟩,⟨Z932,Z1868,Z3298,Z932⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),Z3811,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z161 12),Z1506,Z2579,Z4039⟩,⟨Z558,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4143⟩,⟨Z988,(R u110 (R u101 Z1936 101) 110),Z3351,Z988⟩,⟨Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3906,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1228,(R u126 (R u110 Z2369 110) 126),Z3957⟩,⟨(R (R Z378 u16 16) u136 136),Z1553,Z2679,Z4067⟩,⟨Z819,Z1770,(R u60 (R u57 Z2948 57) 60),Z819⟩,⟨(R u21 Z1045 21),Z2017,Z3546,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1337 u89 89) u122 122),Z2394,Z3997⟩,⟨(R u12 Z470 12),(R u15 Z1573 15),(R (R Z2777 u53 53) u62 62),Z4102⟩,⟨Z901,Z1818,(R u126 (R u110 Z3204 110) 126),Z901⟩,⟨(R u21 Z1081 21),Z2044,Z3663,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1445 u76 76) u124 124),(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z4019⟩,⟨(R u12 Z515 12),Z1641,Z2824,Z4124⟩,⟨Z943,(R u101 Z1890 101),(R u126 Z3306 126),Z943⟩,⟨(R u21 Z1143 21),(R Z2086 u33 33),Z3821,(R u21 Z1143 21)⟩⟩,⟨⟨Z180,Z1517,(R (R Z2589 u113 113) u122 122),Z4043⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1727,Z2906,Z4153⟩,⟨Z995,(R u101 Z1941 101),Z3417,Z995⟩,⟨Z1199,(R Z2218 u105 105),Z3913,Z1199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1245 57),(R u126 (R u110 Z2375 110) 126),Z3983⟩,⟨Z404,Z1558,Z2686,Z4071⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,(R u57 Z2955 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1062 85),Z2022,Z3602,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R u15 Z2401 15),Z4001⟩,⟨(R u12 Z474 12),Z1586,(R u126 Z2793 126),Z4106⟩,⟨Z908,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),Z908⟩,⟨(R u85 Z1104 85),Z2050,Z3689,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u21 Z1455 21),Z2486,Z4024⟩,⟨(R u15 (R u12 Z519 12) 15),Z1650,Z2838,Z4129⟩,⟨Z954,(R u101 Z1898 101),Z3318,Z954⟩,⟨(R u85 Z1159 85),(R (R Z2141 u44 44) u170 170),Z3866,(R u85 Z1159 85)⟩⟩,⟨⟨Z258,Z1527,Z2594,Z4050⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1734 u33 33),Z2910,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z3495,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1205,(R (R Z2274 u76 76) u124 124),Z3943,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1219,(R u110 Z2356 110),Z3949⟩,⟨Z288,Z1538,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4056⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z1755,(R u57 Z2923 57),(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨Z1036,(R u101 Z1986 101),Z3517,Z1036⟩⟩,⟨⟨(R u1 Z39 1),Z1305,(R u15 Z2386 15),Z3988⟩,⟨(R u65 Z434 65),(R u15 Z1563 15),(R Z2697 u124 124),Z4080⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1791 u33 33),(R u123 (R u121 Z3039 121) 123),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1073 85),Z2029,Z3639,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2416,Z4008⟩,⟨Z495,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2806,Z4114⟩,⟨Z927,Z1865,(R u126 Z3292 126),Z927⟩,⟨Z1129,Z2057,Z3703,Z1129⟩⟩,⟨⟨(R u12 Z158 12),Z1500,(R (R Z2563 u52 52) u178 178),Z4033⟩,⟨(R u15 Z531 15),Z1657,Z2859,Z4137⟩,⟨Z967,(R u37 Z1908 37),Z3325,Z967⟩,⟨Z1189,(R (R Z2167 u105 105) u122 122),Z3899,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1225,(R u110 Z2366 110),Z3953⟩,⟨Z336,(R u126 Z1542 126),Z2674,Z4061⟩,⟨(R u15 Z743 15),Z1762,(R u57 Z2927 57),(R u15 Z743 15)⟩,⟨Z1040,(R u101 Z1999 101),Z3524,Z1040⟩⟩,⟨⟨(R Z61 u130 130),(R (R Z1312 u28 28) u154 154),Z2390,Z3994⟩,⟨(R u12 Z463 12),(R u15 Z1570 15),Z2753,Z4088⟩,⟨Z897,Z1808,(R u57 Z3118 57),Z897⟩,⟨(R u21 Z1078 21),Z2035,Z3649,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1422,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176),Z4016⟩,⟨(R Z507 u76 76),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2814,Z4119⟩,⟨Z933,Z1869,Z3299,Z933⟩,⟨(R u21 Z1140 21),(R u57 Z2074 57),Z3816,(R u21 Z1140 21)⟩⟩,⟨⟨Z164,Z1511,Z2583,Z4040⟩,⟨(R (R Z559 u76 76) u79 79),Z1712,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4147⟩,⟨Z989,(R u101 Z1937 101),Z3375,Z989⟩,⟨Z1195,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3907,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1231,(R u126 (R u110 Z2371 110) 126),Z3960⟩,⟨(R (R Z379 u16 16) u136 136),Z1554,Z2680,Z4068⟩,⟨Z823,Z1771,(R u60 (R u57 Z2949 57) 60),Z823⟩,⟨(R u21 Z1049 21),Z2018,Z3550,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1338 u89 89) u122 122),(R u15 Z2395 15),Z3998⟩,⟨(R u12 Z471 12),Z1580,(R (R Z2778 u53 53) u62 62),Z4103⟩,⟨Z903,Z1819,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z903⟩,⟨(R u21 Z1083 21),Z2045,Z3665,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,Z1447,(R u110 Z2465 110),Z4021⟩,⟨(R u12 Z516 12),Z1643,(R Z2829 u53 53),Z4125⟩,⟨Z944,(R u101 Z1892 101),Z3310,Z944⟩,⟨(R u21 Z1144 21),Z2117,Z3823,(R u21 Z1144 21)⟩⟩,⟨⟨Z183,(R Z1523 u62 62),(R (R Z2591 u113 113) u122 122),Z4045⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1728,Z2907,Z4155⟩,⟨Z1001,Z1958,Z3488,Z1001⟩,⟨Z1200,Z2250,Z3917,Z1200⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1248 57),(R u110 Z2377 110),Z3984⟩,⟨Z405,(R u15 Z1559 15),Z2689,Z4072⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R u57 Z2956 57),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1064 85),Z2023,Z3613,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1358,(R u15 Z2402 15),Z4002⟩,⟨(R u12 Z475 12),Z1588,(R u126 Z2794 126),Z4107⟩,⟨Z920,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),Z920⟩,⟨(R u85 Z1106 85),Z2051,Z3690,(R u85 Z1106 85)⟩⟩,⟨⟨Z151,(R u21 Z1458 21),(R u57 Z2490 57),Z4025⟩,⟨(R u12 Z520 12),Z1653,Z2840,Z4132⟩,⟨Z956,(R u101 Z1901 101),Z3319,Z956⟩,⟨(R u85 Z1166 85),(R (R (R Z2143 u44 44) u46 46) u170 170),Z3868,(R u85 Z1166 85)⟩⟩,⟨⟨Z262,Z1529,Z2606,Z4052⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1735 u33 33),Z2911,(R (R Z666 u69 69) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3496,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1206,(R u37 Z2287 37),Z3944,Z1206⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1221,(R u126 (R u110 Z2358 110) 126),Z3950⟩,⟨(R Z298 u69 69),(R u126 Z1539 126),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4057⟩,⟨(R (R (R Z697 u16 16) u46 46) u142 142),Z1758,(R u57 Z2924 57),(R (R (R Z697 u16 16) u46 46) u142 142)⟩,⟨Z1037,(R u101 Z1987 101),Z3519,Z1037⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1309 u28 28) u154 154),Z2387,Z3990⟩,⟨Z459,(R u15 Z1565 15),(R Z2698 u124 124),Z4082⟩,⟨Z883,Z1796,(R u123 (R u121 Z3040 121) 123),Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,Z3641,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u123 Z1387 123),(R Z2430 u79 79),Z4009⟩,⟨Z502,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2811,Z4115⟩,⟨Z929,Z1866,(R u126 Z3293 126),Z929⟩,⟨(R u21 Z1130 21),Z2059,Z3756,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1501,(R (R Z2565 u52 52) u178 178),Z4034⟩,⟨Z532,Z1658,Z2869,Z4140⟩,⟨Z971,(R u37 Z1911 37),Z3327,Z971⟩,⟨Z1191,Z2170,Z3902,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1226,(R u126 (R u110 Z2367 110) 126),Z3954⟩,⟨Z353,(R u126 Z1544 126),Z2676,Z4064⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1763,(R u57 Z2928 57),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨Z1041,Z2011,Z3525,Z1041⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1314 u28 28) u154 154),(R u15 Z2391 15),Z3995⟩,⟨Z465,Z1571,Z2765,Z4090⟩,⟨Z898,Z1809,(R (R Z3129 u53 53) u62 62),Z898⟩,⟨(R u21 Z1079 21),Z2042,Z3651,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1425,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z4017⟩,⟨Z512,Z1634,Z2815,Z4120⟩,⟨Z936,Z1870,(R u126 Z3304 126),Z936⟩,⟨(R u21 Z1141 21),(R u57 Z2076 57),Z3817,(R u21 Z1141 21)⟩⟩,⟨⟨Z174,Z1512,Z2586,Z4041⟩,⟨(R u12 Z567 12),Z1723,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4149⟩,⟨Z990,(R u101 Z1938 101),Z3380,Z990⟩,⟨Z1197,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3908,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1239 57),(R u126 (R u110 Z2372 110) 126),Z3981⟩,⟨Z402,(R u15 Z1556 15),Z2683,Z4069⟩,⟨(R (R Z825 u76 76) u79 79),Z1773,(R u60 (R u57 Z2950 57) 60),(R (R Z825 u76 76) u79 79)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2019,Z3560,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1339 u89 89) u122 122),(R u15 Z2398 15),Z3999⟩,⟨(R u12 Z472 12),Z1583,(R u126 Z2790 126),Z4104⟩,⟨Z904,Z1825,Z3211,Z904⟩,⟨(R u21 Z1085 21),Z2046,Z3668,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1449 21),(R u110 Z2472 110),Z4022⟩,⟨(R u15 (R u12 Z517 12) 15),Z1647,(R Z2830 u53 53),Z4126⟩,⟨Z945,(R u101 Z1894 101),(R Z3315 u124 124),Z945⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u46 46) u170 170),Z3825,(R Z1154 u151 151)⟩⟩,⟨⟨Z186,(R Z1524 u62 62),(R (R Z2592 u113 113) u122 122),Z4046⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1729,Z2908,Z4161⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z3491,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1201,Z2251,Z3941,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1251 57),Z2382,Z3985⟩,⟨Z406,Z1560,Z2692,Z4074⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R u123 (R u121 Z3036 121) 123),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1065 85),Z2024,Z3632,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2409,Z4003⟩,⟨Z478,(R Z1605 u79 79),(R u126 Z2796 126),Z4109⟩,⟨Z922,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),Z922⟩,⟨(R u85 Z1107 85),Z2054,Z3691,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1462 21),Z2541,Z4026⟩,⟨(R u12 Z521 12),Z1654,Z2841,Z4133⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),Z3321,Z957⟩,⟨Z1180,(R u110 Z2154 110),Z3872,Z1180⟩⟩,⟨⟨(R Z270 u5 5),(R u126 Z1530 126),Z2610,Z4053⟩,⟨Z671,(R Z1737 u33 33),(R u57 Z2915 57),Z671⟩,⟨Z1028,(R u37 Z1970 37),Z3500,Z1028⟩,⟨Z1213,(R u37 Z2290 37),Z3945,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R u126 (R u110 Z2361 110) 126),Z3951⟩,⟨(R Z323 u5 5),Z1540,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4058⟩,⟨(R u110 Z710 110),Z1760,(R u57 Z2925 57),(R u110 Z710 110)⟩,⟨Z1038,(R u101 Z1996 101),Z3521,Z1038⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1310 u28 28) u154 154),Z2388,Z3992⟩,⟨(R u12 Z460 12),Z1566,(R u101 (R u85 Z2736 85) 101),Z4084⟩,⟨Z894,Z1798,(R u123 (R u121 Z3041 121) 123),Z894⟩,⟨Z1076,Z2033,Z3644,Z1076⟩⟩,⟨⟨(R u1 Z103 1),(R Z1388 u89 89),Z2435,Z4010⟩,⟨Z505,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2812,Z4116⟩,⟨Z930,Z1867,(R u126 Z3294 126),Z930⟩,⟨(R u21 Z1131 21),(R u57 Z2067 57),Z3810,(R u21 Z1131 21)⟩⟩,⟨⟨Z160,Z1503,(R (R Z2567 u52 52) u178 178),Z4037⟩,⟨Z554,(R u101 (R u65 Z1692 65) 101),Z2875,Z4141⟩,⟨Z986,(R u37 Z1912 37),Z3328,Z986⟩,⟨Z1192,Z2188,Z3905,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,(R u110 Z2368 110),Z3956⟩,⟨Z372,(R u126 Z1545 126),Z2677,Z4066⟩,⟨Z817,Z1765,(R (R (R u57 Z2929 57) u59 59) u185 185),Z817⟩,⟨(R u21 Z1044 21),Z2016,Z3545,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1336 u89 89) u122 122),(R u15 Z2392 15),Z3996⟩,⟨Z469,(R u15 Z1572 15),Z2766,Z4096⟩,⟨Z899,Z1814,(R u126 (R u110 Z3198 110) 126),Z899⟩,⟨(R u21 Z1080 21),Z2043,Z3661,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1431,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4018⟩,⟨(R u15 (R u12 Z513 12) 15),Z1635,Z2823,Z4123⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z3305 126),Z941⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),Z3820,(R u21 Z1142 21)⟩⟩,⟨⟨Z177,Z1514,(R (R Z2588 u113 113) u122 122),Z4042⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1726,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4150⟩,⟨Z992,(R u110 (R u101 Z1939 101) 110),Z3385,Z992⟩,⟨Z1198,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3909,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1242 57),(R u126 (R u110 Z2374 110) 126),Z3982⟩,⟨Z403,Z1557,Z2685,Z4070⟩,⟨Z830,Z1774,(R u57 Z2954 57),Z830⟩,⟨(R u85 Z1060 85),Z2021,Z3598,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1340 u122 122),(R u15 Z2400 15),Z4000⟩,⟨(R u12 Z473 12),Z1584,Z2792,Z4105⟩,⟨Z906,Z1831,Z3231,Z906⟩,⟨(R Z1102 u150 150),Z2048,Z3670,(R Z1102 u150 150)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1452 21),(R u110 Z2474 110),Z4023⟩,⟨(R u15 (R u12 Z518 12) 15),Z1649,Z2837,Z4128⟩,⟨Z946,(R u101 Z1896 101),Z3317,Z946⟩,⟨(R u85 Z1157 85),(R (R (R Z2140 u44 44) u46 46) u170 170),Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z188 u76 76),(R Z1525 u62 62),(R Z2593 u122 122),Z4049⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1732,Z2909,Z4164⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z3493,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1204,Z2254,Z3942,Z1204⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1256,Z2383,Z3986⟩,⟨(R u1 Z408 1),(R u15 Z1561 15),(R Z2694 u124 124),Z4075⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1787 u33 33),(R u123 (R u121 Z3037 121) 123),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1068 85),Z2025,Z3633,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2411,Z4004⟩,⟨Z484,Z1606,(R u126 Z2797 126),Z4110⟩,⟨Z923,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),Z923⟩,⟨(R u85 Z1108 85),Z2055,Z3694,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1475 85),Z2560,Z4027⟩,⟨(R u12 Z522 12),Z1655,Z2842,Z4134⟩,⟨Z959,Z1905,Z3322,Z959⟩,⟨Z1182,(R u110 Z2156 110),Z3896,Z1182⟩⟩,⟨⟨(R Z271 u5 5),(R u126 Z1533 126),Z2613,Z4054⟩,⟨Z688,Z1752,(R u57 Z2916 57),Z688⟩,⟨Z1034,(R u37 Z1971 37),Z3501,Z1034⟩,⟨Z1216,(R u37 Z2291 37),Z3946,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
