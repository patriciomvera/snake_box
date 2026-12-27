import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2719866 : Store4 := (node (node (node (node (node (lf 286739) (lf 105015642742935) (lf 1810525) (lf 141303352131776)) (node (lf 1269787) (lf 8523341883) (lf 9445746397715736690848) (lf 3342703)) (node (lf 8486322024707362447522) (lf 647245) (lf 132507057627309) (lf 1597608)) (node (lf 12819226767) (lf 132506252353741) (lf 2056403) (lf 139653010145376))) (node (node (lf 10134610055) (lf 4094124083) (lf 1826911) (lf 3227941)) (node (lf 4160962574) (lf 35738289143856) (lf 130307766132933) (lf 15436218470)) (node (lf 1044936280432255140) (lf 7315529805) (lf 140203907735783) (lf 126455917625396)) (node (lf 97318390276241) (lf 14698602707) (lf 7986798679) (lf 97318390276241))) (node (node (lf 918828892453707908) (lf 4094124085) (lf 8523604047) (lf 3178813)) (node (lf 1351843) (lf 9445602263833815416992) (lf 131407277777095) (lf 15771861020)) (node (lf 3288703013) (lf 5436465223) (lf 62129789829200) (lf 117660629778496)) (node (lf 3691405331) (lf 531476438915366982) (lf 8188166236) (lf 3691405331))) (node (node (lf 417811) (lf 106115557073053) (lf 6510313552) (lf 3211601)) (node (lf 125906229436549) (lf 5839118407) (lf 131957033566376) (lf 14362632278)) (node (lf 1433647) (lf 16040845519) (lf 9445818463007429755056) (lf 15034122336)) (node (lf 846777897163571364) (lf 15034163414) (lf 140204578824415) (lf 846777897163571364)))) (node (node (node (lf 1335429) (lf 855785096552431766) (lf 6510321741) (lf 3227907)) (node (lf 120409073885339) (lf 8523341871) (lf 15504023779) (lf 10470162460)) (node (lf 128104447402149) (lf 1679555) (lf 1067481769849749676) (lf 15302197348)) (node (lf 1450033) (lf 1080987069898670284) (lf 1728691) (lf 139653278580836))) (node (node (lf 13355901063) (lf 12819341499) (lf 53332690001999) (lf 3227943)) (node (lf 106113677893777) (lf 141300197744829) (lf 9003074085041039229092) (lf 10469269532)) (node (lf 1342104577880981538) (lf 14027432133) (lf 140203907735727) (lf 105565330604086)) (node (lf 132503030833297) (lf 121510599237829) (lf 1040507) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 35738221912093) (lf 123710025162959) (lf 3227973)) (node (lf 1351717) (lf 1859779) (lf 1071984270166999238) (lf 1376419)) (node (lf 7315234853) (lf 7449731143) (lf 132507192107185) (lf 15772155968)) (node (lf 12550856883) (lf 64877494984774) (lf 7248511036) (lf 12550856883))) (node (node (lf 14161207443) (lf 1564735) (lf 141302345490649) (lf 3244381)) (node (lf 1368103) (lf 1468229559387799623) (lf 2056427) (lf 15302156388)) (node (lf 7449485359) (lf 1712209) (lf 1007715) (lf 16107864176)) (node (lf 1098981675319574692) (lf 6241869907) (lf 1153061709118554334) (lf 1098981675319574692)))) (node (node (node (lf 1597575) (lf 106115288719529) (lf 12839366271999406604316) (lf 3326211)) (node (lf 4093878299) (lf 140200686117047) (lf 55531981545509) (lf 12080775220)) (node (lf 128104984289445) (lf 1794255) (lf 62129856897071) (lf 17047027838)) (node (lf 1369155862660497452) (lf 1080987069898653840) (lf 16443416757) (lf 16108052592))) (node (node (lf 95117487743109) (lf 16845889723) (lf 6510338127) (lf 3195179)) (node (lf 105563922071696) (lf 106115557171377) (lf 9003074085041038983332) (lf 100066027552796)) (node (lf 1925293) (lf 14832738501) (lf 140203773255855) (lf 123157516910646)) (node (lf 132504104607889) (lf 9003002018649834406084) (lf 8523833403) (lf 132504104607889))) (node (node (lf 792721505079378060) (lf 4094074909) (lf 140202699579599) (lf 3227975)) (node (lf 99517413531813) (lf 125908377247941) (lf 1071983720075411622) (lf 12215148598)) (node (lf 15906250925) (lf 4058707078566841466894) (lf 132507057856721) (lf 14362894422)) (node (lf 1482805) (lf 122609976533143) (lf 572024230805094462) (lf 1482805))) (node (node (lf 237587) (lf 35738356211759) (lf 141302345474265) (lf 3342687)) (node (lf 96218610196615) (lf 963883583311200390) (lf 62129722662957) (lf 1925283)) (node (lf 7449600047) (lf 6510223437) (lf 811059) (lf 126458199326806)) (node (lf 531458844581576742) (lf 14967087323) (lf 1148555359906676926) (lf 531458844581576742)))) (node (node (node (lf 11074117765) (lf 105565532897448) (lf 123709890928845) (lf 3326223)) (node (lf 990895282853224602) (lf 864796144299327662) (lf 55531914428452) (lf 1736848)) (node (lf 8560118009301034123428) (lf 1053962173398220994) (lf 69826438291503) (lf 14228553780)) (node (lf 106114751783057) (lf 1522266157846519826) (lf 974903) (lf 106114751783057))) (node (node (lf 95118293049477) (lf 1548349) (lf 8523604059) (lf 3178801)) (node (lf 303139) (lf 9445602264933595545776) (lf 531485236082262086) (lf 117658213859356)) (node (lf 1532067) (lf 14832738445) (lf 1974385) (lf 131953610063926)) (node (lf 3691421747) (lf 1098999269653364932) (lf 1144052309766652090) (lf 3691421747))) (node (node (lf 936845490254913678) (lf 106115557187741) (lf 53332690051153) (lf 3244363)) (node (lf 125906229469349) (lf 954875284410613892) (lf 132506789388457) (lf 1597603)) (node (lf 12684992653) (lf 14027448463) (lf 9445818464107210014896) (lf 1925315)) (node (lf 32988906012708) (lf 999917878962077846) (lf 141304358985967) (lf 32988906012708))) (node (node (lf 118209782145171) (lf 69823350956079) (lf 9445746397716005191888) (lf 3211631)) (node (lf 127004935774343) (lf 581701) (lf 7315693613) (lf 17046986878)) (node (lf 16040468655) (lf 12396716473473078771788) (lf 2007267) (lf 125359358771296)) (node (lf 105015777091751) (lf 14967070875) (lf 141303419248833) (lf 105015777091751))))) (node (node (node (node (lf 17314365458) (lf 855785096552530086) (lf 6510321755) (lf 3162371)) (node (lf 6107144219) (lf 4228309039) (lf 9445746396616225063072) (lf 3252619)) (node (lf 8486285992611741450374) (lf 745549) (lf 130307497500845) (lf 1736872)) (node (lf 16040583343) (lf 123709085556881) (lf 2056371) (lf 126459138850916))) (node (node (lf 11208351879) (lf 8254890043) (lf 53332690034775) (lf 3309861)) (node (lf 6308446222) (lf 4362584124) (lf 128108474179749) (lf 1925264)) (node (lf 385069) (lf 6241755205) (lf 132507192058063) (lf 15772057652)) (node (lf 132503030833321) (lf 14430134419) (lf 7986798647) (lf 132503030833321))) (node (node (lf 1171471) (lf 4094124061) (lf 105785658228184424664186958) (lf 3244349)) (node (lf 1368227) (lf 1614019) (lf 131407277777063) (lf 131951865233436)) (node (lf 4094042157) (lf 6376005711) (lf 62129789829168) (lf 123158187999296)) (node (lf 12282405043) (lf 51682885648454) (lf 8188166204) (lf 12282405043))) (node (node (lf 679955) (lf 103915996946589) (lf 123710025212121) (lf 3227987)) (node (lf 6641602578041397330052) (lf 6912860231) (lf 1941739) (lf 15033172003)) (node (lf 3288719399) (lf 14966972559) (lf 1007735) (lf 15302557796)) (node (lf 9002857885867424759972) (lf 15034163412) (lf 140204578824383) (lf 9002857885867424759972)))) (node (node (node (lf 1597573) (lf 855784546461073558) (lf 53332555702301) (lf 3252619)) (node (lf 119859250954395) (lf 106115691405495) (lf 8634112179769926238370) (lf 1179683)) (node (lf 128104984289447) (lf 1794253) (lf 1957999) (lf 15436415078)) (node (lf 62126769446959) (lf 1008921229322190992) (lf 1126034062429536434) (lf 15772467302))) (node (node (lf 13356032135) (lf 12685107355) (lf 69825498701911) (lf 3309863)) (node (lf 123705863938193) (lf 141300197744825) (lf 8707908163813707907236) (lf 10940022812)) (node (lf 1433773) (lf 14832771277) (lf 140203773452495) (lf 13087719478)) (node (lf 106114751733905) (lf 134705007239381) (lf 1007707) (lf 106114751733905))) (node (node (lf 113811198713999) (lf 4362575917) (lf 140202833862871) (lf 3293509)) (node (lf 55528894341157) (lf 1613893) (lf 1071984270166999206) (lf 12080021539)) (node (lf 7315365933) (lf 5302181903) (lf 141303419363561) (lf 131954281152576)) (node (lf 12282388627) (lf 122610110881991) (lf 2089087) (lf 12282388627))) (node (node (lf 12013756563) (lf 35738356244535) (lf 123710025179297) (lf 3277149)) (node (lf 1324087980348203042) (lf 127008023109831) (lf 1941613) (lf 15435874339)) (node (lf 4228243495) (lf 6510223439) (lf 1007699) (lf 17047388286)) (node (lf 1098981675520925860) (lf 8255152219) (lf 1153061709118554302) (lf 1098981675520925860)))) (node (node (node (lf 1335443) (lf 106115288703145) (lf 123709890978005) (lf 3350935)) (node (lf 88521223397517) (lf 140200686117039) (lf 59930162274341) (lf 12214992950)) (node (lf 128105521160357) (lf 1925327) (lf 69826572574799) (lf 100067638165556)) (node (lf 106114751783081) (lf 1728595) (lf 1040503) (lf 17047576702))) (node (node (lf 95118293082253) (lf 12550824091) (lf 8523620447) (lf 3244331)) (node (lf 123158188531868) (lf 141300197728441) (lf 1892455) (lf 105563585773596)) (node (lf 1433763) (lf 15906480325) (lf 8855513644349823500462) (lf 125356540198966)) (node (lf 8855301943827497320616) (lf 990910679573217476) (lf 17114816731) (lf 8855301943827497320616))) (node (node (lf 936836693155233932) (lf 4094009373) (lf 1008928926708973774) (lf 3342663)) (node (lf 95119098552453) (lf 117111747289221) (lf 132506789404901) (lf 12885426211)) (node (lf 12684992677) (lf 14027448519) (lf 141303419314385) (lf 15033983072)) (node (lf 4094074931) (lf 999917878962176198) (lf 572024230804963390) (lf 4094074931))) (node (node (lf 434195) (lf 4362592311) (lf 123709890961569) (lf 3178861)) (node (lf 127005338443943) (lf 1035941177349128326) (lf 7584194637) (lf 16107044899)) (node (lf 11879702695) (lf 7583965261) (lf 679987) (lf 15772336214)) (node (lf 64875347238962) (lf 16846135515) (lf 141304358904033) (lf 64875347238962)))) (node (node (node (lf 13221601413) (lf 105565532881064) (lf 123709890928797) (lf 3277077)) (node (lf 8117414157133615939724) (lf 1144019871287689390) (lf 59380406452260) (lf 14362476630)) (node (lf 1044931881915957412) (lf 1679437) (lf 13503521126143398363182) (lf 117659824472116)) (node (lf 132504104607919) (lf 14430150867) (lf 8523800679) (lf 132504104607919))) (node (node (lf 112710479093893) (lf 35738222026805) (lf 69825364418639) (lf 3211569)) (node (lf 319523) (lf 9445602264933595545760) (lf 531485236082262054) (lf 123155772080156)) (node (lf 1925307) (lf 15906480269) (lf 62129856946225) (lf 139650191573046)) (node (lf 3959857203) (lf 1098999269854716100) (lf 8255283293) (lf 3959857203))) (node (node (lf 936845490254913676) (lf 103916399665309) (lf 53332622934096) (lf 3260747)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 131957033582820) (lf 1736739)) (node (lf 15906349229) (lf 14966972615) (lf 8892402629997261095088) (lf 16107724912)) (node (lf 101716973740197) (lf 999917328870719638) (lf 141304358985951) (lf 101716973740197))) (node (node (lf 118209782145159) (lf 8523358271) (lf 8302034753247350751392) (lf 3244399)) (node (lf 127005875364007) (lf 663623) (lf 13429734148748914294828) (lf 12080971828)) (node (lf 12819226791) (lf 132506252353743) (lf 2007251) (lf 126458870415456)) (node (lf 105015777091735) (lf 14698569883) (lf 141304291786976) (lf 105015777091735))))) (node (node (node (node (lf 1106053) (lf 855785096552530070) (lf 53332555816989) (lf 3187075)) (node (lf 102814874558611) (lf 69823216672815) (lf 1859683) (lf 3187075)) (node (lf 97318121824421) (lf 181425459019852) (lf 1080994218402152620) (lf 14362673238)) (node (lf 16040452239) (lf 132505178579089) (lf 1859795) (lf 15772450916))) (node (node (lf 13355835527) (lf 4228341811) (lf 69825498701915) (lf 3326245)) (node (lf 6308741146) (lf 4362584112) (lf 130307497435301) (lf 16107307120)) (node (lf 483373) (lf 7315497029) (lf 132507192058031) (lf 131953475846196)) (node (lf 106114751766673) (lf 14698569875) (lf 7986667575) (lf 106114751766673))) (node (node (lf 148439304617999) (lf 35738221977645) (lf 123710025195735) (lf 3350935)) (node (lf 1466531) (lf 1630403) (lf 128108608413863) (lf 139648446742556)) (node (lf 7315267629) (lf 7449747535) (lf 62129789599792) (lf 125357211287616)) (node (lf 12550840499) (lf 64877494984786) (lf 8188035132) (lf 12550840499))) (node (node (lf 10403111059) (lf 864795044787683500) (lf 123710025212113) (lf 3277139)) (node (lf 8412490009117514285188) (lf 6912925767) (lf 1958123) (lf 15033720928)) (node (lf 4228259887) (lf 16040714383) (lf 974931) (lf 15436775526)) (node (lf 1098981675520925874) (lf 1794139) (lf 140204578693311) (lf 1098981675520925874)))) (node (node (node (lf 1204359) (lf 106115288719541) (lf 6510321693) (lf 3260675)) (node (lf 119859250946194) (lf 140200686117051) (lf 1876069) (lf 1335440)) (node (lf 128105521160359) (lf 1925325) (lf 69826572574823) (lf 1925288)) (node (lf 62126769446957) (lf 1080978823360118928) (lf 16443547861) (lf 131956831289446))) (node (node (lf 891803995751956615) (lf 16845873339) (lf 6510338135) (lf 3326247)) (node (lf 123708011454621) (lf 141300197744817) (lf 9003056068993060733092) (lf 11275567132)) (node (lf 1417379) (lf 15906513101) (lf 140203773452463) (lf 14228570166)) (node (lf 132504104607913) (lf 134704738771141) (lf 1007675) (lf 132504104607913))) (node (node (lf 113261375783055) (lf 4362575901) (lf 140202833862863) (lf 3342661)) (node (lf 1315079681447600162) (lf 6778626117) (lf 1044962122311188646) (lf 12080930868)) (node (lf 11879686309) (lf 7449862223) (lf 141303419363537) (lf 139650862661696)) (node (lf 12550824083) (lf 122610110881943) (lf 69826438225983) (lf 12550824083))) (node (node (lf 14161240211) (lf 4362592315) (lf 141302345490593) (lf 3342685)) (node (lf 1324114368627269666) (lf 118211393151111) (lf 7584194661) (lf 15436374118)) (node (lf 3154436111) (lf 7583965263) (lf 1007667) (lf 123159664394326)) (node (lf 1499191) (lf 6376087635) (lf 1153061709118423230) (lf 1499191)))) (node (node (node (lf 1597587) (lf 105565532897460) (lf 123709890977949) (lf 3162383)) (node (lf 846764701413228684) (lf 140200551866551) (lf 59380406698052) (lf 12886081600)) (node (lf 128105521225897) (lf 1794243) (lf 69826572574767) (lf 105565196386356)) (node (lf 97318524493969) (lf 6107619411) (lf 974951) (lf 139654083887216))) (node (node (lf 112710479126669) (lf 16845856923) (lf 69825364451415) (lf 3309867)) (node (lf 123158188531856) (lf 141300197695665) (lf 56631493189671) (lf 13087506460)) (node (lf 1532079) (lf 13758931085) (lf 9372026984762365821102) (lf 126456051843126)) (node (lf 8855234388183685070992) (lf 1098999269854716114) (lf 17114816699) (lf 8855234388183685070992))) (node (node (lf 936845489248256140) (lf 95507501207548606221221916) (lf 1144037465621479630) (lf 3162443)) (node (lf 125905692598437) (lf 125907840311429) (lf 128108608659625) (lf 12886237248)) (node (lf 11611185293) (lf 14966989007) (lf 141303419314353) (lf 15302418532)) (node (lf 3557187621) (lf 999917878962176150) (lf 572024230268092478) (lf 3557187621))) (node (node (lf 434205) (lf 69823350956087) (lf 123709890896033) (lf 3309933)) (node (lf 100616656707719) (lf 1035945575395639430) (lf 7584194605) (lf 16107462768)) (node (lf 12819243183) (lf 62128917192781) (lf 549504032302579762) (lf 131955757547606)) (node (lf 64874877435942) (lf 14832853147) (lf 141304358904001) (lf 64874877435942)))) (node (node (node (lf 13221798021) (lf 1531963) (lf 123709890863261) (lf 3178789)) (node (lf 990895282651873420) (lf 1581121) (lf 125909316706469) (lf 15033565280)) (node (lf 1044936279962468516) (lf 5436448837) (lf 13503584177088541343790) (lf 123157382692916)) (node (lf 132503030849681) (lf 14698586323) (lf 8523800663) (lf 132503030849681))) (node (node (lf 112711552835717) (lf 35738222026781) (lf 6376054863) (lf 3309873)) (node (lf 417827) (lf 9445602264933595480224) (lf 531481387455791142) (lf 125354795368476)) (node (lf 1053944579064430754) (lf 8707854109071898083468) (lf 62129856716849) (lf 13087801408)) (node (lf 3557187603) (lf 1761367) (lf 8255283261) (lf 3557187603))) (node (node (lf 1204243) (lf 106115557138605) (lf 6510329948) (lf 3293515)) (node (lf 99517413499013) (lf 1026937276495052932) (lf 128108541542568) (lf 1736867)) (node (lf 15906218125) (lf 16040714439) (lf 9445818464107209818288) (lf 17047249022)) (node (lf 103915996995749) (lf 123709622509781) (lf 141304358887615) (lf 103915996995749))) (node (node (lf 100065692762246) (lf 4228341815) (lf 9445746397716005191840) (lf 3285391)) (node (lf 127005338427527) (lf 663621) (lf 132507057823949) (lf 12215189558)) (node (lf 11745419407) (lf 123709085573265) (lf 2007219) (lf 15772418144)) (node (lf 101717107859607) (lf 16846119067) (lf 141304291786944) (lf 101717107859607))))) (node (node (node (node (lf 1204357) (lf 828762948696850582) (lf 6241869853) (lf 3195139)) (node (lf 120407060603027) (lf 8523341879) (lf 6913040483) (lf 3219847)) (node (lf 101716168335525) (lf 1695949) (lf 1080994218401956012) (lf 15033761888)) (node (lf 8781505959783715618958) (lf 132506252353681) (lf 1859763) (lf 131956697071716))) (node (node (lf 11208417415) (lf 8254906427) (lf 6510338139) (lf 3211559)) (node (lf 6308741134) (lf 4362567728) (lf 9003074085041039229124) (lf 17046831230)) (node (lf 385059) (lf 7315628109) (lf 140203907735759) (lf 139650057355316)) (node (lf 132504104607917) (lf 8043744303020015894674) (lf 2056315) (lf 132504104607917))) (node (node (lf 96216999387271) (lf 4362575925) (lf 140202833862875) (lf 3178821)) (node (lf 1859747) (lf 1728707) (lf 131407143297191) (lf 1376291)) (node (lf 4094009381) (lf 6375989319) (lf 62129655382064) (lf 126456722931776)) (node (lf 12148170899) (lf 64877025181766) (lf 67077457805372) (lf 12148170899))) (node (node (lf 12013723795) (lf 864795044787617948) (lf 123710025179345) (lf 3178845)) (node (lf 8412526040113556504708) (lf 56630687948871) (lf 1925347) (lf 15301640227)) (node (lf 3288719375) (lf 8781650092566125265038) (lf 974899) (lf 1925332)) (node (lf 1098979476296319140) (lf 6376104027) (lf 140203773386943) (lf 1098979476296319140)))) (node (node (node (lf 1335431) (lf 101717107974313) (lf 6241755165) (lf 3293443)) (node (lf 1286173) (lf 106115691372719) (lf 59930162520101) (lf 1376400)) (node (lf 101716705222821) (lf 1695939) (lf 62129856897103) (lf 16107503728)) (node (lf 1369129474381430828) (lf 1080987069898670224) (lf 16443547829) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 12819325083) (lf 69825498701903) (lf 3162411)) (node (lf 123708011454609) (lf 141300197744801) (lf 9003074083391570215076) (lf 98966515908636)) (node (lf 1532077) (lf 14027432077) (lf 131407143362735) (lf 117659958689846)) (node (lf 132503030800529) (lf 134705007206597) (lf 8523833435) (lf 132503030800529))) (node (node (lf 113261375774854) (lf 4094074925) (lf 140202699612375) (lf 3211591)) (node (lf 1315106069726666786) (lf 178127595208773) (lf 1071984270166769830) (lf 12214255651)) (node (lf 12685025453) (lf 7449731087) (lf 141303419347177) (lf 1736899)) (node (lf 6863008549520194945170) (lf 119311441649815) (lf 572024230805094494) (lf 6863008549520194945170))) (node (node (lf 945853788618670227) (lf 69823350956091) (lf 123709890961617) (lf 3318163)) (node (lf 100617059377319) (lf 127008023044231) (lf 62129722662989) (lf 1925155)) (node (lf 7449468967) (lf 62128917192783) (lf 811091) (lf 125358687682646)) (node (lf 34088551858214) (lf 4501428942933745877018) (lf 1153061708313116862) (lf 34088551858214)))) (node (node (node (lf 873787397950718084) (lf 101717040857256) (lf 121510733455517) (lf 3293455)) (node (lf 990879889489084556) (lf 140200551833775) (lf 59380406698020) (lf 1597584)) (node (lf 828759099802173604) (lf 1925339) (lf 69826438291535) (lf 13087703092)) (node (lf 132503030849705) (lf 5839151123) (lf 974935) (lf 132503030849705))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 6376087639) (lf 3326251)) (node (lf 1335331) (lf 7121298999747529801888) (lf 61029808136231) (lf 14228357148)) (node (lf 1925295) (lf 15906611405) (lf 9372022478413690945710) (lf 15772074038)) (node (lf 1466419) (lf 1098997070630109380) (lf 16846119099) (lf 1466419))) (node (node (lf 7674638256168252850316) (lf 106115557187765) (lf 1843297) (lf 3195211)) (node (lf 99517145063557) (lf 125908377182341) (lf 132506789404841) (lf 1597475)) (node (lf 15906218149) (lf 16040730831) (lf 9445818464107210014928) (lf 15436636262)) (node (lf 4094074917) (lf 972895731106496662) (lf 572022031244836926) (lf 4094074917))) (node (node (lf 151736094523410) (lf 4362592303) (lf 141302345441489) (lf 3342701)) (node (lf 127005875314855) (lf 5436399685) (lf 7315693645) (lf 17046683683)) (node (lf 11879702671) (lf 7584096337) (lf 2056437) (lf 139652339056726)) (node (lf 64875347238950) (lf 16846151899) (lf 141304358772929) (lf 64875347238950)))) (node (node (node (lf 107763146522757) (lf 4228358203) (lf 121510330736797) (lf 3195173)) (node (lf 990895282853224588) (lf 35738356260913) (lf 134706081112293) (lf 15302000740)) (node (lf 1044936280432255142) (lf 6241787981) (lf 13503584176538181550126) (lf 125356405981236)) (node (lf 106114751766697) (lf 14295916691) (lf 8523800631) (lf 106114751766697))) (node (node (lf 112711552966797) (lf 4362575931) (lf 8523604055) (lf 3326257)) (node (lf 811043) (lf 9445602264933327044768) (lf 531485236082032678) (lf 126454307012636)) (node (lf 1417261) (lf 1695823) (lf 62129722499121) (lf 14228652096)) (node (lf 3959873587) (lf 52232641470535) (lf 7315628093) (lf 3959873587))) (node (node (lf 221203) (lf 106115557138589) (lf 6510329936) (lf 3342667)) (node (lf 125906229502117) (lf 1630279) (lf 131957033582760) (lf 14362001443)) (node (lf 8707709976289488437388) (lf 13893165199) (lf 9445818464106941382832) (lf 14363033686)) (node (lf 103916265447589) (lf 14564376788) (lf 141304358756543) (lf 103916265447589))) (node (node (lf 117657878806662) (lf 69823216705591) (lf 9445746397716005126304) (lf 3309935)) (node (lf 127005875298439) (lf 5369282628) (lf 132507057823917) (lf 12886278208)) (node (lf 16040452263) (lf 132505178595473) (lf 2056419) (lf 131956428636256)) (node (lf 100617327796375) (lf 9224371956933029675162) (lf 141304291655872) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf023cbc2730545 0x15f40f5479985ca 0x37413181e183c2 0x1e6e0e1820483d7) (w 0x174a3cec0d703c1 0x1e86143879f8b52 0x55404a47a38b3e 0xa4c09e47a582a6)) (q (w 0x15ac2e9428d851a 0x17dc24147a78aca 0xf242b283c28f53 0xf4a1e4c42d0787) (w 0x15c40fa47ab88a2 0xb941e147ad897a 0x1ec621987a28f5f 0x12c23d9c40908b9))) (q (q (w 0x132a255c4ab0af2 0x14342e844b18b0e 0x1ede2c085e88f6b 0x25c04f822b0119) (w 0x1eee2b681f28f73 0x1ef62b385730789 0xece1dd857b0765 0x17121ddc1b903e5)) (q (w 0x16941e347bf8b52 0x1f0e24384b88f83 0x173a3e2c6870cad 0x15ac2e747c78b52) (w 0x17423e5c3c10f93 0x1e1409e47cd8b52 0x1f3e06080d101b2 0x17423e8c2750ba5)))) (q (q (q (w 0x34409e47d38b26 0x1f5e0cf813c8fab 0x1b743b3828d0ed5 0x1f6e13482a48fb3) (w 0x19723eec5930ba5 0x4a418286350cde 0x1394294813c8fbf 0x1f8e07a82068fc3)) (q (w 0x1f2a3f2c1c703c9 0x18da1a5c34b069e 0xed21a7c1290c26 0x72c10246378736) (w 0x1f9e210845e8f97 0x133a3f4c14d0279 0x3bc10447eb81ee 0x1fbe14a813c8fdb))) (q (q (w 0x4723f8c4870931 0x174a3f9c0c10186 0x162410345af8b5e 0x18d631a81288feb) (w 0x14da3fbc50d0bad 0xccc2ab453786ba 0xe9404383fe8ff3 0x103412885c4810f)) (q (w 0x1fee27685c8874b 0x10042e247fd881a 0x16de2db858a8fff 0x19e2400c25103b1) (w 0x146c3e2c3050f8a 0x201616582fe9007 0x141a403c27b0549 0x202625384ad02ae))))) (q (q (q (q (w 0x141c0a881570241 0x202e20083b882af 0x7623eac7d503cd 0x15a424b480d8372) (w 0x204611c81e4901f 0x117a409c1b903e1 0x184c30848158866 0x184e0e3806e8c23)) (q (w 0x4f240bc1c90b15 0x16a42e048198392 0x207614582ba9037 0x1ce240fc2390579) (w 0x1182410c73309da 0x140418c482386ee 0xb142af855906a6 0x157c0a88556904b))) (q (q (w 0x20a62d283ba904f 0x20ae2ab88270a11 0xa9a416c5b50279 0x13d42e1482f848e) (w 0x20ce1b484609063 0xa41ac4eb0b81 0x1422304c60b0c12 0x182e2ac855f065a)) (q (w 0x16da41bc2390b89 0x13ac2ad45b78742 0x20ee19285c09073 0x81241ec1890549) (w 0x20fe06180fb1032 0x4f2420c1c303c5 0x7342c5484381e6 0x18cc09448458b6a)))) (q (q (q (w 0x211e13485f08c67 0xc12424c5690929 0x95c09e46598cb2 0x98c12d813c9097) (w 0x160c11687d4909b 0x15ac2e247d589d2 0x21460a981e4909f 0x57a035c06b039d)) (q (w 0x167c0fb48538066 0x1814301800290ab 0x181614388548c07 0x17aa42ac0690b15) (w 0x13a441648578522 0x2166210845c905b 0x7be0fb856703dd 0x10041da41f784d2))) (q (q (w 0xf1c2b981f490b7 0x217e16b84ac90bb 0x21860ad822d04cd 0x162a431c4ed0b81) (w 0x1f42432c39f0396 0xcbc1c447d18b3e 0xf52433c05900a2 0x8cc2c548698736)) (q (w 0x93c2e14235846a 0x8ac132486b89ea 0x21b612886b28457 0x99a425c25d1095) (w 0xccc254486f82a6 0xb2c1d94871895a 0x21d61a9847a90e7 0xa9a43bc39b076d)))))) (q (q (q (q (q (w 0x9ec2e94879849a 0xcb42ac487b887e 0x5f4027487d8abe 0x4c007807e82fb) (w 0xb9421f83c290ff 0xf1c2b784b89103 0xaec0cc884a9107 0x6941464885857e)) (q (w 0x173a443c2bb0582 0x1403f48898a1a 0xcc04f488b800e 0x223e296813c911b) (w 0xaec0bc814f0369 0x11241e94891857e 0x234130809c9127 0xf4a01ec12f007a))) (q (q (w 0x17b244ac3a1088a 0x4f244bc2910896 0x12ea44cc25904c2 0xac103489b890e) (w 0x3240f0489d8052 0x22861ae8534913f 0x228e28b85190fbd 0x132a452c56f0979)) (q (w 0x143425d48a78912 0x22ae21f87a29153 0xafc160828f1131 0x4f444c881c915b) (w 0x207645681a70336 0x1202457c5690971 0x170a458c37b0892 0x142c2f448b389da)))) (q (q (q (w 0x22de276849a916b 0x21ba45cc2fd0935 0x21be0f381e50452 0x4f245dc173057d) (w 0xb04145828f034e 0xb9425e48bd8576 0x12e2460c487117f 0xa2c09e48c38a16)) (q (w 0x231e2c9879e918b 0xa4410148c9887e 0x21a61ee88689197 0xf0244bc5f7112d) (w 0x1fda452c2e5114a 0xb941e347f78b26 0x1fa60ba87e8919b 0x1f1a467c421118d))) (q (q (w 0x15fc2f548d18a1a 0x184400148d389a2 0x122426984cc8c23 0x235e0cd884a91ab) (w 0x9a414688c90e75 0xa3c45d820291b3 0x236e13488c89177 0xb0415f828f1095)) (q (w 0x237e17284be91bb 0xa6a470c59d10f5 0xa5c3f748e38452 0x163c07081e68fdf) (w 0x239e0bf820291cb 0x70c3cd817b040d 0x238e3cd88e311d3 0x79a475c269118d))))) (q (q (q (q (w 0x8e444f485190a2 0x23b6116858a913f 0x12f2477c7ef0f35 0x16a443d48f1890e) (w 0x238c0f2487b8b3a 0x168446048e38386 0x23ce148879a9183 0x17aa47ac82d0bd5)) (q (w 0x122426448f78b06 0x23ee0a884a891f3 0x20b247ec24d0d61 0x23fe2f785ed0a52) (w 0x169c0f982690bd9 0x235c45e49018ada 0x55407248bd91ba 0x8c0be48d78032))) (q (q (w 0x5f606088d68047 0x73a080c0c30201 0x13a42dc41cf818a 0x14ce27285328b73) (w 0x122a179c2c505e5 0xb14178448b8592 0xe9e16383a685e3 0xb6a16cc2c305b1)) (q (w 0xb0c16e42db8586 0x40e061810285bb 0x14d217ac2c505e9 0x138c283453589ca) (w 0x141627185048a0f 0x392284c4e30a11 0x30407140e58182 0x39e06080e681c7)))) (q (q (q (w 0x1aa29bc4e50a6d 0x834479406b8466 0x1fa606087e88467 0x3aa450c4e51141) (w 0x2ec07640eb8176 0x33605c80cc81db 0x217a067c0b9019d 0x16843cc485f8b1a)) (q (w 0x209609888248f33 0x55a3eac5770fa9 0x10ec1a5415789c6 0x235e206845c8697) (w 0x240201ec30b0079 0x1cdc46c48dd8ac6 0x23362d088cc91b3 0xa307c60f0005))) (q (q (w 0x183400146078c0e 0x183631781288007 0xc12094c6310251 0x195c182462f8caa) (w 0x195632d83048c63 0xc1232bc65d0609 0x198c1cc43058cbe 0xe6633283988cb7)) (q (w 0x183230ac6850c29 0x1a14317460d8d0a 0x187e343861e8c5f 0x4a2303c6870c0d) (w 0x1a1c31841298d0e 0x188634186208c63 0x1922314c6830c51 0x1a0c32846498d06))))))) (q (q (q (q (q (q (w 0x196e341865a8ca3 0x1952001c67d0005 0x19bc30b46558cfa 0x192e337864a8c2f) (w 0x195a307c66f0c1d 0x191430c46578cde 0x189632286248c33 0x18fa316c6450c59)) (q (w 0x1d6400b463f8c8a 0xc3e18780168c8b 0x5a163c2c7002d 0x1b5c00b42c38586) (w 0xb1616280168cbb 0x5a164c2c9002d 0xc5400b43098612 0x197e3808016862b))) (q (q (w 0x5a331c755002d 0x1cf400b46658e9e 0x19f63ae80168cdf 0x5a341c75b002d) (w 0x1cac00b46858ea2 0x1b5e3ab80168d0f 0x5a380c753002d 0x1a5c00b47178e2e)) (q (w 0x5e35a80168d2f 0xc6200ac0150631 0x2c18c46b58db2 0x4600883188017) (w 0x191218cc6f10d69 0x31c24546458de2 0x1ae062806a8917 0xb2232ec0b70cb9)))) (q (q (q (w 0x1b2432f42c9818e 0x198e37486628cbf 0x19ba332c6dd0cc9 0x1be433e466f8daa) (w 0x1a0e37a86828cfb 0x1a1a342c6e10d09 0x1bb436b46878da2 0x1b5e37287008d6b)) (q (w 0x1a5a36cc6cd0e2d 0x1aac00b468d8d1a 0x1a5e41f8208802f 0xf21a5c59d0695) (w 0x1b4446c403d800e 0x1c5e13981f28e03 0x155a395c0f70999 0x4239ec4fd0702))) (q (q (w 0x7923a7c447089a 0x160c2da885104ce 0x1d4e3f782048ea3 0x1c823aac27b0545) (w 0x14842ac475785ca 0xe5c304475989ae 0x10dc32b475b878a 0x1434390475d887a)) (q (w 0x9cc39d483f8e4a 0x35c0f348d984f6 0x1d462bb875091e7 0x2406123824d0d5d) (w 0x240e226837b08f1 0x47410182950fd1 0x148426b84b1023e 0x135c258490581ee))))) (q (q (q (q (w 0xb2c24a49078a42 0x242e12687969213 0x1484486c0f70995 0x244626c8489121f) (w 0xaec0cc81a51189 0xb2c1dc48c58582 0x125c2b485c09227 0x245e1ba8460922b)) (q (w 0x4f248cc42107b5 0x11720d2c1a50332 0x9a415b491b8866 0x16be21285ae923b) (w 0x247e1b783750609 0x1e82490c42708b9 0x2a435849238866 0x12400849258d26))) (q (q (w 0x24a60e081f2924f 0x2102495c42508b9 0x15cc0f9492d841a 0xe001861a925f) (w 0xa9230dc4051255 0x1c4307492b84e6 0x4400a866e9263 0x4433e49338016)) (q (w 0x150249ac7930016 0x834102493789d6 0x24ee14085d29273 0x1e2249ec5b10866) (w 0x125c373493f892e 0x15024a0c0b9017e 0x14342a04943869a 0x251e21985ce928b)))) (q (q (q (w 0x12524a4c07b0cf9 0x16a4459494b89da 0x9524a7c763129b 0x88c30686418c82) (w 0xadc14885fa8447 0x10c422f49518582 0x255614885f092a7 0x88e2e482230b81)) (q (w 0xcd44abc01b05b5 0x164404f83b912b3 0x25762d685c492b7 0x16244ad495f8486) (w 0x258604f817d03d2 0x258e0b281690ba1 0x25960b281690bad 0x862330c6310cc1))) (q (q (w 0x259e0f081e90386 0x25a60e1820d03c9 0xa4415c825d11fd 0xc124b5c5f5041a) (w 0x58c0f7496d8c7e 0x50c2e4496f82ca 0x25724b9c4f912e3 0x21242e04975847e)) (q (w 0x1da18ec4f7063a 0x58c44d40038006 0x121c24b407782d2 0xd1c1a684b892ef) (w 0x25ee290855e92f3 0xae24bec4870929 0xc9c24d497f8522 0x59c05349818646)))))) (q (q (q (q (q (w 0x14842f740a782ca 0x260e1cd83b882cf 0x173a478c59511e1 0x2616217845f068a) (w 0x261e27c81430b85 0x244a4c4c26f0545 0x12642c889138736 0x262e05c80bf0db6)) (q (w 0x123e2dd848f0ae9 0x24e22ddc8490b85 0x7416149398386 0x8fc13682a2931b) (w 0x13e44078986931f 0x25c60a28970930f 0x17b42f885210c01 0x264e2ca889a9323))) (q (q (w 0x26324cac433118d 0x1d24499498d8182 0xc1427c834e9267 0x2666219876a932f) (w 0x146a4cdc5a70be1 0x6c43ca499d8cf6 0x103448d499f8d4e 0x195c33a84fa9343)) (q (w 0x146a4d2c3211347 0xc843ef49a78d02 0x121448483b89353 0x8fc4c449098b0a) (w 0x149407d84ca9313 0x25ac0d388fe9357 0x1a124b5c5f50522 0x1dcc00a800b0022)))) (q (q (q (w 0x340278054935b 0x25d43ef49af811a 0x17c24d9c2771363 0x158c2ea49b58afe) (w 0x15b43e845d58bae 0xa3447f45d783e6 0xa3447a47d18bea 0x23d62fa81a70336)) (q (w 0x26de2c8825f12d1 0xb6a4dcc2690571 0x26ee1da83b70662 0xd0c22e49bd800e) (w 0xf4c014807c937f 0x444c649c187aa 0x271600582da9387 0x271e21784250cad))) (q (q (w 0x272621784250cb1 0x24d63c980151269 0x11724e5c4ed0a8d 0xd742f849cd8802) (w 0x69c0cd813c939f 0x13a42f4879293a3 0x31406081e293a7 0x274e27289d293ab)) (q (w 0xf6a4ebc58303cd 0x167c2eb49d985be 0x276e12582a68baf 0x122a2ebc2750bad) (w 0xe8c16349dd89ce 0x2786293882a93bf 0x17aa4f1c035013d 0x169c2e249e58a52))))) (q (q (q (q (w 0x27a642681e493cf 0x156a4f5c3570a69 0x534194858b0bb2 0x39416d848509d6) (w 0x32400e84990936 0x25b40c8414d8596 0xbfc22f834713db 0x13ac27c855b06d2)) (q (w 0x584294818913df 0x8e442682a70b76 0x260c165814d12ce 0x1b2438686ff0d5a) (w 0x100429c81c3041e 0xe6c2018409081a 0x1f7a0a6c45707c6 0x59417f845f068e))) (q (q (w 0x156c15382a306d2 0x102427584f90b7e 0xa642f849f18806 0x3cc1e58583038a) (w 0x32426584c903d2 0x263c4f8849b1212 0x1ca422b80b5035e 0x10044c182cb0d9e)) (q (w 0xb8c3ef40b58a42 0xa9c28580770972 0x125427c85bf13e2 0x263c39a8595090e) (w 0x100c204895b016a 0xb2c36787290736 0x100420686b11306 0xd1c22f40b5835e)))) (q (q (q (w 0x14a44f7490985fe 0x213415385bb02c2 0x1a4c0d780b50472 0x1cdc35889830596) (w 0x53437e87290da2 0x102420684010a72 0x2d622b83e30806 0x536384820f0e65)) (q (w 0x1cb24f7c6370e05 0x2d44f7820f0c6e 0x266a05ac14d0802 0x21342e287ef0a52) (w 0x1c2a4cdc23904c6 0x5a42ad89930a42 0x9dc152818902c6 0x27be36384270fbe))) (q (q (w 0x32448a84eb09f2 0x1c34364899b12ce 0x27c621086ff12ea 0x25cc2e484eb13dd) (w 0x11744ba8879049a 0x1ab24f7c46106d2 0xdac1b889ef13e2 0x1bfc230845d06d2)) (q (w 0x214c09e49ef841e 0x27742c581c503b6 0x14a429085d9109a 0x189406641db8ab6) (w 0x16ac0a3830510a7 0x27c62e089150b92 0x165424382fb0971 0x156c28585210e6a)))))))) (q (q (q (q (q (q (q (w 0x1a4c0d789f109d6 0x11841b4836b06e2 0x74405a89ef0dfa 0x53422b85ff0c02) (w 0x24261b58908816b 0xa9c15181650321 0x259a4f7c4f90b7e 0x126c2dd80c90472)) (q (w 0x2424182863f13de 0x100c38189830596 0x27ce37f84010812 0x4bc183830b135d) (w 0x7407282db0256 0x3960be8983013a 0x184402e89270cbd 0x374363870d00aa))) (q (q (w 0x1264242858b105a 0xc143ef816105fa 0x39420f8417084e 0xe6c4b380c902fa) (w 0xdc41b586c70d92 0x1b240e1899b0d1e 0x108437f89750e1a 0x1c0c0e889f109f2)) (q (w 0x1174230836b06e2 0x1f7a072c53913e6 0x934151842702ca 0x13e407286ad10f2) (w 0x11741b5837113e2 0x1bfc4f9897508c2 0x14e40e8820f0d8e 0x15d41f689b081cb)))) (q (q (q (w 0xa8c15285bd00ee 0x6dc2c185f104d2 0x249e27c8421090e 0x162c0f485a7106d) (w 0x27c4396839b124e 0x118422e836b06e2 0x249e2ca86cf03a2 0x1254182863f13dd)) (q (w 0x1cb44c182cb1212 0x249c20084090806 0x44c4ee8735090e 0x39437e872909ae) (w 0x2d42a985550a96 0x115c30085390bfe 0x25cc4ed40b5829a 0x5364b782a481cb))) (q (q (w 0x249e4d8854b84e6 0x25ce05d80bd03e9 0x11841a18427124e 0xc74072859908ba) (w 0x33424c49af88c2 0xd0c182862505fa 0x13e44fac42713b7 0x26bc3a389f1090e)) (q (w 0xc7422e834303a2 0x92c15149f788c2 0x249e493827313f3 0x12524fdc0770549) (w 0x27c24fec2cd09ee 0x109c4934997932e 0x180426b89f6924f 0x2d40f6821908ae))))) (q (q (q (q (w 0x16ac1f6857493ef 0x162c24381b713b6 0x14842ec89dd0e8e 0x13ac27c855b0736) (w 0x1a544f881af0e7e 0xda42cc81d1135e 0x118422e8343063a 0x86422b85ff0c02)) (q (w 0xfb64fb80b503da 0x11741b8836b124d 0x1b9c3a2892788c2 0x3321f6c0b507da) (w 0xbf42dd849b0496 0x196431d862113de 0x14e420184090c62 0x276e19982da935f))) (q (q (w 0x27be13989290005 0x10344c589f783a2 0x1d924c5c5990802 0xdac4a949ff9306) (w 0xba617482fe9403 0x262e1f6898b0169 0x142424d813f0199 0x280e16584eb0666)) (q (w 0xba426b836903b5 0x6bc3a486d50e8e 0x126427c80cc83b7 0x281e2438a05892a) (w 0x193c3108a0303b6 0x242434a86310cb2 0x1acc1cd89830596 0x18040e8898b0e7e)))) (q (q (q (w 0x7b410c84570bfe 0x10242068401016a 0x117a0edc3ed0806 0x16644f7421992f2) (w 0x76c37387451317 0x2d40e883ed081a 0x76e4df8460816b 0x12e21f6c60f0c69)) (q (w 0x8644dfc3450682 0x265c0b089e88433 0x11741b8836b084e 0x7444f9898f08c2) (w 0x70c363870d0d92 0x249a4f7c5390dfa 0x27bc363853913e6 0x115c30080b50e12))) (q (q (w 0x13dc1b58996924f 0x172423081650b56 0x21e4151895f0b8a 0x1ab44cbc40d049a) (w 0x7443638709124e 0xa9434589b2924f 0x13ac2ad8189035e 0x135c18e836913e2)) (q (w 0x27a24d9c4270a42 0x264c39a878b0386 0x8e40b4816313aa 0x58413b82a3054a) (w 0x14744c949b19362 0x26c405d81270dd6 0x39421386570cfe 0x11744d9845d063a)))))) (q (q (q (q (q (w 0x172c29c81d101ca 0x49e22e84610686 0x1c5c15181b71021 0x19e428e431d84e6) (w 0xc762cc831c9023 0x266c0f24127824e 0x1ba40e1845d0842 0xc74399499b8f0a)) (q (w 0x80a093c1271336 0x27a44cdc0ef052e 0xdac4d749b18386 0x24124f7c1d1135f) (w 0xb2c4c1872d0ece 0xba24f9c4b305d2 0x27fe4ff8a038596 0x16544fdc27713f5))) (q (q (w 0x1474075889a9413 0x27cc4ff85951412 0x18c4316867f0c9e 0x172c29c83050cae) (w 0x10044f7845f0862 0x49c18e84030812 0x1b9c04789f6824f 0x1e144d887330b32)) (q (w 0x1422093c1270dd2 0x193e19982db03d6 0x135c4d8c5210ab5 0x27ce0e181e493df) (w 0x265a4fbc0ef0405 0x162c1cd86b70db6 0xd0c4d989dd0ea2 0x70c0e880e508ba)))) (q (q (q (w 0x1b3c4cb86b081cb 0xc7423081d101ca 0x5942d589a881cb 0x17142e4846112e2) (w 0x76c15382a312ea 0x39437386bd049a 0xa8c290884681cb 0x27cc2c582390916)) (q (w 0x1ac218ec1c30ea2 0x117c210831d1316 0x1af435b839b135e 0x39420686c10d52) (w 0x2d4493812703a2 0x39622b86010bfe 0x27d2093c44f07a5 0x6bc4f78747090e))) (q (q (w 0x27c434a84eb09f2 0x11740ed836906e2 0x1bfc0e8831d88c2 0x281c3a3448b8e8a) (w 0x6bc3a281d113de 0x35c09049278dfe 0x249c2a9832905b6 0xc1434a8625035e)) (q (w 0x260c165864f1212 0x1024201873f0dfe 0xc72245c48b0802 0x74424586b3081a) (w 0x180407287450dfe 0x2d605a84570bfe 0x7ba072c4d7121d 0x91c2e1431d84e6))))) (q (q (q (q (w 0x154e1ae82f28917 0xa41ad83d105e1 0x1896032808c87a3 0x2342327c42d08b9) (w 0x13b42a148d18b36 0x249e27685ba921f 0x1ffa4c5c52111e9 0x91c49347ff8472)) (q (w 0x265e1bb845e924f 0x26a628782e30971 0xf124d7c2e505fd 0x10cc4cb49b38b2e) (w 0x13fc06f84a893e3 0x27d624484a893e7 0x239a4ffc59d0f3d 0xe6c1eb48e78306))) (q (q (w 0x282647b88ca940f 0x173a505c0fb0a5a 0x1d6c32c4a0d8a26 0xd2e1a58350941f) (w 0x22221a8c51305c2 0x25b40c748898b36 0x17b4473882c92db 0x1c42508c7ef0bde)) (q (w 0xf7431b4a138866 0x28560b981028c6f 0x1172503c07b140d 0xa9a50bc4030846) (w 0x1f4a4b8c24b12e2 0x2f40f847d38b52 0x8bc3f441f18176 0x7ca50cc2c10576)))) (q (q (q (w 0x162a50dc1b90b32 0x71c4c64a1d8912 0x97c1dc81e103ca 0x288629485ee943f) (w 0x17a2511c38708fd 0x112443a4a258a42 0x289e22685ee90eb 0x9a40f94a298a4e)) (q (w 0x28b605480589457 0x1202517c1b90e2d 0xcc41db4a3186fa 0xa1c1dd4a33876a) (w 0xa41ea4a358b3e 0x6bc08d4a3787a6 0x28ee16c84ac9473 0x1eea51ec02707ad))) (q (q (w 0x3a40f747bb8b32 0x290617683da947f 0x1ee2521c5270bdd 0x28da522c0a9006a) (w 0x9341514a478b02 0x292e28687d29493 0x166438b4a4d850e 0x29462258478949f)) (q (w 0x141a529c39f0769 0x12242564a5582ba 0x296613a82a094af 0x296e22385b307fd) (w 0x29761aa83570bdd 0x7ca418c24b1061 0x141a52fc1b904ea 0xe8451b4a6182b6))))))) (q (q (q (q (q (q (w 0x299612381d894c7 0x299e1c2803500b5 0xa8a534c2f307a5 0x3dc08e4a6b84d2) (w 0x29be3ed85f094db 0x1472538c2690541 0x3a425e4a7382de 0x29de148820894eb)) (q (w 0xa8253cc0f7040d 0x79a53dc2690312 0x17a253ec1c30b1e 0x5540714a7f8896) (w 0x2a0e10781e49503 0x2a1610780d914f9 0x2782543c2470545 0x27862f9830706f6))) (q (q (w 0x1992544c7bd03e9 0x1d9c008800b002a 0xf5417789de9517 0xd404b43d987b2) (w 0x14d220ec41d13bf 0x7140f1417982f2 0x64c3eb4a8d81b2 0x3cc0cb811e8faf)) (q (w 0xc9c1f38304951f 0x2a4e29084ce9523 0x2a5613f82850fbd 0x12e425e816f01d5) (w 0x2a66244872a952f 0xdcc2e0832305fd 0xe7c3094a9b89e6 0x16943de81f2953b)))) (q (q (q (w 0x49e1d08126953f 0x1712550c5a90749 0x68408d4aa3849e 0x140c2574aa581a6) (w 0x2a6626a8a98954f 0x14ca554c1490b91 0x762555c18506ca 0x22ea554c24f1552)) (q (w 0x2f453248bb8b06 0x80a556c6cb0172 0x2ac63758aaf81ee 0x27da42ac9dd10a9) (w 0x168445f49f7851e 0x250245fc0bf0176 0x1bcc559c6e709da 0x1bcc45486ea956b))) (q (q (w 0x2ec36384d509b2 0x23ca55bc593017e 0x1f540f248f38b22 0x16440e1807911d2) (w 0x1ec3f14ab9841e 0x23cc55c865d0fc7 0x277445f86df0b16 0x1bcc10784d70dd6)) (q (w 0x25041c984ed0d8e 0x164455b85750dce 0x2f42c985a90db6 0x25060e180bf016e) (w 0x214408487ef0405 0x70c37780b703ce 0x16444a086f7041e 0x1972084c6db0d8e))))) (q (q (q (q (w 0x23cc36d494181ea 0x13b448a48f38cba 0x164442a807e956f 0x80c36d802701ee) (w 0x1f541518269040a 0x83c0e180b70472 0x1fa3eac3bd150a 0x80c11b80f500ca)) (q (w 0x34447787ef027a 0x1f540f281e10aee 0x83c0e186ef016e 0x266c43d86f7077a) (w 0x83c0e1887b0dee 0x197406b81188fab 0x23a4101807902ea 0x83c3f1810901de))) (q (q (w 0x1e447941098386 0x1b7c0e1820f0fc6 0x213435448558faa 0x35c474c1e11492) (w 0x9a408486ef016e 0x1b7c10788550f36 0x34447448ef8faa 0xe8c037822f027a)) (q (w 0x1e6c13488ef0cba 0x1b7c3f1810910aa 0x70c37780b70faa 0x1944a04109841e) (w 0xa2c11b879b0406 0x15dc06b80d1027a 0x2dc42581e503c2 0x1b4c10781c30dde)))) (q (q (q (w 0x42436989f70212 0xf12084c1c3041e 0x165c2f887d58842 0x229e07d88a690ab) (w 0xf12474c42d0dc5 0x17fc2b047c98f92 0x1bac2ca84ba91df 0x42608486c691e7)) (q (w 0x2c00880150cb9 0x1b3c2cc89728cbb 0xa1c0f841098212 0xc9619282fe9283) (w 0x17ba1ccc6550731 0x2ae6285899b8842 0xf6a55dc33305b1 0x22a255ec5f10b02))) (q (q (w 0x2a32454c0bf0176 0x2a36109858f04ae 0xbc255fc2f708b5 0x2b0e2658ac186ba) (w 0x2ab2562c50b0a81 0x105c32e4aad8212 0x82232ec6ef083e 0x47408f8a19055a)) (q (w 0x2b417880990052 0xed426583e106ba 0x3dc2c684891532 0x2b1e561872a9433) (w 0x2acc37981ad023d 0x286607b86ef1432 0x2b2626b84d51569 0x148c1db85790995)))))) (q (q (q (q (q (w 0x2acc24c86f30596 0x2b2e05f80b90dce 0x122454c835d0995 0x106c32e83e11596) (w 0x1bac07b8ac91432 0xe4c1de88bf0d8e 0x2ab436980bf0aea 0x1d435481d90472)) (q (w 0x1b2c05c80bd0db6 0x84436348bf8212 0x22fe55686d3117e 0x22fc50cc1f50d9d) (w 0x21ca45fc0bd0176 0x10043274acd8cba 0x17b42fb88e8959f 0x1b3c14883c50842))) (q (q (w 0x1bdc2b585a712e6 0x22fc55686d30b52 0x23a60e48202917f 0x7624b9c5b50fad) (w 0x120a568c2bd0472 0xda422f435586aa 0x1f5a56ac42115a7 0x165c45f4ad78392)) (q (w 0x22a62ca88a8917f 0x120256cc59903e9 0xe044ab4adb870e 0x120c04f83b30b1a) (w 0x1b6c20d83dd076a 0x1b4c45f86df015a 0x9443548239155a 0x1b2c05e80b903b2)))) (q (q (q (w 0x16344ac49578212 0x25661da809f0766 0x9a410881f10d9d 0x1b4c0d682bd0582) (w 0x8444dc41f1955a 0x181421986cf0f3e 0x1b4c05d86c7035a 0x2e40ec8239155a)) (q (w 0x15d41c989570dc6 0x16a405f81090d96 0x1b1a4abc593017a 0x16640ec823903e2) (w 0x42436580b9017a 0x16d44e88ad083e3 0x2e437780b7017a 0x1b3c14881090d96))) (q (q (w 0x1bdc55686d303e2 0x148447949b992ae 0xa444dc85eb0a16 0x2fc05d81f10d9e) (w 0x255c37b8aad0da6 0x1aa4054868a83e3 0x2e405e81f11002 0x2ab436981090d96)) (q (w 0xae456b820283e3 0xa44363821101ee 0x2ab40ec86d30472 0x165436786f70dd6) (w 0x2dc05e85990b26 0x42436580b90dde 0x260c1bb88049003 0x2a6416f82eb0cba))))) (q (q (q (q (w 0x23ce2c688bf0dbe 0xa4415c89730bd5 0x12ec454850b0dee 0x2ec10888f30dd6) (w 0x1b6c05f86ef016e 0x2acc36380750d52 0x76411c8aad0da6 0x2e40f886f31002)) (q (w 0x286405e81090d96 0x7c605e80bb1002 0x2562400caad0da5 0xe6c0ec89578472) (w 0x1aa436d80ad0836 0x1b7c05c80bd00ea 0x1b2c0f886e3117e 0x1b6a4b9c8010212))) (q (q (w 0x7c4371897307ba 0x47a0f8c8bf0dbe 0x2ec50c821101ee 0x17fc37b8593017a) (w 0x22fc36f83dd03e2 0x109432d89c892e7 0x25ca4dcc8bf0002 0xf742ff81ad1592)) (q (w 0x1b1c45f86df0db6 0x16fc55f497383e2 0x27f44bb84991372 0x156a4dcc0bf0172) (w 0x16a42e084eb1066 0x102420183989433 0x26e437384d91432 0x12f425d83490a16)))) (q (q (q (w 0x6b42ba89730dd6 0x405d85ff0b52 0x2e405e81d9017e 0x1b1c36d83dd0dc6) (w 0x1b7c08486cb03e2 0x637b8593117e 0x7c400085f51001 0x1b3c10889508003)) (q (w 0x2ec34580a903ea 0x1d435481d90472 0x1b2c05c80bd0d8e 0x1a2e0f886010212) (w 0x208a4a8c4011045 0xddc0c485470b7e 0x1b3c47986ea92e7 0x25cc34585990b2a))) (q (q (w 0x1aa436d81d91566 0x2e405e86c700ea 0x1bcc37181090d96 0x1b6c1ee80010d17) (w 0x2502000c8bf0dbe 0x22a437548f38b26 0x2b2c56684989283 0x405f80b9091a)) (q (w 0x25ce45f86df0736 0x2a641da82eb0cb9 0x3dc4b986e70b1a 0x22fc36f839b0002) (w 0x25ce2c6885a8cbb 0x26e428586e71432 0x197437584bd0976 0x1b6c2ba839b03b2))))))))) (q (q (q (q (q (q (q (q (w 0x17e437183a50d52 0x2fc05c80bd0176 0x1b7c2c9800103e2 0x16a408486cb117e) (w 0x106c2c683b4874b 0xe9437985fb1566 0x1b6c1cd85cb0002 0x1d435488bf0dbe)) (q (w 0x608486cb03e2 0x15d40ec89b90979 0x135c26c86eb0dce 0x2f405d84570bf6) (w 0x42436580bf0172 0x16a42c985cb03e2 0x7c42fc8ab48173 0x2ec26a89408177))) (q (q (w 0x2e437185f90de6 0x22a455840b983e2 0xab43eb86f30392 0x84405c8001035a) (w 0x60f886ef016e 0x200400088f30d9d 0x17dc2fa868a8003 0x1bdc0f88aad0da6)) (q (w 0x10844cb40018002 0x600086c6816f 0x240a05cc33b14a9 0x16444c140bb8be6) (w 0x2fe26b8a8e817b 0x26f2084c0ab0839 0xc4c4f041f18b22 0x107610688bc874b)))) (q (q (q (w 0x220a32ec59113d1 0x164450f468b8b42 0x1b1e0a089868d53 0x2a221a8c43b06a1) (w 0x16743e446cb8b4a 0xe44183838e8d9f 0x7c61cf81f0871f 0xd421c8c2971415)) (q (w 0x4498435186da 0x1b6e00a89c28da7 0xf1a36fc5f31445 0x168417286e3872e) (w 0x7425182da8dcf 0xb9425c46eb9466 0xeca379c4870ddf 0x13bc24a46f7900a))) (q (q (w 0x7d23e4c56f059a 0x5bc28f48018382 0x10cc21687769107 0x22f621689969153) (w 0x22fe2c985990e75 0x1cba2ecc5d90b15 0x25da479c5970b32 0x203c459490389da)) (q (w 0x235c35c480f89da 0x1344272888e9263 0x2c00a868c911f 0x11f24a0c6a30022) (w 0x112c1ed435586aa 0x58c0b78544930f 0x15ac2b28a0c9373 0x84407b88ca8acb))))) (q (q (q (q (w 0x270e0e18a82937b 0xf124f0c43f0d9d 0x1eec2e849e9886e 0x10d421d87de9417) (w 0x16141dc4a0d8002 0x44514a198af2 0x180e00086029147 0x1842303c0010c0d)) (q (w 0x430446118002 0x183e000860e8c13 0xd3a31ac0010c69 0x4319434f8002) (w 0x1836000860c8c67 0x1d6a094c0010251 0x4111475b8002 0x1f7e00087de8447))) (q (q (w 0xfb2001c0010005 0x450743ed8002 0x60008a94941f 0x125250fc36b0fbd) (w 0x3b2511c7df059a 0x3aa52ac60f0c56 0x17c0524a838c56 0x3dc26a84ca814b)) (q (w 0x183c3114a898912 0x18a40754a8f819e 0xddc2a240eb8c66 0x2c00886d6952b) (w 0xc12556c77d002a 0x2a415e4ab18c22 0x7d42b884ba9567 0x16ac27b87de956b)))) (q (q (q (w 0x2afe2e285c90b5a 0x2b262c985950f1d 0x27a565c0750d6d 0x210a566c15d02b6) (w 0x199c20848438186 0x2a3c0ec4ad18c5e 0x173c1a18540951f 0x83c42045138a26)) (q (w 0x3e417784cc95af 0x10a4211865895bb 0x2b860b4851a95bf 0x8243a980ef1031) (w 0x2b8e3f785f09033 0x1674572c43f0789 0x2ba607b84d095cf 0x1342575c1ab1281))) (q (q (w 0xa443c94aed81d2 0x2bc650d873695df 0xc3418b831315d5 0x2bce26984ca95d7) (w 0x792575caeb0e19 0x2bd62cb81f3036e 0x251a3dac5a90f69 0x251e2ca850d0b52)) (q (w 0x162a57bc4f50fbd 0x70c27384e90736 0x2bc2414af98b22 0x2bf616f84ce95f7) (w 0x2a4257fc0e90c09 0x2bc4a04b018c22 0x250618b8313061a 0x2c0e26882df0785)))))) (q (q (q (q (q (w 0x1d9a582c4210f45 0xe4c2c58b078b22 0x201a584c4e709d2 0x2c2e57587490312) (w 0x106c23f4b0d8f26 0x1e143e784a8961f 0x139c271813b026e 0x139c272890c8f9f)) (q (w 0x2c4649787c0921b 0x1e4a589c5f10f25 0x13942748b0b14de 0x29be57587490312) (w 0x1d2453784210bad 0x62449545d795d6 0x822495caeb0e92 0x3dc48681150fb6))) (q (q (w 0x6241e8892b0e6e 0x29bc3868aeb0e92 0x139c2728ae894df 0x223c2eb87929617) (w 0x139c09d86f10262 0x2c563868b0b0e6e 0x139458a810b0991 0x29be537870d09ce)) (q (w 0x8e40f2810f03d1 0x2bac1238748821f 0x13a422585f0962b 0x2c541534b1789ca) (w 0x2c5657587490312 0x215258cc0d70c89 0x17cc3c888b30ad6 0x13a42f585f108a6)))) (q (q (q (w 0x1dcc18b831309ca 0x2bac3a4818914e2 0x2bac53d8748862f 0x83c0e1820288a7) (w 0x114c52c873714e3 0x1d240c483170f26 0xc5e58a872315d6 0x114e3c2858f0f9d)) (q (w 0x2966575887b0e91 0x1394274829910a9 0x1e4c575813b026e 0x83c3ed820294f7) (w 0x15f45848a5914f6 0x1c8c57587490312 0x70c58488cc8fb7 0x29663b98a6f0f16))) (q (q (w 0x1cdc08781b7149d 0x1dcc18b87db14b2 0x1c8c2298aeb0e92 0x52c24b410f962a) (w 0x2c6408e4317828e 0x1e410781c30fc6 0x1cdc10781c3040e 0x43c58a87231256)) (q (w 0x13942748a7e821f 0x1f6e2be820288a7 0x12a2495c27b0fa5 0x92c3ef4a598b1a) (w 0x43e087870c94f7 0x18ca53fc82f0e45 0x1e5c39b4b098c42 0x1d240f08a850472))))) (q (q (q (q (w 0x45426d8a7f15d6 0x4c42aa81b30222 0x2bac3a48189026e 0x17aa087c10f14de) (w 0x20f427284e904d2 0x2c340878aeb0e92 0x4460178052821f 0x40c080802b140d)) (q (w 0x40e0158a3c8203 0x9cc2c581c30e6d 0x91c39182a50b22 0x139c274839b054e) (w 0x155657587490312 0x28f608581050951 0x43c074842d1149 0x2296537878b0b2a))) (q (q (w 0x43c27384e31479 0x6cc2f985e8947b 0x16341e08421147a 0x230425e87850ade) (w 0x4dc27284e90262 0x165408780e915d6 0x1df4537878b05ca 0x15562aa8773114a)) (q (w 0xb9425e856911c1 0x1e4c2ca810f01d2 0x1e2c57587490aaa 0x9ec3cf48a594de) (w 0x3d417983d30842 0xe6c57587490626 0x29bc08783dd0202 0x175c39b4101826e)))) (q (q (q (w 0x15543c985950202 0x22943b98a6f0f16 0x175e2c68a3c8203 0x6bc1c585ff0aad) (w 0x1e1444d850d0f22 0xc34272810b0bae 0x43c07484e30626 0x1e2c57581010b2a)) (q (w 0x1c342aa879314de 0x42e1a786808203 0xac179410f8a3a 0x40608087668aab) (w 0x1f7a2ebc0c903b1 0x16a42e148a58a22 0x28f6064890291c3 0x2a5c537c60f0c55))) (q (q (w 0x2bae312809c94ff 0x13be27884ef0fbd 0xbca586c3730a8d 0x1d643864b15804a) (w 0x2c6608084e30bea 0x1b04054825f0581 0x1df41c58461081a 0xda40808313061a)) (q (w 0xe2e1c386a2861b 0x13942ae8213061a 0xc362fa810109c6 0x215e27284e910ad) (w 0x7cc134899b08bd 0x6e435183870efa 0x15741b4830d0e46 0x165408084e309ca))))))) (q (q (q (q (q (q (w 0x215c39b8b190f16 0x1df2186c70d0bea 0x9a44ca499b902a 0x1e4c1b4899a9633) (w 0x138c272855d061a 0x266e3c887490202 0x266a58dcaf90ecd 0x138c272855d0716)) (q (w 0x116a4cdc7910202 0x272432c8b1d8806 0x2c7e1b488149393 0x138c27281010ab6) (w 0x2c8e21587ae9643 0x1df41868b210f25 0x2c863c887490bf2 0x2724592c0730c11))) (q (q (w 0x1e2c24389fd05c6 0x18a44e44b278f26 0x2c9c25c8517152e 0x164c3c5848713fa) (w 0x1cc32d4b278f26 0x196445182250aea 0x100c27c88c70b9e 0x8e43df85c308b2)) (q (w 0xdac35180a9056e 0x2c641088b23164e 0x27f42d481010e6e 0x2a84360878b090e) (w 0x1e4c3d887930b26 0x2c8c57c8772844b 0x188417c8a048cb7 0x121c4fe82e31392)))) (q (q (q (w 0x196c3d887368d47 0x1e1411287230ece 0x1e4c26b84d90f16 0x8962fc877d061a) (w 0x762186c0731561 0x894386465b8376 0x8963c887491642 0x272621785170b9d)) (q (w 0x266a57cc40308b9 0x211c1514225844a 0x211e27284e9048e 0x2d614e80b50ee5) (w 0xef417283e10ded 0x16443e7848d016a 0x108420088470e46 0x115c14e85ff08be))) (q (q (w 0xda438684610ece 0x40427184e50ab6 0x64237bc2250f22 0x100c4f647cf8c76) (w 0x1b1c4fe8219157e 0x1e4426c8785090e 0x91c15382a302ca 0x211e38682250b2a)) (q (w 0x147433c8a170c61 0x2d446086f302de 0x27f410c87670b22 0x1e4426c8785090e) (w 0xa7422b85ff0b96 0x211c38687230b2a 0xc7205ac2250dee 0x2434265873701d2))))) (q (q (q (q (w 0x1c3427384e509ae 0x8943c880b50f16 0x13941c5855a816b 0x1f3a18ec10109c6) (w 0x262415389630252 0x164c12385c309f2 0x91c3aa46f78b52 0x146436383ec908f)) (q (w 0x9d43e982a51252 0x1cda486c5931312 0x266e391890d1636 0x181c4868627152d) (w 0x266c3b982e50dce 0x1e1442384870b26 0xc7426b84d90f16 0x1e443be85f30f26))) (q (q (w 0x24363068672863b 0x1c321bcc66106f1 0x2d611280b5063a 0x1394080838b0ab9) (w 0xbfa18ec79109c6 0x1dcc05e82cb0d46 0x117c37b842b0e46 0x274c23087670802)) (q (w 0xc743be845f0842 0x135c26c878b0f0a 0x15642ae83690e1a 0x40427184e5016a) (w 0x2b4205ac2250f22 0x7ba112c7df0486 0xf9c2e0431d9372 0x16442c5438b8b56)))) (q (q (q (w 0x9042e144e38e46 0x50c3ef46618b5a 0x1bde1cb80028d47 0xa9c1e28247049a) (w 0xe5c30447918b2e 0x27b63ad86329337 0x62c0c68597131e 0xbc23c8c791016a)) (q (w 0x2c2c1048a178052 0x215a55fc31301ee 0x23443c988578bee 0x1c341088abf0f16) (w 0x1d241de80b50efa 0x1f243c24abf8f22 0x133c31384d50c62 0x22242b2878b01da))) (q (q (w 0x3a438680b509ca 0x1ebc3c545658ad6 0xe542b28793111e 0xf14074816b05be) (w 0x2afc39b86cb0786 0x4ec378813104d2 0x2bba098c59709ce 0x1e443a48abf118e)) (q (w 0x2a7c39b45658262 0xada098c1310aca 0x9ec3a482111282 0x2a243c288b30472) (w 0x40427288890f16 0x1e4c2d480b50e1a 0x1dcc3be8269162e 0x29e417945658262)))))) (q (q (q (q (q (w 0x19142bd8079130e 0x70c3ce87e303ca 0x8e41238723041e 0x1e4c44b87490546) (w 0x1c3418984e9118e 0x159409887730efa 0xc4c3d187368627 0x1df41348b170f26)) (q (w 0x138a2b2c1310ee6 0xe6c0f981b70372 0x138e2cc84e709d2 0x92c273c18d0541) (w 0x2c5c2fb82988c8b 0x4dc3cf879308a6 0x4c43b9877d0276 0x159418987370b32))) (q (q (w 0x1502098c0b5132e 0x2834189c31f064e 0x9e413782a7031a 0x159609880b50b9a) (w 0x1f7a378c43f0f25 0x32440747918316 0x2a140f382390f0a 0x1c3410781c31386)) (q (w 0x4a4313479d816a 0x1e762c8879c9283 0xa8c494824d0005 0x165c3ce873704e6) (w 0x4c23cec7230ece 0x17dc4e94abf887e 0x1e743a48abf0f26 0x1dcc3be81310842)))) (q (q (q (w 0x1bc642b86f08f3b 0x13cc2e0831f0a81 0x215c435800090af 0x16a421d84350b9a) (w 0x641480b50262 0x9a458985650f7d 0x139427482470546 0x1e743b981310842)) (q (w 0x159437887488acb 0x15963b9877d0262 0x85412385d7022d 0x3a42f785f70e92) (w 0x40fa82690f26 0x159439b81b91052 0x1dcc2cb879d03a2 0x1084386810109ca))) (q (q (w 0xbfa000c77d0262 0x138a080c343068e 0x2c6c39b8767050e 0x2c6c00045658002) (w 0x114c58b85f70532 0x4ec09b85650f26 0x3b209bc0010efa 0x25cc3c2413b9282)) (q (w 0x159605a88b30b8a 0xa2414088570fbd 0x11042d480b50b9a 0x17022ebc1310872) (w 0x13b44598a9b044a 0x14543c58a890f0a 0x10e42eb85d10f6a 0x13941e982df0882))))) (q (q (q (q (w 0x2d409884210e1a 0x1df41ee85a90b26 0x63a112c7670736 0x173430685450c72) (w 0xda405a8131050a 0x106c056847b09c6 0x90412887490d82 0x89439b8565048e)) (q (w 0x1d9c1ee839b10d6 0x2d409884210b52 0x4dc39180010efa 0x9a45438748844b) (w 0x1e4c2298b170bee 0x409b8723044a 0x10cc09840018efa 0x792112c001026f))) (q (q (w 0x16640f981b7160e 0x9a415582910e6e 0x17a42f886010552 0x139427482250f26) (w 0x115c09884210a72 0x18d205ac0b50002 0x2c4a137c27904de 0x13942748269026e)) (q (w 0x600081310842 0x2bc427284e912a9 0x2a1c3a482250f26 0x108405a87230002) (w 0x13e43ef40018262 0x4c62be8204816b 0x12ea09bc3870ab9 0xd143ef42258ad2)))) (q (q (q (w 0x114e3de8a4e8557 0x12ee0b581710975 0x1512271c14b0a8d 0x15d2272c34d0686) (w 0x21ec38843eb87d6 0x159627c85c289d3 0x15d22ebc5ad0b85 0x2b142f846c1896a)) (q (w 0x1c360a185468de3 0xf1a391c4b703dd 0x92c2b2473785f2 0x175e11f85d68acb) (w 0x4f23a4c0ff0999 0x81c145828f0186 0x24ea3b3c001040a 0x148447c45b18b62))) (q (q (w 0x1b543f7477389a6 0x82c3bec0010522 0x1e2e148821a8f0b 0x18ca32dc2410cb5) (w 0x15d23c9c26d04ee 0x22a43c04227844e 0x1e7600c8a808aeb 0x1ed606280c30405)) (q (w 0x24ee244852115e5 0x129a4aac2910bd9 0xa324b9c48909a6 0x409e428d8002) (w 0x1a5e0008696827b 0x2132305c0010c15 0x4404484d8002 0x212e000884a9013)))))))) (q (q (q (q (q (q (q (w 0x20aa44cc0011131 0x4456482b8002 0x1076000841c915b 0x1fba3f4c0010fd1) (w 0x444247ef8002 0x1d4e0008752910b 0x2a482c0011209 0x4462400b8002)) (q (w 0x221e0008886918b 0x420d2c0010349 0x400a40118002 0x1d3e000874e802b) (w 0x1f4247ac00111e9 0x44e247d18002 0x1976000865c938b 0x262a4e8c00113a1))) (q (q (w 0x440e498b8002 0x274e0008a10903b 0x1b6a3ebc0010fad 0x457146db8002) (w 0x210e00088429423 0x1bb2000c0011031 0x1ba437c86f51276 0x17e420e48198186)) (q (w 0x293e00586d8883b 0x1722540c2710c69 0x227e2768915113e 0x1f7a320c60d0c81) (w 0x59431a4abf84fa 0x17dc2fa877e95c7 0x2b6e0578ada95df 0xf1a578c4d71525)))) (q (q (q (w 0x9741464af385be 0x540088a4e960f 0xb040cf828c9617 0x13fc2544b138576) (w 0x5432f4b1781aa 0x1f5c15f4b198016 0xa2c3eb4b1b851a 0x17b2590c2c10576)) (q (w 0x91c2e44b238efa 0x2ca62b681d8964f 0x295a595c5211055 0x9343564a5789aa) (w 0x2cbe59485c4965b 0x2cc606280c103cd 0x17c2599c50b0bdd 0x8fc15141818302))) (q (q (w 0x163c06c8a56966b 0x2ce60328098966f 0x2c4c12c82611635 0x2a643ab42598bee) (w 0x68c09e4b1385be 0x296c00a4b1b832e 0x163c06c8ad69677 0x2cf654c878e95af)) (q (w 0x259fc35d0bd1 0x14a42ae40018fde 0xfbe2d583ee9683 0x135c29081a30ab1) (w 0x2c660088b188ab3 0x29e2145c28b0279 0x161c3954b438386 0x5ac0764b4594f2))))) (q (q (q (q (w 0x2d264008929168f 0x39a145c28f0515 0x2d2e08b811f09b2 0x4725a6c5150ba1) (w 0x2a225a7c0f909aa 0x7625a8ca991142 0x14ec1504b538292 0x170c435826f0ba2)) (q (w 0x1f4a5aac5a9048e 0x2b841504b5784de 0xdec23f4ae18ba2 0x20762fc881c96b3) (w 0x150a5adc9630541 0x135c5a245158a2a 0x2d763148658968b 0x226218fc31f05fd))) (q (q (w 0x2c8659088ad0326 0x132a561cac30999 0x27dc4254b5f9142 0x2d8e46d820296c3) (w 0x2d825b2c28b0fd9 0x14942654b618386 0x22be28688ae96cf 0x218a5b4c0a9056d)) (q (w 0x258c28a48499092 0x714068813c8a2b 0x2bda5b5c1e503c2 0x26e452a4af789e6) (w 0x2dbe08a805896db 0x1a425b8c0ad1641 0x9e45ad4b738156 0x2dd629582f096b7)))) (q (q (q (w 0x46a555caab0be1 0xb1247dc0d511f6 0x3a40fa4b77913a 0x29b626a8a6c96f3) (w 0x29da5bdc0b9013d 0x243427d4a778422 0x1f5c15688e8921b 0x23a61c08482855b)) (q (w 0x9625b8c21116e1 0x8e44594259815a 0x2dfe1738ab096fb 0x6560d081950279) (w 0x151a584cb09019d 0x9ac5404b818316 0xd6c1a9847e84d7 0x2e0e01282f09503))) (q (q (w 0x1bba5c2c17f0411 0x1f5c08f46ef8b42 0x14b426547f38fe6 0x2d7e5af84cc970f) (w 0x2e2636882111195 0x210e09e8843170d 0x2e1e29085231269 0x6ca4fac4d313e9)) (q (w 0x6ce02d805302ee 0x22925c5c52d114d 0xfe404648a58a1e 0x1b41fd83a6971b) (w 0x1b60e48817046e 0x1f1a11bc20f1685 0x169449443fb8b26 0x297e2cf8a5e9687)))))) (q (q (q (q (q (w 0x1bca4f4c39513d1 0x166c4e446f38b42 0x27261098b608b37 0x2c8240ec0ad1039) (w 0x27545b54b218422 0x2c462d28b1093ab 0x282a156c2b50559 0x16945a442b58b26)) (q (w 0x2dae2c1820a96c3 0x293a28fc10b0a3d 0x1134223874f002a 0x6340c5834e8e9f) (w 0x2e3e13d85d4949f 0x2e4658d88251085 0x31c37c85210995 0x7244214b938186))) (q (q (w 0x1fbc1018b958b0e 0x60c5a84b9781ee 0x2e6607d813c96a3 0x151a5cdc02f013d) (w 0x4f25cec1490282 0x3dc563417582ea 0x122406d885e958f 0xb24162872a973f)) (q (w 0x2d465a88a889743 0x8f611e82490c69 0x1d6c1ca87c90cb1 0xca416d4249878a) (w 0x1fbc0e4820a8f93 0x13442c382029747 0x1e9c16f850b04d2 0x2e961e283c30d9e)))) (q (q (q (w 0xad42858afd1621 0x2bcc39542b5947e 0x2bce43d8728947f 0xb0a57ec87b0e85) (w 0xb4418c8011002a 0xb1c1dc4ba785ae 0x4400589c5002a 0xd244ce4ba98632)) (q (w 0x16741e186cf0eb6 0x267643d87148eb7 0x1b3c1e281710f4d 0x1d6e2ce875b0d9f) (w 0x523d3c1cb0cf9 0x14ac5d34bab810e 0x2ebe0b58a54975b 0x82a5bcc1b916f1))) (q (q (w 0x4342644bb180fe 0xf12086c57f09a2 0xe5c1e24bb3872a 0x269e1a789a6976b) (w 0xfb25dbc28b0d2d 0x1d43584bb98196 0x2ef62c482029777 0x2efe0d682130571)) (q (w 0x2f0610980d103c5 0xc645e1c39d0b15 0x1525e2c0c5018e 0x4bc14c4bc78082) (w 0x111c51242998256 0x2f2e1498a269793 0x1a2a5e6ca5503e9 0x14c45e54ab99572))))) (q (q (q (q (w 0x3140618b889797 0x2f3e285868a9713 0x2c4434582691665 0x25fe108897e9667) (w 0x2ccc5e8c4210785 0x2f4e1658a049667 0xdc4205c40b08c1 0x2f5e243821897ab)) (q (w 0x9aa5ecc4eb12ed 0x2f6e15382a3031a 0x1f0a1bac3750815 0x146a205c50f05ce) (w 0x191a5eec5cf02e2 0x3a40fb46478c06 0x2f7e0d5811683ef 0x117c22e8405123d))) (q (q (w 0x247e14485d4880b 0x1cea124c2e10491 0x265c3a54b3d967a 0x18c40b7881097c3) (w 0x2f6a379c6f31182 0xb3c17f423d847a 0x2f6e1728b329023 0xf0a5f1c0730c21)) (q (w 0x12e25f2c45f05f6 0x2cca1dfc56f077e 0x24bc4664be78eae 0x21fe43f820a925f) (w 0x29fa11ec6d30479 0xf0a53fc2e50dce 0x2fa6588868b0b9a 0x1e625f5c56f14fd)))) (q (q (q (w 0x9cc4974bed8842 0x2fae5f588cc97df 0x1324265802b05e1 0x9241e14bf19432) (w 0x2fce0c481868493 0x18d2538c0f714e1 0xb5c2574bf58da6 0x63428f4bf781c2)) (q (w 0x13be27785470a82 0x4f25fcc35d0a65 0x16d44d584c9104a 0x262c2f5857f0b66) (w 0x2fee14885f50a42 0x11fa5fec20f0231 0xf741e94bff8156 0x148c47c4c018736))) (q (q (w 0x300e2bd83d291f3 0x1cb2602ca3705e5 0x31c2c54c078f2e 0x111c4aa4c09818a) (w 0x30362c987769817 0x122426880c31731 0x2d361448b4c9733 0x303e1a9801105e5)) (q (w 0x28c256cc1b915b1 0x1403e4a318892 0xd5c2a683889823 0x13222a6c5f10bda) (w 0xb0a609c52b05d6 0x2a3a60ac07b00f2 0x283260bc4f509da 0x18ca60cc24b047e))))))) (q (q (q (q (q (q (w 0x1d0a60dc97112ea 0xac49d4be197c2 0x10641d84c1d8ee6 0x16245194c1f974e) (w 0x100c1824c218afa 0x30961ee83b49847 0xfb2613c5910c6d 0x24a40a681f3037e)) (q (w 0x16241e9414d8b32 0xb1416383d29853 0x100405e86649857 0x135c4f788ee985b) (w 0x16b42d58af691df 0x30be069811693df 0xaea618c8a50a81 0x1e62619c0ad1132))) (q (q (w 0x1a7221ac395086a 0x30d60c481a1152a 0x30de06180c70999 0x30e6228844f1615) (w 0x2b0a61dc5ab1149 0x2b0e06380c3001e 0x204218fc323063d 0x2b4261ec4ed0a7e)) (q (w 0x16cc5e24c3f864e 0xecc20085c8978b 0x31c0608a589883 0xb2c2498c4094b3) (w 0x26fc17182fe8927 0x31060278056937f 0x2af61af83651579 0xf6a621c2f31801)))) (q (q (q (w 0xd4c1794c4585e6 0x312611c884e988f 0x21c606380c110e1 0x14cc19f898f0fbd) (w 0x6340c5832709aa 0xf9c54a85410d92 0x142c0998823132e 0x17ba625c6f506ee)) (q (w 0x142c2e686f90c02 0x9ba626c2690842 0x312c52c49c7938e 0x13b42f786650dd2) (w 0xc9c4e386f90c02 0x2a542a0818d09d6 0x115c29c8269189a 0x208c4cb842106ee))) (q (q (w 0x3c0098009053a 0x250e4a187de938f 0xa8c59a84090b7e 0xa940c5818d07ce) (w 0x271c1bb89971046 0x1ed4108865e938f 0x1b5400780090026 0x24dc2574c4b938e)) (q (w 0x1df44f886f8926f 0x312e4e38c4b025a 0x1a1a626c2e10785 0x3c00480131896) (w 0xb7c40284ae9897 0x1184204896c900b 0xd34363838b138e 0x151c2a08169132e))))) (q (q (q (q (w 0x4c33184ed06ee 0x1b324e3c00f0012 0x1f7c3308c4f83d2 0x170c2e082390812) (w 0xf6a628c0c1018a 0xbfc16f8c5380fa 0x30427584af0596 0xe6c2c68421018e)) (q (w 0x3c00980090d0a 0x170c3868c5098ab 0x265c0f6837718aa 0x1a141cd8c090b4e) (w 0x163400780130012 0x24da386cc4b138e 0x30419f834d174e 0x1c3249bc58d018e))) (q (q (w 0x30242d98937084e 0x4c00486850736 0x265c4e3858d001e 0x5a42a0470d86ee) (w 0xddc3868c550a8e 0x271c4cb8c4b03da 0x13ac5d384ae8e1b 0x2f1249bc5410a56)) (q (w 0x24da5e2c3110616 0x163406380c10a16 0x265c216870c926f 0xa1457b85408e1b) (w 0x1ad428687d304fe 0x1be400780090026 0x141c40284d098a3 0x16e4188830b0a6a)))) (q (q (q (w 0x1a141cd8c511812 0x1be4212842b085e 0x14e44e3858d0e1a 0x3c0048013025a) (w 0x4cc06380c30182 0x265c62583770272 0x112c434470d8dba 0x271e03e83d4900b)) (q (w 0x31411c8247189d 0x104c23e4c4b8182 0x11146214c4f888a 0x84c32f4c438622) (w 0x24096813904ce 0x3140f3800f0026 0x16440f485910182 0x2406080c50cca))) (q (q (w 0x2f7a628c00f0026 0x309a5efc0c30182 0x1e5c3434c278836 0x8e412f866f18ab) (w 0x314332859103d2 0x3c00480130182 0x83c32f4c5198a2 0x19942c88b3118a2)) (q (w 0x314600780090026 0x4c007824718a9 0x29ac5d84c558012 0x19bc1238c55018a) (w 0x30c0048c510db2 0x29ae00783bd0026 0x2ec262ac0730c1d 0xef406180c511b6)))))) (q (q (q (q (q (w 0x2ec600780130df2 0x2ec462bc8ab0d0d 0x24009800f0df2 0x2ccc5c4865e9763) (w 0x24009800f05ca 0x1b945358bb10bee 0x2a041784b898e1a 0x16345e289369503)) (q (w 0x142c2a084ed0dd2 0x17dc20d8a8109a2 0x2b45c486ed077a 0x3c38686e514d6) (w 0x1ba606180c71762 0xf145688c490135 0x2e3418c89e9006a 0x2c3c3468421088e))) (q (q (w 0x1ba41b4837306da 0x1bb454084d10a56 0x23c056841b1712 0xef409c80c70186) (w 0x3c00980090b2e 0x1b945358bb10bee 0x104c18c409b8e1a 0x1d400b40c78832)) (q (w 0x314436c809b0dd3 0x1b7400780130012 0x106c05589588137 0xf7434680750d56) (w 0x9941cd870d0dca 0x1a1436e8139025a 0x99662886d90136 0x1bb60098009001e)))) (q (q (q (w 0x271c1ae82910bdd 0x24de2fb844b05e6 0x31c23e80ad0dd1 0x314436c893705d6) (w 0x112c600839b07ba 0x2404d86850dba 0x1bb42fb800f0026 0xed2376c70d0dca)) (q (w 0x30242dc89c78826 0x4e41ee839b0b1a 0x1c3437286ed0dba 0x4c007809b0d0a) (w 0xe6c4ac41398012 0x1aac056866507ba 0x218c11c82510802 0x16a409c86631166))) (q (q (w 0x314436c870d0dca 0x1bb437c809b0d0a 0x99400780130012 0x26e00780130012) (w 0x112c09ccc010cc9 0x260a132c09b058a 0xf6a355c09b0586 0x26c16382c5016e)) (q (w 0xc241878265155a 0x208a376c09b062a 0xb0c54386d9185a 0xc241878265155a) (w 0x1aaa386c09b062a 0xeca355c8230802 0x26c161845d0802 0xb141e984210cca))))) (q (q (q (q (w 0xc3c1328aad058e 0x29ae04d83150612 0xf342f685770d55 0x29ac30086ed0cca) (w 0xc3c14e8265155a 0x14e404d83150612 0x532132c70d04d2 0x9d4355c2a5031a)) (q (w 0x2ba2376c2650cfa 0x1fdc2ea86b50a16 0x197c04d82c50592 0x1c361ee86648bab) (w 0x10846158433155a 0x26c184830f062a 0x17523fbc2650cfa 0x99433e87f704f6))) (q (q (w 0x1a1a132c6ed0d0e 0x16341db45d5850e 0x1fde33286ed87ba 0x14d2535c4d50cbd) (w 0x5fe26684c902fe 0x172c0bf8a6b09c1 0xb2404d82c5061e 0x175407b8ae98a72)) (q (w 0x2ba410881169713 0xc2418a82651266 0x29ac0e880e702f2 0x134429a812b02fe) (w 0x172c16482c51712 0x175429c809b061e 0x1b6453885d495d3 0x29ac270826915d2)))) (q (q (q (w 0xb14164853902fe 0x5fe2e5809b061e 0x1ad22eac5a910c5 0x4e24a3c17f128e) (w 0x251c1fd8aad0842 0xc2418a830f058a 0x5fc35a850d0136 0x27c4556417f919e)) (q (w 0xc54332817f1802 0x26c184830f058a 0x112c05b8aac82ff 0xc3c18a817f0cfa) (w 0xee2467c09b0612 0xb1c161858d12a2 0x2ab24a3c6650136 0xc3c16189470fee))) (q (q (w 0x26c1638309062a 0x233c38683d28fef 0x1c3604d82c7058a 0x17c420085771751) (w 0x142c03e829108c2 0xf4c1bb83e30a82 0xf6c276870d155a 0x19f446782c7058a)) (q (w 0xc3c132893302fe 0x198c04d8309062a 0x32c594417f8fee 0x202a386c86b049e) (w 0x70c2c547f78b22 0xf8456783b0919f 0x199416382c3155a 0xc24187817f135a)))))))))) (q (q (q (q (w 0x1ba24a3c09b062a 0xb0c1dc89518836 0x251c04d8665058e 0x22241df88cc94d7) (w 0x26b42d485970a1a 0xc54184830f02fe 0x14543ef43bf8136 0x103c203824304a6)) (q (w 0x2ba64058862959f 0xefc35a8b370cc6 0x199416382c30b52 0xb1c57443bf8136) (w 0xb0c59b86630cca 0x2d740764ae98136 0x7d40b58b5d85c2 0x27f434387bb0f82))) (q (q (w 0x15a42b585ab119e 0x198c574856d0b4e 0xb0c16486b5166e 0x5fc4d68597058e) (w 0x26c18a8309061e 0x17dc4994ae98cbe 0xb942cb8bef1666 0xefc33e8ae917d6)) (q (w 0x165c32f8a6b0db2 0xc24187817f135a 0xefe4a3809b062a 0x18a407686e707d9) (w 0x20a40fa816b0c66 0x13b4330870d0372 0x1b642cb858d0cc6 0x26b433283bf0b22)))) (w 0xc54184830f02fe 0xed8136 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77075810226505036154028182),(1,3489890322),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,13825794191),(30,8117490736470296862853),(53,100067639189659),(54,5071206583964293841118646878298295),(59,531481387656945711),(67,9224371956933029240979),(77,1335409),(82,6308741139),(83,6308634671),(90,32946955232168386857746478),(91,14966202465),(92,16108069005),(93,9408924968811891458255),(94,990910129817288885),(95,1085494516138762409),(99,1013431426489106595),(102,160532187676709),(103,160535408902181),(113,810742502202318980),(114,9408924972110828724393),(115,1026919682631049348),(117,261238468288806951),(118,657599221734449207),(128,6375989316),(129,972895731106242695),(132,1013422626637562001),(133,201764276387884),(134,9261337508720391168169),(135,38085295888475773427105836),(136,7674566196924947480709),(147,1148538315999994054),(148,216057927548972),(152,1103486374659940502),(155,77380144857966263972266129),(156,68010268676074399452938372),(157,459399050916364327),(158,102266259734690),(166,35738289102892),(171,8855504636049312121001),(179,9445881516150925017278),(186,860289795288826018),(188,1144046262788145329),(190,125355601207437),(191,968354193227153521),(192,9408965508355497255055),(202,837766848812695697),(210,869296994543485073),(217,594274090083926928478755233932),(231,837769598330101906),(237,6510313551),(240,103366442524836),(245,828761848849604741),(247,4161200166),(248,1026939476591943827),(251,12819161143),(268,531481387456012367),(273,32644391618763516815966236),(274,554007632735428646),(275,4353872999243141570610),(277,864795044384964763),(281,1148524020133961878),(282,1099002567986733211),(283,1040432131384615062),(286,508942495712133149),(292,531486885215453271),(300,77077322904561673680732317),(306,7932757550916841644097),(309,1819489987813892140),(311,1819524072808636460),(325,869299743725289634),(326,1148524020670759074),(332,105565935550637),(341,33551012273072582468943916),(342,77680605177708426292412578),(346,8560329651539981877303),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(364,116561924366468),(365,125358017388676),(366,125358554259588),(372,12027736550504988786756),(376,117661570228358),(377,126457663250566),(378,126458200121478),(386,224306412503116),(388,923326993851793540),(390,49483258363957),(391,932334193106534532),(393,62129789706317),(394,986377388634980484),(395,55531914371117),(396,119860593524899),(398,508950742519177263),(399,6241755206),(402,59928753053766),(421,38387453479846891496267846),(423,224854020571180),(424,69826572378191),(426,9445746396616225054880),(442,62128917159965),(444,4132503067558626836556),(453,7248535643),(455,131956429430928),(456,77380661335251488196714671),(460,3320801288470640820242),(466,9408924972660719100111),(467,981902380739747986),(473,120960776315076),(477,64875347238965),(479,1098958582420897905),(481,6308945990),(484,6510272582),(488,14966907031),(492,69823657410009289765077124),(501,4353873005292334759986),(502,31888924573714),(503,423388948615282714),(509,8523726942),(514,1837530776884461597),(517,4353940564784974585935),(526,72846082535909922618753184),(538,69825901322327),(553,51682885509175),(581,67077457584181),(583,35667333523754324494532645),(585,7969952762093124419621),(597,1062977070777794724),(600,1071984270166614182),(605,531481387455733807),(625,508950742452011053),(626,62128782958640),(627,508942496182009901),(628,139649251729473),(631,20937633098467934348929976828118384686),(642,131957302001836),(643,131957301805228),(644,130307430383788),(649,4686022498755535536207),(650,4686022498755535536175),(655,38085258954455229361668140),(665,1080995317645164718),(666,1144046262788145326),(667,1144045712428294318),(677,4362526767),(678,77078245381397841012424894),(681,131407076188294),(682,126457663250599),(684,77380661380311127124451497),(690,67076987822125),(698,1144037465016746079),(717,572024229798355023),(727,572022030372397118),(728,69826907979835),(731,9003029041897000100018),(732,139654822838458),(733,59380406452284),(746,69826572492892),(747,7248289851),(748,77682892848727232232439986),(769,3186706),(770,8523276326),(771,3219474),(772,3252242),(773,77380144857964065150337196),(774,213858904293420),(775,3317778),(776,3350546),(777,945855437886111891),(778,3186959),(779,3318031),(780,3350799),(781,69825498669085),(783,3219749),(784,3252517),(786,119859250946199),(788,3252519),(790,3350823),(791,213861052039244),(792,216060075294796),(793,217707194990636),(794,222105241501740),(795,1099002018902237397),(799,3350833),(800,19345063877848428137775132),(802,62126769553453),(803,2662418),(804,3252549),(805,3318085),(807,6510313559),(808,3252551),(810,220458121805900),(811,222657145061452),(812,217709342736460),(813,3959857188),(814,64382089111547529435299997),(815,92368775725188),(816,7248240693),(817,1026900988382969956),(818,116558031536260),(823,864771401797632064),(830,1143994578694602878),(833,1080944183911415920),(834,963850593599782998),(835,819735405523927094),(837,60480052453446),(838,80274013601924),(843,8523251547150365327510),(849,27203708975711765798461486),(852,544758000333963606812479692934),(853,62126769553463),(858,1035908187637710950),(864,36876591393763431643758631),(867,6778396717),(869,51682885427238),(871,572022030171037743),(873,3317789),(875,1008886589873487968),(876,810728206269186100),(877,981897982156251301),(879,77077913344508114605703313),(881,64877025083411),(883,6912925715),(884,702641815212294197),(885,73753072152125359902990501),(886,8449622213886928896196),(887,60480052543575),(888,77078245372373043128402000),(889,311994743623349231121865490508),(891,47834326269980),(896,7121303500047816253494),(902,62129185398829),(907,64875548565554),(913,499956188252192823),(917,8560329705973257527465),(923,64877025181765),(926,77380144857964065217847501),(932,8560329705973257527431),(935,9408852910117267865652),(936,9408969986663807099036),(937,77075810226508334890238102),(938,8523358268),(939,1035926876180766772),(940,77380661380311127124476073),(941,572018732173082711),(942,222657480679500),(947,7121271975400583823510),(953,1148550411634647238),(958,1148522920622260288),(962,77075773310498890396647488),(965,9408699766837807055016),(968,279801652587471656092023791660),(969,217707664891948),(971,4362567735),(972,56631157776466),(973,855785096552554646),(974,98967322140813),(975,69826907979838),(976,69826907979831),(977,8523595831),(978,779213455983091866),(979,9371770246591545376894),(980,77077323026176458423279776),(981,9408812373322977894598),(982,531481385576620070),(983,6912983127),(984,8523620407),(985,6510329933),(986,104465954168995),(987,1153061708313116883),(988,8117549265122436989068),(989,8254898231),(990,6308945971),(991,8523579452),(992,47834259308599),(993,531485236082286662),(994,201766424133708),(995,69826908110942),(996,125358352932996),(997,855785096552300691),(998,69826908110910),(999,1765472629869101100),(1000,9408924967160811716770),(1001,8523726910),(1002,122603466055762),(1003,869296994543542434),(1004,954869236693827710),(1005,1103486374659940518),(1006,69827176415294),(1007,3320765255823988736044),(1008,9408924976506190790818),(1009,7932928714643804070023),(1010,1098981675520925843),(1011,14966071376),(1012,105015844151461),(1013,8781695141206178586793),(1014,7010591510958125162646),(1015,1148522920622260386),(1016,56631627382820),(1017,8560158547196245254310),(1018,950360688727212182),(1019,959382182505652317),(1020,77380144857964063808397509),(1021,62129185718332),(1022,508962289740120093),(1023,14832607354),(1024,64874877337619),(1025,33854018585810625662386222),(1026,1148541614467752086),(1027,8523358256),(1028,73753330478608783041462468),(1029,1098995421161226333),(1030,32989040255012),(1031,62129185456164),(1032,1459221260218761286),(1033,531458844581601318),(1034,8523620432),(1035,9224471039422762541239),(1036,734156016010969188),(1037,8523710556),(1038,72846082535910472508784797),(1039,9445602264932790042685),(1040,1080989267109191734),(1041,7584096348),(1042,633898146676441616215547707565),(1043,9445818464106941382829),(1044,47832917008437),(1045,77380144857964065150599372),(1046,1148555905367113890),(1047,4362510384),(1048,67077793128493),(1049,14026547292),(1050,15905800284),(1051,12684574812),(1052,8892402627796626964589),(1053,67076383940677),(1054,11878801470),(1055,8855473082259450224692),(1056,9002857885867559002276),(1057,631419546256495266526410383522),(1058,9408938480159858057363),(1059,8523358261),(1060,508966138299514948),(1061,869298644079460514),(1062,851279847053607069),(1063,6174695484),(1064,1098979476296319149),(1065,224853617901605),(1066,9408965508353349050450),(1067,67077793497165),(1068,14966071388),(1069,1098997070630109277),(1070,531472589483597862),(1071,8560320698775009263749),(1072,1130533811484336284),(1073,67077793423452),(1074,9224471039422963835027),(1075,72543814246061063361667214),(1076,1013431976379195542),(1077,67077793030189),(1078,864776894657568821),(1079,73751559406505380170580124),(1080,1099005867796832419),(1081,120960776314949),(1082,68010194893611054185111712),(1083,1098997070764351684),(1084,4362469405),(1085,8523538497),(1086,9445818464106941358256),(1087,7896062248094149165219),(1088,8523669591),(1089,13503584176538181550119),(1090,633883637795502616463772221585),(1091,633902376256405123706014400657),(1092,572024230469492830),(1093,14362534021),(1094,8117414164280642871441),(1095,631419243840446821342454792354),(1096,5192891141994123632034088530215056),(1097,8302007728900404797638),(1098,1013430327178879174),(1099,9408965501208202059959),(1100,869298643609600157),(1101,531485236082286630),(1102,896317493198864519),(1103,828761844822614108),(1104,1144046262788087982),(1105,38387490413869084560539692),(1106,34156250045217882449068076),(1107,8781695141208258961583),(1108,139652338819167),(1109,8523538487),(1110,633883637574137181230851162269),(1111,4686027002355162865734),(1112,77380144799408473029337248),(1113,67077793423420),(1114,1153061709118423151),(1115,62129185521700),(1116,59380406558756),(1117,77380513590157164810723488),(1118,7584096343),(1119,17047142519),(1120,56631627538470),(1121,1076425189040603206),(1122,633883637721715641268445642897),(1123,8523595838),(1124,8523538494),(1125,9408708773487305965734),(1126,6912925778),(1127,9224471039422762508469),(1128,69826572509278),(1129,77380661366797577248817318),(1130,1085494519158849702),(1131,6510329885),(1132,139650191073343),(1133,12818833495),(1134,1153061707238563895),(1135,531485236082171942),(1136,8523710524),(1137,76775792421429218662326422),(1138,1031425481885761669),(1139,1076461478293684399),(1140,77380144799410672119685280),(1141,12818833502),(1142,9003029036947452944562),(1143,596758434082315238355125010601),(1144,56631627399206),(1145,14362787959),(1146,9408924975956904779938),(1147,1153061708312854707),(1148,8892375605650516467910),(1149,73753035317191151982026918),(1150,819740898450972726),(1151,77380661380303427791585442),(1152,98966516015165),(1153,62129320009764),(1154,9408924972108010152105),(1155,9408924972107674493094),(1156,6510207044),(1157,4362526749),(1158,33853944789819433645621292),(1159,62129789771824),(1160,9408924972111030050985),(1161,1098999269787607109),(1162,59380406648868),(1163,62128917282893),(1164,968389381894357087),(1165,8523620444),(1166,7121289990348714803263),(1167,69826371108911),(1168,6510313563),(1169,69826908004407),(1170,869294794445602844),(1171,508962287794004021),(1172,64875347238931),(1173,8523726913),(1174,9002880406064719110308),(1175,531481386717528119),(1176,963856088674582614),(1177,981897982156210240),(1178,1144034165945630846),(1179,42373807876991340938732488625486971014),(1180,869299193969549462),(1181,1148550411634647206),(1182,69826908004411),(1183,9371972879435973804068),(1184,162181857787948),(1185,2292179708976433390155883748900908),(1186,572019282331623504),(1188,76774722469722402436710526),(1189,62129185767492),(1190,69826572492860),(1191,1026937271796768828),(1192,68010231773550464671449141),(1193,6510215247),(1194,9445881521098123124919),(1195,66498890031626627224674365),(1196,66498890031626629103747229),(1197,564567156693471044646867304605),(1198,6174507067),(1199,6174498845),(1200,4949472510447700955404735215829149),(1201,572024230804594735),(1202,572022030170726447),(1203,9002875902464957415588),(1204,1098984424568447157),(1205,77077913330981370322133154),(1206,27203708975713414461898796),(1207,3691388975),(1208,6174548013),(1209,9003096605238333579460),(1210,6174548027),(1211,59380540940324),(1212,531481387455995983),(1213,77380661380308928101482672),(1214,59380540940356),(1215,77380661164111953510400169),(1216,55531578957860),(1217,1098999269787607236),(1218,572024230804987983),(1219,9408852905719624155286),(1220,8523358267),(1221,9408924972108614082722),(1222,108312969494662),(1223,532539),(1224,77078245412924138787963070),(1225,60480052568102),(1226,8523620414),(1227,7584096350),(1228,139652204601439),(1229,26642931795),(1230,864790093025173556),(1231,1144020420103487600),(1232,8523620381),(1233,33853944789827131569438764),(1234,33853944789827131770781740),(1235,33854018585804027250196524),(1236,531486885349703759),(1237,8892375605650314944687),(1238,981902380337037398),(1239,56630687957060),(1240,77077913394053208803508400),(1241,6308946002),(1242,1148548762098712766),(1243,959372835784401053),(1244,62127776063527),(1245,9003038047446853369988),(1246,9408879915220948369577),(1247,531481387455864900),(1248,8191327264458147283090),(1249,1098981675453817001),(1250,1026940575633998021),(1251,9003024538297440051410),(1252,7121294493398921978018),(1253,62129185620016),(1254,14831853662),(1255,9408965499558397796542),(1256,1085473625552068770),(1257,633902377326298265033976938658),(1258,9002857885867424727209),(1259,1130537659238097060),(1260,999917328870326343),(1261,130307430326404),(1262,15436906723),(1263,8117490718327281238161),(1264,8523726935),(1265,8117490733720645378193),(1266,9445881521099398168751),(1267,16845078588),(1268,7919591511),(1269,1144046262788169902),(1270,4353854987593075507244),(1271,554004883889045550),(1272,8523751521),(1273,73753367372096930460377261),(1274,9003096605238333579428),(1275,7121271975400583848105),(1276,4362584109),(1277,531481387657076783),(1278,6778798157),(1279,69825297309758),(1280,794703),(1281,12028164401266084675662),(1282,1315106623106613300),(1283,7969961830873688367239),(1284,633902377916634611638022365350),(1285,572022031244574775),(1286,38386900045993434027507756),(1287,4353854989244289368140),(1288,77078245444448234050519202),(1289,139649251811423),(1290,1035925232349929606),(1291,117661570228375),(1292,124809335447748),(1293,4161200181),(1294,9224471042172816867506),(1295,29319771904421380357472300),(1296,9445881516150320775343),(1297,267425577478554614063253798956),(1298,9445881521099398504670),(1299,9445881514501254799550),(1300,9445881516150522241214),(1301,105011279749170),(1302,7674714826158816501902),(1303,64875548565557),(1304,77379554463065167384281233),(1305,1098997070630109389),(1306,8523276341),(1307,999917878962176135),(1308,8892375571561427796113),(1309,604184865318429938479590047876),(1310,90717293437029),(1311,574474002033251765353211158610),(1312,8191322758109539254407),(1313,9445881516150320914622),(1314,66498963782564778993664145),(1315,1130525566757953671),(1316,4362584093),(1317,69826572509246),(1318,69826572509239),(1319,1842034374364053553),(1320,77380661308244735987212496),(1321,1098999269854716051),(1322,56078180343826),(1323,9003051565391419875492),(1324,1062977070777933987),(1325,9408852908469007302810),(1326,1153061706366836926),(1327,69823350890549),(1328,131957301805245),(1329,999919528296767623),(1330,35737685082148),(1331,8892253978219376779409),(1332,69521425955105635693084806),(1334,8523427187535832752292),(1335,2416658),(1336,1040435979809628329),(1337,13503584177088541343783),(1338,752166015869927494),(1339,9408708772936610529430),(1340,8523224525002509721750),(1341,27203708975713965023117358),(1342,1031425482020004004),(1343,531481387455930422),(1344,77379554481079015601078406),(1345,222104973066279),(1346,125906363785385),(1347,4362584117),(1348,1071983720276615337),(1349,119860996194508),(1350,1031430430090764457),(1351,3689619059859966492690),(1352,1837528577726980174),(1353,9408924972660920205478),(1354,62129789739056),(1355,10847216996728672141366),(1356,1040457421293019305),(1357,67077793226822),(1358,959366236768223379),(1359,51682885484599),(1360,69825498357789),(1361,67076383744045),(1362,8560068465856640852101),(1363,73752924623204367514050724),(1364,50581092057133),(1365,77078245453459833969164431),(1366,1008926177124515936),(1367,8523251547150365376681),(1368,49483258363922),(1369,77378373754336014173970577),(1370,531485236081909798),(1371,62129185718308),(1372,77380661150554419477798982),(1373,130306356584580),(1374,77077212323189069018480783),(1375,27203708975712865108738092),(1376,131406002446470),(1377,127558852722851),(1378,131399223705680),(1379,70126220951341721758015622),(1380,17047535735),(1381,14228357173),(1382,1067474069577007261),(1383,2576168112700828905860487593828381),(1384,3542193746400837730332),(1385,14026547294),(1386,14966988897),(1387,1031427681043259561),(1388,3691421734),(1389,77380144799411771631214737),(1390,8560329705974398263431),(1391,1783478785128718412),(1392,60814756975272601977334515503026651196),(1393,1819488887966670892),(1394,69826907922514),(1395,8523538514),(1397,66498963705999737037709452),(1398,1071983720075411495),(1399,1157565304919687264),(1400,9408924972108949561510),(1401,864791192536801334),(1402,73751411801025937525948471),(1403,4169455102501000265774),(1404,6510329947),(1405,77379554481080115716956305),(1406,1008911878170869847),(1407,11208220727),(1408,490944592427466770),(1409,8781690634855623934039),(1410,14966317111),(1411,9408708777335999340706),(1412,450391851661623333),(1413,981897982156111924),(1414,62129655357488),(1415,77379554490085665703985309),(1416,47833453936695),(1417,69217755492009345446109236),(1418,126457663250575),(1419,73753367372096930460311721),(1420,119860593524904),(1421,1085469776657326242),(1422,53332622925904),(1423,14026793057),(1424,77378373722800370482413725),(1425,77380661420835823968157760),(1426,3252277),(1427,59379802447925),(1428,67623992074276),(1429,633902378027490739008688488652),(1430,92369446248509),(1431,50581561843748),(1432,134152768102563),(1433,9445881440274957778999),(1434,4362584123),(1436,8117414157133615915155),(1437,631417430230410524706970222739),(1438,76775239046120354976940086),(1439,9445881521098123239623),(1440,77380661380311125580972207),(1441,47832917008403),(1442,72846303919357355160314006),(1443,161635054903335),(1444,1324123168478519315),(1445,596742716164876160082612895876),(1446,572024230805119023),(1447,8523427187534893187207),(1448,76775645023141754001875113),(1449,490925348289396781),(1450,14905541233588763631669),(1451,1819524075828551724),(1452,77380144799411771899764896),(1453,4686022498752313917487),(1454,30830929205961265462493223),(1455,76775645027646455489609894),(1456,1324114371378864147),(1457,6789226075724599779415),(1458,477900472504155614534926876822),(1459,8892375605650314879142),(1460,58337681405931764137042065),(1461,1130507972356915350),(1462,508962838354911250),(1463,70427603671345663134802062),(1464,77379554359464781218594973),(1465,1013408883010674740),(1466,9408915964910768808070),(1467,60150848751903525773131908),(1468,91817140215861),(1469,8855504629451168415901),(1470,103912037032037),(1471,3800434650984487641106),(1472,508966136890007599),(1473,117661570228367),(1474,8818399452329718177942),(1475,8892407130847169839230),(1477,9408884439714383716527),(1479,69826371108929),(1480,2854842513474000280329566383196065650500247714),(1481,1085495069048594558),(1482,631419546256301607894142754978),(1483,631419546256306113692793381026),(1484,71939609694265668510605484),(1485,8117414157133615865989),(1486,62127776047141),(1487,8560329707623531487365),(1488,574474000446768720772995268740),(1489,77075920906969478210011286),(1490,571983915489803958288179249239),(1491,1031444175731146949),(1493,75566055071188231870718099),(1494,77077839584557265688633541),(1495,56079321194514),(1497,64877495017559),(1498,64877494984723),(1499,69822587354720235020370070),(1500,3726503540807862362130),(1501,100066027552821),(1502,950363987329343654),(1503,77380144655278989490167977),(1504,73751596286481079238762665),(1505,9224471039423366734002),(1506,1148552060096651427),(1507,515044718053547159299254501508),(1508,77380661420846272550281435),(1509,9445881507353221144751),(1510,4353890998797371555858),(1511,131398552444998),(1512,14965989446),(1513,1315159399866318900),(1514,6510190621),(1515,531481387657338959),(1516,130299040931876),(1517,1153061699252314167),(1518,7423676388583081296061343298338879),(1519,869295894494994577),(1520,1080987068756901952),(1521,3350581),(1522,6510329943),(1523,633902377621428111828247306292),(1524,572013783363928119),(1525,64878098964534),(1526,122602459422802),(1527,531481386717552695),(1528,589329584920765330977990492356),(1529,8781505959233355628593),(1530,31888924573725),(1531,73753182891143744342892677),(1532,1080995317645107374),(1533,77077913376038257987870882),(1534,70124449861227770748911780),(1535,77379554490089513994657937),(1536,1013431976379195590),(1537,1103503968993730758),(1538,69521425955105635693084871),(1539,116560446890044),(1541,77380661420837475651690679),(1542,139652338999382),(1543,1035947775090065607),(1544,100065692762245),(1545,9408884439714182652111),(1546,7932987261437885997188),(1547,4169455086006648061970),(1548,38386900045993434497392686),(1549,217709476847662),(1550,1148550411634647175),(1551,4949474987839121394242693149343949),(1552,118761551667379),(1553,1837521980522872908),(1554,9003024538847128756434),(1555,1013428127954018461),(1556,999917878962077875),(1557,67103352950414751847989380),(1558,64986994743195018181247069),(1559,6789194547778630762629),(1560,279807093676060184251115978796),(1561,633893309312767021187264168093),(1562,8264938577275021828206),(1563,127558852591779),(1564,9408843898519966613556),(1565,37178638417266694068584492),(1566,11953999126450166874161),(1567,4021822604766240948252),(1568,515045322516465976012119834758),(1569,8486515704233505497222),(1570,69521425950599287017750662),(1571,126457864577158),(1573,134151357866045),(1574,6308945999),(1575,77379554476576516559511712),(1577,67103316034428399917351046),(1578,3317813),(1579,6715272442052011352151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719866,get4 s2719866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13824a3c48714fd 0x29ae26884c901ee 0xf02574c0f70cbd 0x24ca1e0c3950716) (w 0x5840c58535137a 0x122c0c74b378a72 0x4a43ef863b0b56 0x2ba426684e1166e)) (q (w 0x15042a1837306da 0x251c35a8a6b0a16 0x1c3433080ed0d0e 0x163436c866309da) (w 0x14e41df857d0b22 0x165c33282c50592 0xc24187817f135a 0x28da076c09b062a))) (q (q (w 0x2e442644309888a 0x135c2bf85b30b6a 0xc3e2f98a250a42 0xefe2b1856b078d) (w 0xbac2c583fd0029 0x134c53044e18912 0x2fdc1068967095a 0x70c47282d701c2)) (q (w 0x12ba4a3c489150a 0x8d2430c1df10c2 0x2f0a542ca9d073e 0x94c2e14ae98b66) (w 0x2bea59bc34f15ee 0x133257dc5f9070e 0x9c4654b898912 0x8ce0e1820d0466)))) (q (q (q (w 0x206c2898acf1165 0x181a567c4ed0b52 0x20a40014b8d80e6 0x22a446b4b919686) (w 0x2ea64fd87de9153 0x11825d8c5a114fd 0x23e25e1c3710812 0x1bac1db48f985d6)) (q (w 0x16c1ac80508dd7 0x13f425343598152 0x6660cc88989813 0x2992624c4290785) (w 0x316639d8c518372 0x316e3ca880f0f11 0x3dc09e82310415 0x1e44d581cb10ca))) (q (q (w 0x104c20c8c0e98bb 0x2e9a607c47d0902 0xf641eb83f106b6 0x265c3ca43d98736) (w 0x1824039872698bf 0x109c388865901b2 0x1004230845d06e2 0x1dac2c6839b076a)) (q (w 0x1c9c06c871098c3 0x106c362807518c7 0x3182632c58d076a 0x31943c0840103b6) (w 0x1dac2c6839b076a 0x155c4cf85fe83b7 0xdfc2abc5390ab6 0x6145e3499f8d4e))))) (q (q (q (q (w 0xf6c29b812b033a 0x2f1e02e8608833b 0xf9417786590cfa 0x155c0ce8b8707b6) (w 0x24245ea83690f2a 0x1b1420684611046 0x2ac20cec7810d4e 0xdac1b883e500ba)) (q (w 0xbbc17f86db0cfa 0xb2c1ed82df05d6 0x6145164b87803a 0x155c2b085370bfe) (w 0xddc3888795035e 0x1a9c16f82ff06d2 0x5ac1f645378f02 0xf6a516c3bb03ea))) (q (q (w 0x74165819d0a6e 0x1e041688b87094a 0x1dac1cd81db07ba 0x14de0d78710833b) (w 0x17fa4cfc361133d 0x1b142b080990152 0x117422f840d06d2 0x14dc4cf86db07f2)) (q (w 0x317c21086a70f02 0x2663c08421094a 0x6dc0ee81d90e4d 0x267c36d83f70b16) (w 0x108404c823918be 0x16341cd80c9033a 0xb4424e83dd0f02 0x76c3b583a9094a)))) (q (q (q (w 0x6761288c628133 0xcfc23083711561 0x1c4406c872700e6 0x6743628417126a) (w 0x13ac2e085c90b56 0x2642c689830802 0x1dac0ed83dd0f02 0x1474592867a833b)) (q (w 0xb7c25e84b902de 0x1174210897907b6 0x10041cd80d90e4e 0x1e3c56487110a72) (w 0x674253848512e6 0x1e042c680991306 0x6763b581db07ba 0x142c21089d90971))) (q (q (w 0x1e3c564855708ba 0xcac2538973090a 0x10041cd819d066e 0x1e0404c858d1306) (w 0x6763b581db07ba 0x6740eec8230f29 0x163404c89830802 0x1dac0ed83dd0f02)) (q (w 0x1e5426c87108133 0x76c1ee87811046 0x26425189830802 0x252204cc76b0b1a) (w 0x93c1f6419d80f2 0x203410f828307f3 0x1cc0ce873b0776 0x1c4406c80db0e4e)))))) (q (q (q (q (q (w 0x127604c80c90b2a 0x1c9c266859916f1 0xf3c06c84d5167a 0x1e3c24481db0132) (w 0x2a04cc711093a 0x27320edc41f082e 0xbac449449d8842 0x12e63f8878e894b)) (q (w 0x14de1cd844507a9 0xa6c62c80f70415 0x22c04f80ad0e9a 0x155e33e82f300de) (w 0x5542ab82ef0971 0xd6c095812f02a6 0xf5c1ea872701ce 0x3242be8591075e))) (q (q (w 0xe6c00e82cb0f12 0x741cd89bb0a6e 0xc2c22a83d48a6f 0xe6c29b82db060e) (w 0x2bac3624537803a 0x39c03a812f02a6 0xebc18583350e4e 0x744dd82db0b22)) (q (w 0x14d21d7c39b0a6e 0x6ac26b8055030a 0x3a43a684d1099a 0x121c0fa87170f1e) (w 0x12643538571090a 0x30541e7873b117e 0x19f229bc2cb0df2 0x5ac1778a5500ba)))) (q (q (q (w 0x11540fa81f307b6 0x12642b884870f1e 0xb2c1cd80c90b32 0x84414d4557803a) (w 0x19f40e58a790416 0xf6c095812f05de 0x3dc11b845501ce 0x14dc2ab873b0972)) (q (w 0xc1c18583350652 0x3241d783dd05b6 0x7416587890736 0x39e3b580990e22) (w 0x2ada14dc4b90f11 0xebe3ca83b30802 0xeba22ac9030f29 0x5bc08743af8192))) (q (q (w 0x1e3c24384bd0f86 0x43e19f82df05d6 0x24d408788591805 0x106c20f84170f02) (w 0x2cbc12882410d8a 0x164448a872709f2 0x3241d983b70802 0x39c1d785390736)) (q (w 0x43e3b580990f12 0x1c9a25cc41911d1 0x1d3443b859114ca 0x84408f45378192) (w 0x135c07b8537035a 0x43c2b388bf1592 0x1c440738789075e 0x1e9a087c76b0132))))) (q (q (q (q (w 0xebe5a28a7905de 0x246229bca650e99 0xebc33e8c5f05de 0x2b2453c81cb075f) (w 0x34c5db4557917e 0x1c9c29b82110aae 0xe6c06486f9046e 0x155e45f8ac90ace)) (q (w 0x1cac20084d703b9 0x80c3ed85871306 0x1c9c29b82110516 0xf3c0ce80d701a6) (w 0x22fc56480f70aae 0x1e0406486f90ace 0x14bc49a41dd87ba 0x107c20b84d1027a))) (q (q (w 0x1b142c381c91306 0xa2c03a82030fb6 0x67406b80d30e4e 0x3dc10886f9079e) (w 0x72c06983ae8aaf 0x1be42ab8a79176e 0x8441ee87810736 0x2a5c17b8460875f)) (q (w 0x2e344c186270802 0x7b42be81c30e4e 0x108458e4557890e 0xb8c30483db0cb2) (w 0x12f402e82df05ee 0x81c3f180e90cfa 0x121c108839b0aae 0x4f22b3c789059a)))) (q (q (q (w 0x1d9c14581c90fda 0x84437c856701a6 0x80c17c8a748acf 0x674069828b0aae) (w 0x1e3c14d84870ace 0x32437c8211075e 0x1e240ee83dd0f02 0x2a5c3168a90875f)) (q (w 0xbf417c846108be 0xa6c24389770432 0xa9a2abc7890f1e 0x13e430781bb15c6) (w 0x1cc29b8247150e 0x10041dc85910e4e 0x1d3406482fd08c2 0xf743c08789075e))) (q (q (w 0x26438880e7021e 0x8da2b3c76b0736 0x12620cec0d7033a 0x14dc2b884970ace) (w 0xebc2ab819d0e4e 0xf743c080c903da 0x39c3c4810f03ba 0x6763b580990e22)) (q (w 0x23642b883170299 0x8de39d87170f2e 0xebe0a58145054d 0x1e2408781dd046d) (w 0x1dac04c871101ce 0x16fc4064237833a 0x10044c185910e4e 0x125c24c82fd08c2))))))) (q (q (q (q (q (q (w 0x189c13e81288a6f 0x121c0fa816b168e 0x3243c485370ae2 0x67439d83dd0f02) (w 0x1c44073810f03ba 0x14da2abc0990ed6 0x3242ab81f30ae2 0x43c0ee83dd0f02)) (q (w 0x26438880e70f12 0x155e0ce873b0ed6 0x1b14109825f16d1 0x295403980710e4e) (w 0x6ac0f981f504d2 0x14dc3538571090e 0x1e0406485570246 0x1e2408781dd07ba))) (q (q (w 0x1dac04c871101ce 0x8dc3a6819d0e76 0x1f9407a867c8133 0x43e2fc8bbe81cf) (w 0x1e3c091c4871761 0x1e241458a71033b 0x7b437c80d901a2 0x77604c87770e22)) (q (w 0x3dc3f981c9155d 0x19404a42378422 0xadc08282ac812b 0x416108828b1642) (w 0x41429bc0a90d4d 0x1d436286f901c6 0xfd404640e38e4e 0x14dc3d28095013e)))) (q (q (q (w 0x1b14071812f02aa 0x236445872700ea 0x8445578a7f0f1d 0x7642b881b703da) (w 0x1ddc38880c90b2e 0x54c14582390e4e 0x26437c81dd011a 0x2562168be4811b)) (q (w 0x1ddc37c881d0f02 0x14dc59040e38422 0x76637c84570bf6 0x2b404f81550209) (w 0x38c0ec87810836 0x1c9c03a86c50df2 0x54c5b2889881c7 0x1b1437c821101c6))) (q (q (w 0x38e388872700ea 0x1fb4104884b01cd 0x1c4406880d70516 0x2340718591041a) (w 0x23604c876b0df2 0x38e10980f113a9 0xc05685751769 0x2643bb85970d8a)) (q (w 0x43c1f086ea81cf 0x39c0388a5508aa 0x64c0fa82b7023e 0x27540db858902c2) (w 0x165c06480e303ca 0x23439d80990eee 0x19f406c878903a2 0x1dac10985910fca))))) (q (q (q (q (w 0x164457a40e381ae 0x2643bb80e304d2 0x84c3b5808d0e76 0xf0c1a6851c81c7) (w 0xa6c24382f90dde 0x181c05f86790f1e 0x5843c480c900e2 0x316c29c80990eee)) (q (w 0x97c36282390426 0x36407186f91096 0x9041f640bf8192 0x5ac03980e3849e) (w 0x6e441481f5101a 0x165c06480bf0e4e 0x23439d80990eee 0x13d42e4408d8e22))) (q (q (w 0x16fc3cb40bf84a6 0x15a406c893e81cf 0x32440685c30e4e 0x125c2b8871681e3) (w 0x91c39380d90f12 0x165c06480e701e2 0x36439340e78e22 0x32448a8b270f12)) (q (w 0x41617c8b1081e3 0x183c31386e716c1 0x414138826b0252 0x9c44a08b46820b) (w 0x12cc2b881f303ea 0x1e242cb829b0932 0x3643c484f9020a 0x39c07889750192)))) (q (q (q (w 0x1ddc046874d0e22 0x1d3462887270132 0x1262073c0c9011a 0x165c2b985710e6e) (w 0xfb2078c0c90eee 0xa9c151810582ca 0x3c604c80f0821f 0x6f40dd83af021d)) (q (w 0x1c4406c8727048e 0x2343a680f10f12 0x43e4e1871081e3 0x122c11c87270b22) (w 0x1dac2b680f10b86 0x39c39d808d0e9a 0x1cec11c810e81e3 0x2994393859101ce))) (q (q (w 0x2343a680c901e2 0x6743c4410f8ed6 0x1cec38880d914e2 0x3c4532872701ce) (w 0x1ddc046874d0192 0x1d3415182690132 0x27a046c10f011a 0x25ea04bc0970456)) (q (w 0x104c61240998be6 0x1582073c3a10b1a 0x2c2a078c4fd09b2 0x13a087c38306fa) (w 0x22442f54153830a 0x61656284d082ab 0x6761bd83811615 0x76603d80790db1)))))) (q (q (q (q (q (w 0x17020eec8810e41 0xa0459b8af70822 0xc1432a866b0512 0x55a135c5a90457) (w 0x36c25484ad0666 0x9c61778a0682af 0x2c2a14dc8990579 0xfd61f88419089a)) (q (w 0x226413085250c15 0x22b40cc88c488ab 0x1be0e6806e8333 0x7362c68c1f1615) (w 0xfcc1ec80670b15 0x16341cd83b5076e 0x202c2e040678912 0x163425384eb0b52))) (q (q (w 0x1266422884287b3 0xe6c25289c70399 0x1c03341cd8b1a 0x14d409a81ce8a6f) (w 0x30e42688a070b16 0x40c51b82ef07ee 0xeda081c30b0736 0x14dc08186d905ae)) (q (w 0x12242c6839b0d9a 0x40c5198b0a8207 0xf4a081c58d0736 0x1c7408182eb016e) (w 0x40e392839b039a 0xffa05bc0b70e49 0x16cc2c5886500d6 0x35425683a9174e)))) (q (q (q (w 0x1354244858d0932 0x1c944f88726826b 0xe6c6098134839b 0x2dc0e684d50912) (w 0x1b641ee871d0d9a 0x12240818add173e 0x1c7205bc6fb09aa 0x1c9c45f83dd1246)) (q (w 0x3174389839b0932 0x2c5c56e8b9f0db2 0x122405b858d09a6 0x2e9c1ec41038d9a) (w 0x1c9c47c810300ce 0x2e7c36c839b0932 0x16342698b1715ba 0x19e3668489016e))) (q (q (w 0x1bea05bc9650fbd 0x30e41ea406780ce 0x49c53182f28207 0x54e1b28152826b) (w 0x20ca0e6c58d05b5 0xd9638e81cf8802 0xf663b98c1d05e1 0xfde1b2837d0d21)) (q (w 0xfdc58584130e31 0x2892195c32b06ca 0x24043cb43658bea 0xd4c3db87aa87ef) (w 0x1924408449986ae 0x15140c586330a6f 0xf941b48975114a 0x155e27684f309ea))))) (q (q (q (q (w 0x49c393850d16ad 0xb8c38d865707ba 0x1c742ab82df0eae 0xf9427a84f31066) (w 0x1c6a171c4b30e32 0x13d616f8757024e 0x311a2abc3bf0b81 0x1c6c09381030052)) (q (w 0x1c641ce84f50aae 0xda44a287270966 0x155a081c30b05c6 0x40c1ee871b0eae) (w 0xc2c18887190712 0x40e17184b30a72 0x151c182818d10a5 0x13b44bb89fd1352))) (q (q (w 0xf941b4871f090e 0x39c38d41278b2a 0x49c1b482cb135e 0x191c40842e38e32) (w 0x1c6c3ab86e7063e 0x163417183b107ba 0xcac1b48127091a 0x1c6408184b3073a)) (q (w 0xc4418583888207 0x252a081c1030a72 0x2e6c4804127890e 0x16ec48080ab0472) (w 0x19418a83b30596 0xe341ee88690612 0x1c7c1ff84ed0712 0xcac36680671872)))) (q (q (q (w 0x14e41ce830b0622 0x2e0427742e38b66 0x1c4c589871f09da 0x1bec38b83c7087a) (w 0x263c0308397176a 0xda404785970006 0xb8c38d85cb07ca 0xc2638c81030e42)) (q (w 0x11dc1d981cd0769 0x1452482690bda 0xe2419585b3073a 0x1abc18585390622) (w 0x2a6403585d8839b 0x13b438f858d0912 0x17b42f8850b0a82 0xbc452482690df6))) (q (q (w 0xda418486af039a 0x40c39082e30622 0x16cc38c839d07fe 0x30e4512406b8656) (w 0x7362198b8e8207 0xb8e200891b0e39 0x7fe2c481ff07b5 0x1c9a184c2730e25)) (q (w 0x6c4559438d8f62 0x13d626988f889df 0xbfa2abcbdd0ba5 0x10bc1b585cf0692) (w 0x159e0ce8478885f 0x146c2e7845905d1 0x196431886510cf2 0x564020442f885e)))))))) (q (q (q (q (q (q (q (w 0x122426a8adc8a37 0x174e45587128aeb 0x1766240832b08f9 0xf6a2ffc45707c1) (w 0x2ac2305c0250042 0x1abc323c071084e 0x1a4430580590152 0x10841b4837106d6)) (q (w 0xcc3e8838c8cab 0x1a4430580a900a2 0x1954230840d0d5e 0xe3232ac4210d9a) (w 0x16c30580351872 0x103435780a900b2 0x117c22e869106d2 0x115c1f1839b0caa))) (q (q (w 0x1c4c1c6c5ff035a 0x1c4c03d8a768cab 0x17fc2198727071a 0x8244758726871b) (w 0x1954108807b14ee 0x20b21c6c5ff071a 0xd5c2a685ff830e 0xcbc0198389051a)) (q (w 0x182c054805900a2 0x103435786910356 0xddc4cb84610842 0x1c9422b86cd0736) (w 0x2da197c719071a 0xa8c0a185b10b5e 0x10cc2c9827b054a 0x3d41088b4a816f)))) (q (q (q (w 0x1f7c389813f0df6 0x1c944638289050e 0x100c2c985b1000a 0x2dc38a81b10866) (w 0x11741bb872506d6 0x205421986910f66 0x72c03c8206816f 0x6c42fc8136871b)) (q (w 0x182e21387de826f 0x112432ac4191615 0xfc61f8849d0e3a 0x82c2aa80f70df5) (w 0xa1c3898c1507ae 0x2c2c16988c704d2 0x108436684450892 0xfc41da857d0766))) (q (q (w 0x51c24d43d78736 0x1f7c27c85c3093b 0x11743d989850806 0x231c3e381710502) (w 0x1c7c2d483d70e3a 0xed41d9858d0596 0x164c1cd842107e2 0x13e44be842e87af)) (q (w 0x117420187df132e 0x1ecc1448281130a 0xb2c38f85a9118e 0xef41da83b30b1a) (w 0xb8c21985930736 0x5bc31a43f18e3a 0xa1c30287d30da6 0xb5c4348c150e26))))) (q (q (q (q (w 0xe6c1eb86cd0dda 0x1f7c25d85d0885f 0x1c7c24384f71146 0x10be2c985a9085e) (w 0x142c41f81370d21 0x13ac21784390f8e 0x90c12987151036 0x1abc2c987bf1202)) (q (w 0xe6c2528721067e 0x100420d84131616 0x24043aa424387e2 0x11ec05780ab0e2a) (w 0xb7c17f83690d22 0xed41d98c030596 0xf5c1cd83f10486 0x110421c8ab08487))) (q (q (w 0x1c4c02e8287118e 0xecc1698c151856 0xf5451b831b0d9a 0xf5e1cd824307ae) (w 0x90c1eb841905c5 0xb8e2fc84b88487 0x46a1ebc24d0ea9 0x4421f8c4d701ee)) (q (w 0x28c36c83690086 0x1abc21980b7102a 0x1a44001805f00ba 0x2de12183dd0e3a) (w 0x1c54219827b0149 0x1abc00180b70152 0x90c1ee871d0d22 0x90c1ee871d1342)))) (q (q (q (w 0x44620686ae816f 0x1764121c0af0d21 0x10be1ee844b0bee 0x1f225dc0b70e4e) (w 0xa4403e466b92aa 0xaa41578b390db7 0x1c941bb84ed0de2 0x17400146ed8bea)) (q (w 0xcfc558466b8cd6 0x1740438b0b0e57 0x163416b89828e6f 0x1dcc376871e8ee7) (w 0x23c33587370db2 0x12ec38e80b70e4e 0x18945be809c8cd7 0x1bb636c87730e3e))) (q (q (w 0x1bb439285f51485 0x169c36c86db0036 0x1c9c2d98b0b0b6a 0x19ac2bb8983016e) (w 0x2c2c19f8659178e 0x2dc393866b0b66 0x2c2c2d980868cd7 0x2dc393805d0e56)) (q (w 0x27c05486908db7 0x1bc414682610072 0xd94392837709da 0x1b3418885b305e6) (w 0x12ec38e80b70e4e 0x33201cc7730e3e 0x13b424b85470282 0x23c40b7851d06ee)))))) (q (q (q (q (q (w 0x19fc2ca84870f86 0x18bc32b87210c3a 0xe4585833f05d6 0x1b6c36c87730e3e) (w 0xe6c33583db05be 0xe625d871d016e 0x9c197c32f0df5 0xcba335c0b70e4e)) (q (w 0x28dc33583db0056 0x1c9c1cd80390057 0xe625d871d016e 0x2dc393839b0055) (w 0x1f4428085588057 0xd344b6432f8bea 0x151c2a081690d8e 0x1c941bb84ed132e))) (q (q (w 0x1c9c36686fb065e 0x12ec38e829d016e 0x59a197c0670e3e 0xcbc17941678bea) (w 0xe3c19e432f860e 0x1f2282c5050152 0x1566047800300ba 0xf43dc87d10a09)) (q (w 0x1b6401d82d30ee6 0xcbc1ed855900f2 0x1b3401c830b0056 0x1c7405b87270736) (w 0x6c402d402b8976 0x291201cc0a9006a 0x113c001869100ba 0x1024201802b1872)))) (q (q (q (w 0x12ec38e8111011e 0xae20080b70e4e 0xa8c15281430299 0x1c4c01ec2730077) (w 0x53601587150223 0x25f44fd83af0fbd 0x23bc37d432f8b2a 0x9dc53d45058312)) (q (w 0x15664c782a5054e 0x15e454983cb0761 0x3dc07284d70666 0x265c392814d0a0a) (w 0xdac2ac86fb06d2 0x100c18d842108be 0x1c741cd84011872 0x1c5405b87270896))) (q (q (w 0x1b1c5d4414d8056 0x2e9c27e833c8763 0x1c842ca83b10e3e 0x1a4401a8559029a) (w 0x263c22f836906d6 0x100c35789970e4a 0x113c2288421081a 0x1c7401587150636)) (q (w 0x2dc3938c390896 0x2e9c4c1414d8802 0x142c2a084ed0e3e 0xddc18583070bde) (w 0x2dc3938725029a 0x62c4a143cb8802 0xa9459a86450b7e 0x265c1e582690546))))) (q (q (q (q (w 0x1c74300840306ee 0xac38a87250636 0x159a1e5c4010c6e 0x2dc39383dd0be6) (w 0x1bea282c14d0802 0x159e0128055035e 0xf6c322c07b0221 0x1c541cd85670cd7)) (q (w 0x159e0a686910056 0x19642b38bc70db1 0xb4c19a83291212 0x1c7420189830596) (w 0xc2c18d83cb0a0a 0x5ec26543cb8802 0x14042a7822f027a 0x1a4204ec33d013a))) (q (q (w 0xa8c11c809d006a 0x1484512899104d2 0xf541ed83ad05e6 0xc1c05b87270736) (w 0x5341e585790aee 0xc2c28286cd0802 0x284204ec02b0e2a 0x13c03e81530256)) (q (w 0x6bc02a800300ba 0x27434886fb006a 0x15dc18380b70e4e 0x1b340a6808f0796) (w 0x2741c28690813b 0x150430088b4813b 0x17a2117c3690706 0x1c743008377158a)))) (q (q (q (w 0x2ac23d43d58e4a 0x8bc1ea83dd0a9f 0x27439284ed0d22 0x10040a680b70e4e) (w 0x163438f85770056 0x21cc2dd409d8796 0xf74282872509da 0x1abc480840d0e3a)) (q (w 0xac38a84010616 0x8be1e5858d0e3e 0xf5639284ed07a9 0xd41ea83850acd) (w 0x27451b83dd0d22 0x15dc2c6871f045e 0x2dc393839b0796 0x156204ec02b029a))) (q (q (w 0x121c10c898f0762 0x1c5417787210b2a 0x19ac20184090056 0x53401587150736) (w 0x54c2a680548433 0x34c03e8a110fde 0x17436c802f003e 0x1a4437d81af0006)) (q (w 0x82a117c08f0d9a 0x4443f78205020e 0x1b64017801f01a6 0x1a4437d800300ba) (w 0x1c5404780b70e4e 0x19621d8c6cd0056 0xec21e5c6091402 0x1c9c2be83ad045e))))))) (q (q (q (q (q (q (w 0x8640a6809d016e 0x54c0c0422f8e3a 0x6bc02a835f009e 0xb7c17f86fb06d2) (w 0xfc419787208303 0x1bec0d7807d131e 0x1a440c083db065f 0x7400d8909000e)) (q (w 0x8bc4c182cb05b6 0x27405b87270736 0x10040a6802b0e2a 0x8642018409091a) (w 0xcfc197422f8e3a 0x65437d432f8d22 0xcbc1ed835f00aa 0x6c003869106fe))) (q (q (w 0x2c2c16582db003a 0x15dc2d985b51306 0x2dc393839b045e 0x5340158715013a) (w 0x102424686cd0802 0x8be38e82190806 0x6c2bb81810d21 0xf4c1da82cb05b6)) (q (w 0xe6c10c822f0766 0x1c7404e80b70e4e 0x6e2468401029a 0xb2c02e89091561) (w 0x10043b989830db2 0x191438a41818b1a 0x244c17f42198056 0x2842117c05506d2)))) (q (q (q (w 0x6a4117432f8fc2 0xcbc08841a98066 0x16cc1ff80890352 0xb7c17680251616) (w 0x604348821907b6 0x100c00d871f0b1a 0x1c541cd871d0812 0x10040a6809d0056)) (q (w 0x6e36680b70e4e 0x28dc2d981031885 0x6c1ee85050be6 0x27405b87270736) (w 0x2dcc23d401b829a 0x1c94200806b07ba 0x53401587150036 0x1c7a081c0b70e4e))) (q (q (w 0x4460bf877307aa 0x6c3928103010e 0x53405b87270056 0x24c02c40878802) (w 0x8641ed802500aa 0x1a4437d8195010e 0xe6c1ff806b0112 0x6c39280b70e4e)) (q (w 0x10040a6802b0e2a 0x86452040878d9a 0x442049c14d0736 0x1c94047800300ba) (w 0x2dc393802b0036 0x2740438b0b0126 0x21d2049c401029a 0x24c1ee8c0116e6))))) (q (q (q (q (w 0x53404e80871616 0x1e442ac40878802 0x10242018831131e 0x18dc585871d067e) (w 0x21c2bb85a70b66 0x2dc393801b0e4a 0x27401584010e2a 0x1abc206871c8037)) (q (w 0x14fc39240878036 0x17cc17f85bb10f2 0x9a41d985ed0596 0x16cc38f89011492) (w 0x6c357840101ce 0xb7c1ee802b0e2a 0x1c9c0a680871802 0x1c45584087816e))) (q (q (w 0x2c2c19f840f080e 0x6c357809d010e 0x21e20986548037 0xfb2049c1830a69) (w 0x80a03bc59500ee 0x5d204ec5f10b06 0x82a073c229029e 0x3dc25884cf07a2)) (q (w 0x165c606410389ae 0x53603a86b88223 0x1d434841758e36 0xbc41ad89ce8303) (w 0x9dc136860c8353 0x7940fe86128433 0x60c105422f8386 0xcbe07d88a70307)))) (q (q (q (w 0x342448ac10999 0x7e40f2435b8746 0x12a20fcc1c30452 0x1e6c0ef84ad1576) (w 0x1c2c7848900da 0x1a41d1839f0b02 0x7e41ad84ca80d3 0x1a62c7848900d2)) (q (w 0xd74036c07905e1 0x3426684cb0416 0x70c034858b0462 0x8b4117858f0912) (w 0x1224034858b046a 0x1ada034c58f0386 0x7a20fcc73f049a 0x8a606f84a902b6))) (q (q (w 0x70c24480fb027a 0x8be03480130b1e 0xcba114c58f0451 0xd74114813d00da) (w 0x1a411784cd0996 0x70c244800d0026 0x4f41d388ec80d3 0xbc427f831103d2)) (q (w 0x163c00280e10952 0x1d04495877680db 0x1dac43d873e845f 0x3fc332422f845e) (w 0x23940348b77099a 0x1b7424481c3041a 0x8a4283422f845e 0x1b425684a905aa)))))) (q (q (q (q (q (w 0x30c07f82c501c2 0x122426584c9114e 0x1b6034858f0386 0x202425480e105b1) (w 0x162c1d3830b0a0e 0x163c0e18489105a 0x8d6036852100d2 0xd6e0e184890451)) (q (w 0x8d4036850b045d 0x285c266422f86b6 0x8bc07d852f065e 0x1b7403681c30912) (w 0x8be2c789f280db 0xe745d38c090021 0xa410582310b16 0x163c0e184c705e2))) (q (q (w 0x12244d5822f027a 0x8c6291806d1586 0x3fc11ac0e10cbd 0x12b442f82c2875b) (w 0xec454c83ac8763 0x1a411884cd01fe 0x1b456184890b1e 0xb1407083b08463)) (q (w 0x122426584c901fe 0x1b456180690b1e 0xf560768682875b 0x163c1d883f181c2) (w 0x228411487ee88f7 0x1334014832f0416 0x70c244847b01fe 0xeb40368ac300d2)))) (q (q (q (w 0x8d2036c3ad0462 0x122403483b101b2 0x2ff432f42298b1e 0x1bd452c84cb0a92) (w 0x2406080c30136 0x8a624480690452 0x141a118c2ef0e91 0xb54254800b0a46)) (q (w 0x163c24482c3131a 0xcbc11a84ac865f 0x3ec1ad813d0b6e 0x133454c84c9186e) (w 0x8c4034858f0386 0x141a11ac48900da 0x16dc09e80fb16ce 0x12b425482d50016))) (q (q (w 0x70c1ad82c501c2 0x122411880690b1e 0x1a6036823505d6 0x2406088711475) (w 0x1b4118822900d2 0x1bd2034c58f0912 0x1354381406d8136 0x1fc103422980d2)) (q (w 0x1fe0e1820d113a 0x1a426984d50e1d 0x80c147884a846b 0x70c106807f0fca) (w 0x18cc4cd83c680ff 0xa3e2cb82df166a 0x170c1cb833f1601 0xefc1e382f10b8a))))) (q (q (q (q (w 0xa7c1058b030052 0x62c2cb828f04d2 0xb7c0e18489031a 0x8d403484c50982) (w 0x21e437b83c6846b 0xa3e2cb82df03a2 0xa3a020c0410365 0x1a426a8705046a)) (q (w 0x13542c7807f0dfe 0x1a4269806d098a 0xfcc19b800a80ff 0x6ce2c7877317ee) (w 0xb441dc841f0115 0x2a1427083fd046b 0x6cc1628079153a 0xbbc175839b0b16))) (q (q (w 0x70c244822900fe 0x1a4269806d0b1e 0xff41cd823480ff 0x5422885b88367) (w 0x2a141ed83fd0366 0x162c03f8079153a 0x163c24481c30736 0x5fe0bf86828367)) (q (w 0x2fdc0f4833714c1 0x3862c7877301c2 0x82c1b085e10125 0x1ec07f83db09a2) (w 0x3840d9817e8453 0x12241cd858b0452 0x1a4269858f0386 0x3ec0c140e180fe)))) (q (q (q (w 0x1b40e1813d1732 0x3ee03f806909a6 0x37c0f482630115 0x2a7454283fd01f6) (w 0x12242c788650386 0x5fe4738b988117 0x25a442882571096 0x1b42c781c3041a)) (q (w 0x60e03f806909a6 0x5fe116817f0279 0x1b40e187e510a2 0x219403f806909a6) (w 0x1c120d9c4890b1e 0x27843a6422989d2 0x223c11482358e82 0x7f4268850b00da))) (q (q (w 0x384045818300fe 0x8b403484d309aa 0x6cc244858f10ca 0x2cc23a8b3a851f) (w 0x14416889eb06ae 0x53c0ac886100aa 0xe7c147812b04c6 0x54c032858f10ca)) (q (w 0x12240d981fd09a2 0x60c347800d00fe 0x1a426984d50116 0x106c23780408117) (w 0xee41f084730832 0x7a425180df0dd6 0x163c0e1868f0116 0x13541cf80e109a6))))))))) (q (q (q (q (q (q (q (q (w 0x1060c1800700d2 0x1bfa045c5b5111d 0x14d2059c06909aa 0x2eb20d9c5b90622) (w 0x3fc26881b30b66 0x56c4308bf70586 0x4bc06f81e904c6 0x163c0e184890256)) (q (w 0x1fc03484d300da 0x135411441b38082 0x22c03480b301c2 0x1fc03484d300da) (w 0x163c24481c30b16 0x8b41f881e88167 0x2cc26180ff1732 0x1fc03484d30366))) (q (q (w 0x12240e1858b0082 0x5fc0f240b38b1e 0x12242c580b310a2 0x134c036858f0386) (w 0x1a3a059c07f00d2 0xecc1f086250212 0x12bc1338a61083e 0xe745d3858f03be)) (q (w 0x24ac4f087408213 0x14bc08481e9011a 0x4f4285852d11ce 0x70c2448b9901f6) (w 0x134c03684d50b1e 0x2cc070807f00d2 0x15140c58af681f7 0xbec42a850b0a82)))) (q (q (q (w 0xf141e387ef087a 0x165c43d89e90e22 0x1b426a870f0e0a 0x1604070806909a6) (w 0x3ec10e80b30726 0x2ce03484d50dfe 0x2cc2c780df154d 0x2ce0c1848905a2)) (q (w 0x24e0088ae90125 0x14ac07dc7d30e21 0x163c0e182690126 0x142c05984d309aa) (w 0x1fc24480ff09a2 0x9ec07d409380d2 0x134426a850b0e22 0x3fc034807f0912))) (q (q (w 0x1224268850b046a 0x80c10680e100fe 0x24e07f81c30126 0x3862958ae90021) (w 0x1fc07f84d10126 0x12240e1858f0166 0x1fc4a383d480ff 0x1a4269858f0166)) (q (w 0x1d4c47140418082 0x1c0a03fc1c310a2 0x10603484d50082 0xcf4034c3830d1d) (w 0x2e9c20c84af0f3a 0x1ec1ef83e10b1a 0x122454c80110082 0xe0c026802c8127))))) (q (q (q (q (w 0x1aea016c419067a 0x19c22e804d80ea 0x10844c18401083e 0xb41f0839b07b6) (w 0x1e7407f84d10a5a 0x1042c68489095e 0x178c105402d9532 0x2e9c01640b38b16)) (q (w 0xb61ea80930022 0x16241ef898707c5 0x261a07dc2910416 0xf7c1f1821b0fea) (w 0x104049802d01f6 0xb61ea80ff1532 0x11ac3dc89b302e9 0xa742fb8b230842))) (q (q (w 0xe4c03d821b07c2 0x72440b820b0406 0xcdc09e87ef0116 0xb424f80b90a06) (w 0x133454c84d10a5a 0x4407f80410912 0x129a016c06d07aa 0x4f41ef8503174e)) (q (w 0x15f40e484c10a5a 0x17dc5b5820b0bd6 0x4f2049c4890522 0x295c5c580d51746) (w 0x1fd41dc40fb89aa 0x2e9c20c80fb0436 0x24c02083df0b1a 0x3fc00882ef0052)))) (q (q (q (w 0xf841ea802d00da 0xb61ea802d05de 0x3084105878b16ed 0x3fc03680410e06) (w 0xf54014802d0022 0x16345d380fa8127 0x12a406a88428213 0x3ec05983330392)) (q (w 0x2ce54484d50912 0xcc423c8c350ed1 0x35408d84ab0652 0x1fbc2f385dd0a06) (w 0xe9c059857d0416 0x1354544850b0212 0x1b417780290126 0xb41ea801101fe))) (q (q (w 0xd341f38802805b 0x1f742e881690a76 0x122c19385930542 0x24e12387bf0b52) (w 0x2ce20984191631 0x1f7a07dc1c90fd1 0xa8c2e481650642 0x3fe4b88975054e)) (q (w 0x42638f894b0e49 0x1f120bfc0af1461 0x1efc2e18ae1064e 0x17141f385a90b26) (w 0x1f4c463834d0b52 0x15fc2da88428307 0xb7c17b81848367 0x125c2b78485078e)))))) (q (q (q (q (q (w 0xc3c37f41858936 0x77e36a87430e96 0x1b242c882131661 0x1f642cc83bb0d9a) (w 0xa3436882690b96 0x1644366421b8522 0xa8c5438c4b0453 0x312c1238228846b)) (q (w 0x23c453987c28453 0xe1c5ff42678b2a 0xa8605586de851f 0x1b5413482350db9) (w 0xb562c68a1c846b 0x117422f8403143d 0x2d1c0fa42f78f66 0x8444fb432f83e6))) (q (q (w 0x15a446185f08663 0x21ec38d43378b4e 0x206c1908324867b 0x28341e14325863e) (w 0x26e04d881886b7 0x2e7a1d3cb9300d9 0x17dc5e543ad89aa 0xf7e2c887e48763)) (q (w 0x2ed21f8c25d1781 0x16cc60543f38b4a 0xd8e1b18abc87fb 0x102a237c4510931) (w 0x15fc045440b8b42 0x11ce1708c488117 0x2ad203fcb3100fd 0x168442e44758b46)))) (q (q (q (w 0x126e2d1892e8933 0xbd224fc59d1749 0x16845f542f5926e 0x14c0bb804e8947) (w 0x2b3404b405380b6 0x16cc5e440978172 0x13ac47040b98be6 0x1fbc47f41778472)) (q (w 0x86c11a87ee8987 0x131e3fc882a898b 0x2782270c98b0131 0x5cc26545038a16) (w 0xd9a0b9c57f105a 0x14016450586f6 0x122454c8ac7001a 0x132a291c30b060e))) (q (q (w 0xf520fbc5ef03ee 0x52440645358016 0x206a29fc24f11c2 0x16a457b8b370822) (w 0x15263178667060a 0x15362d583e70b89 0x311224bc141092d 0x80a2b3c00d00f2)) (q (w 0x7ca2c5c20d0516 0x28da110c221043e 0xd241fd45a18896 0xd0c1fd4347868e) (w 0xfcc0014345868a 0x12fa2d2c40d085a 0x300a0b5c16b02e2 0x15fc57645b9980a))))) (q (q (q (q (w 0x18c11389288bbb 0x18743068603037e 0x1fc44be8149140a 0x1f5c08c4227890e) (w 0x136410980d9151a 0x178e0d4888e8bc3 0x6d211bcb51046d 0xaec0a781551176)) (q (w 0x61a0a7c291057e 0x134c07e84cf004a 0x5562fa897a81fb 0x18243088adf0809) (w 0x15dc4eb41b58006 0x10160e182068577 0x1422267c28703e5 0x23820aec15d0676))) (q (q (w 0x184219dc4f9062e 0x1c4c2cc81f30382 0x1372284c2690522 0xae40af848d0226) (w 0x17142e082391346 0x2c2c28080370ac2 0x17bc2d385b30a4e 0xc1428481670bda)) (q (w 0x4fc0d885f5084e 0x1a4436687250fa2 0x1c9c42c882306e2 0xda422e8343016e) (w 0xf22015c02b08c2 0x182433d403785ca 0x2294377415f8a3a 0x17242b485ab09e6)))) (q (q (q (w 0x208c38e41678b8a 0x14262b583c48a03 0x2ac2309c2cb116d 0x6c38c43c18782) (w 0x18be16983b28c4b 0x16e231bcbed08fd 0x105c585457b8af6 0x191612687fc8b73)) (q (w 0x14cc32ac82d0be1 0x19fc1bb85568a67 0x10ac4c288150cae 0x100c2d485930966) (w 0x199e215845d0812 0x1c9a335c58d13e9 0x140c25846678cce 0xa8a258c0f709ae))) (q (q (w 0x2d8a281c7151202 0x3dc258899d0422 0x8da258c6fb0e4a 0x236c15b423789aa) (w 0x1abc0568b71055a 0x1c7c4598acf0472 0x164c3668211046e 0x3dc29c87270b52)) (q (w 0x199c258871d133a 0x1c6211bc6fb0e4e 0x12c638d82ad816e 0x125211bc727046e) (w 0x125617f83691072 0xf6a333c34506f1 0x22322f3ca6b0bce 0x1c7448080ab0836))))))) (q (q (q (q (q (q (w 0x8e438d8719117a 0xbbc61786d88cf7 0x624348867b0bce 0x1b3400082a3054a) (w 0x9a40e585870fea 0x29dc38a87250412 0x3dc11b8207120e 0x3545a786d88bcf)) (q (w 0x241c2f384d502ae 0x42be85870396 0x3dc11b86cd040e 0x2e5c06a8a6c8003) (w 0x684348415789aa 0x6122bec0f7022e 0x61638d859709da 0x6141c6807b04c9))) (q (q (w 0x1b6403d818484cb 0x99438a89bd0396 0x32406989050e4a 0x55c38f80f70afa) (w 0x55e36682370002 0x223c29683d10be1 0x160c2c381c9027a 0x1b340ab87ef155e)) (q (w 0x600080f7046e 0x1abc5b9801b0a01 0x6436980510e32 0x6340c5811b0c6a) (w 0x4f410e890f0312 0x1b34285852d02a6 0xf443f54005800a 0x82c34880051422)))) (q (q (q (w 0x1b340d987ef172a 0x84438a80f7046e 0x2a9434840058002 0x1402002c0f7000a) (w 0x22da00cc01b100a 0x51c45c4153819a 0x63427882a70a8e 0x2840808044828f)) (q (w 0xa9402f80a50316 0x29630a82190c06 0x51c052861d02a5 0x1e4c28140a58e3e) (w 0xbc35780710c12 0x51c05282cb003e 0x1c9434880050226 0x410887150e3e))) (q (q (w 0x76400c8718800b 0x163928237000a 0x1c6450c841f0b71 0x140c0d184950596) (w 0x121438f8269098a 0x7e08185f08033 0x15fc16f82eb0032 0x3942908af109ae)) (q (w 0x84407b8237000a 0x19c38c40058002 0x35408d4005800a 0x7245ca8691032a) (w 0x148c2c68ac701c2 0x12244888a8909aa 0x3dc00287190d9a 0x3240c24019846e))))) (q (q (q (q (w 0x1c7c34881a10236 0x19e07b80050032 0x92421082fd0de1 0x1c9427685970212) (w 0x121451f40a58e3e 0x6cc3f780a50ade 0x1c6c2cb86cd00ce 0x1c9400c8237000a)) (q (w 0x215c22b8ad080cf 0x29ac045850b1322 0x934210810105be 0x22cc1e283c707ce) (w 0x15a42b7849110c6 0x12c17840e18fde 0x20b42608029030e 0x1214070408b8116))) (q (q (w 0x82c0c2808b014a 0x3dc002871b0b2e 0x6438f87250d22 0x19c08a82110e2a) (w 0x8dc36687ef0002 0x29629681868117 0x7242f1813d008e 0x1fbc04585830b0e)) (q (w 0x1a4407b80050d9a 0x40338115046e 0x11b40878b6e808f 0x6a43008025088e) (w 0x9626885f10bd6 0xdcc0c589e90fbd 0x142c2a0854306da 0x22e09f87150b2e)))) (q (q (q (w 0x11a4105888b1375 0x18042bc85870b0a 0x1c642f885eb004a 0x175c03380470116) (w 0x1c7c27687150d22 0x1438d87250032 0x8dc000821101ee 0xd4c1af8054804b)) (q (w 0xa448082f10066 0x169c5b5810d1166 0x454023808b004a 0x1c5434885d700ce) (w 0x1c9400c871f09da 0x84407b80050e36 0x19ec15140198002 0x1a44023801904d2))) (q (q (w 0x84438a80050e4a 0x292400140198002 0xb7c371801f04d2 0x3942908af10afe) (w 0x1438d85970032 0x3dc00082110e2a 0xff2000c6fb046e 0x103423040058bee)) (q (w 0x4f441688168033 0x96075889a803f 0x58c0b482250b81 0x9dc4fd82a509f6) (w 0x16544c789710fbe 0xcf2023c6570cea 0x1182033c719016e 0x1034126808b81fe)))))) (q (q (q (q (q (w 0x6c01b871a81c3 0x109c02340e588ba 0x208c230837106d6 0x1c74072871b0036) (w 0xdc00087210e32 0x39600087210e3a 0x6c38d81ed0945 0x3ae00087210e32)) (q (w 0x62c2b489a913dd 0x40615385c50b92 0xd3c33884a30885 0xdcc45241038316) (w 0x26a408185470a86 0x40e2b485ab0b7a 0x18d43ae8c250e35 0x3944b8897504ee))) (q (q (w 0x1c6a084c0eb0e32 0x43616f87571802 0x62c61e86491835 0x17042798109054a) (w 0x16540f681010206 0x1c844b8897508ae 0x394210810d01d6 0x406000871900ce)) (q (w 0x40e0b18169097d 0x1654243897904cd 0xe2c1a180468213 0x42433b84fb1022) (w 0x25d44b8834f0d02 0x110a084cc1b0c92 0xc04181851d0d16 0xd3c33886810212)))) (q (q (q (w 0x4264b8897508ae 0x16540b581030549 0x30ea084c1090207 0x121c3e1886313fa) (w 0x424080858d0e3e 0x1c844b889750b2a 0x394210810d01d6 0x406000871900ce)) (q (w 0x29242e28269066d 0x40420d86af1202 0x1c842ca80eb021a 0x1c9c07284210002) (w 0x49a075c71900ce 0x17c05141018596 0x182419f8045808a 0x306c31a861705e6))) (q (q (w 0xb7c4c7810312e2 0xf7422585a107a6 0x1c6400087210036 0x3ac07280670e4e) (w 0x19e3d7872080bf 0x17c38d80eb0002 0x1c6c1c988cc80bf 0x17c1cd80010e42)) (q (w 0xc842e0405f8e32 0x2dfa051c40908b6 0x39621683c9176a 0x3ae00080370e41) (w 0x1c6c015c02b0e31 0x3ae02f871501d6 0x232419d828106b5 0x121c377816f13fa))))) (q (q (q (q (w 0xa4450441099182 0x142c07481090e4e 0x1c7c24386ef1182 0x439084d90eae) (w 0x3ac38e82110bf2 0x1f52084c05f0e2a 0x56c2e187d10ad6 0x67411c856109d6)) (q (w 0x77439383fd12fe 0x165436681ad0212 0x1c542fc80010e42 0x1bec075871d00be) (w 0x1c6c25d87188213 0x1c54075871d0212 0x84437d410980be 0x160c25f80e91196))) (q (q (w 0x17bc4aa810d0a16 0x439085950522 0x17c38a80eb0e3a 0x20fc4f0871a8227) (w 0x4260008109016e 0x108422580670e35 0x19c2fb811280cf 0x3ac38e81090e4e)) (q (w 0x6000805f0e2a 0x17dc12c8199029d 0x6000871880bf 0xf0c1a085a508b5) (w 0x1c7400087130852 0x18ac0728b4680cf 0x15ac1ca80a30cae 0x16643658a9f078a)))) (q (q (q (w 0x4389871d00ce 0x1172033c71d085a 0x1c6c38e87190036 0x25bc2ac40e580ce) (w 0x109c38e40eb8fbe 0x1c4c1b880eb01ca 0x25d407284610686 0x19c38d801b12e2)) (q (w 0x1c64000871d0e2a 0x19c38d871d0056 0x6b426b81548037 0x19e455871a8057) (w 0x10842258a9f0e35 0x39600d80010e26 0x1c62075c0010611 0x112c2cc87c3021a))) (q (q (w 0x1c8400087130036 0x23fc134803a8213 0x17cc00087130d9a 0x43638a801b0896) (w 0x68c26c80d50241 0x44c084871e8227 0x1bec0008215021a 0x2fbc39041098a16)) (q (w 0x438d87130b32 0x42638a8109021b 0x1702086c10d0e29 0x6742ae84eb0c4a) (w 0x169c2da85b31636 0x424086844b0bd2 0x1bec00d86cd0be6 0x42415687268213)))))))) (q (q (q (q (q (w 0x1f4c3918b10821b 0x43400087130e36 0x1c84084872704ea 0x42600087150e26) (w 0x1c4c13a82b50961 0x42426b80010e2a 0x20f42af410d8df6 0x2e4290819d01d6)) (q (w 0x135c08687270be6 0x6c38a86fb0212 0x45f3871281d7 0x10bc00d41098e42) (w 0x244050410d8e4e 0xb7c28285c70086 0x169c13484eb1622 0x23d42f485ef0aba))) (q (q (w 0x106c293844d0d5e 0x1b34200832b010e 0x1c4c00d80eb0bf2 0x90c23f40438002) (w 0x3ac2fc837b089a 0xc3c37d40918036 0x3ac2fc86cd0212 0x2dfc5a341138036)) (q (w 0x181c1ca831b0c4e 0x1b2c1e183c51616 0x108422380e507e6 0x10c048801b0226) (w 0x1c9c075810d0e36 0x1c6400087130b32 0x19e05b80668087 0x1c62048c38101e1)))) (q (q (q (w 0x4389804300ce 0x19e3a7801a8087 0x2bc08784470bb1 0x2de348801b0bee) (w 0x1a44087844700d5 0x10c39280b70e2a 0x106c2a7406b8036 0x438983f7016f)) (q (w 0x3ae035801b0e32 0x1c4c075842108a5 0x1ea2075c71b0002 0x17dc05785d907ea) (w 0x3ac38a40f18036 0x1a4438c806b01e2 0xa0c5bf8a5480d7 0x1b2c1e189e907e6))) (q (q (w 0x1bec26a81f681d7 0x17a4431857f0e3e 0x118c084852b11ba 0x1c642008471010e) (w 0x1c94035871b0036 0x21e00087130086 0x604057890b0e29 0x1c4c00d8b730d5e)) (q (w 0x9cc35540f18002 0x1c940008713021b 0x50c2a141138086 0x2bdc3ef850b0b86) (w 0xb842b5839511a6 0xa0c13e80e905be 0xf0c1e2831b04d2 0x108403380e50d96))))) (q (q (q (w 0x1c542fb810908fe 0x1c942cc80870226 0x438980f10086 0x19e393801b0e36) (w 0x16cc043c10f0d21 0x2a7c072c2690bda 0x43e00087130036 0x42a072c0e50035)) (q (w 0x15042a388830286 0x26e40df8af70b86 0x166407281ef03e6 0x42425988dd06d2) (w 0x119c00087130e4a 0x6c021806708ee 0x396393871b00d6 0x1b8c4b785731799))) (q (q (w 0x166417084e5078e 0x3941f280868217 0x424259810f0216 0x1ac033847708ce) (w 0x6c00087130e36 0x10e39380430e4a 0x3c42ec83dd0e31 0x6c02187270896)) (w 0x87 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12282396724),(1,3489890322),(2,1148541614736023735),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,6510215197),(13,15033860148),(15,631423172849414610433667858594),(17,13825794191),(18,292187098531873321814491250732),(21,9408924972109620846761),(22,42374010715946587046437488984683856004),(27,6913007703),(28,8892267504963392086161),(29,4362584119),(30,532535),(32,127008962437301),(33,140749568983092),(34,1216023581671407635),(35,33853723392869450035855425),(38,123155772080181),(41,7674773364157073948806),(47,5172608728159231565936791244767389),(52,123709085556904),(54,1966243),(55,945858736420995219),(59,3800484174635657953298),(63,9002875900266068484246),(69,3579082730948629372988),(70,17047003262),(72,77380144817427818669801641),(73,572013232131653685),(74,794711),(75,72544293924466172028518557),(76,77077913376038260135559344),(77,89618654216292),(78,77077802650515278864507046),(81,67076719624269),(82,77077544251975361669415054),(83,6308634671),(89,1013431426489106600),(90,32946955232168386857746478),(91,68010268680586249578455185),(92,1148550411634614491),(93,9408924968811891458255),(94,990910129817288885),(95,62128581353501),(99,1013431426489106595),(102,160532187676709),(103,160535408902181),(112,436898647113211933),(113,33538661793810),(115,105016045478050),(117,4353854987594283606071),(118,80273342496881),(125,860288146155643045),(126,596759038545247553771170816135),(127,3394606278064476790844),(128,108309479481445),(129,56629546983471),(130,283758665650241554),(134,7583834167),(136,17047404663),(137,12080128052),(145,56631627538486),(147,62129320009796),(148,216057927548972),(152,1103486374659940502),(154,77077507502626044578029774),(155,8892402629996791210129),(156,68010268676074399452938372),(157,459399050916364327),(158,102266259734690),(166,117658213859381),(170,77077913376038258994585776),(174,15906668685),(175,4649083970761202712594),(179,34155954847771456853983276),(181,531481385576685615),(185,631425288912419899384035377314),(186,117659825045590),(187,15906349183),(188,1144046262788145329),(190,125355601207437),(191,77379554463065167384551569),(193,4685977453959947206716),(204,633883637574137173534135525521),(210,869296994543485073),(218,4169401057656070111250),(230,69826371133505),(231,14832771169),(237,995412629462950021),(239,77077544396099341609861184),(240,103366442524836),(245,828761848849604741),(247,4161200166),(248,1026939476591943827),(252,116561118724157),(255,8191322751510859112615),(268,213859374194732),(269,140200686117036),(272,64875280162871),(273,32644391618763516815966236),(275,35667112162811694272643118),(276,117108927635517),(277,314473646385381391720050688063),(279,8892375604550803300525),(280,8560329705974398378119),(281,1148524020133961863),(282,12886466723),(286,508942495712133149),(292,531486885215453271),(309,38387564169320182141517887),(311,1819524072808636460),(312,8523368657785120546951),(325,869299743725289634),(326,1148524020670759074),(327,77380144799411771899355281),(332,105565935550637),(333,633883637795466583818462560413),(336,77077913344508114605678737),(341,33551012273072582468943916),(342,118209580621876),(346,8560329651539981877303),(349,138001058799780),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(362,9224412494277075681458),(364,116561924366468),(365,125358017388676),(366,125358554259588),(369,72846082639509208333557920),(372,12027736550504988786756),(376,117661570228358),(377,126457663250566),(378,5172583969359294525661072386572422),(379,436900844794134572),(386,224306412503116),(390,49483258363957),(391,77077913371531361771659426),(393,62129789706317),(394,986377388634980484),(395,55531914371117),(396,119860593524899),(398,508950742519177263),(399,6241755206),(402,8523456582),(407,1324123168478519346),(408,869295345343258793),(411,77077212210552894013628486),(413,69825767161901),(418,8523489359),(419,8523472967),(421,38387453479846891496267846),(423,224854020571180),(424,69826572378191),(426,9445746396616225054880),(428,7637821338011397398668),(433,9408807865323961368719),(434,9408965510005369061569),(442,62128917159965),(444,4132503067558626836556),(453,7248535643),(454,968375087236694163),(455,131956429430928),(456,77380661335251488196714671),(460,3320801288470640820242),(466,9408924972660719100111),(467,127558852305022),(470,1040457422299537541),(471,7315398701),(472,1148541613930717359),(473,120960776315076),(477,64875347238965),(479,8255103046),(480,35667296567207535552544786),(481,6308945990),(484,6510272582),(485,53332354367506),(490,131951194325124),(491,8523358237),(492,9408924972111030304974),(495,959370087072440467),(501,4353873005292334759986),(502,31888924573714),(503,423388948615282714),(504,9002880402216092803241),(505,51682885427219),(508,274751466663952402),(509,8523726942),(510,9445881507354026451127),(514,828762948898177174),(517,508963389520404559),(526,72846082535909922618753184),(538,69825901322327),(554,42540184500305790092577785859863232669),(567,9445881502405955821775),(569,6510272591),(570,60480052191270),(573,4868352778273971378819967776604294),(581,67077457584181),(583,35667333523754324494532645),(585,7969952762093124419621),(587,486444291670286381),(588,463918595073040422),(589,56630687809591),(590,486444289657118765),(591,69822255308813959751778391),(593,6912925750),(594,8523409190731657134287),(597,1062977070777794724),(604,77380144799408472895103136),(609,77380661380303427321823394),(610,140200551833772),(611,77380144857964065150599365),(615,69826907660338),(624,631422266376505427030502285474),(625,508950742452011053),(627,508942496182009901),(628,139649251729473),(631,77380144655278989489971345),(634,1085494519158989007),(643,131957301805228),(644,67627884724311),(649,4686022498755535536207),(650,4686022498755535536175),(653,918838238302544004),(655,38085258954455229361668140),(665,5172608729671458850694393765396642),(666,8855419053362740609158),(667,1787984033016807494),(671,69822679785517),(676,314470925675070932103314489390),(677,4362526767),(678,6376087612),(679,68010268698602297355378833),(681,131407076188294),(682,126457663250599),(683,906210496653208166023113195598),(684,405366852517634096),(690,67076987822125),(691,69521425950599287018021011),(698,1040457422433755271),(701,9039940546092263465166),(709,58337423119986236008480930),(717,572024229798355023),(720,9408852906269715611783),(727,572022030372397118),(728,69826907979835),(731,9003029041897000100018),(733,59380406452284),(745,819754096751468596),(746,69826572492892),(747,7248289851),(750,1130534363857469479),(752,72846230109861411978264738),(767,5172635966768994041551097521520782),(770,8523276326),(772,3252242),(773,29319956358351318570876972),(774,213858904293420),(775,3317778),(776,3350546),(777,108309479464996),(780,3350799),(781,69825498669085),(783,3219749),(784,3252517),(788,3252519),(790,3350823),(791,990910679573176453),(792,216060075294796),(793,217707194990636),(794,222105241501740),(795,633893310308972252761967747154),(799,3350833),(800,19345063877848428137775132),(802,508962289740161053),(803,436901395892371485),(804,3252549),(805,3318085),(807,6510313559),(808,3252551),(810,77077802650515278193328290),(811,222657145061452),(812,217709342736460),(813,3959857188),(814,64382089111547529435299997),(815,92368775725188),(816,7248240693),(817,1026900988382969956),(818,116558031536260),(819,4685977450663090200652),(821,8892393620049025999012),(823,864771401797632064),(830,1143994578694602878),(834,963850593599782998),(835,819735405523927094),(837,60480052453446),(838,80274013601924),(843,8523251547150365327510),(849,27203708975711765798461486),(852,544758000333963606812479692934),(858,1035908187637710950),(864,36876591393763431643758631),(867,6778396717),(869,51682885427238),(871,572022030171037743),(873,3317789),(875,1008886589873487968),(879,77077913344508114605703313),(881,64877025083411),(883,6912925715),(884,702641815212294197),(887,60480052543575),(889,311994743623349231121865490508),(896,7121303500047816253494),(902,62129185398829),(907,64875548565554),(926,77380144857964065217847501),(936,9408969986663807099036),(938,8523358268),(940,77380661380311127124476073),(941,572018732173082711),(942,222657480679500),(947,7121271975400583823510),(953,1031445275377049733),(958,1148522920622260288),(962,77075773310498890396647488),(969,217707664891948),(972,56631157776466),(973,855785096552554646),(975,69826907979838),(976,69826907979831),(977,8523595831),(982,531481385576620070),(983,6912983127),(984,8523620407),(985,6510329933),(986,104465954168995),(987,1153061708313116883),(988,8117549265122436989068),(989,8254898231),(990,6308945971),(991,8523579452),(992,47834259308599),(993,531485236082286662),(995,69826908110942),(996,125358352932996),(997,855785096552300691),(998,69826908110910),(999,1765472629869101100),(1000,9408924967160811716770),(1001,8523726910),(1005,1103486374659940518),(1007,3320765255823988736044),(1011,14966071376),(1015,1148522920622260386),(1016,56631627382820),(1019,959382182505652317),(1021,62129185718332),(1023,14832607354),(1024,64874877337619),(1025,33854018585810625662386222),(1026,1148541614467752086),(1027,8523358256),(1028,73753330478608783041462468),(1029,1098995421161226333),(1030,32989040255012),(1031,62129185456164),(1032,1459221260218761286),(1033,531458844581601318),(1034,8523620432),(1037,8523710556),(1038,72846082535910472508784797),(1039,9445602264932790042685),(1040,1080989267109191734),(1041,7584096348),(1042,633898146676441616215547707565),(1043,9445818464106941382829),(1044,47832917008437),(1046,1148555905367113890),(1047,4362510384),(1050,15905800284),(1051,12684574812),(1053,67076383940677),(1056,9002857885867559002276),(1059,8523358261),(1060,508966138299514948),(1061,869298644079460514),(1062,851279847053607069),(1063,6174695484),(1064,1098979476296319149),(1067,67077793497165),(1068,14966071388),(1069,1098997070630109277),(1070,531472589483597862),(1071,8560320698775009263749),(1074,9224471039422963835027),(1075,72543814246061063361667214),(1076,1013431976379195542),(1077,67077793030189),(1078,864776894657568821),(1079,73751559406505380170580124),(1083,1098997070764351684),(1084,4362469405),(1085,8523538497),(1086,9445818464106941358256),(1087,7896062248094149165219),(1088,8523669591),(1090,633883637795502616463772221585),(1091,633902376256405123706014400657),(1092,572024230469492830),(1094,8117414164280642871441),(1095,631419243840446821342454792354),(1098,1013430327178879174),(1099,9408965501208202059959),(1100,869298643609600157),(1103,828761844822614108),(1105,38387490413869084560539692),(1108,139652338819101),(1109,8523538487),(1110,633883637574137181230851162269),(1111,4686027002355162865734),(1112,77380144799408473029337248),(1113,67077793423420),(1118,7584096343),(1122,633883637721715641268445642897),(1123,8523595838),(1124,8523538494),(1125,9408708773487305965734),(1126,6912925778),(1127,9224471039422762508469),(1128,69826572509278),(1129,77380661366797577248817318),(1130,1085494519158849702),(1131,6510329885),(1134,1153061707238563895),(1135,531485236082171942),(1136,8523710524),(1138,1031425481885761669),(1145,14362787959),(1147,1153061708312854707),(1149,73753035317191151982026918),(1150,819740898450972726),(1156,6510207044),(1157,4362526749),(1158,33853944789819433645621292),(1162,59380406648868),(1163,62128917282893),(1165,8523620444),(1166,7121289990348714803263),(1167,69826371108911),(1168,6510313563),(1170,869294794445602844),(1171,508962287794004021),(1172,64875347238931),(1174,9002880406064719110308),(1176,963856088674582614),(1177,981897982156210240),(1180,869299193969549462),(1181,1148550411634647206),(1182,69826908004411),(1189,62129185767492),(1190,69826572492860),(1191,1026937271796768828),(1192,68010231773550464671449141),(1193,6510215247),(1195,66498890031626627224674365),(1196,66498890031626629103747229),(1197,564567156693471044646867304605),(1198,6174507067),(1199,6174498845),(1200,4949472510447700955404735215829149),(1201,572024230804594735),(1202,572022030170726447),(1203,9002875902464957415588),(1205,77077913330981370322133154),(1208,6174548013),(1210,6174548027),(1212,531481387455995983),(1214,59380540940356),(1215,77380661164111953510400169),(1216,55531578957860),(1217,1098999269787607236),(1218,572024230804987983),(1220,8523358267),(1221,9408924972108614082722),(1222,108312969494662),(1223,532539),(1224,77078245412924138787963070),(1225,60480052568102),(1226,8523620414),(1227,7584096350),(1228,139652204601439),(1232,8523620381),(1233,33853944789827131569438764),(1234,33853944789827131770781740),(1235,33854018585804027250196524),(1236,531486885349703759),(1238,981902380337037398),(1240,77077913394053208803508400),(1242,1148548762098712766),(1243,959372835784401053),(1244,62127776063527),(1245,9003038047446853369988),(1247,531481387455864900),(1248,8191327264458147283090),(1250,1026940575633998021),(1252,7121294493398921978018),(1253,62129185620016),(1256,1085473625552068770),(1257,633902377326298265033976938658),(1261,130307430326404),(1262,15436906723),(1263,8117490718327281238161),(1264,8523726935),(1265,8117490733720645378193),(1266,9445881521099398168751),(1267,16845078588),(1268,7919591511),(1270,4353854987593075507244),(1271,554004883889045550),(1272,8523751521),(1276,4362584109),(1277,531481387657076783),(1278,6778798157),(1279,69825297309758),(1280,794703),(1281,12028164401266084675662),(1282,1315106623106613300),(1285,572022031244574775),(1287,4353854989244289368140),(1288,77078245444448234050519202),(1289,139649251811423),(1290,1035925232349929606),(1293,4161200181),(1296,9445881516150320775343),(1297,267425577478554614063253798956),(1298,9445881521099398504670),(1299,9445881514501254799550),(1300,9445881516150522241214),(1301,105011279749170),(1302,35665451748671230881136658),(1303,64875548565557),(1305,1098997070630109389),(1306,8523276341),(1307,999917878962176135),(1308,8892375571561427796113),(1310,90717293437029),(1315,1130525566757953671),(1316,4362584093),(1317,69826572509246),(1318,69826572509239),(1319,1842034374364053553),(1320,77380661308244735987212496),(1321,1098999269854716051),(1322,56078180343826),(1323,9003051565391419875492),(1324,1062977070777933987),(1325,9408852908469007302810),(1326,1153061706366836926),(1327,69823350890549),(1328,131957301805245),(1330,35737685082148),(1331,8892253978219376779409),(1332,69521425955105635693084806),(1335,2416658),(1342,1031425482020004004),(1344,77379554481079015601078406),(1345,222104973066279),(1347,4362584117),(1348,1071983720276615337),(1349,119860996194508),(1351,3689619059859966492690),(1352,1837528577726980174),(1353,9408924972660920205478),(1354,62129789739056),(1357,67077793226822),(1359,51682885484599),(1360,69825498357789),(1361,67076383744045),(1364,50581092057133),(1365,77078245453459833969164431),(1366,1008926177124515936),(1368,49483258363922),(1372,77380661150554419477798982),(1375,27203708975712865108738092),(1377,127558852722851),(1381,14228357173),(1383,572022031446220829),(1384,3542193746400837730332),(1385,14026547294),(1386,14966988897),(1387,1031427681043259561),(1388,3691421734),(1389,77380144799411771631214737),(1394,69826907922514),(1395,8523538514),(1397,66498963705999737037709452),(1399,1157565304919687264),(1400,9408924972108949561510),(1401,864791192536801334),(1403,4169455102501000265774),(1404,6510329947),(1405,8892344074404938391697),(1406,1008911878170869847),(1407,11208220727),(1410,14966317111),(1411,9408708777335999340706),(1412,450391851661623333),(1414,62129655357488),(1415,77379554490085665703985309),(1416,47833453936695),(1418,126457663250575),(1420,119860593524904),(1423,14026793057),(1424,77378373722800370482413725),(1426,3252277),(1427,59379802447925),(1428,67623992074276),(1429,633902378027490739008688488652),(1430,92369446248509),(1431,50581561843748),(1433,9445881440274957778999),(1439,9445881521098123239623),(1440,77380661380311125580972207),(1441,47832917008403),(1444,1324123168478519315),(1446,572024230805119023),(1449,490925348289396781),(1450,14905541233588763631669),(1452,77380144799411771899764896),(1453,4686022498752313917487),(1454,30830929205961265462493223),(1455,76775645027646455489609894),(1456,1324114371378864147),(1459,8892375605650314879142),(1460,58337681405931764137042065),(1461,1130507972356915350),(1462,508962838354911250),(1466,9408915964910768808070),(1469,8855504629451168415901),(1473,117661570228367),(1474,8818399452329718177942),(1476,1044962122512515238),(1477,9408884439714383716527),(1478,3219509),(1480,47832917008412),(1482,631419546256301607894142754978),(1485,8117414157133615865989),(1486,62127776047141),(1488,574474000446768720772995268740),(1491,1031444175731146949),(1493,75566055071188231870718099),(1495,56079321194514),(1496,56631426211894),(1497,64877495017559),(1498,64877494984723),(1500,3726503540807862362130),(1501,100066027552821),(1502,950363987329343654),(1503,77380144655278989490167977),(1505,794701),(1506,1148552060096651427),(1511,131398552444998),(1512,14965989446),(1513,1315159399866318900),(1514,6510190621),(1515,531481387657338959),(1516,130299040931876),(1517,1153061699252314167),(1519,869295894494994577),(1520,1080987068756901952),(1521,3350581),(1522,6510329943),(1524,572013783363928119),(1527,531481386717552695),(1528,589329584920765330977990492356),(1529,8781505959233355628593),(1530,31888924573725),(1532,1080995317645107374),(1533,77077913376038257987870882),(1536,1013431976379195590),(1537,1103503968993730758),(1539,116560446890044),(1543,633894821650777292974023303328),(1544,100065692762245),(1545,9408884439714182652111),(1546,7932987261437885997188),(1547,4169455086006648061970),(1548,38386900045993434497392686),(1552,118761551667379),(1553,1837521980522872908),(1555,1013428127954018461),(1556,999917878962077875),(1557,67103352950414751847989380),(1558,64986994743195018181247069),(1560,279807093676060184251115978796),(1561,633893309312767021187264168093),(1566,11953999126450166874161),(1567,4021822604766240948252),(1568,515045322516465976012119834758),(1571,126457864577158),(1574,6308945999),(1575,77379554476576516559511712),(1577,67103316034428399917351046),(1578,3317813),(1579,6715272442052011352151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c2fb81130e29 0xab400dc01b0e4e 0x6c00085d28087 0x18ca000c0430e36) (w 0x6e49486090442 0xaaa021c35f1629 0x16c43d9845f0286 0x1d540e689650b5e)) (q (w 0x2d62033c27b054a 0x212c000406b889a 0x396191883a810f 0x1b84425889902e9) (w 0x111c22689ac81e3 0x1224269822e8213 0x43e1ee8c4e8217 0x4f2089c5b30bd9))) (q (q (w 0x62c4d14115845a 0x1e410541478fbe 0x13542ba8ba10396 0x53c21f8740829f) (w 0x164c2e785d104d2 0xeb428586d50b52 0x1e120a7ca890e7e 0x122401488fb172a)) (q (w 0x2e9c52b415389aa 0x219400f85b301aa 0x2e2c0a98ba1073e 0x2a241ae84d50912) (w 0x1d320a9c3ad0b1a 0x53e36a8153029e 0x22220a9c28314a9 0x10643174157915e)))) (q (q (q (w 0x5d63a8800082b7 0x11520c0c5910769 0x9044ae41858562 0x2b420d847c830f) (w 0x6e42cc8a2c832b 0x6a61068000833b 0x6ce03d807907a9 0x20e6c44b0985)) (q (w 0x5dc15e41d992d6 0x10cc3cf4177826e 0x7de4db800083bb 0x25aa10ac58d1305) (w 0x103435b421d90b2 0x2efc4c58a14844b 0x1cc547422d8572 0x44e2238112845f))) (q (q (w 0xd3a11bc3830905 0x2b402f42438496 0x9661a489a680bf 0x2eca132c1c703d1) (w 0x13b442442678846 0xa966268a0e84eb 0x76e00581db0c5d 0x25d427684f3028d)) (q (w 0x289a155c18d0b92 0xc5c51142ad8a56 0x221c58388848563 0xc0e21682488603) (w 0x13b42dd8493101d 0xc5e59686fe8613 0xc8600a80110a69 0x153a11bc0ab046d))))) (q (q (q (q (w 0x1c4304432b8706 0xd060748a92867b 0xd541a4c4470641 0xd221aac23708fa) (w 0x2bc241847d0706 0x93c5a985c28693 0x300c59f857a86b7 0xe7e225835f8aee)) (q (w 0x21d6c41b14a5 0x40438443c784be 0x1c243fd870e8203 0x11841a1864687a3) (w 0xfd65ea840d11ae 0xfb21fbc2690775 0x28423a81bf02da 0x4fc2cc81f31252))) (q (q (w 0xffc36487d10102 0x1c2c2f682690742 0x16cc2f4850b06ca 0x2a434740818bea) (w 0x1f44130803f013e 0x137201fc70f0d92 0xbac412855d09fe 0xcc34740a186a6)) (q (w 0x1edc05083db15d6 0x20401f8b190a4e 0x1ab4130812f0bea 0x1c3c36487d1034e) (w 0x15742d38834807f 0x107c38140818bd2 0x73c04085271632 0x69c2fa84010e1e)))) (q (q (q (w 0x20638786c90fa2 0xfc04084170e05 0xe4347403f8d5a 0x113c58c845f06d2) (w 0x1c3c01f842108a2 0x100c558403f8d5a 0x2864118a010103 0x27a097c7f70001)) (q (w 0x4054803504be 0x208c03984010d1e 0xfc356831b0142 0x204204fc71107ea) (w 0x2bdc2468541096e 0xa0c12f859112c2 0xcbc0fa800104fa 0x192403080731252))) (q (q (w 0xc1432c80a10c5a 0x100420184090152 0xddc411868f0e06 0x166401f8b19067e) (w 0x2aac02c416d8d5a 0xcbc0d282690966 0x18b404480611252 0x2a418283ff0142)) (q (w 0x28041c484010812 0x115c36488230d1e 0x16cc1f283110a72 0xe84356803f0b32) (w 0xfd404f816d089e 0x1ebc5ae403f8e22 0x7cc2b582830146 0xf1413383c30d96)))))) (q (q (q (q (q (w 0x1c142cc842d0f7a 0x10c4186403f807e 0x1c0c4db80618002 0xf9c20684090d5a) (w 0x169c2e1409f8dfa 0x14a42ae85eb09d6 0x1ab427782391132 0x6c42fa86c9081a)) (q (w 0x265c22f870f06d2 0x1bf404f82910d1e 0x1a3c13084ee813f 0x1c3c21085f50986) (w 0xa44364882308ba 0xf42050c6fd013e 0x7944728239043a 0x70c10686c90b22))) (q (q (w 0x24e403c82330cbe 0xa4435680750002 0x27c37e80a10e06 0x5b60f280008143) (w 0x27c050864f0e09 0x2c6201fc711007e 0x17dc1fe8a5d00d2 0xfc38387110522)) (q (w 0x165c4f482a480d3 0x112c58c87050636 0x1c1c3888421089a 0x2c3c381409f807e) (w 0xff4034809f0143 0x1c1c05687110bee 0x17dc0504069807e 0xfc38380ad0e22)))) (q (q (q (w 0xc6c0758a9e813f 0x11342258b190e0a 0x1c4404f8421088e 0x1bf42cc803f0e0e) (w 0xd54347409f80d2 0x1c442fb846708ca 0x28601f8707015a 0xaf415f825f042d)) (q (w 0x6fc4dc813a81d7 0x7cc0f7849b027e 0x6940758269051a 0x16cc1ce83ff0112) (w 0x1a3c1c1837d1632 0x106c0ca83dd0e0a 0x2b438885f70d92 0xda42cc803f0e0e))) (q (q (w 0x1a437e809f0142 0x1c0a034c7030a72 0x17dc225848107ba 0x226388803f0e0e) (w 0x1bbc38484851011 0x150c38584df09da 0x2cc1d483ab055a 0x14e4240847f0832)) (q (w 0xc6c152409f8e06 0x111c2268b1913d2 0x1c1c2cb87110842 0x207c0b340a1807e) (w 0xab404f870b0312 0x2cc28580bf12be 0x28423f85ef0802 0x1a435687110bee))))) (q (q (q (q (w 0x1c1c04487050e06 0x11340594089807e 0x112c54f8704813f 0xfc38387110842) (w 0xbec18e801a8143 0x1c143dd8b110b8a 0x120423f83dd0802 0xfc38385f70142)) (q (w 0x1b24146813f04d2 0x22414886fd0b32 0x1c2a00dc7030e22 0x83429686fd17b6) (w 0x1c1c2fb86c91096 0x2044c711007e 0xaf415f808900ea 0x17bc28585450312))) (q (q (w 0x1a435687110bee 0x1c1400d846706d2 0x1c0c01f870707ba 0x126c5a18b6c8113) (w 0x9a414886fd03de 0x1c441ee87050112 0x6c1b4803f0e0e 0x26e45fa40898e06)) (q (w 0x16640f981ef037e 0xa34148813f0dfa 0x1a3a050c6c904d2 0x28452e80b30692) (w 0x14e401f87070bee 0x6c1b480690d5a 0x6e38887030112 0x1c1c00d80af0d1d)))) (q (q (q (w 0x57402d401b807e 0x1484270813709a6 0x1a3c0d880af070e 0x1b24388801b0e1e) (w 0x11fa034c03f0e0e 0xa4451480b317a2 0x1c2c1728b330dfa 0x1a3c1c380af00d2)) (q (w 0x1c1c2fb83dd0e0a 0x6c3878711007e 0x2bec04f848080d3 0x1c1c2fb8387015e) (w 0x6c3878711007e 0x6e38180690d1e 0x1bf201fc1e10001 0x292c38540698f62))) (q (q (w 0x6a044c70f0036 0x205400d409f9236 0x268435640a186ee 0xcc02840bf8036) (w 0x2c7c02c40eb8086 0x1a3c0d880bf0152 0x55a05fc01b0086 0x1c2c05f870f0866)) (q (w 0x2fe00d859305be 0x116431886790aad 0x100c050881506d6 0x12cc04f831f0b52) (w 0xb7c00d8593017e 0x164c2198066813f 0x1824053804480cf 0xb2c05e8060808b))))))) (q (q (q (q (q (q (w 0xc7c200845905fe 0x19642ac8619008a 0x100c022c31f060a 0xb7c04f86ff1402) (w 0xf2438240618e06 0x152030c2df00c2 0x16444b3804102fa 0xec000804f0dfa)) (q (w 0xa7c11c824702c2 0x156407f87df0312 0xbac177897512e2 0x193c21387050e06) (w 0x11741b4836b06e2 0x1bfc347806108c2 0xdc4023403b813e 0x1c2c022882308c2))) (q (q (w 0xf243828a010076 0x27c37f870305be 0x18422e403b884e 0x309c000403b8076) (w 0xc442278134809f 0x27e0e3800080c3 0x8ba050c0750d59 0x21ac12081bb129a)) (q (w 0xb945f440a78b52 0x122c0a08b28817f 0x3fe12283af054e 0x209ac2630001) (w 0x34400040dd81ba 0x5060f1800081a3 0x20abc1e70001 0x1e6c000415d83d6)))) (q (q (q (w 0x5f612b800082cf 0x20d3c25d0001 0x164400041c783d2 0x7862c78000839f) (w 0x20f1c2130001 0x83c00040d781ae 0x70e0e1800083cb 0x20e2c1c50001)) (q (w 0x36400041e784b6 0x37e06f800081b3 0x20f4c8410001 0x214400041eb909a) (w 0x83e4378000841b 0x205ec0bd0001 0x259c0004213925a 0x8764ad8000842f))) (q (q (w 0x20f8c1f10001 0x1aa400042578cba 0x97653e800084b7 0x212fc89f0001) (w 0x2b5c00042639392 0xa3620e800084cf 0x214fcbbf0001 0x258400042a587e2)) (q (w 0xc7e6168000863b 0x21a4c8cf0001 0x8cc000435587be 0x1fe03f80008467) (w 0x21b8c47b0001 0x74404b40418082 0x7462c58000812f 0x21bec4050001))))) (q (q (q (q (w 0x60400042bb8576 0x99613280008303 0x2116c22d0001 0x1784000410b8216) (w 0x618080008707 0xc0605487170e81 0x1b840568b210e09 0xe260a687750bf2)) (q (w 0xa341d4c0af0d35 0xe263ba86e10712 0x6fc19380b50edd 0x17141c184410872) (w 0x28d447087a303e6 0xa4c0bd87770b52 0x9a411c80f102c2 0x1b841d482bf0582))) (q (q (w 0xe2439788f30bf2 0x78a05ac775035a 0x23cc39780b507ee 0xeec0f1417b8712) (w 0xe2439788f3016a 0x9f45dc43838e0a 0x288408480910ede 0x2460b081ad0bf2)) (q (w 0x1ddc29f827f07d9 0x3c40b083830122 0xaf411c880d00e6 0x1dd40d685f902f6) (w 0x1cbc38280b503c6 0x2b40a640918712 0x1c1405a81e30122 0x105c20f83208123)))) (q (q (q (w 0x87c4b186a2816b 0x238428985430716 0x164c42b87c70fa6 0x110413541098b52) (w 0x71a0bdc8570872 0x90a0f3c1c503ce 0x1054150421f847e 0x17e40bf4243888e)) (q (w 0x9ae1eb86bc82ff 0x30fa13fc4ed0211 0xa863df88e10a9a 0x17c21c1c145092d) (w 0x17a2157c5e9055e 0x2e6a1c4c5b3089e 0x106c05583090472 0x1d43a286b30d2a))) (q (q (w 0xf7407b81b3029e 0x1b5418788691802 0x1f20a7c45703be 0xcac4e2430f800e) (w 0xecc52d858d0d2a 0xc3c6158065075a 0x53c03a86b30836 0xe6c51b84a50daa)) (q (w 0x17f20a7c86907ba 0x2ac05b847d070e 0x1a5403a86b30836 0x14a0a7c3dd029e) (w 0x1acc34a80ab006a 0x17f4499838100ea 0x1ca43598271046e 0x1d3434a8a3500ea)))))) (q (q (q (q (q (w 0x111449984190896 0x6041cd83dd094a 0x129422289330832 0x24ca029c39b07ba) (w 0x1bfa11bc4190826 0x14c11b8181029e 0x14e1cd83dd094a 0x164c5a6414f8e7e)) (q (w 0x6b42fa897e8303 0x122c19384fa846f 0x204a187c2470b8a 0xcae2cc816f02e2) (w 0x17242d684ed1611 0x223a1c5c5c51552 0xc0434d43a9838a 0x1cbc0dc88f3029a))) (q (q (w 0xc0407882bc8603 0x23cc39781b91456 0x6dc0e782a481e3 0xae410d8a2b0ebe) (w 0x1b8407881e3010e 0x1cbc3ba81ad0bea 0x1dd4294874111e6 0x10841e3893081e3)) (q (w 0x17d410d85ef053e 0x3440d3803e853f 0x78c048876d053e 0x2b4c2af429f8eea) (w 0x25f2152c5ef0842 0x2b542ae84eb05fa 0x17bc210845f0eea 0xbf426c876e85fb)))) (q (q (q (w 0x28ac15284d70ee2 0x2443b6829f0372 0x1d042fa81ad01e2 0x1c1439788f30eea) (w 0x1b8444c814c81e3 0x14a447b8330853f 0x1c1411b8263053e 0x17d437080f10522)) (q (w 0x1db2078c7750e82 0xf43a142378f62 0x1ddc01e80f084c7 0xa962fa89e4853f) (w 0xbf60a285090b85 0x1b4c17e898f0c69 0x21e412682a302ca 0x2bc0bb42fd8b2e))) (q (q (w 0x142c134868f0362 0x6c2fc87c713fe 0x235c38382fd0dfe 0xbfa0bbc6ad0b2e) (w 0xc941d982cb0cce 0x2e444a871105be 0x2cc29c845707ca 0x6c61cd83dd094a)) (q (w 0x73c60a8a5f0df9 0xecc0ad86ff0e22 0x11e42fc85f3076a 0xe041ee839b0d92) (w 0x1e40ad865e85fb 0x1e8437e82710603 0x108422587110b26 0x2cc0d88b1905fa))))) (q (q (q (q (w 0x6c61ee839b094a 0x1e8437e807b0601 0x112c22487111632 0x1c2c2ca83dd0842) (w 0x25c408243018362 0x10044ba8a4910f2 0x73c0bf83b50dfe 0xe6c03880750d1e)) (q (w 0x2dc347410587ba 0xf741bd81050d5a 0x2cc17e8b18820b 0xed2082c301020a) (w 0xc4420984450af6 0xf741cd81b1020a 0xb8a0bfc869020b 0x9ec37f80a1015a))) (q (q (w 0xe6c1da81cf118e 0x414402871107ba 0x111458c80b30842 0x1ab2050c17f0892) (w 0x8e412880af12b2 0x249c184868f0dfe 0x73c2c682cb0e12 0xe6c05983b50766)) (q (w 0x2ce050870f07ba 0xed41d9858d0201 0x4160bd88d08203 0x6c04485a90a1a) (w 0x226385870f08ae 0x21e42e285ab0555 0x22435686ff062e 0x1c3c08084010836)))) (q (q (q (w 0x1294385833f0142 0x2261cd83dd0166 0x1e4a050c5f31451 0x21e4387818d067a) (w 0xb9434540b38546 0x17bc28585210e16 0x108443d87110be6 0xa8c13480b302ee)) (q (w 0x22438286ad062e 0x299c58c40b38dfe 0x28434782430156 0x224382818909d2) (w 0xa9c13480b30dfe 0x40637f82a30dfe 0x130a0bbc0ab0d1d 0xb945f786fd17a2))) (q (q (w 0x17cc03583d90e16 0x5dc18e80df0d92 0x85c059841b0b2e 0x40412381cf0472) (w 0x13a404487050dfe 0x1ae04487050dfe 0x104066880f0e11 0x188437380730e16)) (q (w 0x63431a86330c1e 0xa9c15186fd02ca 0x224382803d131e 0x1ae035870f0dfe) (w 0xc02086e70e15 0xc7437f803d0dfa 0x1ac11c8247039e 0x2cc047841b02ee)))))))) (q (q (q (q (q (q (q (w 0x10604487050dfe 0x7da035c25317e9 0xe5c03586ad07f2 0x2b9437e82890502) (w 0x1c142cb88ab1192 0x1ae020801b0112 0xf0c17085491005 0x278421f82890502)) (q (w 0x165c46489e91102 0x23842e283270167 0x10400d85a900d6 0x10622b80890e0a) (w 0x1ae02084730e0d 0x2ed422e87b30101 0x1ac02087070b2e 0x1ae0208707085a))) (q (q (w 0x122c2e28a011521 0x5941a782f7048e 0x1c2c03b80ce8113 0x169c532899100e6) (w 0x108431080890ada 0x9a438882f70c66 0x2a1c12382a702ca 0x6c37f870701fe)) (q (w 0x1dc4c786fe80ef 0x77203bc0410036 0x100c18640898512 0x26142e280df8812) (w 0x164c02087070b52 0x164c044410180ee 0x1c1c2d489850fbe 0x22612785930082)))) (q (q (q (w 0x2220bbc42515f1 0x1dc08081771786 0x1742044c0410e0e 0x164c49e41018656) (w 0x224020870700ee 0x172c50988d680ef 0x107c4f140898036 0x1ab40fb806882ef)) (q (w 0x104383801b0112 0xec1ed401b80ee 0x1fbc4c8406980f6 0x1dcc10b89dd026a) (w 0xd240348315131a 0xc2c2d9844f1756 0x10438386c90622 0x1c1405e81cf0736))) (q (q (w 0x7f45f9406980d6 0xa9c3f7804b0a62 0x8e409a81eb07b6 0x2c6410b81570076) (w 0xe6c36482d3003a 0x10438386ff039e 0x1ac38280bd0386 0x7460a83da803b)) (q (w 0x1c1405e839b0d92 0x104383803b00d6 0x100c17d8044803b 0x74210845d08be) (w 0x1ac38280691402 0x1c4401e86fd00ee 0x1c1c00d86ff00ce 0x37432a401d8082))))) (q (q (q (q (w 0x7ac12b821703f6 0x1e403d804b0cbe 0x149c01d83db06ce 0x2c64387845106fe) (w 0x100420f84171046 0x73c1cd86c9003a 0x1bf40e1806b0e0a 0x19c3888077007a)) (q (w 0x104383801b0dfe 0xd0c46b401d8d1e 0x17142d5846101c2 0x1ab418b803b881a) (w 0x1c1c00d86ff003a 0x9a450d401b8082 0x1061b68540803b 0x11628c82890fa5))) (q (q (w 0x1a621c84410609 0x1c0a035c14b0939 0x164c567401b8036 0x2262cf84ce80ef) (w 0x71a003c0071821 0xd9a06ec0c50182 0x167c08040e18a16 0x20bc3a54101850a)) (q (w 0x19641bc853682f7 0x145c21d834a82ff 0x99c00d41b1868a 0xbdc500860a83bb) (w 0x132c5ba84cc83d7 0x1cb43d1876a83f7 0x486090801a83fb 0x5b210bc3c7007d)))) (q (q (q (w 0x6a121c5790b0e 0x9463bc80d981b2 0x94e35887a30d89 0x5b2133c3770d49) (w 0x97a140c5770b06 0x1d843b18769044a 0x100430983b8850b 0x27bc21e83c48513)) (q (w 0xaae2e285c9109e 0xd9208ec11d0035 0xb8e2288c130afe 0xac26b832d155a) (w 0xe24372898b0eb2 0xbde00d85210bea 0xb7c1b285dd03dd 0x148454f8b110842))) (q (q (w 0x1cc417b876d04d2 0x297455642fd8522 0x1b944c5887d02aa 0x148417e85eb0b66) (w 0x135c00d42fd8bea 0x217217ec2fd0603 0x132426582df01d2 0xc5e16f8340862b)) (q (w 0x26d41348b1103de 0x269a0f7c521062a 0x3944be4315869a 0x3064150431d89ee) (w 0x174446385190a2e 0x1e3a150c5930b52 0xcae3ca8789024e 0xc82196c2350f69)))))) (q (q (q (q (q (w 0x2232198c44f08a2 0x1a4c492841b04c2 0x1cbc38080750d62 0x19c394433d8e5a) (w 0x2bec1b080c68683 0x31e2fc813715b6 0x19bc09bcafb0d19 0x170447084010452)) (q (w 0xb641ee8a5909d6 0xd2e1ea85a90586 0xd2c168c2d10cc9 0x8d4050434b8cfa) (w 0x2f146008ba705ea 0xb641cd83dd0b1a 0xf54161844b05a2 0xb0c06183d51276))) (q (q (w 0x136400d42d18696 0xb461ea82d105b3 0xf741ea80c70d19 0xd2e2f98a50818f) (w 0x31c36a82290ea9 0xd2c33e89db0586 0xb741ee82db0832 0x31e1ea82d10f92)) (q (w 0x1a1418d84570165 0x8d443f40b3818e 0x31c16180c3018a 0x2bc45ed86b485a3) (w 0x30c16886870036 0x31c342830705e2 0xb0c05986f90be6 0xb945e742d187aa)))) (q (q (q (w 0xac0d686b50aba 0x1a141ea85f30036 0x2cc37c82d1018e 0xae16183290666) (w 0x263416d84d90235 0x30c00d81ad0056 0x1a12059c3d50586 0x2cc36a80c710f6)) (q (w 0xac16d40c78586 0x2845e2831885a3 0x163406386f9046a 0xf5401580b305a2) (w 0x6a015c6650586 0x26341ea868d1472 0xf5418082c30186 0x31e0f18bde8167))) (q (q (w 0x1d400b80a91881 0xcd41618133018e 0x31e1ea81af060e 0x18c4099c54d15f1) (w 0x8a415381910c76 0x19ba11ac59513f6 0xb0c0768235018e 0x13dc3f8814905ba)) (q (w 0x121c4df87c912fa 0x1654165868d05b6 0xac36b86630d6a 0x283a063c0b30036) (w 0x26a0a4c42d13d2 0x71a04dc5930b2a 0x100c11c8659164a 0x166c40d88e10812))))) (q (q (q (q (w 0x86c27742358b52 0x8e4114866f0bea 0x1994161812d07aa 0x26fc2048080825b) (w 0x4b42e185690b92 0x1a340398075002e 0x1ad427582350df2 0x1634246809b0166)) (q (w 0xac36b80c70cca 0xb0c165898d018a 0x2ce08d801a8137 0xf1c36a82a70312) (w 0x8e42e4840d002e 0x13ac250809b038e 0x19942c680c3018a 0xb0c01586d7018e))) (q (q (w 0xb6452c402b931a 0x31c33283d50056 0x73c132402b8586 0xe61c280388137) (w 0x662062c2930549 0x167436740c78152 0x4b60e181d08237 0x3f20ccc3a30acd)) (q (w 0x17cc0e640fd8a4a 0x746015831e839b 0x1eb2114c06d06e1 0x158c19b42358b46) (w 0xa962d48b5a84cb 0x30f20d8c2e70361 0x5140a342c389e6 0x51e061822c828b)))) (q (q (q (w 0xa020c2c2b30309 0x160c2bb820d022a 0x67e0cf801a822b 0x6a0d0c1a10035) (w 0x34c00d41a38346 0x346068801a81a7 0x6a0c9c1930035 0x6b400d41ab8356)) (q (w 0x8b626a801a835b 0x6a108c2110035 0x6bc00d41e383c6 0x65e0cb801a835f) (w 0x6a06bc0d70035 0x3bc00d41e583ca 0x3ce079801a81df 0x6a07cc0f90035))) (q (q (w 0x35400d40f781ee 0x36e06d801a81ab 0x6a083c1070035 0x46400d40f581ea) (w 0x45e08b801a8233 0x89a00dc11f0035 0x100c490411f8b46 0x78406c84ac844f)) (q (w 0x4e616281388567 0x1332168c1ad0035 0x23dc10142db81ee 0xb9e4058b2e85bb) (w 0x12bc275880b0b91 0xb9e2c682e70192 0x1322183c2d90565 0xf5429083a7058a))))))) (q (q (q (q (q (q (w 0xf2a18cc67d0592 0x1184201831f80e6 0xdac06f43359786 0x109c18640df866a) (w 0xdac06f845d061b 0xcd65e180df866a 0xc6219bc0ef1131 0x26ea18cc3d50602)) (q (w 0xf741cd85f3073e 0xd2c3aa867c8697 0xb2401583d505ce 0x199419a86d70736) (w 0x1d5418c434b848e 0x4da1a5c2470696 0xbd460041378836 0xbd61ee839b0896))) (q (q (w 0xd2c33781370dd1 0x199419a86d707ba 0x84415f413787aa 0xb844fe8a0e8697) (w 0x10841e283c30ade 0xf544f4868d051e 0x198c09b86850b2e 0x5c1ea85f9051f)) (q (w 0x18dc35a436180ea 0x12b425788d50aa2 0xe4c16380c10186 0x2a041b0858d0772) (w 0xac1ea85f9015a 0x5c09b86850592 0x235435a40c180ea 0xe4c16387990186)))) (q (q (q (w 0xb2401583d505ce 0xa3c09b8685048e 0x5c540847f0842 0x4dc060866f00ea) (w 0xa3e055868c8187 0xb1e1ea83870d19 0xc9c13782a10125 0x9be12387bf11c2)) (q (w 0x198c2c682d9094d 0x13ac62a826f0aca 0x17cc33e85a911c2 0x91c14782c70186) (w 0x1d400b80c10cde 0x115c164802b07aa 0x5e4a881370d0a 0x1b5c09b864f0d09))) (q (q (w 0x28040a440c1802e 0x1a1406084090b2e 0x5e00b86d7026e 0x2a1c0b28b8d0f9d) (w 0x5e00b86648183 0x5c0f2832d0271 0x30c01e86868187 0xf1c28d40c38cde)) (q (w 0x11fc160805b0672 0x30c2fc81e3015e 0x1a340d78387002e 0x2bc14640c387aa) (w 0x9ec0f287b50cde 0x164c3cf868704d2 0x1084225867d0f46 0x5c1ea868d0186))))) (q (q (q (q (w 0xd0c2a6808a8187 0x7940b6408b88c2 0x70c33281cf0472 0x171400b803d0d0e) (w 0xf434383490b4e 0x5c0e781d10592 0xd2209bc6650736 0xe6c0e782c913ce)) (q (w 0x4e600b81d10cca 0x11742e2842111b9 0x19f42fa81390d0e 0x30c36b81d11236) (w 0xf5409b866f002e 0xf6c06e82c48273 0x73c03e845d0842 0x1b5c0e886650736))) (q (q (w 0x4e411c80170186 0xa440a388ca81bb 0x8e406e81c30352 0x246c33e85f50272) (w 0x30c36b81d107aa 0x30e09b866f002e 0xb12045c08b08b9 0x30c16482db1586)) (q (w 0x315c06ec3d50602 0x4de06186850632 0x17341ca89790de5 0xb9458887c10786) (w 0x27f45d884870dde 0x4dc35a848701da 0x198c06186850b2e 0xac1648017060e)))) (q (q (q (w 0xb9452a402b87aa 0x3b606a80b28187 0x71a09bc21105a1 0xb642ad4139839e) (w 0x5260f182b8828f 0x65e0d181970279 0x6a607b82111195 0x84417880290d2d)) (q (w 0x15820e3c2db0516 0x13f40d685f905b2 0x143c02041d18702 0x19341b688108083) (w 0x9be30486110cb2 0x7140f981a51239 0x12d456c41a5836e 0x2c32147c56f0f82))) (q (q (w 0x18e4208818f09e6 0xa861a7860d0cda 0x16a4435811b13d9 0xb162c9843f0b62) (w 0x196a163c0f7093d 0x33e30f8129019e 0xc82094c0db0231 0x9ec04942c98826)) (q (w 0x14340828a4a8127 0x1ec10441058b52 0x91427342d181ea 0xb9e0298746848b) (w 0x1d0a178c2910695 0x214037432d85fa 0x122406d885e80df 0xb5c43b4085845a)))))) (q (q (q (q (q (w 0xed43ff816c81b7 0xa1c5054339839e 0x81c07d801a8687 0x36412e40fb8412) (w 0xd2e049874284bb 0x2e221b0c1930279 0x2b421b2c0f7045a 0x3ec08e436d86e6)) (q (w 0x80c073811881f7 0x9e428c87cc823b 0x1d0c17b877a84f3 0x2daa17bc77f0f02) (w 0x1aec44c80c501de 0xdc614886e500ea 0x11441e681db0ec1 0x22640628a210b66))) (q (q (w 0x1ec36b80750d76 0xa44372837100f2 0x21c077812c83b7 0x1b940ed812d834e) (w 0x15740648bd883b7 0xb641c282bb0ef2 0x2ab443e869d03c6 0x314294844f08a2)) (q (w 0x5f404387d113a2 0xbf43bd86e5034e 0xfb4065877882fb 0xeec43e827d05b2) (w 0x28842d98451155a 0x66c14980c50a52 0x1cc35d889902c2 0x1cc40be8075101a)))) (q (q (q (w 0x1654372823903b6 0x1a72062c2fd0ef6 0x16541dd826909de 0xbf43bd80750d76) (w 0x86c068803e8197 0x6b40a4c1e30292 0x6b415c40cb8196 0x1cc40bec2110522)) (q (w 0xb42062c0c50196 0x157a065c2910422 0x4620cdc52708de 0x3bc16e41db81a2) (w 0x3cc5b342938a52 0x68c2b042b98602 0x12aa0d1c2d909fe 0x29a215dc2d901b2))) (q (q (w 0xaea168c44b0b42 0x1cf215dcba709fa 0x209c0b942dd89a6 0x204cc5210132) (w 0x4541574173815e 0xb441ae8c0f0762 0x112c1cd83dd1802 0x17bc1ae82d0855f)) (q (w 0x112c1cd83dd1802 0xed451982c885fb 0xab408983208593 0xafc2358c208227) (w 0x72409e85ed033e 0x8440d483910b06 0x726148811300da 0xaa14dc0ad0535))))) (q (q (q (q (w 0x2e00a80110016 0x55443e801186f6 0x148405c8301035a 0x240078016802b) (w 0x12e400543718026 0x43e1ee88b1021e 0x19aa1bcc4890571 0xa6a06ac0d509fe)) (q (w 0x55a1bcc1ad06f2 0x1ec1be438581ae 0x1d7a03dc1e501ea 0x7aa1c8c769117a) (w 0x2a1c07f898f04ee 0x1cfc1cbcbc30727 0x293c182439f8ec2 0x263c21385590747))) (q (q (w 0xe9e4cb8bc31402 0xeae3b0873f0ed2 0x138a1c8c3910ec1 0x36426d41438286) (w 0xf4a1d6c1170036 0x17bc2c08a470aa6 0xfa41f543b18bda 0x8940fc808a8773)) (q (w 0x18c45eb80ce8117 0x4cc0b281910c76 0x91c543882f01fe 0xe0c15340cf8b2a) (w 0x121c4fd81eb0496 0x79412e898f0ec6 0x1cb2099cbc30b2a 0x33c09981f9807a)))) (q (q (q (w 0x1d941d585391786 0xf439840cf8e7e 0x33e06787608267 0x16401a80490641) (w 0x2eac629404980b6 0xc2c2d983a105e6 0x1cc1f640598622 0x9b413b80ff05e7)) (q (w 0x1d8a185c2470546 0x188412e80cd101e 0xa8c153818d0f26 0xc2c3b48c0703ca) (w 0x28f401f43838e7e 0x7e40f281dd0ec6 0x1cfc18583830472 0xc3a0eec7650ed2))) (q (q (w 0x19cc2d3850b004a 0x9a410c85ed0bde 0x263c41782a302ca 0x642012c2470b2a) (w 0xa9c10c82770c72 0xfa0c8c5390546 0x79406881910472 0x1cb40e6813f004a)) (q (w 0x1b740ee85f30a72 0xf4067844b0eca 0x40c21e815e804b 0x1b9c17283c30d16) (w 0x1d94012875f019f 0x1cfc0ee85390b96 0x40e108805e804b 0xd820c8c19f0435))))))))) (q (q (q (q (q (q (q (q (w 0x17b415e85b5033e 0x28045e1830c839b 0x16fc61841dd932e 0x1da210cc4030812) (w 0x2b2a13bc76103ba 0x8440be82931132 0x5f62fa86dd0522 0xec401c84510015)) (q (w 0x7cc34c82691596 0x1cb40dc83e300c2 0x9413b85f502fa 0x50201cc7650b2a) (w 0x3ac0688c031852 0xadc000821b0bbe 0x6ac0f183c70152 0x184112882280c3))) (q (q (w 0xf8c3b087690d32 0x5f601286dd0072 0x69c11288590fa1 0x17d434c814900c2) (w 0xe41f1817d035a 0xe636e80250ec2 0x17e108805f1595 0x22cc11740618dba)) (q (w 0x23740e6886b0472 0x2b40dc83bb04d2 0x18439680750d6e 0x112c2fb86dd0ed2) (w 0x207456540618b2a 0xa6a0bec6dd0422 0x1cb403a86b707ee 0x6b43e8812b02fa)))) (q (q (q (w 0x1d942ca86dd00c2 0x9401c844b0bee 0x5f60b9869880c3 0xe42fb806103c6) (w 0x1d8201cc0250dba 0xe43b2875f006e 0x2ccc02f872c806f 0x1d7c17285f706e2)) (q (w 0x2840e88a8a80bf 0x48c14880050ec6 0xb9402f8b330e5a 0xdc2fb875f0eca) (w 0x5f2002c039004a 0x78c01b85f70dba 0x254a002c025000a 0x3a408b402586de))) (q (q (w 0xe6045873e806f 0x1da202fc03d0e71 0x45a030c72d021a 0x1cfa045c20101ce) (w 0x6ac5b440a183f2 0x39c19b801a81cf 0x16542cc87348037 0x34410d80e6821b)) (q (w 0x7460f18216839b 0x2b415f81931865 0xee41898ad08403 0x9de2048916845f) (w 0x26460983810015 0x17cc2258a250afe 0x161c16d42b78172 0xa40fd430d8352))))) (q (q (q (q (w 0x3dc1488209061a 0xc360d485870422 0x17d41c482e30015 0x160c44b42e38a42) (w 0x4740f4430f8352 0x132c18c857901ae 0x79407b838d00f6 0x298401f411d8386)) (q (w 0x78425484ad0666 0x78c244822d01b2 0xc0443e82e283d3 0xb8e0d685f50a42) (w 0xf9c21884090745 0x265c23082a704da 0x1da4136c3770546 0xa9e3b0873f048e))) (q (q (w 0x1c342a08169031d 0xba416784ed1396 0x195c32486510c7a 0x2952167c3770cb2) (w 0x10b4365828307e6 0x2d8430443139052 0x100c16743198c52 0x12cc01288231786)) (q (w 0xb3e3b483bd053a 0x2264210852d1421 0x1d8c073824904c2 0x1b74186822d0d32) (w 0x84414881a90b06 0xb3c3af85970ebe 0x1da400280750d6e 0x7d40398152859f)))) (q (q (q (w 0x14259830d8776 0xb3c39681b90b32 0xc32153c761054e 0xe7a167c1b90b32) (w 0xc3600282a705c6 0x30641780ff0181 0x14e436e8bfb0e7e 0xa9e00282a70602)) (q (w 0x20a40398baf15b1 0x1d7c153872d066f 0xa9e00284b3061a 0x2e240fd802901f5) (w 0xa607b8489045a 0xa4410882011595 0x1b74185873f0bee 0x14b414d40fb854e))) (q (q (w 0x1a6413481ab0bde 0x166400286dd0776 0x28bc39f82a70bee 0x1adc2cc82a70896) (w 0xa9e07d872d00ea 0x1cb415383370ebd 0x3ee00284b301f6 0x1fbc0d9815d0071)) (q (w 0x79407b8203040e 0x3ec00286dd0386 0xe63b0829d00c2 0xa141e381cd03a1) (w 0x140f181e90d32 0xe4407d80390e7e 0x1a640d081168073 0x3dc10187ef01a2)))))) (q (q (q (q (q (w 0x1436e81c303ca 0x2982030c1f901f6 0x17dc0be415d8666 0x18439f81e30072) (w 0x28201cc6dd01f6 0xc0417185cb023a 0x1407d80390a42 0x65c0ed40a18dba)) (q (w 0x3dc10182950fde 0x47618081c303ca 0xda43b087e703dd 0x6b42fa8155002a) (w 0x165c18080610e7e 0x47439680a10ebe 0x1b7400280fb0072 0xa5c5c28a10800b))) (q (q (w 0x2fe40ff40398256 0xe410482050be2 0x7142db40398b06 0x28601e874a80c3) (w 0x2f0c0f540fb8e72 0x3162fa80c482ab 0x52e2e2814b0b81 0x17cc05c82dd0015)) (q (w 0x741d8417d8a42 0x7362108be0803b 0x9b44c781430431 0xf41bb88230e6a) (w 0x1d2a0a1c13300be 0x76e0a1874303ba 0x200403181c10d81 0xbfc32c88dd0c12)))) (q (q (q (w 0x2f0c05e82cb1212 0x10841f3840103b6 0x43400289971046 0xddc39487470c02) (w 0x18e0a187430e96 0x73c0f2820d13a5 0x1418581438386 0x76e031806d0c02)) (q (w 0x79403f83cd1465 0x76c198830b039e 0x76e03180050736 0x196430480730285) (w 0x18045e18025044e 0x1d2c031806d000a 0x76c0e681db0e86 0xee126803a80c7))) (q (q (w 0xf6a036c3970265 0x2ca0a1c555004e 0x7aa0e6c0d905b2 0x263c5e189fb0d8e) (w 0x1640a181cc83b7 0x7a605e839b174e 0x170c16f826904c9 0x7ac10f836713f2)) (q (w 0x13fc09e81610096 0x7a4293837f028e 0x1ccc0a280d903ce 0x624200869303b6) (w 0x263c1828559008e 0x1ac45e18a01044e 0x140e785390e6a 0x18c01e810d0076))))) (q (q (q (q (w 0xaa023c13300da 0x260098009001e 0x6cc0e181e50709 0x64c10d8532801f) (w 0xeb2009c009033e 0x50c1d6404b8aaa 0x2a541c780e08287 0x841d681890356)) (q (w 0xe6c17683db004e 0xaba070c1e3000a 0x5b20a2c0090bee 0x1ca20a3c1c3025a) (w 0x2dc34a41db8616 0xf7418580750d66 0xe6c1688c0106a6 0x2de031800507ba))) (q (q (w 0x9bc09c85ab106d 0x26ec02e809f01b2 0xdcc13a800700fa 0x100443b82cb05fe) (w 0x3c1cd83dd076a 0x73c00780fb039e 0x168460082df016e 0xe6c031880507ba)) (q (w 0x77439840b7800a 0x7a6054886681f7 0x10c0f481dd0d39 0x1d40ee86ba83d3) (w 0x219a0f4c1e903d7 0x1944ef41f98042 0x7e402c807d0642 0x2d40ee869d0152)))) (q (q (q (w 0x2dc00981e907b6 0x1660f580050736 0x164032c3350efd 0x7a62ff85f080b3) (w 0xf6c1b1835d01d6 0xcc0f440eb8012 0x84024805106ae 0x8ba010c0090622)) (q (w 0xd6c2b48265096e 0x1f402e819d1552 0x6ac05480eb0042 0x9a413e869d01d2) (w 0x1dec35d83bb03ea 0xcfc086839b03ba 0x1407d80750372 0x8603280b700b2))) (q (q (w 0x74019c1951775 0x1401083dd0bee 0x136c00d401d816e 0x1aec05a87730d3a) (w 0x2410881dd00ea 0x140cc801307aa 0x2dc00e80cb0522 0x6ac01783588037)) (q (w 0x2401c82048043 0x1aec010869c805f 0x6cc00d81dd00ea 0x2dc1488211005e) (w 0x1e417a8065003a 0xa4410880cb005e 0x6e05b8005003a 0xf6c03e805d0c21))))))) (q (q (q (q (q (q (w 0xe6c009804b0286 0x2dc00d81e3000a 0x17416b83d48027 0xb2c09386110d7a) (w 0x38412d812f0d7e 0xc14200840d0026 0x89c13b8461004a 0x6c0f181450736)) (q (w 0x4e1bb8005016e 0x1de200ec21b0be1 0x8e406480d9101e 0x73c04f835502ae) (w 0xf6c013807c8043 0xeb4074823505be 0x1cc434e81ab0042 0x5141cd80130ef6))) (q (q (w 0x1405b801b03c6 0x240f181468027 0xeb407488008043 0x1a9432c81ab0c12) (w 0x78c50082271786 0x4c3bf8739004f 0x8408681e3028a 0x2dc00d8005039e)) (q (w 0x6e09987428027 0x76c00984b3059d 0xe607d8738805f 0xe2024cba70429) (w 0xe600984b3059e 0x12e5688aa90fbd 0x146002830b00a5 0xf7402885f70065)))) (q (q (q (w 0xce00280390026 0x10641db832908f1 0x17dc2f681130aee 0xcc50d8269005e) (w 0xe4009839b07ba 0x72c06e402f800a 0x6cc1ed820b05de 0x3fc0aa403381ee)) (q (w 0x5ec5438165131e 0x1d0a01cc1dd0e96 0xe601c80518616 0x7c0cf80d3022d) (w 0x2743ed85870a5a 0xa4410881a90066 0x4c07b839b0072 0xce0048005005e))) (q (q (w 0xcc187830b029d 0x17a017c013005e 0x1822019c133074e 0x9dc32c86291692) (w 0xe62cc8025044e 0xcc394874b0e86 0x2f2019c0130966 0x100432c86511406)) (q (w 0x89c012882304ee 0x142598377077a 0x12cc01c40258e62 0xbbc1d440398026) (w 0x3440b6824301f2 0x85c1e380b504b6 0x240f181cf0736 0xa04295801c80a7))))) (q (q (q (q (w 0x85c1e3805301a2 0xbc0f18013000a 0x8e44598778803b 0x15b40ab816d01b2) (w 0x1c4537832f036e 0x166401c80598d76 0x78c0e784b3004a 0x740028013005e)) (q (w 0xfd436140258066 0xcc00e80250efe 0x794007837c803b 0xb22007c1cf01ee) (w 0x73c1cd83dd094a 0x4c017800f003a 0x11c3a14013800a 0x9619a801d8012))) (q (q (w 0x4c01283350189 0xb3c1cb8728804b 0xbe00982e30966 0xce398803d05ed) (w 0x12cc29c85cb005e 0x1f0a012c013004a 0x7343a2811f05f2 0x200414180e90a3a)) (q (w 0x18c430486791252 0x2f0c50081af0cb2 0x1ca43a38695044e 0x4c29c85cb008e) (w 0x74004810d004a 0x1f440d38148803b 0x4c00e81ad0bea 0x20b200ec009004a)))) (q (q (q (w 0x14844c889b50572 0xf3c4dd402f8012 0x2a4c177802b00de 0xb540b680d7020e) (w 0x20b409e81c503ce 0xa8c11c821f02c2 0x73c1cd802f04d2 0xbe00482e30602)) (q (w 0x4d409c85831321 0xc1401780d10532 0x1ac450082271786 0x9417187290076) (w 0xbe002801d0026 0x19640e08629065d 0x89c5008bc30006 0x1c41e540398b32))) (q (q (w 0xe6113803917aa 0x9400e84b3005e 0x12cc29c85cb0066 0x198200ec01d0026) (w 0x1d0a012c1251346 0xcd4062802f8182 0xaa019c0130a72 0x70c01dc079070a)) (q (w 0x1fa023c07b03ca 0x79403d803b039e 0xcc0ec81cf0386 0x240098005003a) (w 0xb6400389ba803b 0x17a42da81970336 0xe6c168835f0a4e 0x242f983dd100a)))))) (q (q (q (q (q (w 0x2418082b6800f 0x26ec01880548067 0xa440cb81a30162 0x43c00382950fde) (w 0x10c2f982fd06be 0x106c60085a1188e 0xe6c01982d10176 0x4c00e800907ba)) (q (w 0x163406d4007800a 0x764cb87388027 0x112c03680df0e85 0x1144227800b0636) (w 0x743984031800e 0xce003844b0842 0x203c1c585ab0541 0x1de411c870d1166))) (q (q (w 0x1a74054804902ee 0x7cc05a828304fa 0x1d419a877f0d76 0x1401985990372) (w 0x1144227800b0896 0xee018829d000e 0x10e003844b0189 0xc6018803b066a)) (q (w 0x10844cb83930e95 0x1144227800b0636 0x8c1c6403b800e 0xd405480570f72) (w 0x117c35283690356 0x10844cb86c3016a 0x1c228844f0016 0x1d401d8211000a)))) (q (q (q (w 0xf3409840238062 0x5a01ac3b31306 0xd200bc1b30f96 0x5c169804d016a) (w 0x1d0c10880cb0522 0x112c00280230616 0x1c228844f0016 0xc6c06f40178062)) (q (w 0x1c228844f0016 0x14e4003844b005e 0x2be418f4023802e 0x108400b80230086) (w 0x1144227800b0636 0x265c0504017800e 0x1084031800f0066 0x1400380170896))) (q (q (w 0xbe18089b08047 0x58c0b489930e69 0x1b1c1998635005e 0x156432b81af017a) (w 0xf44c786930e66 0x113c00582bb0636 0xda4113800508a2 0x108422e840108be)) (q (w 0x18845e9402f800e 0xe432c80bd090e 0x100401787290e8a 0x1084500822708ba) (w 0x5c01182bb0636 0x1c228844f0016 0xa4c08a402f800a 0x27741a485e50bb6))))) (q (q (q (q (w 0xaec01781e5023a 0x113c005839b0046 0x5c0e7800708a2 0x18a011c009000a) (w 0x1c2258005001e 0xd242f28166801f 0xaec08e89dd008e 0xf439881e5001e)) (q (w 0x112c1cd80230e86 0x113c0058017039e 0x24002800708a2 0x1c210801c801f) (w 0x1400b81cf0042 0x14c361401d801e 0x11744cb840d004e 0x1c22884210b32))) (q (q (w 0x740078005002e 0xccc5a08086803b 0xda420089830292 0x6b42fa845f08ba) (w 0x2c0e78421003a 0x140038451089e 0x760048017001e 0xbe40ab894b04a1)) (q (w 0x7d411a81b70ae2 0x16643bd83ad01d2 0x14c02c40238efe 0x16640d580230966) (w 0x84398869d03c6 0x114400b800f039e 0x1c225877f000a 0x3c00e8043003a)))) (q (q (q (w 0x3e123886c800f 0xd6a00bc0071331 0x19640aa8609037a 0x1f1c3cf840302e2) (w 0x11743d9893d0b52 0x164c00b845f06d6 0x1f7a00bc0070ed6 0x12a200ec8a3123e)) (q (w 0x5e40944021845a 0xe3426582eb0056 0x122407b82db0462 0x240814023845a) (w 0x24108881c804f 0x3dc14587da805f 0xa2a018c0090422 0xce00488ad033e))) (q (q (w 0xd6120824f0c65 0x21a01cc0090279 0x2444c403b8012 0x11e00488c48087) (w 0xa2a024c00904ad 0x24146404d8012 0x1560048c1480a7 0x7a02bc009018d)) (q (w 0x240c2401f8012 0x6004800080b3 0xde202ec009038d 0x24100405f8012) (w 0x196004829a80c7 0x692036c0090115 0x240cb406f8012 0x21e004809880fb)))))))) (q (q (q (q (q (q (w 0x4b2045c00902e5 0x56402d40098012 0x2bc02382bf009a 0x18a023c5f9070e) (w 0x172019c0ad0066 0x2d7c265812b0a5e 0x16e244822d01ee 0x15042a381690541)) (q (w 0xa6108802880bb 0x8204cc1d71229 0x13ac010c4890b1a 0x3dc11684ca813b) (w 0x3dc08c40a18912 0x3cc05240a98422 0x20c1f740a58326 0x67c2834083886e))) (q (q (w 0x147a058c1210952 0x2d62a381690d8e 0x2de48a81d70b91 0x1e0205dc16f0979) (w 0x4ec56c40bd946a 0x1ec40ee8794818b 0x16c3b740bd817a 0x31e3a087710e5e)) (q (w 0x1b0c02b82671029 0x1ce41088aa10bf6 0x8a065c9f10e96 0x1d32011c05b0422) (w 0x19c065405b8616 0x1b1402b86a68197 0x16c10880750bf6 0x16e05e80cb0e76)))) (q (q (q (w 0x1dc35d80570d39 0x8c10887790bf6 0xbca02bc77f0f02 0x201c122823b0316) (w 0x1d0c3c0827b0eaa 0x2f4398877f00ae 0x15e02d877b00b6 0x1e0402b81050efd)) (q (w 0x2543ba405780b6 0x16e0ee8057000e 0x13b418484010131 0x1f6c5de8779076a) (w 0x1c10880290522 0xcdc398805101ee 0x1dfc003876d000a 0x15c00383e10ef6))) (q (q (w 0x2a6c182402980b6 0x2f8c1df89a9072a 0xb942cb828f0f82 0x2ef43ed885a8133) (w 0x10c0b080ef0556 0x1d435d80e70472 0x1dfc00282110522 0x144003876d0b2e)) (q (w 0x1db434e80990e62 0x1eba028c77f000e 0x14205ec2e51572 0x15c003802907c2) (w 0x53c3a3402980b6 0x40405380c480a3 0x208202bc5a910d6 0x9842c688e10062))))) (q (q (q (q (w 0x106c4ac83b50472 0xaa407787da8063 0x106c4ac83b50086 0x1afc1088033015a) (w 0x10e1cd83dd0e6a 0x2c4c083e50095 0x9040e981d70a26 0x253427685d502b6)) (q (w 0x9c41c686bd0056 0x1ac407b82110046 0x12942d4859308ae 0xc202dc3dd0736) (w 0x604021805b015a 0x1d41cd85a900ae 0x255c184403187ba 0xb3c39d80230f12))) (q (q (w 0x1e3c36280ad0836 0xe6c1ee80750062 0xc418582e68063 0x10e15487da8063) (w 0xd3c1a38a9107f5 0x1efc32582c30a76 0x122c4178989054a 0x16a4435824716aa)) (q (w 0x90428a82f280b7 0x16c063894d09da 0x16a4435811100ae 0x253a018c0310eee) (w 0x1d94396802301c6 0x15c028818100e6 0xc2c2d480290062 0x1d7c01480310ed6)))) (q (q (q (w 0x80a011c0290062 0x1634195403181de 0x106c1d983b50596 0x1dac36283dd0736) (w 0x115c082877700ea 0x8e01180290966 0x7d202bc5f70391 0x1cbc0dc83bb02a6)) (q (w 0xc2c3a0805711e6 0x1cc0038771000a 0xdb202dc0230052 0x2aa45ce80410b56) (w 0x18cc4068c1710d6 0x1824141827d006a 0xd62ca81b90776 0x1d0401a80270e5d))) (q (q (w 0x53400384570616 0x1c02d807500e6 0x1a9a011c0290046 0x3dc10881170356) (w 0x1e3c04683370e76 0x19a201ac023058a 0x2c9c2d584110c12 0x249c27688b3059a)) (q (w 0x843c44041848e 0x1a9c05580970082 0x1b1420d80350e9a 0xb143b5808d0f1e) (w 0x1cc03a802908ae 0x26425140358046 0x1a8201ac023006a 0x106002869300ae)))))) (q (q (q (q (w 0x16e39a80210e65 0xe7400f81a101d9 0x2e2c295800d005a 0x8b4050836503f6) (w 0x3dc244858d010a 0x7e19b8040801b 0x14b40528b8311a5 0xcf4156806501e6)) (q (w 0xbc419b87350d62 0x17dc00f80af0356 0xc2c34a401f877a 0xcdc0ed402d803e) (w 0xc2c3a34041803e 0xdcc02e4065803e 0x924304843d0cb2 0x1c3433080b713d2))) (q (q (w 0x165c22b874509da 0x14006807300ea 0x104032830b077a 0xa403a801f005a) (w 0x1a22006c023006a 0x7e349802700ea 0x6ac178833d0179 0xef42fb801f015e)) (q (w 0x340148099006a 0x2a6c568401f8046 0xefc2a6884f0a1e 0xb943d788cd0d16) (w 0x3e0078075005b 0x144454d82410095 0xb42b983950a1e 0xb94466868b077e)))) (q (q (q (w 0x7c007808f08ae 0x34011802908ae 0xed40218958801b 0x2b41ee839b0836) (w 0x84407b80330ed2 0x28d403a86c30e72 0x3e00387950f1a 0xa400788470e95)) (q (w 0x3e00680070f2a 0x8443ca843f058d 0x1e3419b873900ae 0x3043a5401f8ed2) (w 0x1dd4014801f0047 0x2b42007c00d001e 0x1fc44df81d50772 0x23843c38327090e))) (q (w 0xb2c11c858d0f7e 0x106c1d98959076a 0x1b0c1ee839b015a 0x165422b80750ed2) (w 0x1dd401180070f2a 0x7e007800d0052 0x1ce401380750d85 0x11c5f717b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,77380661164109752943386676),(1,3489890322),(2,2089172),(3,2089175),(4,106115557154868),(5,14631420108),(6,16107053109),(7,16106962997),(8,1085491219885859020),(9,1031443076353794181),(10,9445881516150925041857),(11,118211727859765),(12,6510215197),(13,123158188703840),(14,314467903286734919235539517484),(15,16106831925),(16,1062976521022120100),(17,631421963886624907425980538933),(18,33853612703391211319681077),(20,16107962421),(21,9798992004),(23,1085491218207924381),(24,855785096552530095),(27,101166882258983),(28,12483674284),(29,106115557081140),(30,532535),(31,103366442385460),(34,8523669551),(35,72846082535910472508899473),(36,7859141735599918260276),(38,106115691372716),(39,1013428127953821748),(40,1013428126544085056),(41,8892344059559316553780),(42,968382234062151812),(44,596757225156513629877921325213),(45,71334482489983820557484086),(47,633898146418173692232620032157),(48,9003029041897000099892),(49,9445746381771073061021),(51,8523620417),(52,224308895670348),(53,55529901105197),(54,7047507517653973762199),(55,3914970574576736052112174516461620),(59,69826572492829),(61,118209782014004),(62,16174760113),(63,9002875900266068230196),(64,436900296380743698),(65,414381199336292381),(66,127008962683013),(67,633902378396466153429483135184),(68,8523276338),(69,77380661308229890432180276),(70,17047003262),(72,1013427576855461974),(73,69825834000437),(74,794711),(77,959370085729984564),(78,1040457422299496557),(79,12013690932),(81,67076719624269),(84,8560329687830308978852),(88,4949502224636011730335010926297252),(89,127555161342116),(90,2555863418060665419808054423699514),(92,1148550411634614491),(93,4353931557585518379055),(95,69825901289527),(96,7516725301),(97,391852203331346450),(102,160532187676709),(103,567515132612763713),(104,11611185204),(106,1085494519158972589),(107,11074052148),(108,15369281588),(114,8187912261),(115,7121298999747529646225),(120,1148535560240545856),(122,12282290311),(123,15503646887),(124,15503515783),(126,72846304058972241673969799),(130,69826572509280),(132,69826572566636),(133,1085494519158644788),(135,9445818456958974992544),(139,101166882275492),(140,1044936280432230564),(141,69825297309743),(144,127555698294948),(145,56631627538486),(155,1085495066498621606),(156,959370086669647924),(160,9002857885867223318580),(165,8188035117),(171,1098979476094877748),(174,131957301747901),(175,4649083970761202712594),(181,531481385576685615),(182,1098981675520901172),(186,9408969986663806894132),(190,9408924972111030395086),(191,33853612730419406288027718),(192,69827176570927),(193,4685977453959947206716),(195,6174498869),(200,140200686117041),(201,12953460911),(213,12953460881),(214,16174817457),(215,16174686353),(216,69825901289551),(218,4169401057656070111250),(225,12282388532),(226,12550823988),(231,16443416628),(232,106113879220276),(239,77077544396099341609861184),(240,16443547700),(241,12953526324),(242,12416639028),(247,631422266376505425375194177591),(248,1026939476591665204),(251,959372835784204340),(254,139652205297758),(263,73751559406505379969073204),(264,12953526455),(265,9002880406064718970932),(266,1031445275377049796),(267,869295894159401012),(270,564567156693471044645457993780),(271,224854490456110),(272,64875280162871),(273,32644391618763516815966236),(274,116558702321757),(275,794715),(276,594281345004146896826260308020),(277,314473646385381391720050688063),(278,15638257893),(281,1148524020133584948),(283,1008923972798693431),(286,508942495712133149),(292,531486885215453271),(297,1144014371379986460),(300,33854018585800178959499308),(302,125906430910516),(303,828724460621889588),(305,123158187999287),(309,1026906485471084609),(311,4169414570104219811858),(316,572022030774837295),(319,69826572566629),(324,73752334255285830859595812),(335,963839597006733367),(344,267425577478554614063455223854),(345,1044961022799544372),(346,8560329651539981877303),(348,132506655146159),(364,16175145189),(371,8302003224200056979520),(372,12027736550504988786756),(384,16175145191),(385,531486885215477847),(387,1085493419445878836),(393,459420494144659509),(394,33854018585813373099032620),(395,9408924972660919164967),(396,218259903930423),(398,67077122334797),(402,8523456582),(406,9408924972110693793856),(407,1324123168478519346),(410,794677),(412,65289853518022464467058740),(413,69825767161901),(416,864791192536883254),(417,69826908110903),(418,8523489359),(421,8265006105976168513589),(424,69826572378191),(426,959370087072161844),(429,67073766473773),(442,62128917159965),(460,3320801288470640820242),(466,9408924972660719100111),(471,7315398701),(479,8255103046),(480,35667296567207535552544786),(481,6308945990),(483,106115556941876),(502,31888924573714),(509,8523726942),(517,508963389520404559),(538,69825901322327),(583,35667333523754324494532645),(588,463918595073040422),(589,56630687809591),(591,69822255308813959751778391),(593,6912925750),(610,140200551833772),(611,77380144857964065150599365),(634,1085494519158989007),(643,131957301805228),(649,4686022498755535536207),(650,4686022498755535536175),(676,314470925675070932103314489390),(677,4362526767),(678,6376087612),(690,67076987822125),(717,572024229798355023),(728,69826907979835),(733,59380406452284),(747,7248289851),(770,8523276326),(772,3252242),(774,213858904293420),(781,69825498669085),(794,222105241501740),(799,3350833),(800,19345063877848428137775132),(802,508962289740161053),(811,222657145061452),(812,217709342736460),(813,3959857188),(816,7248240693),(837,60480052453446),(867,6778396717),(869,51682885427238),(873,3317789),(879,77077913344508114605703313),(881,64877025083411),(883,6912925715),(938,8523358268),(941,572018732173082711),(942,222657480679500),(947,7121271975400583823510),(953,1031445275377049733),(958,1148522920622260288),(975,69826907979838),(977,8523595831),(983,6912983127),(984,8523620407),(991,8523579452),(992,47834259308599),(1001,8523726910),(1007,3320765255823988736044),(1025,33854018585810625662386222),(1027,8523358256),(1031,62129185456164),(1034,8523620432),(1037,8523710556),(1040,1080989267109191734),(1041,7584096348),(1044,47832917008437),(1059,8523358261),(1074,9224471039422963835027),(1084,4362469405),(1085,8523538497),(1086,9445818464106941358256),(1088,8523669591),(1092,572024230469492830),(1108,139652338819101),(1109,8523538487),(1123,8523595838),(1124,8523538494),(1126,6912925778),(1135,531485236082171942),(1136,8523710524),(1145,14362787959),(1150,819740898450972726),(1157,4362526749),(1158,33853944789819433645621292),(1165,8523620444),(1172,64875347238931),(1190,69826572492860),(1201,572024230804594735),(1218,572024230804987983),(1220,8523358267),(1226,8523620414),(1232,8523620381),(1234,33853944789827131770781740),(1235,33854018585804027250196524),(1245,9003038047446853369988),(1248,8191327264458147283090),(1253,62129185620016),(1262,15436906723),(1264,8523726935),(1268,7919591511),(1278,6778798157),(1282,1315106623106613300),(1287,4353854989244289368140),(1298,9445881521099398504670),(1306,8523276341),(1307,999917878962176135),(1316,4362584093),(1317,69826572509246),(1318,69826572509239),(1322,56078180343826),(1345,222104973066279),(1357,67077793226822),(1361,67076383744045),(1375,27203708975712865108738092),(1384,3542193746400837730332),(1395,8523538514),(1399,1157565304919687264),(1401,864791192536801334),(1406,1008911878170869847),(1407,11208220727),(1410,14966317111),(1429,633902378027490739008688488652),(1469,8855504629451168415901),(1480,47832917008412),(1491,1031444175731146949),(1498,64877494984723),(1505,794701),(1517,1153061699252314167),(1522,6510329943),(1528,589329584920765330977990492356),(1553,1837521980522872908),(1567,4021822604766240948252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e5401180cf0e95 0x34014801f1102 0x5c3af400d801e 0x3c43bb400f8ec2) (w 0x1cbc003873a802f 0x3dc1808136803f 0x9e02c82bc8047 0x100c1a281711005)) (q (w 0x205405183fb0f3e 0x16a42c984331236 0xb61cc848e8053 0xce12784f911c1) (w 0x14e451a80290e61 0x14e40144035801a 0x1dec011834a8053 0xa600680350052))) (q (q (w 0x14e401ac0910e81 0x2bc3494041801a 0x10c087872c8087 0x24c394404b8bf2) (w 0x3451a872f0096 0x11c350404b8052 0x1440d682110046 0x12c014800d0082)) (q (w 0x10fc3ad4023908e 0x198461f81868053 0x14e401480228097 0x1c3a04023801a) (w 0x43c3b540298e9a 0xcd43c085f9015a 0x1c01480750d8a 0x3429c8057802e)))) (q (q (q (w 0x1c3c040598046 0x14e4060405d8eda 0x2a202cc00d00b2 0x1e3c189873b011a) (w 0x17c01382be80cb 0x2b439d882904d2 0x1943c085f9005e 0x1d343628301035a)) (q (w 0x2543bd40278f1e 0xa0c061405f865a 0x20a40fa8bb50786 0x1b7c39a84210372) (w 0x1a8401780ad0836 0x17c00287470d7e 0x8c03a8027012a 0x19600680590b2e))) (q (q (w 0x2c170831b141d 0x77c210844d0786 0x17cc03280b9002a 0x27a4013809500be) (w 0x8c006853900ea 0x14e406080590b2e 0x2f0c00e400b801a 0x16a42cd8433044e)) (q (w 0x100c01680248047 0x6ec32d8661030e 0x166c0408aa2804b 0x8c2d48bc300e6) (w 0x1cc2cd8595004a 0x2c011c5a91786 0xfb2012c00d0a72 0x11040254027808a))))) (q (q (q (q (w 0xb612085b10a9a 0x8143b980550429 0x1340db87790802 0x4fc1ad80331546) (w 0x1cc007802d004e 0x1db4398821100ea 0x2c2ca8a35004a 0xe04008400f8b52)) (q (w 0x1cb401786b68023 0x2b40578688804b 0x28d403a8025021e 0x3400780410bf2) (w 0x1d140198026801f 0x106c1da858d005a 0x1acc3a183dd0736 0x1d403980230e7e))) (q (q (w 0x3429c800f0e82 0x14e402b800b0b2a 0x3429c80c1001a 0xd3405d815e801f) (w 0x1ebc466868b0ade 0x220437382e50b2a 0x2c006800f0a72 0x1e40e587668017)) (q (w 0x1dd40038794801b 0x1b1400386b8801f 0x96002876a8047 0x1db2013c4091845) (w 0x21c512402d806a 0x17cc0be837b089a 0xce2f98b2a805f 0x2e9c01c800b00c1)))) (q (q (q (w 0x42c27a82b9060e 0xd600581e10912 0x8415983330161 0x3640f08489045a) (w 0x482020c00b03c6 0x36416c8045835a 0x12b2025c00b03c6 0x784116802102ba)) (q (w 0x20a026c00b01b2 0x55a02ac395080e 0x2bfc08c4057813e 0xb6413181e3035a) (w 0x2c06c87b10efe 0x17e01e802880b3 0x78c090406180b2 0x1c35381af00c2))) (q (q (w 0x36402c800f05b2 0x3e02c829f0016 0x4143bd80410035 0x3c29c81ed0f62) (w 0x18600581d080b3 0xddc00c802300be 0x364007805900ba 0x1c40da400f8016)) (q (w 0x3a02cc00b06ea 0x17e131805d812a 0x3a43bd82e50931 0x6ac0908117045a) (w 0x17402f81e30d3a 0x3e00580d9001e 0x10e425b832502fd 0x1e8c1a186050882)))))) (q (q (q (q (q (w 0xb4173805d8b32 0x115c246803d0052 0x1743c6405f801e 0x1c02587950082) (w 0x115c246805f0122 0x9cc5c8405d801e 0xe2032c90b00bf 0x4e201cc07d01fa)) (q (w 0x26c0158039038a 0x13ac13488e10472 0x8404280d5056a 0xb6406c80bf0e8e) (w 0x2f6c3a340398016 0xe43a6802f0be6 0xe616c804b00ca 0x1be005806f0281))) (q (q (w 0x2fc470809d0f19 0x2039c00b01b2 0x8e4039879515de 0x78c35280af00de) (w 0x17401c803d0e96 0x115c2cc80d903c2 0x412000c00b001e 0x24a452a403988ae)) (q (w 0x166414386050302 0xe62d4803900bb 0x6dc0c9803703e9 0x166401f81570076) (w 0xa401bc00b03c6 0x3640f0803d0072 0x1345bd40298016 0x2c06c84890042)))) (q (q (q (w 0x1be45580288073 0x143c55f8ad10295 0xefc54d816b072a 0xb9424d88cd0d16) (w 0x3e405940738b32 0x26c283822902a2 0x8402682b30666 0x14e406c8489045a)) (q (w 0xe5413740218016 0x1b9c46683bf1536 0x78c045404d85ca 0x1e3c3a386a10bee) (w 0xf40378021009a 0x123400780010052 0x2c02b40018016 0x206c0a589a4801f))) (q (q (w 0x261420680190c36 0x103c40d40298b52 0x17dc045404d89e6 0x1841a040578016) (w 0x400f80d90e62 0x208c014406f8016 0x164c03786b1081a 0x4398848d003e)) (q (w 0xa60008731012a 0x238420783af1219 0x23f4037c9890f7e 0x12c39a872904f2) (w 0x164c2468739006a 0x7c397804f0d62 0x23f43aa40358016 0x108451b404b8e52))))) (q (q (q (q (w 0x3c39a802b1112 0x14e402581e30082 0x16a406c81e1006a 0xf74009804f0736) (w 0x400f80290e5e 0x18457940138016 0x1cd201ac00b01b2 0x1ce416c802f019e)) (q (w 0x1cec06c80610e52 0x2ac34940418016 0x14e425187350072 0xd620d80350082) (w 0x21e447e896300dd 0xe62d486b10b2e 0xe439481e30089 0x364246853905b2))) (q (q (w 0x2a0c46f40398016 0x292c286865702d6 0x8439a843505ca 0xe439c8351009a) (w 0x1cd2010c6b10b2e 0x1cec16c802f0946 0xf12017c0350042 0x18d42b5840f0eba)) (q (w 0x13ac2eb85c30b92 0x6340c584a300b6 0x1ac42cb887911fa 0x10602b86928073) (w 0x1ce401c872903c6 0xd4010873b005e 0x4c00580d9091a 0x972000c0290002)))) (q (q (q (w 0x8aa009c00b03ca 0x1342d488c900aa 0x4c000402186a2 0x2c10b82248003) (w 0xbe00581408053 0x5b201ac00b02ad 0x2c01f40398016 0x12e0058254807f)) (q (w 0x73a026c00b0199 0x2c0e1405b8016 0xee005803a80df 0x5d203ac00b041d) (w 0x2c109407d8016 0x20e005821c8103 0xa042c00b03e1 0x2c02440038016))) (q (q (w 0x21e005825e8093 0x1902029c00b00a5 0x2c027408b8016 0x2460058222809f) (w 0x8ca049c00b06a9 0x2c03f40978016 0x2660058a0480ff 0xf1a04dc00b03ed)) (q (w 0x2c06c409d8016 0x28600581e2813f 0x792051c00b01ad 0x2c06840a58016) (w 0x2a60058338814f 0x1ea055c00b0271 0x2c004407b8016 0x8fc12583148013))))))) (q (q (q (q (q (q (w 0x2e0c188c70fa6 0x439f80a10089 0x1da401e82d9013e 0x439640458002) (w 0xe2022c045013f 0x293402240b1813a 0x2cc2d4805c8167 0x6441604045808a)) (q (w 0x18e04e80ad00c6 0x600080450049 0x27a022c5f700c5 0x1ca2000c0130002) (w 0x4e00d80670f62 0xd200dc05b0071 0x1fa01cc05b0146 0x1ec01c802b00f2))) (q (q (w 0x18e02d806f014a 0x4c03387610eda 0x1cfc031874080cf 0xfa009c01300ce) (w 0x2400d40678146 0xaa00dc0a100de 0x39c349406780ce 0x1ac404e899504d2)) (q (w 0x268400d80a10f62 0x28c006802a80f3 0x3603d80a1014e 0x1cb400680291235) (w 0x4c03c80a10f62 0x1e602d80b08053 0x182403dc9fd0cb1 0x24a422084390ae2)))) (q (q (q (w 0x164c14387a30112 0x27e000877900ff 0x1cc2033c09300cd 0xa43b0801b013e) (w 0x24e11b80298026 0x26c35c85cb1151 0x1db4049872f0ebe 0x22ac009c0290026)) (q (w 0x4c2158be48053 0x28c2c489ba8127 0x28402d806100f2 0x24c57e409f8002) (w 0x127c3bd40a38026 0xac07a843f1102 0x1bc04980130072 0x1cc41f080850422))) (q (q (w 0x24c00983bd0052 0x24c3b080010146 0x21458289c08027 0x4c0f6839b07ba) (w 0x43b787630002 0x14c057869e8053 0x9aa049c74500a7 0x1d8c0008013009e)) (q (w 0x1e1c04980010ede 0x400980290e66 0xa2049c87b0053 0x14c39940299156) (w 0x1e1c04987450052 0x1f7a014c0010026 0x10e40058053863a 0x1f4c4638963069a))))) (q (q (q (q (w 0x15944c4827b100e 0x2e01485a90b26 0x6fc19d8053134d 0x110421c816f0ae2) (w 0xd0c3d186050112 0x14e2d485930052 0x18e39f80630e51 0x17e4087801b0085)) (q (w 0x11c34c40438026 0x2840d680430e5a 0x14c005801300c6 0x10c00587408087) (w 0x11c14e802c808f 0xb600984570086 0x14c39c801b0ed1 0x2e016800b0e96))) (q (q (w 0x10fc4f485b10039 0x6c419d800b0b3a 0xa42d48487063a 0x46c12c401b8016) (w 0x10fc4f083c30b62 0xcea00ec00b0b3a 0x6c573801d0ade 0x20a005c0290016)) (q (w 0x27420d80790b12 0xc8c174401b8002 0x14ec32980691036 0x1f4c10f84410a7a) (w 0x201c0c08a4b118e 0x2c2d4827b0eaa 0x183430e804c803b 0x14341a187328053)))) (q (q (q (w 0x9fc00085930016 0x2a016c00b0a1a 0xb439985a900ba 0x15c4158402d8002) (w 0x7f404484390442 0x10e009804f0b96 0x2144e0842104a5 0x10c35b839b07ba)) (q (w 0x144c00985cb00ee 0x13b447085a90a2a 0x4016800b0b26 0x1ac4027872c8087) (w 0x4c016804300ee 0xf7405440438016 0x1bc2d487630736 0x7402187450422))) (q (q (w 0x4a023c0010026 0x3401f404d80a2 0x238411c80a5009a 0x424286800b09da) (w 0x10c005804709da 0x28400d400d803a 0x1dc35c801b815a 0x743a080130ebe)) (q (w 0x4005800d0ede 0x1aa00ec87b001b 0x1dc2a4808b01ca 0x1454289801308ae) (w 0x342ce84ed0b52 0x6c358403f8016 0x1dc03f87290e5a 0x740058013005a)))))) (q (q (q (q (q (w 0x26c01086bc8037 0x2c22b87450ec6 0x6c00e800d0026 0x16c401f40138002) (w 0x4c4a6843f13d2 0x3400e859d0016 0x2600480668017 0x36005803d003d)) (q (w 0x128a009c03d0e75 0x219200dc00d00ca 0xc200ec02b00fa 0x7e052806f052e) (w 0x294037808d0069 0x72010c00b00b6 0x1d4101401d80b6 0x76024801d01ea))) (q (q (w 0x16c01c8021003e 0x1bc25989dd053a 0x94000801b014a 0xe400e401b8016) (w 0x7c052806f00b6 0x4e0058012803b 0xc0429081af0ab5 0x1a4c39c836909d6)) (q (w 0x103432284610b92 0x7e0008733049a 0x108436583170785 0x32010c30103de) (w 0x843c3402d80be 0xbe404c8783047a 0x7d42b885730f82 0x1c43698a550c46)))) (q (q (q (w 0x23cc00d802d0a96 0x4009800d000e 0x106c2638bf0805b 0x17cc05c8011074a) (w 0xc0429080950e62 0xc60008005000e 0x10f417d80b50a81 0x175c00182490dc6)) (q (w 0x1ac401887391042 0x1cd4399800d11e6 0xb400980070036 0xca001c0010016) (w 0x17cc05c801110fa 0x3600083010a42 0x208440785d70051 0x1b1c0b2800d0e72))) (q (q (w 0x93452487310312 0x1cd4001801f10f2 0x6c009802d0e66 0x7400240038002) (w 0x400589dd0f1e 0x23411c80aa801b 0x80c13482a3004a 0x34052806f01ee)) (q (w 0x2c001829d0036 0x16c05380348023 0x80c0088005098a 0x6c14e800d01ee) (w 0xe00180a500de 0x1bc02d806d005d 0x16c01b4005814a 0x1d3439d8025011a))))) (q (q (q (q (w 0x45a006c00b0006 0xac01d80f50326 0x16c01c8081001e 0x1d340508025011a) (w 0x2c006806f0006 0x3241448086801b 0x16c03c80610b12 0x25400b400f8142)) (q (w 0x2c00680070006 0x1d0418187448023 0x440008003000e 0x4e006800711e6) (w 0x6600580190045 0x63c048863f004d 0x5a43638249069a 0x1af427689cb0a82))) (q (q (w 0xf8404f801900b2 0xc00388f30026 0x441bb8457001a 0x460058001004a) (w 0x1ca45ed80210e8d 0x1d0c3a585f30006 0x34003801711e6 0x1dea009c00b0006)) (q (w 0x66398832d17b6 0x43998bdb0f05 0x7e5ed86a08037 0x6c00f81230e69) (w 0x5c00c8057002a 0x2bbc0508003000e 0x1a9200ac00b001a 0x28400a877f00ae)))) (q (q (q (w 0x4e008800d0026 0x34022800f0ef1 0x12a007c0010142 0xb342dd806b0442) (w 0xc6421e86430cb2 0xc4f484ed0492 0x1d043a2808f00e6 0x560008003000e)) (q (w 0x1b9c17289fd0781 0x5e27684870816 0xcbc21e857100f5 0x1c4304862b0492) (w 0x5e00b80550da6 0x1c3a080150d66 0x1ca400080030e8a 0x1c47980110006))) (q (q (w 0x1a6a00ac013001a 0x66003876d00ae 0x43bc80570d3d 0x1aec02b86888037) (w 0x1cc200bc0a1002e 0x6400d80170082 0x23cc00a80a1001e 0x44012800d000e)) (q (w 0x12003c00b0026 0x80c103877d014e 0x294037800301ee 0x7404b80088007) (w 0x1c052800313ba 0x2c000800d004a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h11 h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h123 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u10 := (R (R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44) u140 140)
  have u4 := (R (R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44) u140 140)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u68 := (R u4 Z141 4)
  have u3 := (R u36 (R u12 (R u4 Z150 4) 12) 36)
  have u8 := (R u36 (R u12 (R u4 Z159 4) 12) 36)
  have u20 := (R u36 (R u12 (R u4 Z161 4) 12) 36)
  have u74 := (R u10 Z459 10)
  have good : Claims4 f s2719866 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1384,Z2329,(R (R Z3316 u124 124) u126 126)⟩,⟨Z618,(R u15 Z1569 15),Z2486,Z3825⟩,⟨Z984,(R u37 Z1873 37),Z2795,(R Z4021 u20 20)⟩,⟨(R u85 Z1169 85),Z2051,(R u121 Z2940 121),Z4140⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1452 21),Z2382,Z3491⟩,⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,(R Z3911 u8 8)⟩,⟨(R Z1041 u68 68),(R u37 Z1908 37),Z2837,Z4043⟩,⟨Z1220,(R u121 Z2102 121),(R u57 Z3013 57),Z1220⟩⟩,⟨⟨(R Z298 u69 69),(R u62 Z1507 62),(R u15 Z2402 15),Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),Z1658,Z2626,Z3956⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4069⟩,⟨(R u57 Z1251 57),(R (R Z2191 u44 44) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u57 Z1251 57)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z1540,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3690⟩,⟨Z929,(R u36 Z1770 36),(R (R Z2699 u100 100) u124 124),Z3998⟩,⟨Z1129,(R u101 Z1998 101),Z2911,(R Z4115 u42 42)⟩,⟨(R Z1335 u74 74),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3251,(R Z1335 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1392 u123 123),(R u62 Z2343 62),Z3321⟩,⟨Z654,(R u15 Z1573 15),(R u121 Z2516 121),(R Z3896 u8 8)⟩,⟨Z1019,(R u101 Z1890 101),(R Z2804 u126 126),(R Z4026 u20 20)⟩,⟨Z1182,(R Z2058 u100 100),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),Z2387,Z3501⟩,⟨Z817,Z1636,Z2589,Z3941⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1932 101),Z2841,Z4050⟩,⟨Z1224,Z2154,(R u62 (R u57 Z3106 57) 62),Z1224⟩⟩,⟨⟨Z333,Z1514,Z2413,Z3635⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),(R Z3982 u20 20)⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),Z2889,Z4074⟩,⟨(R u121 Z1274 121),(R (R (R Z2195 u11 11) u44 44) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z447 65),Z1553,Z2467,Z3745⟩,⟨Z936,(R (R Z1791 u3 3) u33 33),(R u101 (R u85 Z2746 85) 101),Z4002⟩,⟨(R u21 Z1133 21),Z2011,(R u57 Z2923 57),(R Z4120 u42 42)⟩,⟨(R Z1339 u74 74),(R u37 Z2281 37),(R Z3258 u123 123),(R Z1339 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1425,(R Z2351 u42 42),Z3327⟩,⟨(R u10 Z677 10),Z1586,Z2551,(R Z3901 u8 8)⟩,⟨Z1028,(R u101 Z1895 101),Z2813,(R Z4033 u20 20)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z2063 u100 100),(R u121 Z2982 121),Z4155⟩⟩,⟨⟨Z285,(R u85 Z1488 85),(R u15 Z2391 15),Z3519⟩,⟨(R (R Z824 u76 76) u79 79),Z1643,Z2593,Z3945⟩,⟨(R u85 Z1064 85),(R u101 Z1936 101),Z2852,Z4056⟩,⟨Z1228,Z2164,(R u57 Z3118 57),Z1228⟩⟩,⟨⟨(R Z400 u68 68),(R u62 Z1519 62),Z2425,Z3645⟩,⟨Z920,Z1755,(R Z2646 u123 123),Z3986⟩,⟨(R u85 Z1106 85),(R Z1983 u167 167),Z2897,Z4084⟩,⟨Z1288,Z2214,(R (R Z3233 u64 64) u191 191),Z1288⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z1558,Z2473,Z3757⟩,⟨Z968,(R Z1813 u100 100),Z2766,Z4008⟩,⟨(R u21 Z1144 21),(R u36 Z2022 36),(R u57 Z2927 57),Z4126⟩,⟨(R (R Z1363 u28 28) u155 155),(R u101 Z2304 101),(R Z3263 u123 123),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1445 u76 76) u124 124),Z2366,Z3390⟩,⟨(R Z720 u74 74),(R Z1600 u79 79),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3907 u8 8) u42 42)⟩,⟨Z1037,(R u101 (R Z1904 u69 69) 101),Z2824,(R Z4039 u42 42)⟩,⟨Z1216,(R (R Z2086 u33 33) u42 42),(R u60 (R u57 Z3003 57) 60),Z1216⟩⟩,⟨⟨Z290,Z1500,(R u15 Z2398 15),Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),Z1654,(R (R Z2615 u52 52) u179 179),Z3951⟩,⟨(R u85 Z1069 85),(R u101 Z1940 101),Z2859,Z4061⟩,⟨(R u57 Z1239 57),(R Z2168 u74 74),(R Z3155 u126 126),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z404 u68 68),Z1529,Z2437,Z3665⟩,⟨Z924,(R Z1760 u100 100),Z2686,Z3992⟩,⟨(R u85 Z1110 85),(R u101 Z1988 101),Z2907,Z4094⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u123 123),Z3239,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z554,Z1562,Z2482,Z3820⟩,⟨Z972,(R u36 (R u4 Z1822 4) 36),(R u62 Z2771 62),Z4016⟩,⟨(R u85 Z1159 85),(R Z2035 u8 8),(R u121 Z2932 121),Z4133⟩,⟨Z1372,(R u101 Z2317 101),Z3310,Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1389 u123 123),(R u62 Z2332 62),Z3317⟩,⟨(R u15 Z622 15),(R u15 Z1570 15),Z2487,Z3854⟩,⟨Z985,(R u37 Z1875 37),Z2798,(R (R Z4023 u20 20) u42 42)⟩,⟨(R u85 Z1170 85),Z2052,(R u121 Z2941 121),Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1456 21),Z2383,Z3495⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u143 143),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2583,(R Z3913 u8 8)⟩,⟨(R u21 Z1044 21),(R u37 Z1910 37),Z2838,Z4045⟩,⟨Z1221,(R u121 Z2106 121),(R u57 Z3014 57),Z1221⟩⟩,⟨⟨Z300,(R u62 Z1510 62),Z2403,Z3601⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2627,Z3957⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4070⟩,⟨(R u121 Z1265 121),(R (R (R Z2192 u11 11) u44 44) u171 171),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u121 Z1265 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z1543,Z2462,Z3701⟩,⟨Z930,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3999⟩,⟨(R u21 Z1130 21),(R u101 Z1999 101),(R u57 Z2919 57),(R Z4116 u42 42)⟩,⟨Z1336,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3252,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1393 u123 123),Z2344,Z3322⟩,⟨(R (R Z668 u69 69) u79 79),Z1580,Z2537,(R Z3898 u8 8)⟩,⟨Z1022,(R u101 Z1891 101),Z2806,(R Z4027 u20 20)⟩,⟨Z1191,(R Z2059 u100 100),(R (R u121 Z2945 121) u123 123),Z4149⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),Z2388,Z3505⟩,⟨Z818,Z1639,Z2590,Z3942⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2849,Z4052⟩,⟨Z1225,Z2155,(R u62 (R u57 Z3111 57) 62),Z1225⟩⟩,⟨⟨Z336,(R u62 Z1515 62),Z2414,Z3639⟩,⟨Z901,Z1712,(R Z2642 u123 123),Z3983⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),Z2890,Z4075⟩,⟨(R u121 Z1277 121),Z2201,Z3211,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z449 65),Z1554,Z2468,Z3746⟩,⟨(R (R Z957 u3 3) u20 20),Z1808,Z2753,Z4003⟩,⟨(R u21 Z1140 21),(R u36 Z2016 36),(R u57 Z2924 57),(R Z4123 u42 42)⟩,⟨(R Z1340 u74 74),(R u37 Z2284 37),(R Z3259 u123 123),(R Z1340 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1431,Z2356,Z3328⟩,⟨Z699,Z1588,Z2560,(R Z3902 u8 8)⟩,⟨Z1030,(R u101 Z1896 101),Z2814,Z4034⟩,⟨Z1213,Z2064,(R u60 (R u57 Z3000 57) 60),Z4161⟩⟩,⟨⟨Z287,(R u85 Z1490 85),(R u15 Z2392 15),Z3521⟩,⟨(R (R Z826 u76 76) u79 79),Z1645,Z2594,Z3946⟩,⟨(R u85 Z1065 85),(R u101 Z1937 101),Z2855,Z4057⟩,⟨Z1230,(R Z2165 u74 74),(R u121 Z3143 121),Z1230⟩⟩,⟨⟨(R Z401 u68 68),(R u62 Z1520 62),(R Z2430 u79 79),Z3651⟩,⟨Z921,Z1756,Z2674,Z3987⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),Z2902,Z4086⟩,⟨(R u10 Z1294 10),(R Z2217 u123 123),(R (R Z3234 u64 64) u191 191),(R u10 Z1294 10)⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R u15 Z1559 15),Z2474,Z3810⟩,⟨Z969,(R Z1814 u100 100),(R u62 Z2767 62),Z4009⟩,⟨(R u85 Z1156 85),(R u36 Z2023 36),(R u57 Z2928 57),Z4128⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R u101 Z2310 101),Z3298,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1446 u76 76) u124 124),Z2368,Z3417⟩,⟨Z721,(R Z1603 u79 79),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3908 u8 8)⟩,⟨(R Z1038 u68 68),Z1905,(R Z2829 u53 53),Z4040⟩,⟨Z1217,(R u121 Z2093 121),(R u57 Z3010 57),Z1217⟩⟩,⟨⟨Z291,Z1501,Z2399,Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),Z1655,(R (R Z2616 u52 52) u179 179),Z3952⟩,⟨(R u85 Z1073 85),(R u101 Z1941 101),Z2863,Z4064⟩,⟨(R u57 Z1242 57),(R Z2169 u74 74),(R u62 Z3166 62),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z405 u68 68),Z1532,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z925,(R Z1761 u100 100),(R (R Z2694 u100 100) u124 124),(R Z3995 u42 42)⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),Z2908,Z4096⟩,⟨Z1316,(R Z2222 u123 123),Z3240,Z1316⟩⟩,⟨⟨Z558,(R u15 Z1563 15),Z2483,Z3821⟩,⟨Z980,(R u36 (R u4 Z1825 4) 36),(R Z2776 u53 53),(R Z4017 u20 20)⟩,⟨(R u85 Z1166 85),Z2045,(R u121 Z2933 121),Z4134⟩,⟨Z1373,(R u101 Z2320 101),(R (R Z3311 u124 124) u126 126),Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1390 u123 123),Z2333,Z3318⟩,⟨Z650,Z1571,Z2488,Z3866⟩,⟨Z1016,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2801 u126 126),(R Z4024 u20 20)⟩,⟨(R u85 Z1171 85),Z2053,(R u121 Z2942 121),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1458 21),Z2385,Z3496⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u143 143),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2586,(R Z3914 u8 8)⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),Z2839,Z4046⟩,⟨Z1222,(R u121 Z2109 121),(R u57 Z3015 57),Z1222⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z1511,Z2409,Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2630,Z3960⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4071⟩,⟨(R u121 Z1268 121),(R (R (R Z2193 u11 11) u44 44) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1548 u126 126),Z2463,Z3703⟩,⟨Z932,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨(R u21 Z1131 21),(R u101 Z2000 101),(R u57 Z2921 57),(R Z4117 u42 42)⟩,⟨(R Z1337 u74 74),Z2276,Z3253,(R Z1337 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1421,(R u62 Z2345 62),Z3323⟩,⟨(R (R Z670 u69 69) u79 79),Z1583,Z2541,(R Z3899 u8 8)⟩,⟨Z1024,(R u101 Z1892 101),Z2811,(R Z4029 u20 20)⟩,⟨Z1197,(R Z2060 u100 100),(R u121 Z2980 121),Z4150⟩⟩,⟨⟨(R Z139 u68 68),(R u85 Z1482 85),(R u15 Z2389 15),Z3506⟩,⟨Z819,Z1641,Z2591,(R Z3943 u20 20)⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),Z2850,(R Z4054 u42 42)⟩,⟨Z1226,Z2157,(R u62 (R u57 Z3112 57) 62),Z1226⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u62 Z1516 62),Z2416,Z3641⟩,⟨(R (R Z904 u2 2) u20 20),(R u36 Z1724 36),(R Z2644 u123 123),Z3984⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),Z2893,Z4078⟩,⟨(R u121 Z1280 121),Z2203,Z3231,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z450 65),(R u15 Z1556 15),Z2471,Z3749⟩,⟨(R (R Z959 u3 3) u20 20),Z1809,(R u62 Z2764 62),Z4004⟩,⟨(R u21 Z1141 21),(R u36 Z2017 36),(R u57 Z2925 57),Z4124⟩,⟨Z1341,(R u37 Z2287 37),(R Z3260 u123 123),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1443 u76 76) u124 124),Z2359,Z3382⟩,⟨(R Z718 u74 74),Z1592,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3903 u8 8)⟩,⟨Z1033,(R u101 Z1898 101),Z2815,Z4035⟩,⟨Z1214,(R u57 Z2076 57),(R u60 (R u57 Z3001 57) 60),Z4164⟩⟩,⟨⟨Z288,(R u85 Z1493 85),Z2394,Z3524⟩,⟨(R (R Z828 u76 76) u79 79),Z1650,Z2610,Z3948⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),Z2856,Z4058⟩,⟨Z1231,(R Z2166 u74 74),(R u121 Z3144 121),Z1231⟩⟩,⟨⟨(R Z402 u68 68),Z1521,(R Z2432 u79 79),Z3661⟩,⟨Z922,Z1757,Z2677,Z3988⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),Z2903,Z4088⟩,⟨(R u10 Z1296 10),(R Z2219 u123 123),(R (R Z3235 u64 64) u191 191),(R u10 Z1296 10)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z1560,Z2476,Z3816⟩,⟨Z970,(R Z1815 u100 100),(R u62 Z2768 62),Z4010⟩,⟨(R u85 Z1157 85),Z2025,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4129⟩,⟨(R (R (R Z1365 u11 11) u28 28) u155 155),(R u101 Z2311 101),Z3299,(R (R (R Z1365 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1447,Z2370,Z3488⟩,⟨(R Z722 u74 74),Z1606,Z2577,(R Z3909 u8 8)⟩,⟨(R Z1039 u68 68),(R u37 Z1906 37),(R Z2830 u53 53),Z4041⟩,⟨Z1218,(R u121 Z2096 121),(R u57 Z3011 57),Z1218⟩⟩,⟨⟨Z292,Z1503,(R u15 Z2400 15),Z3550⟩,⟨(R u21 (R u1 Z847 1) 21),Z1656,(R (R Z2618 u52 52) u179 179),Z3953⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1957,Z2869,Z4066⟩,⟨(R u57 Z1245 57),Z2170,(R u62 Z3167 62),(R u57 Z1245 57)⟩⟩,⟨⟨Z406,Z1537,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨Z926,(R Z1762 u100 100),(R (R Z2697 u100 100) u124 124),(R Z3996 u42 42)⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),Z2909,Z4102⟩,⟨Z1319,Z2250,Z3246,Z1319⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R u15 Z1565 15),Z2484,Z3823⟩,⟨Z981,(R u36 (R u4 Z1831 4) 36),Z2791,(R Z4018 u20 20)⟩,⟨(R u85 Z1167 85),Z2046,(R u121 Z2934 121),Z4136⟩,⟨Z1375,(R u101 Z2322 101),(R (R Z3312 u124 124) u126 126),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1391 u123 123),(R u62 Z2339 62),Z3319⟩,⟨Z651,(R u15 Z1572 15),(R u57 Z2490 57),Z3868⟩,⟨Z1017,(R u101 Z1889 101),(R Z2803 u126 126),(R Z4025 u20 20)⟩,⟨Z1180,Z2057,(R u121 Z2943 121),Z4144⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1462 21),(R u15 Z2386 15),Z3500⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u143 143),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2588,(R Z3917 u8 8)⟩,⟨(R u21 Z1049 21),(R u37 Z1913 37),Z2840,Z4049⟩,⟨Z1223,Z2112,Z3105,Z1223⟩⟩,⟨⟨Z332,(R u62 Z1513 62),Z2411,Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2639,(R Z3981 u20 20)⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4072⟩,⟨(R u121 Z1271 121),(R (R (R Z2194 u11 11) u44 44) u171 171),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1550 u126 126),Z2466,Z3742⟩,⟨Z934,Z1782,(R u101 (R u85 Z2745 85) 101),Z4001⟩,⟨(R u21 Z1132 21),Z2009,(R u57 Z2922 57),(R Z4119 u42 42)⟩,⟨(R Z1338 u74 74),(R u37 Z2278 37),Z3257,(R Z1338 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1422,(R u62 Z2349 62),Z3325⟩,⟨Z671,Z1584,Z2548,(R (R Z3900 u8 8) u20 20)⟩,⟨Z1026,(R u101 Z1894 101),Z2812,(R Z4030 u20 20)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z2062 u100 100),(R u121 Z2981 121),Z4153⟩⟩,⟨⟨Z284,(R u85 Z1487 85),Z2390,Z3517⟩,⟨Z823,Z1642,Z2592,Z3944⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),Z2851,Z4055⟩,⟨Z1227,Z2160,(R u57 Z3117 57),Z1227⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u62 Z1518 62),Z2420,Z3644⟩,⟨(R (R Z906 u2 2) u20 20),(R (R (R Z1737 u2 2) u33 33) u42 42),(R Z2645 u123 123),Z3985⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),Z2896,(R Z4082 u42 42)⟩,⟨Z1282,Z2205,(R (R Z3232 u64 64) u191 191),Z1282⟩⟩,⟨⟨(R Z455 u74 74),Z1557,Z2472,Z3756⟩,⟨Z967,Z1811,Z2765,Z4006⟩,⟨(R u21 Z1142 21),Z2019,(R u57 Z2926 57),Z4125⟩,⟨(R (R (R Z1362 u11 11) u28 28) u155 155),(R Z2299 u173 173),(R Z3262 u123 123),(R (R (R Z1362 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1444 u76 76) u124 124),Z2362,Z3388⟩,⟨(R Z719 u74 74),Z1597,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3905 u8 8)⟩,⟨(R Z1036 u68 68),(R u101 Z1901 101),Z2823,Z4037⟩,⟨Z1215,(R u57 Z2080 57),(R u60 (R u57 Z3002 57) 60),Z1215⟩⟩,⟨⟨Z289,Z1496,(R u15 Z2395 15),Z3525⟩,⟨Z830,Z1653,Z2613,(R Z3950 u42 42)⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),Z2858,Z4060⟩,⟨Z1235,(R Z2167 u74 74),(R u121 Z3150 121),Z1235⟩⟩,⟨⟨Z403,Z1527,Z2435,Z3663⟩,⟨Z923,Z1758,Z2680,Z3990⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),Z2906,Z4090⟩,⟨(R u10 Z1305 10),(R Z2220 u123 123),(R (R Z3236 u64 64) u191 191),(R u10 Z1305 10)⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u42 42),(R u15 Z1561 15),Z2478,Z3817⟩,⟨Z971,(R u36 Z1819 36),(R u62 Z2770 62),Z4015⟩,⟨(R u85 Z1158 85),(R u36 Z2028 36),(R u121 Z2931 121),Z4132⟩,⟨(R (R (R Z1366 u11 11) u28 28) u155 155),(R u101 Z2316 101),Z3300,(R (R (R Z1366 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R u21 Z1449 21),Z2373,Z3489⟩,⟨(R Z723 u74 74),Z1608,Z2578,(R Z3910 u8 8)⟩,⟨(R Z1040 u68 68),(R u37 Z1907 37),(R Z2832 u53 53),Z4042⟩,⟨Z1219,(R u121 Z2100 121),(R u57 Z3012 57),Z1219⟩⟩,⟨⟨Z293,(R u62 Z1504 62),(R u15 Z2401 15),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),Z1657,(R (R Z2619 u52 52) u179 179),Z3954⟩,⟨Z1076,Z1958,Z2875,(R Z4068 u42 42)⟩,⟨(R u57 Z1248 57),Z2181,(R u62 Z3178 62),(R u57 Z1248 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z1538,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨Z927,Z1765,(R (R Z2698 u100 100) u124 124),Z3997⟩,⟨Z1128,(R u101 Z1997 101),Z2910,(R Z4114 u42 42)⟩,⟨Z1325,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3247,Z1325⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z1566,Z2485,Z3824⟩,⟨Z982,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2792,(R Z4019 u20 20)⟩,⟨(R u85 Z1168 85),Z2047,(R u121 Z2939 121),Z4137⟩,⟨Z1381,Z2325,(R (R Z3313 u124 124) u126 126),Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
