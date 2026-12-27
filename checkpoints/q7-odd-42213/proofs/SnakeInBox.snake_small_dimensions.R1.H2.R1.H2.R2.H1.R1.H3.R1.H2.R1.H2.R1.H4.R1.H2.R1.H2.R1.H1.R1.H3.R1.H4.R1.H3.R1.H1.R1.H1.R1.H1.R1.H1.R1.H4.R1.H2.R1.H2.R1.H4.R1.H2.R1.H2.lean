import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925307) (lf 5839151123) (lf 141304358887615)) (node (lf 112711552868493) (lf 32988905898004) (lf 17114587355) (lf 3293521)) (node (lf 188437) (lf 139100905906333) (lf 7047274537) (lf 15435874339)) (node (lf 8412526040113556504708) (lf 15637995657) (lf 679987) (lf 17047249022))) (node (node (lf 2483200005) (lf 15906349229) (lf 117112149942421) (lf 3227907)) (node (lf 936845489248256136) (lf 101717107957927) (lf 2105567) (lf 3187075)) (node (lf 12684861595) (lf 17114325175) (lf 1117020816129425576) (lf 117659019165736)) (node (lf 127005875314855) (lf 1794253) (lf 16712130743) (lf 126459138850916))) (node (node (lf 2617319431) (lf 16040583343) (lf 1108003719927611542) (lf 3326245)) (node (lf 5704425491) (lf 136901614280873) (lf 1062977070778040516) (lf 17046831230)) (node (lf 303139) (lf 1613893) (lf 68726792429645) (lf 15772057652)) (node (lf 101716705222823) (lf 1941709) (lf 2056315) (lf 17047576702))) (node (node (lf 1122313) (lf 3691421747) (lf 1745101) (lf 3350935)) (node (lf 3691175955) (lf 9224227824150620029082) (lf 128108608413863) (lf 17046929534)) (node (lf 55528357404677) (lf 56630687948871) (lf 131407143362735) (lf 14228676692)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 68727664902204) (lf 8560118009301034107016)))) (node (node (node (lf 1204357) (lf 4094042157) (lf 14295916691) (lf 9445881521099733975230)) (node (lf 11745239183) (lf 846777897163571364) (lf 1827031) (lf 3211615)) (node (lf 1476558856) (lf 8523341883) (lf 66527500738601) (lf 1925283)) (node (lf 30239321546759) (lf 127556637982856) (lf 2023635) (lf 14227955796))) (node (node (lf 10000343173) (lf 4228259887) (lf 52232641470535) (lf 3318163)) (node (lf 3422724115) (lf 105015642742935) (lf 1859683) (lf 1335440)) (node (lf 846763051944411276) (lf 516145) (lf 876643) (lf 15771959336)) (node (lf 127005875298439) (lf 1925339) (lf 16577781975) (lf 138553766936676))) (node (node (lf 4765048839) (lf 3288719401) (lf 6376087635) (lf 3309863)) (node (lf 5704687637) (lf 136351858458792) (lf 1062977070777794724) (lf 12080873524)) (node (lf 1351843) (lf 11953940561512599404548) (lf 1135037413930401964) (lf 12214362166)) (node (lf 128105521160359) (lf 6376005711) (lf 8523833435) (lf 128105521160359))) (node (node (lf 92918464454791) (lf 3691405331) (lf 1679517) (lf 3211591)) (node (lf 5838921751) (lf 68723570860085) (lf 135805189808295) (lf 12080930868)) (node (lf 88255274414894044026257412) (lf 14430101703) (lf 1144045712696787118) (lf 15302418532)) (node (lf 483375) (lf 1712335) (lf 17249050861) (lf 483375)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 8043744303020015894674) (lf 141304359002361)) (node (lf 13892706439) (lf 846777897163456660) (lf 140202699612375) (lf 3342687)) (node (lf 14698127515) (lf 69823216705591) (lf 128108608659625) (lf 16912769148)) (node (lf 56628540137479) (lf 745549) (lf 2056371) (lf 139652204838996))) (node (node (lf 11074117765) (lf 7449600047) (lf 47834259308566) (lf 3211543)) (node (lf 14161191059) (lf 9076653869361651925158) (lf 1876069) (lf 1597584)) (node (lf 14966841495) (lf 565315) (lf 1925347) (lf 100067638165556)) (node (lf 1384489) (lf 7315529805) (lf 2039929) (lf 136354877866086))) (node (node (lf 13355786375) (lf 401449) (lf 2056411) (lf 3260715)) (node (lf 117110136283283) (lf 4228341811) (lf 61029808136231) (lf 14228357204)) (node (lf 1351717) (lf 15369674949) (lf 7449927727) (lf 125356540198966)) (node (lf 101716168319113) (lf 7449862223) (lf 16980598971) (lf 101716168319113))) (node (node (lf 9731907717) (lf 12148170899) (lf 16980287645) (lf 3162443)) (node (lf 12282159251) (lf 68723570810925) (lf 9076843046387410583718) (lf 1335363)) (node (lf 99517145063557) (lf 14430036103) (lf 60480388137008) (lf 1925187)) (node (lf 1433773) (lf 14027432081) (lf 69827243663423) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 12684992677) (lf 46734747664404) (lf 141304291885304)) (node (lf 792713258540826760) (lf 34088551858214) (lf 14967038159) (lf 3211631)) (node (lf 981886983818403986) (lf 140200551866551) (lf 16712016101) (lf 100066832859176)) (node (lf 100617059377319) (lf 876635) (lf 1126035161941164210) (lf 15772336214))) (node (node (lf 13221798021) (lf 16040468655) (lf 122609976533143) (lf 3178789)) (node (lf 14161240211) (lf 9076653868811560468630) (lf 59930162274341) (lf 15436218470)) (node (lf 122058542629006) (lf 1614019) (lf 7315693645) (lf 117659824472116)) (node (lf 468400752277372936) (lf 15906513101) (lf 1153058410315186360) (lf 16644923512))) (node (node (lf 11208417415) (lf 97318457409680) (lf 1794261) (lf 3309875)) (node (lf 117110136283269) (lf 12819325083) (lf 495453140528185382) (lf 1278059)) (node (lf 55528894308389) (lf 125907840311429) (lf 69826438291503) (lf 136351656640566)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 9372081034554964132026) (lf 8560118009301034123428))) (node (node (lf 86321394720901) (lf 1482805) (lf 69825364418639) (lf 3342667)) (node (lf 14429642887) (lf 139100906021021) (lf 7047274597) (lf 14362001443)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 1007699) (lf 16644595832)) (node (lf 1433763) (lf 5839167571) (lf 69827176546366) (lf 1433763))))) (node (node (node (node (lf 155653) (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 140204578824383)) (node (lf 918828892453707908) (lf 103916265447589) (lf 1827035) (lf 3342673)) (node (lf 1543675913) (lf 1135011022429847708) (lf 66527500754985) (lf 15436374118)) (node (lf 1368103) (lf 127557309087940) (lf 67076786634802) (lf 117661971955796))) (node (node (lf 4630683653) (lf 15906218125) (lf 14295802005) (lf 3252619)) (node (lf 936845489248239752) (lf 105015777091751) (lf 17248805073) (lf 3219847)) (node (lf 103914386137229) (lf 17114325167) (lf 1925227) (lf 125355600674856)) (node (lf 127004935774343) (lf 1695939) (lf 17114783975) (lf 15301697636))) (node (node (lf 4764803079) (lf 16040452239) (lf 1108007568553853078) (lf 3211559)) (node (lf 46732801122323) (lf 101717040857256) (lf 1062977070778040484) (lf 1277987)) (node (lf 319523) (lf 55531042086981) (lf 110016824868412175078228012) (lf 136351522422836)) (node (lf 97318121824393) (lf 1679501) (lf 8523849851) (lf 138555109113976))) (node (node (lf 2751537159) (lf 3959857203) (lf 2072789) (lf 3178821)) (node (lf 5838659603) (lf 1548349) (lf 127008828350631) (lf 11274616867)) (node (lf 55528894275589) (lf 56630687883271) (lf 140203773255855) (lf 14362001475)) (node (lf 385069) (lf 8781650092566125265038) (lf 8389607484) (lf 385069)))) (node (node (node (lf 1335429) (lf 4094009381) (lf 14698602707) (lf 9445881521099197104318)) (node (lf 13892722831) (lf 846777897163571348) (lf 17114587343) (lf 3244383)) (node (lf 155035032051730) (lf 4228309039) (lf 8121032745) (lf 16643981347)) (node (lf 56628540153895) (lf 127557309087880) (lf 2023603) (lf 15772319828))) (node (node (lf 11074084997) (lf 7449485359) (lf 52232641372183) (lf 3326211)) (node (lf 10134659219) (lf 135802505322663) (lf 6913040483) (lf 11275468840)) (node (lf 10403111055) (lf 499761) (lf 1007723) (lf 136350717116456)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 16577781943) (lf 139653278580836))) (node (node (lf 9597689991) (lf 401455) (lf 8255168603) (lf 3162411)) (node (lf 46732801122309) (lf 1531963) (lf 1892455) (lf 12215091254)) (node (lf 1368227) (lf 14295867589) (lf 1957999) (lf 13087719478)) (node (lf 101716705222821) (lf 7449747535) (lf 8523833403) (lf 101716705222821))) (node (node (lf 9731907719) (lf 92484965266054652776169490) (lf 2072733) (lf 3227975)) (node (lf 47832446984211) (lf 4094074925) (lf 9076870068535266394310) (lf 12214255651)) (node (lf 99517413531813) (lf 15503843527) (lf 7449976913) (lf 15435874371)) (node (lf 876591) (lf 14027448465) (lf 141304224653501) (lf 876591)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 1744981) (lf 17249067261)) (node (lf 13892968591) (lf 1499191) (lf 14967070935) (lf 3162467)) (node (lf 120407060603027) (lf 69823216672815) (lf 16712016103) (lf 17046683683)) (node (lf 88858040197222780681601030) (lf 876621) (lf 1859795) (lf 125358687682646))) (node (node (lf 13221601413) (lf 11879702695) (lf 51682885550102) (lf 3277079)) (node (lf 10403111059) (lf 9076653869361651925142) (lf 59930162520133) (lf 14228258900)) (node (lf 104463940632718) (lf 581699) (lf 2056427) (lf 12080144436)) (node (lf 26940786663461) (lf 7315497029) (lf 141303956299961) (lf 138553901154406))) (node (node (lf 10134610055) (lf 97318524493969) (lf 1794203) (lf 3309867)) (node (lf 99516339626117) (lf 12819341499) (lf 495453140528414790) (lf 14362574934)) (node (lf 29140078370853) (lf 14295801989) (lf 8523735119) (lf 126456051843126)) (node (lf 101716705222793) (lf 14027448519) (lf 17114816731) (lf 101716705222793))) (node (node (lf 11342520453) (lf 12550856883) (lf 1135026967093543068) (lf 3195211)) (node (lf 14429642899) (lf 11658900734477227950124) (lf 9076870068535266164902) (lf 1597603)) (node (lf 125906229469349) (lf 15503777927) (lf 60480119504944) (lf 1597547)) (node (lf 1417379) (lf 14027432081) (lf 69827243532351) (lf 1417379)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 46734747664404) (lf 3162371)) (node (lf 936828446616682632) (lf 34088551858198) (lf 17114587351) (lf 3285391)) (node (lf 86322065875085) (lf 17114325179) (lf 136904835899561) (lf 11274838056)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 17114800375) (lf 136353804124246))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 1108007568553951430) (lf 3227941)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 486445941139456068) (lf 1925264)) (node (lf 122058542596238) (lf 1630403) (lf 7315693613) (lf 125356405981236)) (node (lf 468400752277356552) (lf 1679557) (lf 140754200477880) (lf 16912449643))) (node (node (lf 13355901063) (lf 97318457376912) (lf 2072795) (lf 3326259)) (node (lf 810733704834072708) (lf 16845889723) (lf 495452590436827174) (lf 1925276)) (node (lf 55528088969221) (lf 125908377182341) (lf 110621361574202983892762670) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 2072701) (lf 8560081976655523119240))) (node (node (lf 95117487743109) (lf 32988906012708) (lf 1576312102422495310) (lf 3178833)) (node (lf 14429905047) (lf 103915996946589) (lf 66527500755045) (lf 14362632278)) (node (lf 125906229436549) (lf 14027382981) (lf 1007667) (lf 16912449603)) (node (lf 1532079) (lf 6107603027) (lf 69827176415294) (lf 1532079))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 14430150867) (lf 9445881521099734106334)) (node (lf 9731956871) (lf 101716973625493) (lf 14967038159) (lf 3277139)) (node (lf 188425) (lf 1564735) (lf 8121032805) (lf 1925155)) (node (lf 30239724216359) (lf 114362498449544) (lf 2056439) (lf 125358553464916))) (node (node (lf 4630814725) (lf 1433647) (lf 117112082825364) (lf 3260675)) (node (lf 1204243) (lf 105015777091735) (lf 2105553) (lf 3342715)) (node (lf 10537312397) (lf 1144019321196298414) (lf 893035) (lf 126455112319016)) (node (lf 127005875364007) (lf 1794255) (lf 17114783959) (lf 15772450916))) (node (node (lf 2617434119) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3227943)) (node (lf 3556941829) (lf 136351858475188) (lf 1044961022799544484) (lf 1335452)) (node (lf 417827) (lf 55531042021381) (lf 139104127590573) (lf 138550545711156)) (node (lf 128104984289447) (lf 15906480269) (lf 8389615707) (lf 139654620758136))) (node (node (lf 2751537157) (lf 3557187603) (lf 1745053) (lf 3227973)) (node (lf 3691175943) (lf 4094124085) (lf 135805726941383) (lf 11275624488)) (node (lf 88253503491431971867082756) (lf 12027664488512300269574) (lf 1144045712696983758) (lf 14362894422)) (node (lf 483373) (lf 1712209) (lf 8389492796) (lf 483373)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 14430134419) (lf 9445881518900173848766)) (node (lf 113811198713999) (lf 828761849185206420) (lf 1827023) (lf 3293535)) (node (lf 10537361555) (lf 8523341879) (lf 136904835916005) (lf 16644333688)) (node (lf 56627600613383) (lf 127557309071496) (lf 2056419) (lf 136353669906516))) (node (node (lf 13221568645) (lf 4228243495) (lf 51682885648454) (lf 3350935)) (node (lf 10403094675) (lf 135801968320663) (lf 106993846205060452603936802) (lf 12080775220)) (node (lf 12819062927) (lf 4161241136) (lf 1941739) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 1679437) (lf 16577650871) (lf 15435915366))) (node (node (lf 10134560903) (lf 3288703017) (lf 549490837693284378) (lf 3195179)) (node (lf 99516339626131) (lf 4228358203) (lf 57731273252903) (lf 1278019)) (node (lf 1466531) (lf 15369609413) (lf 8523735143) (lf 116560447045686)) (node (lf 97318121808009) (lf 6375989319) (lf 114248139091603012690067514) (lf 97318121808009))) (node (node (lf 11342520455) (lf 12282405043) (lf 16980287693) (lf 3293511)) (node (lf 47832446984199) (lf 8389107765) (lf 9076870068535266394278) (lf 12215148598)) (node (lf 95119098552453) (lf 13893165191) (lf 7449976881) (lf 15436636262)) (node (lf 876603) (lf 14027448465) (lf 1153060609606910140) (lf 876603)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 5704925252) (lf 17249067257)) (node (lf 927837190414786694) (lf 34638307680295) (lf 17114587355) (lf 3342691)) (node (lf 12550627475) (lf 11732696719070832541742) (lf 136904835915945) (lf 17046986878)) (node (lf 88859811084653856798556166) (lf 745551) (lf 1859763) (lf 126458199326806))) (node (node (lf 11074183301) (lf 12819243183) (lf 423386199232135190) (lf 3293463)) (node (lf 12013723795) (lf 9076626847213796245654) (lf 59930162520101) (lf 14362476630)) (node (lf 122056126677134) (lf 680003) (lf 1941613) (lf 13087703092)) (node (lf 468400752277372964) (lf 14027432133) (lf 141303956185273) (lf 139653412798566))) (node (node (lf 11208351879) (lf 97318390276241) (lf 16846151899) (lf 3326251)) (node (lf 117108525670533) (lf 16845873339) (lf 495453140528414758) (lf 15302099044)) (node (lf 55528357437477) (lf 15369543813) (lf 8523735087) (lf 12214689846)) (node (lf 128105521225897) (lf 14966989007) (lf 17114816699) (lf 128105521225897))) (node (node (lf 11342585993) (lf 12282388627) (lf 1826911) (lf 3244363)) (node (lf 118209782145171) (lf 103916399665309) (lf 9076870067985174806694) (lf 14227767331)) (node (lf 125905424130181) (lf 127008023109831) (lf 59380607877168) (lf 1925315)) (node (lf 1532077) (lf 1712273) (lf 69826438225983) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 5704810516) (lf 3187075)) (node (lf 7674638247921714299016) (lf 30239925518358) (lf 17114587343) (lf 3342703)) (node (lf 103914386186389) (lf 12819292335) (lf 15638241449) (lf 13087604776)) (node (lf 127005338443943) (lf 1695949) (lf 16712130791) (lf 138552827412566))) (node (node (lf 1105927) (lf 11745419407) (lf 999917328870719638) (lf 3260709)) (node (lf 1220629) (lf 136901614297269) (lf 486445941139456036) (lf 16644178040)) (node (lf 999903581216882830) (lf 1728707) (lf 8389501005) (lf 126455917625396)) (node (lf 97318121824421) (lf 15906480325) (lf 136905708339384) (lf 16913358972))) (node (node (lf 13356032135) (lf 97318323159184) (lf 1794205) (lf 3277117)) (node (lf 954848892909928580) (lf 12550824091) (lf 131407277777095) (lf 16644276344)) (node (lf 29140078338053) (lf 8412670172895966150788) (lf 140203773452495) (lf 139650191573046)) (node (lf 8560118005452542083208) (lf 13893165199) (lf 68727732019261) (lf 8560118005452542083208))) (node (node (lf 95118293082253) (lf 32988906012692) (lf 1576329145188302926) (lf 3211601)) (node (lf 118209782145159) (lf 139100905971885) (lf 57731273498665) (lf 15301640227)) (node (lf 6641602578041397330052) (lf 15637995717) (lf 811091) (lf 16913031292)) (node (lf 1925295) (lf 5704933395) (lf 69826371108926) (lf 1925295))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 14698586323) (lf 9445881521099734106302)) (node (lf 113809185431687) (lf 103915996881045) (lf 17114587351) (lf 3162463)) (node (lf 172041) (lf 4228341815) (lf 7047258153) (lf 1335403)) (node (lf 56628003282983) (lf 1044949476048404616) (lf 2023651) (lf 126458065109076))) (node (node (lf 9463472261) (lf 3288719399) (lf 1761367) (lf 3293443)) (node (lf 1543675923) (lf 101717107859607) (lf 17181688016) (lf 1278096)) (node (lf 12684861581) (lf 516157) (lf 909419) (lf 11275165736)) (node (lf 127005338427527) (lf 1794243) (lf 17114783927) (lf 136354743648356))) (node (node (lf 4764917767) (lf 1450033) (lf 1794139) (lf 3260711)) (node (lf 5704425477) (lf 136351858475176) (lf 1062975421309026468) (lf 11275567144)) (node (lf 811043) (lf 11953868503918561476612) (lf 130307497500845) (lf 139650057355316)) (node (lf 101716168335497) (lf 5436465223) (lf 8389615675) (lf 139654889193596))) (node (node (lf 1188972292462395396) (lf 3959873587) (lf 2072781) (lf 3342661)) (node (lf 5838659591) (lf 8389107771) (lf 131407143297191) (lf 12080021539)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 1076488969238724782) (lf 15301640259)) (node (lf 876589) (lf 184723389923404) (lf 139105067180221) (lf 876589)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 14698569875) (lf 9408965512754617893054)) (node (lf 11745222791) (lf 846776247694688404) (lf 2089183) (lf 3318163)) (node (lf 12550643867) (lf 8523341871) (lf 15638257893) (lf 16912449571)) (node (lf 56628540203047) (lf 647245) (lf 2056403) (lf 138552693194836))) (node (node (lf 10000375941) (lf 7449468967) (lf 51682885648406) (lf 3178761)) (node (lf 12013707411) (lf 7010591510958326464662) (lf 15504023779) (lf 12214992950)) (node (lf 12819030159) (lf 1597507) (lf 1958123) (lf 139649252048936)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 9372063017957162926262) (lf 15772467302))) (node (node (lf 11208302727) (lf 401453) (lf 1827035) (lf 3244331)) (node (lf 117108525670547) (lf 4094124083) (lf 56631493189671) (lf 1597596)) (node (lf 1859747) (lf 13758931077) (lf 7449927759) (lf 117659958689846)) (node (lf 128104984289445) (lf 7449731143) (lf 17114833147) (lf 128104984289445))) (node (node (lf 92918464454789) (lf 12550840499) (lf 14295867549) (lf 3342663)) (node (lf 10256777044238822162438) (lf 8389107757) (lf 8781695141208057757862) (lf 1597475)) (node (lf 125905692598437) (lf 15503909063) (lf 60480388137040) (lf 876611)) (node (lf 10994736881380318609442) (lf 1712333) (lf 2089087) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 5704925204) (lf 17249050873)) (node (lf 114908697043081) (lf 34638307581975) (lf 140202699579599) (lf 3342701)) (node (lf 14698111123) (lf 12819325111) (lf 15638257833) (lf 98967321215016)) (node (lf 88859811120685952352403462) (lf 876623) (lf 1728691) (lf 14362173526))) (node (node (lf 13221666949) (lf 11879702671) (lf 135804653068487) (lf 3244315)) (node (lf 14161207443) (lf 9076653869361651826838) (lf 55531981545509) (lf 15302000740)) (node (lf 122058542629014) (lf 811075) (lf 8389501029) (lf 116560312827956)) (node (lf 468396903785332744) (lf 1712333) (lf 140754200477928) (lf 16643981419))) (node (node (lf 13355835527) (lf 97318457409704) (lf 14698569883) (lf 3277107)) (node (lf 117110136348821) (lf 12819325107) (lf 468430992672604198) (lf 15436316774)) (node (lf 29139809902597) (lf 125908377247941) (lf 69826438291535) (lf 15772074038)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 16846119099) (lf 6789194545579406164104))) (node (node (lf 756683911430455428) (lf 12550824083) (lf 69825364451415) (lf 3293515)) (node (lf 12282159239) (lf 139100906021045) (lf 1908841) (lf 14228414548)) (node (lf 99517413499013) (lf 127008023044231) (lf 1007715) (lf 16643981379)) (node (lf 1925293) (lf 1728595) (lf 69827176546398) (lf 1925293)))) (node (node (node (lf 2483101701) (lf 12684992653) (lf 14295916741) (lf 3195139)) (node (lf 936845489248256140) (lf 34088551759894) (lf 1827025) (lf 3252619)) (node (lf 10537361549) (lf 140200551833775) (lf 16712016041) (lf 116559507521576)) (node (lf 100616656707719) (lf 1679555) (lf 16712130775) (lf 139652339056726))) (node (node (lf 1543577607) (lf 16040452263) (lf 1108007568553951382) (lf 3309861)) (node (lf 3556941843) (lf 136901614297257) (lf 468429893160960036) (lf 16912613500)) (node (lf 1335331) (lf 1859779) (lf 8389500973) (lf 12080472116)) (node (lf 101716168335525) (lf 13758931085) (lf 140754200363192) (lf 17046683755))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 14698586269) (lf 3277119)) (node (lf 1237015) (lf 16845856923) (lf 131407277777063) (lf 16912711804)) (node (lf 55528894341157) (lf 1630279) (lf 140203773452463) (lf 14227767363)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 8389607532) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 29140413874196) (lf 14967070935) (lf 3244369)) (node (lf 963870385950048390) (lf 139100905971869) (lf 8121032807) (lf 15302156388)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 811059) (lf 17046683715)) (node (lf 1532067) (lf 6107619411) (lf 141304358985967) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a2e6c52b0b99 0x162c15b47c989fe 0xbec14842af855e 0xaca15bc0d302ee) (w 0x5c414847cb84da 0x170c2fd47cd81a6 0x1f461fc842e8f9f 0x1f4e2ef85790829)) (q (w 0xf8a3eac5790bf5 0x8e4246813b00b6 0x145c1c347d7846a 0x1f6e064827c8fb3) (w 0x125c21d47dd84c2 0x15fc14e47df8b4a 0x90c04a47e189ae 0x162c2ca84ec8fc7))) (q (q (w 0x1f9e2a685f88fcb 0x1fa62c4858f0c09 0x17ec3f5c57b0535 0x123424183aa8fdb) (w 0x1fc62c0842e8fdf 0x10fa3f9c2610535 0x33409447f58b4a 0x162422147f7821a)) (q (w 0x12141b4843d887a 0x1fee1a984248ff3 0x1a6c32347fd81b2 0x1ffe16085bc8c8f) (w 0x16fa400c4ab09a5 0x1a8c33948038a3e 0x201e30a85be900b 0xaba404c4ff0ae5)))) (q (q (q (w 0xc84159480b8642 0x684278480d8b4e 0x13c2407c36f0b52 0xdbc220481186de) (w 0x2056244843e9027 0x17b240bc5790bed 0xdc422148198b9e 0x80a221c5a50936)) (q (w 0x5240b581730f4a 0x20761b8843c9037 0x200a40fc30d0bf5 0x162c14548218582) (w 0x2096130827e9047 0x209e28f85a10b79 0x80a314c6290c69 0x1a3c33b4635843a))) (q (q (w 0x20a60f7839b0ca6 0xa2a415c19f0569 0x34400c482d84e2 0x20c628f85bc905f) (w 0x19560f7862d0ca9 0x10b2419c5a70565 0x11bc1d548358faa 0xed41c5446f88be)) (q (w 0x84410148378712 0x1c343bc80189073 0x6842d584f28ef3 0x20f617f828a9077) (w 0x106218cc3190405 0x122421e483f87f2 0x16242cb82b49083 0x21162c084189087))))) (q (q (q (q (w 0x16ea329c65303dd 0x123c25348478b36 0x212e2d682b49093 0x21360a5814d0dda) (w 0x20ba41ec26d1079 0xac147482f81b2 0x11b41db8303071a 0x10241d580190696)) (q (w 0x1662236c597080e 0xeac138884f88a2 0x10941a9834b0032 0xa62236c82f08da) (w 0x56413d482f861a 0x214e1a884c490a3 0x11b242ac5d70b31 0x6ac0f881fb08de))) (q (q (w 0x16f40a582c1057a 0x11be2c0827c88db 0x1a661cd88050d31 0x188242bc5cf0c09) (w 0x1432788598d3e 0x131410e854890b7 0xbf4101485d8982 0x216433a42fd85ee)) (q (w 0x217242cc39b000a 0x98413d485f86b6 0x218e34f867490c3 0xa32432c5770979) (w 0xb8c145486784da 0x21ae2bf829890d3 0x80a436c2610531 0x12fa17cc2f90602)))) (q (q (q (w 0xb64192430182b2 0x18aa437c13b026a 0x9c405d462b8c5a 0x10542be84ba8c5b) (w 0xc5c10c820290e3 0x9b43e5828d0516 0x21d6139859890e7 0x6d2416c0cd1059)) (q (w 0x21e6283887782b2 0x20f243dc2730405 0x170c2ef487d81a6 0x2206186886c90ff) (w 0x1d42441c2ed0fb9 0x7040d548858a6e 0x175410148878466 0x222e29f85e09113))) (q (q (w 0x10fa2b6c56d0bc1 0x14dc2ef488d8926 0x224629a85de911f 0x188400248938986) (w 0xbb42f146218c46 0x225608781368c47 0x107244bc3b30bbd 0x9b41444899817a)) (q (w 0x22760ce82029137 0x7ba44fc0c91049 0x5e444d485b90b6 0x228e15e88669143) (w 0x324452c57b04f9 0x188e31182ed114f 0x193c0f748a98e2e 0x105c2bc85de8c9f)))))) (q (q (q (q (q (w 0x22b62bb84ba9157 0x80a33ac6750735 0x178a17ac2fb05ea 0x21e2457c4150af2) (w 0xd4145487984a2 0x22ce10c828a9163 0x1b2245ac0c904fd 0x97c14748b78192)) (q (w 0x22ee15e889a9173 0x1f2a45ec10f05c1 0x151426148bf857a 0x20bc2bd85fa9183) (w 0x187430d80049187 0x1876190860e8c37 0x22d2444c5331111 0x1662462c141028a))) (q (q (w 0xd0420a48c7881e 0x232e08883aa9193 0xa7a443c14b110d 0x98414e48cd860a) (w 0xcec1b5846c919f 0x138c270805d0b3a 0x23462c0829c88db 0xd6c26248d38862)) (q (w 0x235e17685e091ab 0x178a46cc07d013d 0x237613e88db8af6 0x237e20482750b31) (w 0x33c470c10d0175 0x239618d860e91c7 0x10fa473c0ad0269 0xb742cc48e9880a)))) (q (q (q (w 0x201434442dd85be 0x175447242df8736 0x25611e8094900b 0x1042472c2190605) (w 0x170c40f48eb816e 0x23be247860491db 0x23c62ce84e10b6d 0x232a479c59d0b6d)) (q (w 0x1fbc09d813707ba 0x151c0be47ef8676 0xe3426084c50056 0x213a465c3ef069a) (w 0xd5400c884f881e 0xa84465885d0756 0x1eac1b585bd0586 0x52c0c1872f10f2))) (q (q (w 0x138402e833b0b3a 0x185c13c87c109c6 0x3a414e44e391e2 0x60c1b7879f1197) (w 0x138c0d0875d04c2 0x13141de84c289c7 0x23de074843091eb 0xdbc3cf88f987f2)) (q (w 0x1f0423648fb86be 0x1e42236c4e30e8e 0xaf43ae846d11f6 0x1d1c270859d0b7a) (w 0x1194370446d89c6 0x138e1fc843089c3 0x11b247dc02b0719 0x4f2236c8f10c2a))))) (q (q (q (q (w 0x23c618b80f1022a 0x23f613f857f0979 0x14c43ba88eb0b31 0x134a1d4c5330752) (w 0x131a475c4310afa 0x24c09c48ff8b2a 0x240e04480a09203 0x13c2482c54d0bed)) (q (w 0x241e2ce850d095e 0x10ea484c55f0405 0x22c445d490b890a 0x11fc21d48b184da) (w 0x1034220447f8816 0x1822486c5ad01ea 0x12ac26a490f891e 0x244e28c85bc9223))) (q (q (w 0x245602d805d0569 0x135a48bc3db0ad1 0x12bc27649198afa 0x247628985bc9237) (w 0x210c159823b0359 0x114c08c491f8b2e 0x24862a6891088a7 0x134a491c54d09a9)) (q (w 0xd0c20d49258aee 0x249e2e185f68837 0x1782494c489094d 0x152c302492b8a6e) (w 0x167428685bc925b 0xa2c16988e4925f 0x170c2f148e5851a 0x246648c84309263)))) (q (q (q (w 0x24ce014802b0521 0x8ec15480590355 0x24de2a68786926b 0x13c241cc2351071) (w 0x168c278493980a2 0x18ae31580049277 0xad249ec4870879 0x22409d493f809e)) (q (w 0x250e04280a09283 0xc0a18cc31f0631 0x5ec146494583f6 0x252611f82b0928f) (w 0x169c2e7831f0c0e 0x1f2c11d82b4863f 0x16ac3e5423b84da 0x25361b9838a9297))) (q (q (w 0x1fd2459c8b30519 0x15342b847f5890e 0x25462a5860e929f 0xc74157823d0275) (w 0x255625584d692a7 0x21ca4abc21104ad 0x22c1f148738476 0x9b418f82fc92b3)) (q (w 0x256e2e185f8863f 0xd241cd88630cc9 0x218e2c684c68ccb 0x2224101831b0c11) (w 0x182c2c2860c92bb 0xc410d817e8c17 0x1f8e1f087e28c1b 0x24d204ac0550129))))))) (q (q (q (q (q (q (w 0x52430649358296 0x176629985d88c1b 0xde22b2c52f0ac9 0x14bc2b343798676) (w 0x104619e84108acf 0x6aa1aec33906b9 0x52c0d741ab8296 0x6b60a581ac835f)) (q (w 0x15222b4c52f0ad1 0x5240bf45498a5a 0x5f60a4817c82ff 0x22fa0c0c1490301) (w 0x52441c48bf8b42 0x245e29789169073 0x64a2a1c5250a85 0x50c0cb41938286))) (q (q (w 0x6560a18194832f 0x100a135c14504d5 0xcc41a44403866a 0xd9619983648693) (w 0x5921b3c33306cd 0xcc41a341658282 0x156e293855a868f 0x59a256c5290959)) (q (w 0x5040b441678282 0x110e07c844282d3 0x2472458c2bd1161 0xafc413491d8b3a) (w 0x248627c892092bf 0x1f5a48fc589123d 0x189c00247d7846e 0x187e30f80048c4f)))) (q (q (q (w 0x7ba002c6250009 0x19340f746258c96 0x7be32881ee8c97 0x9aa326c65704d5) (w 0x196c13546518cb2 0x195e338839a84d7 0xe6a32cc6730735 0x19e41cd465b8cee)) (q (w 0x100e34284028737 0x12b2338c6950959 0x1a942e644ad8d26 0x19ce35086868b9b) (w 0x195a312c6a10c49 0x1a8425646578d42 0x187e351861e895b 0x1962325c6a30c95))) (q (q (w 0x1a7c31d46598d46 0x191634f86448c77 0x18f2335c69f0cd5 0x1a6c002463d8d36) (w 0x7be34d81ee800b 0x1a02336c68f0cd9 0x1a3c34646778d1e 0x189e34786268cf3)) (q (w 0x190232dc68f0cb5 0x198413546418cc2 0x19863ba801884d7 0x621d1c3a30031) (w 0xce400c433d867a 0x1a0637780188673 0x62342c7730031 0xcec00c432f865e))))) (q (q (q (q (w 0xcfe19f80188677 0x621cfc39f0031 0x1c7400c43a7874e 0x1a363b480188d0f) (w 0x62347c7610031 0x1e0400c46938efa 0x1a6e3b280188d2b 0x6234fc74b0031)) (q (w 0x1cd400c46a18eda 0x1a9635880188d47 0xeaa00cc6cf0031 0x1bcc1d54017802e) (w 0x3600683aa8d63 0x1ac2009c0130755 0x1c2433043ab8e12 0x1a0609f86808cc3))) (q (q (w 0xcba342c7070d09 0x53c19f432f8de2 0x19c60a38670867f 0x1a1a256c1470959) (w 0x1bfc34646878dca 0x1a3e37b868e8d1b 0x1a52349c7110d25 0x1bec34d46958e2a)) (q (w 0x1a7e376869e8d37 0x1a8a350c7030d41 0x1aa435246a38dd2 0x6636280188d4b) (w 0x216a354c15911f9 0x5fa358c26504c6 0x1b3e14688b30056 0x3400980170ef1)))) (q (q (q (w 0x16ac27846ef8f72 0x9f2379c1a10de3 0x9c4146471d84c2 0x1cf23a5c1730e6b) (w 0x5c414647618a9a 0x1cea3b4c26d0ecb 0x14143d5476d8a0a 0x1dd628287508ee7)) (q (w 0x1b223bec5050f51 0x684276478185da 0x24ac2bd885091fb 0x258e2a585f892c3) (w 0xa224b2c25f0535 0x198c1a34967806a 0x12f42bb85de868f 0x2116422827c92d3))) (q (q (w 0x25ae0c3818d10b5 0x15c24b6c5cf0c11 0x25c629a896f8a96 0x25ce0a881830369) (w 0x13524bac0e10c41 0x25de255854d0316 0x11024bcc0cd0d1d 0x62c488497b8b1e)) (q (w 0x1431980ee92fb 0x25fe13788bc8c67 0x15c24c0c26710b5 0x6d24c1c5250a4e) (w 0x2ea4c2c1430282 0x9c44c3c40d01e6 0xa3a4c4c0cd021a 0x9a414d496592ca)))))) (q (q (q (q (q (w 0x10624c6c0e11317 0x141c3d3498f817a 0x16944b649918a16 0x26562c0829a9327) (w 0x183a4cbc4b30b05 0x7bc32e49998936 0x8440bf42f385e6 0x266e0c584d68cbb)) (q (w 0x134a4cec3690fbd 0x2686255899f8a9a 0xa724d1c4b90ae9 0x4c34a49a58312) (w 0x28a4d3c7c1001a 0x250a4d4c07900e2 0x1f404c494380d6 0x149c2b749ab810a))) (q (q (w 0x12f437e49ad8a4a 0x15ba4d7c141028e 0x3944ba49b187a2 0x25d62a6856e81cb) (w 0x12ea40ec0f91039 0x1d9c3bd89b38a6e 0x1eea4dac331066e 0x26de292852b0bc2)) (q (w 0x177a4dcc5c31255 0x171c2f149bb8a56 0x26fe2d2860e937b 0x250e4d489430ef1) (w 0x17e24e0c1850371 0x1052114c2290456 0xb1a115c3350662 0x270e148828f04da)))) (q (q (q (w 0x10ea4e2c6570cf5 0x25b24e3c5a906de 0x14a425e49c98642 0x27362bf84d69397) (w 0x21c24ddc5251375 0x26f24e7c5410686 0x22b42ef49d185ce 0x135a4e9c541075e)) (q (w 0x12ac25e49d5808e 0x27661e884d293af 0xa624eac04513a9 0x12ac25d49db860a) (w 0xc242e585fa93bb 0x27861b784ea93bf 0x272a4f1c4ab13a9 0x22b42f049cb8a4a))) (q (q (w 0x279601c8338915b 0x1a324f3c0bd051d 0x27a600680170026 0x27ae0ad80650375) (w 0x27924f6c4051025 0x3ec15c49e58292 0x27c623a843c93df 0x27c24f9c597087d)) (q (w 0x14a425d49f186be 0x172c2fc49f58a4a 0x27e600b833a93ef 0x27ee1d783b10fa5) (w 0x194a4fec2ef10b5 0x1a6a124c249049a 0x1e6400b800d0026 0xc5632f831493ff))))) (q (q (q (q (w 0x105232fc58d0c1d 0x10144e34a0187f6 0x280e3378364938f 0x5fa502c36f0715) (w 0x5fe15e889b1162 0x269a458c58d09d9 0x17f24d3c7c1002e 0x3ec4064a078a96)) (q (w 0xa22505c26d1413 0xa32506c14d0292 0x164c2784a0f8b22 0x36400c4a11888a) (w 0xdc44fc4a1381ae 0x183409449f986d2 0x34419d460d851e 0x285e20287fc942b))) (q (q (w 0x28661f8834f0719 0xe2250dc3691215 0x284a50ec83706ba 0x117c1d54a1381a2) (w 0x1fb222fc0190676 0x8fc0d547ed861a 0x286250fc4f109d6 0xb41c14a1980e2)) (q (w 0xd741c14a218716 0x289606884249447 0xa2a513c2e30bc9 0x289419d496792ce) (w 0x285c202837106fa 0x285e120856686fb 0xe124c9c99310ae 0xd3e038834f07e2)))) (q (q (q (w 0x28a61b880fd0879 0x5fa515c40d0679 0x22ea0bfc2bd063e 0xc7c0bf85ed043a) (w 0x5fe15e86110b9e 0x10ea516c3d70ad1 0x1d7a1bec40506fa 0x1241b24a2f8456)) (q (w 0x15041a187d29463 0xc2c0c782988a83 0x28ce0c8829c8fa7 0x194c327862701ca) (w 0xf2c1e384d2946b 0x284013809e946f 0x28e60cc82b0804f 0x107251dc4910875))) (q (q (w 0x13b251ec345018e 0x17bc275846d88da 0x37c1574a3f8b36 0x290e1f484a69483) (w 0x15344934a45891a 0x292630b85ba948f 0x20a423c615108d 0x85401783c3024a)) (q (w 0x15c2017c09b0142 0xfe420b43c38a6e 0x24e602789389497 0xbb4526c5370bc9) (w 0x29462828722949f 0x13761ed84dd0acd 0xd22529c54d0bf9 0x130252ac61b0cc6)))))))) (q (q (q (q (q (q (q (w 0x252252bc50d095e 0x3dc34349498482 0x3343434a5981e2 0x29760d4890694b7) (w 0xe0a52fc0590359 0x25244444a6186de 0x298e18c860b0c12 0x6b2532c15112d1)) (q (w 0xbec4504a678466 0x29a606989469143 0x9b448a80fd1081 0x13e425e48418b42) (w 0x34c52d4a6b8956 0x26340c7898094b7 0x105a4c0c29f0536 0x51414c44498892))) (q (q (w 0xccc47b4a6d8286 0x32420c4a6f866a 0x1662538c331066a 0xbb44b04a73895e) (w 0xa2c13889e492c3 0x15b42fc4a758522 0xcd413085828adb 0xa3a53bc5c3066e)) (q (w 0x141425d48ff91fe 0x29e629b83370662 0x168c2ae836b09d5 0x29f62d489e094f7) (w 0x29fe00b800d065d 0x1102540c3510849 0x12bc50f4a838b52 0x204e2d48812950b)))) (q (q (q (w 0x2a1e19b83331335 0x182a544c50f143d 0xdbc1c44a8b891e 0x288e5108a22951b) (w 0x28ba547c4af10a5 0x144c3b54a2f88c6 0xcc41804a91950e 0x167c21f4a93866e)) (q (w 0x2a5e28988f2952b 0x2a5254cc3bb0849 0x18542db4a9b892e 0x16da54fc59b153b) (w 0xc342fc4aa18a32 0x2a964cf876a9547 0x10d2479c50d11e5 0x10d619a833301d2))) (q (q (w 0x24b2553c4890ec5 0xccc2c184d30b82 0x10fa496c337066a 0x1dfa554c43b00b6) (w 0x122440e492d925a 0x17762ee84ba9557 0x10f41ea840b0025 0x167c1c588370882)) (q (w 0x2ab6278804f00b2 0x2abe3b385071369 0x69c558ca2d0715 0x12bc483893909d6) (w 0x2474160871b155e 0x2ace2ce851306e6 0x98455ac30d0535 0x181450b8608956f))))) (q (q (q (q (w 0x1f9a55cc59b142f 0x2af62e18abb861a 0xc3455fc0e90535 0x2b0e3998ac184c2) (w 0x282562c3510981 0x68c49d47d78fae 0x1c6a49dc373095e 0x29fa543c76b150e)) (q (w 0x2a1a53fc7710026 0x2a1e27b850f0a3a 0x1312111c2230a91 0x35c3664ac7895e) (w 0x164c543885c9593 0x2b24540846308c2 0x1dc4115875f06a2 0x28bc3bd4a878e92))) (q (q (w 0x28be543876714f2 0x1cca53cc30d0659 0x1194517875f14e2 0x29dc3bd4a2f8d9a) (w 0x29de30a86170efe 0x11d43a48435154d 0x222e177888a886b 0x1b32543c1690375)) (q (w 0x2a443a44aa788d2 0x2a4627b8a2f0eee 0x98421a89a11259 0x146c399876b0ece) (w 0x2a4438d82c10a2a 0x1ddc3a483330b76 0x1dfa21ac4f7145e 0x10d42cd859d154a)))) (q (q (q (w 0x1ddc19b833309ee 0xb045614435945e 0x153426d818b0e36 0x16743bf87630ed6) (w 0xcdc199859b0b3e 0x1d2421a85bf0b6e 0x152221aca2f0eee 0x170c3f347678442)) (q (w 0x2a12548c77b125b 0x1c6c5578ab306d6 0x1dac2ce85bd0582 0x29dc399830d1522) (w 0x185c30a877f0e92 0x2a165178777086a 0x2a9627b850d1369 0xd541978271109d))) (q (q (w 0x21745428a7f1566 0x1c6c5578771095e 0x167455285bd0582 0x1ccc1868a910ed6) (w 0x2a9c30a877f14ee 0x1ddc21a86170e92 0x14542de4435945e 0x28be12885728e93)) (q (w 0x9ea53bc2ed0bc9 0x9e41614a7f85da 0x167c5568a1e950b 0x12bc548c51306de) (w 0x2a9e1a88382954b 0x13aa556c36b0715 0x102c4464aaf86e6 0x2ace0c181b8911b)))))) (q (q (q (q (q (w 0x772561c40b087d 0x9441964ac98342 0xae2566c3051597 0xc141964acf8642) (w 0xcd4199843095a3 0x2b4e2d682b8866b 0xac230ec5a70c39 0x68415a4ad58642)) (q (w 0xc14123832c95af 0x2b6e243860495b3 0x267e19b8333133d 0x2b3a56ec21b02f9) (w 0xaec1454acf8b4e 0xaec0b9886695bf 0x2b8e038838495c3 0x1a3a572c7f10539))) (q (q (w 0x1e2c009800d002e 0x25fe18d897e95cf 0x10f421f83771455 0x29c42d4a2b8b52) (w 0xa643e9829d060e 0x2ba611c856890b7 0x13aa575c5ab0561 0x16a44f64aed8b46)) (q (w 0x21d62d5887493db 0x2bbe18883131051 0x64a578c03902f9 0x2bce26984d7045e) (w 0x1bca57ac2bf1005 0xfac4ac4af7895e 0x239e05588e692b3 0x4a16cc2d90231)))) (q (q (q (w 0xa6a57cc3e907de 0x9f23f8c0e90fe2 0x102c51d46b18d62 0x9540ed4a3b8b4a) (w 0x2bda0b6c06f02da 0x26940b34af78a22 0x193c313863b01da 0x8342f249a58ca6)) (q (w 0x90c1f0856695f7 0xbc457d827a95fb 0xa74024843095f7 0xf1c1b34aff81da) (w 0x2c064178712878f 0x1bac0a281430c2a 0x9444c24b03857a 0x29fa582c4f7130b))) (q (q (w 0x1c4a583c141028a 0x3dc3404b099242 0xaf42d08a489617 0x50c30a8b08961b) (w 0x2c2448986fc9613 0x1c02584c2bd0b42 0x16ec15e8b09123a 0x1b0a2ddc2bd0b42)) (q (w 0x26143714b0985ea 0x26ba587c4f70a2a 0x1c024d7c6fd0a6e 0x51c0a1850f1246) (w 0x3643b2492389ee 0x20ae07e882a8ecb 0x2c14371851d135d 0x3ec15a49af89ee))))) (q (q (q (q (w 0x1c4c309831e9623 0x4fc0b989230512 0x26bc387826d0e0a 0xc7c40c49238576) (w 0x1c3c382813f0c26 0x1534389431f935e 0x145c380831f09aa 0x248c37e84bd0a6a)) (q (w 0x13dc0a381410286 0x50658286e30576 0x259a18fc0cd0d85 0x78418b82030426) (w 0xc7c34081710052 0xad411d87cb033e 0x5041368705027e 0xa40ee431f8576))) (q (q (w 0xaa437ecb0b02e2 0xaa605582bb0282 0x16434080d30d85 0xc7c05582a90562) (w 0x1bf2154c2bb04da 0xaec0a080ab055a 0x4fc58442ad8552 0x9b4144831f8e0a)) (q (w 0x8d40ec46fd8576 0x50437e8199055e 0xaba0a0c2ad0576 0x1a0237ec199063a) (w 0xabc170819f015a 0x5ac37e8203062e 0xab40a08035050e 0x1c1409f82a90b0a)))) (q (q (q (w 0x2c2a01ac2bb04da 0x66418e82af01e2 0xa2c1468171063e 0xd601a82bb04da) (w 0x2612056c1a51235 0x1b8c2dd870b0a16 0xfe420a4035806a 0x50640b842e827f)) (q (w 0xc142d2848712d9 0x50c4178a6d0e26 0x165c1464287828a 0x50c3098b008553) (w 0xab601a86eb028a 0xa1c14e80e90df1 0x1bac15681450286 0x5e44604287806a))) (q (q (w 0xc7e0d882c6855b 0x16ee0a28143105d 0x16da340c4af13c1 0x1b8e2cf8b0f1606) (w 0x1bac30a8abd0e25 0xa1e143870f006a 0x37c389835f1279 0x50c14e882f09ae)) (q (w 0x16dc27b8147028a 0x1bac3718701050e 0x1baa143c59f006a 0x1112371c0350b76) (w 0xd7c382c60f0b1e 0xa1e1438846902f 0xa1e14386e30e25 0x1bac0a281431195))))))) (q (q (q (q (q (q (w 0xa1c37c86e3806a 0x135c2a58816850f 0x51c0a184ff09aa 0x126c2d282870e16) (w 0x126c1b7843c828f 0x1b8c37c81470e02 0xa7406f8a6d060a 0x16ec38981450286)) (q (w 0x1b9a01ac0350dd6 0x13c20a1c035160e 0xee41c6414586e6 0xa1e1dc84c0828f) (w 0x16ee2d082bf0b79 0x1b9a371c5191539 0x16da01ac035118a 0x45405d46e78b42))) (q (q (w 0x1bae1298902822b 0x50c38784710d85 0x2b201ac0350dea 0x12bc40740ad8b56) (w 0x1b0e1fa89a88287 0x12b2338c3370ce1 0xf141114337866e 0xf162028a948447)) (q (w 0x2552256c2bb0ed1 0x13ec48846f589f6 0x1c0627d89e28df3 0x2052385c4051535) (w 0x1674539470f8b3e 0x203e2d6882a8e27 0x25da0a1c5110285 0x13e44d048158a02)))) (q (q (q (w 0x20ae27d89d6902f 0x26ca462c5a51325 0x13f44be48cb8a0a 0x246e2d38a629207) (w 0x96e12d81f104b9 0x976277858709e5 0x1af2277c2bd1081 0x1de2279c72b00ea)) (q (w 0x2092420c72b00da 0x12ac180492382b2 0x149c29d864e8603 0x58c13f4955806a) (w 0x25f601a8a5492ef 0x16e24c2c61310ad 0x10c24c9c5a1057e 0x27224d0c40101c6))) (q (q (w 0x21ac26a49af8b4e 0x26ce074810890d7 0x16624e4c7a513d1 0x21624f0c5cf0b4e) (w 0x1f4421680e306c2 0x1a2423e4859806a 0x1dfc3df89e38cb2 0x27a629c84ba8eff)) (q (w 0x105250ac0d91429 0x9a414e4a5592fa 0x225c20a4a6381d6 0x178c01189fc912f) (w 0x27f601a8417082a 0x2b92536c20702d1 0x157c3074a9581d2 0x14dc432892a9537))))) (q (q (q (q (w 0x13d4297890890cb 0x184442b49098b46 0x89c11785728c23 0x2a761368ade90af) (w 0x10f2480c3231201 0x10f202ec05900ba 0x28aa56fc04d00a2 0x54004848901e6)) (q (w 0xecc29d88288013 0x2c0601a84bf097a 0x2c0e2d4836f08fd 0x17da582c35315c5) (w 0x17e2583c5c908ee 0x19bc1b34b098fd6 0x11dc23c88289617 0x98c3ed4b0f806a))) (q (q (w 0xfcc1f6800c8fb7 0x26be30989ae9627 0x186a4b5c03512d5 0xd4002461b806a) (w 0x187e01a861e800b 0x1882315c0350c55 0xd43134621806a 0x194e01a86528c4f)) (q (w 0x193a32ac0350ca9 0xd4312464f806a 0x192e01a864a8c4b 0x18ca0f7c03503dd) (w 0xd44144633806a 0x92601a82489053 0x392179c03505e5 0xd451a40e5806a)))) (q (q (q (w 0x260601a8980946b 0x2bba42dc03510b5 0xd43584aef806a 0xd601a89a48d63) (w 0x1d4a4d2c51b0b75 0x2c562dd85bd0b3a 0x2c5e31386490329 0x2a3e3c98a8f0f29)) (q (w 0x194a340c50f0d01 0x14442764b198c4e 0x18ba58dc4af0342 0x18fa033c0670c36) (w 0x1d72317c1670c4e 0x16e64c985b90b36 0x264e32786450325 0x17f2308c59b0c21))) (q (q (w 0x16743da4b1d88f2 0x15fc26a4b1f8b36 0x3d421f4b21853a 0x1b42591c40d0b5a) (w 0x52c44e4b258192 0x9f4010862e913b 0xf242b7462f84f6 0xc52593c5530bee)) (q (w 0xaec44d41ef83de 0x68c1bb84f0862b 0x66443d4b298b52 0xafc2d082af0566) (w 0x2cae18c860e90f7 0x1d9256bc5ab15ad 0x98455f4b2d8576 0x2cc60d084f4965f)))))) (q (q (q (q (q (w 0x2cce29685330bd9 0x2b1259ac5ab1635 0x2b16298852d0a1e 0x1d5a47ec5ab11f9) (w 0xa2444d825f157e 0x14c42978aae957f 0x16640588660955f 0x14c429989670516)) (q (w 0x19d43358366966f 0x2cee0c5886c9673 0x42259ec54d0785 0xac43ab4b3f8192) (w 0x18ac2a78a029683 0x15f41fe84d509ae 0x1dc441f80630832 0xa443a043fd8a02))) (q (q (w 0x1e2c1fe80bd0192 0x131c1a0872906a2 0x6d40dc8151003e 0x1ca428085310a5a) (w 0xec44e283e687fb 0x5042b98b0708f2 0x1dc4291854d129e 0x280e2cf8912938b)) (q (w 0x129a5a1c52f1515 0x15cc2fb83e508ea 0x2d0c3e0854d0b86 0x20a25a2c7290a02) (w 0x166c3034b478a7e 0x62c54a46078f82 0x2d2e0c581b89693 0x297e1588a5f0565)))) (q (q (q (w 0x20fa5a6c5f5053d 0x1243104b4f8192 0xd7c12e4b518cea 0x2c2e3158b0a96a7) (w 0x2d563de84710db5 0x234a5abc3c30f79 0xd7c3ab8b5981d2 0x13b427581830342)) (q (w 0x14bc2988a7d0f32 0x130c57884c096b7 0x14c429681f716bb 0x2d86075842e96bf) (w 0x95a5b1c0590355 0x2d960fe81f70a2e 0x9625b3c2e3051d 0x21ba5b4c38b07ea))) (q (q (w 0x95a5b5c05b00ae 0x2dbe0fe8b6d83ee 0x7f43d2881b0985 0x2dc6298852d0402) (w 0x23f6298852f11f9 0x1b6c06980cd0cc1 0xc1419682e30522 0x14bc29985a30c1e)) (q (w 0x6f40e081a3048e 0x97c1444b7396de 0x1f0453c882f05c6 0x60c0e081bd16e6) (w 0x23da5b9cb6f048e 0x2dd60748995932a 0xd7c3e08799061a 0x13b412e85a30b52))))) (q (q (q (q (w 0x2dce298852f16e6 0x1ef45bbc46b0db5 0xcb45bdc2ed16f3 0x183a5bfc24716fb) (w 0xc1418687c10b46 0x1d025c0c52f0a66 0x2d945c08b7316fe 0x2dfe5bd874096e7)) (q (w 0x23f25c1c843087d 0x2dbc5b9875716ca 0x1f04186883496e7 0x82c32548358b46) (w 0x17240ca8b010c86 0x1142a985550aee 0x29e44ef85fd103e 0x148c18688c30fda))) (q (q (w 0x6c426582470ee2 0x1e9427b8b7308ea 0x230a40fcb6f0a22 0x16ac5984b85861a) (w 0x1f02598c5310a5e 0x7dc12e8909103e 0x14c410087090a5e 0x1c265b78b310eae)) (q (w 0x7145768b850f81 0x2cc43ab87090306 0x11d45b785310a5e 0x13a45ad470996e6) (w 0x13a65b7870916ca 0x1d5c274883509d9 0x2d941b788fd0f32 0x2dcc23a870906be)))) (q (q (q (w 0x13a6298852f16de 0x1ebc21685791209 0xd7c21b879909d2 0x12842f6443788ea) (w 0xcb43e782e30f7a 0x11d4123852d0a66 0x7f40fb8b688e13 0x198407882ae903f)) (q (w 0x207c036807303a6 0x16c42d78709060a 0x10de21b85ef09d2 0x16b43ab830d14a5) (w 0x13a43d78475086e 0x28dc3e98828886f 0x15dc2e483b1041e 0x253c2b989f70af6))) (q (q (w 0x148c27f854d0fce 0x13a43d782470ee2 0x91c53c85af861a 0x134c21589c48e13) (w 0x15343f385fd0aee 0x13a43d7824709fe 0x1d5c2d68799103f 0x91c4e248358e12)) (q (w 0x242627487af09fe 0xa0400d820d0d61 0x21408687410cc2 0xabc09d81370576) (w 0x242406f80e70202 0x1aec36d84ff129e 0x1ebc12387710a46 0xc9c182830f09d2))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c2d68799106a 0x23da21bc4370e12 0x15ec2bc829d09a2 0x1ef429b892b0ae2) (w 0x3a4247860b0c26 0x13a43d782470a5e 0x16943cc8305064e 0x10dc3e085a70eae)) (q (w 0x13a43d78b7109f6 0x13442358b568c17 0x2dd4074829f0db6 0x91c5b884fb0c16) (w 0x16943cc84e90f5e 0x10dc3e085a70eae 0x20d61768b548c17 0x160c1b0844b08f9))) (q (q (w 0x18842008431085e 0x12ac3b8829d0322 0x148c32586890c9e 0x3b414b885a938b) (w 0xc1c0af8163138a 0x148c196827b04fa 0x9843e982470ee2 0x188214bc4e90f5e)) (q (w 0x292c20a80230186 0x193c3c583f915fe 0xa5c17582e5106a 0x9843e987710a46) (w 0x1e2a14bc4e90f5e 0xd0413d8835027e 0x1e9426184c102a2 0x182c3a08261052e)))) (q (q (q (w 0x16942d387990eae 0x14c429684370f82 0x97c1308b40852f 0x130c0a881cb04f6) (w 0x14c4296832d060a 0x32420e4437848e 0x1e2c26083410c17 0x14c42968437106a)) (q (w 0x1d41c64437852e 0xc344cc87c0938b 0x14bc29989989683 0x12244f982b89333) (w 0x1f0453c875701f6 0x2dec19683051332 0x264a5aac297048e 0x253c07389110a76))) (q (q (w 0xc3418789090a9a 0x6c412385230612 0x2d5e27487af09f6 0x1f045b2c48f0c1d) (w 0x14bc299830516ae 0x2d543cc824716fa 0x10de14b84370f4a 0x2d925aac1710cc1)) (q (w 0x2b4414b852f0a66 0x9b41584ad1848e 0x29e43ab82bb16af 0x91c56887c115b2) (w 0x2b4621b8741052e 0x1bd456cc42b053d 0x2454210838896d3 0x2cdc2cc81cd0752))))) (q (q (q (q (w 0x9b454e889b056a 0xea629885330576 0xe1c3de83411195 0x1d41fa87c1130a) (w 0xd7c23a86bb103e 0x14bc1938b750fe2 0x13a43d78b710956 0x2b4417183a90eae)) (q (w 0xa5c21b87410f32 0x2b4603686608753 0x14bc29983051681 0x82c10784bc966f) (w 0xbcc4e983e6841f 0x83c291864b0cfa 0x15c42ba85510a9e 0x26143de82e70a6e))) (q (q (w 0x12ac123852f0936 0x1f0427487af09f6 0x2d540ee42f38b5e 0x16be15d826d101e) (w 0x91c59b82f30659 0xad407a85ae85e7 0xbcc3ab82bb04da 0x10dc3a08b71052e)) (q (w 0x9b458842f38752 0x1b6c0668ad08b5f 0xcb417189330522 0x7342d78757166e) (w 0x1d041d482f303a6 0x7361238297086e 0x2cdc18685a50f81 0x14cc2d28ada83a7)))) (q (q (q (w 0x185447742978a5e 0xbce2cd852f0a66 0xaba1d4c1cd0f72 0x24b43de443781f6) (w 0x13a43d785bf0c2e 0x167c52587988b5f 0x13e459e480f8192 0x2b6e30b87bd15a3)) (q (w 0x1d043d2880f0b6e 0x16bc0e582c10986 0x1ebc12385310a5a 0x20d453c41cb89d2) (w 0x16be3ab82470e82 0xb045b88adb0b7d 0xc340e5878b0b5e 0x1ebc12385bb0eae))) (q (q (w 0x1ee41d487c109d2 0x273441741cb839a 0x3b448c41cd8316 0x72c12b43a986c6) (w 0x95a0e5c1fd03ee 0x7f40fb85af8362 0x20d631d864e901f 0x17142ef491982ca)) (q (w 0xf9c33e8659139b 0x15d41d78a370cfb 0x91c3b885230976 0x14dc27487af0956) (w 0x1ef427b851d0f4a 0x7f40fb861304ae 0xc844874a378396 0x14bc1828a8a95b7)))))) (q (q (q (q (q (w 0x62c5b48b48966f 0xbb455f8740967b 0x2cdc123832d05c6 0x72c5b781d5039e) (w 0x73e51b82970f32 0x14cc19682e30bd9 0x28dc59b82470a5a 0x23ba0e7c1cf0f7a)) (q (w 0x147c5b742978b36 0x10dc3ab45ed8396 0x1ee221bc305061a 0x1f04384c5ed0e12) (w 0x162c14448ef839e 0x2c441368b7e946f 0x2dbc0ea8437065a 0x73c3e081cb048e))) (q (q (w 0x23be47787570b5a 0x207c48483051481 0x7f40fb825703aa 0x1f042f687b90396) (w 0x72e4778799039e 0x1f040e587090ead 0x2b6446141cb839e 0x7360c5830d039a)) (q (w 0x70e02781c30359 0x14b40e281bd0985 0x10ea0dec1cb0a62 0x195434e41cf8912) (w 0x17b65a7879883ab 0x1e9440781bd0e51 0xfd40e2838a8d3b 0x70c0fb825904ae)))) (q (q (q (w 0x1ebc37a835f03fa 0x1a740e5818309d2 0x7de2a888288387 0x1e9440389210f81) (w 0x60c27487af037a 0x7040e281c30f72 0x6f60fe8b6d0396 0x706298852d0985)) (q (w 0x16742768aaf0355 0x70e29881fd0a5e 0x14cc182830d0c0d 0x11943c541c58a5e) (w 0x1d0417687570fba 0x1b9c5bc86db0582 0x14bc29982968397 0xa5c49687c0852f))) (q (q (w 0x7140e581c30f5e 0x716373875716f2 0x16fa0e5c5c30bc1 0xa5e30b81c5838a) (w 0x1d5a274c6150389 0x16742d087af1576 0x13a43e085c30b7a 0x2b42303c2970f7a)) (q (w 0x70c39487af04a2 0xa5c3de82bd0582 0x1a7627487c10c0e 0x24aa373cabd0f5d) (w 0x1a743a0870985da 0x1ef427487c10b86 0x70c373469d852e 0x1ef415e82c10eae))))) (q (q (q (q (w 0x13a43e08607052e 0x1d5c27686e68387 0x70c5af82bf037e 0x1f0434e87a50382) (w 0x1ef430385b309d2 0x14c429781c5052e 0x70428f87288383 0x14ec29c88288387)) (q (w 0xa5e29b887e838b 0xbcc3e08a490f7a 0x20543ab44e98f4a 0x13a42ce85a10f5e) (w 0x1e9417987c10386 0x7020e1c1c10a32 0xaf43ab44e98a26 0xbce17987c08a73))) (q (q (w 0x1e922d9c3f7082d 0x2af43ab46078a32 0x70428a82bf0f5e 0x2ddc3de82f30386) (w 0x1b9e4f586208d3b 0x258440a85390e81 0x2ddc3de82f30386 0x13a43d7869d0e52)) (q (w 0x193a0e0c1c10c0e 0x98c13d41c381ca 0x55412681ba85e7 0x10ac0748af2849b) (w 0xa02274c4ab0e02 0x14e617681590192 0x102413a80f111c5 0x14e44c487408c0f)))) (q (q (q (w 0x1194555878b0cc2 0x1aec0de86db1352 0x56c1a284be8a73 0x6341b186f4897f) (w 0x1aee23c839a8d3b 0x178a407c30913ed 0x170c3e7881f864e 0x23be2d4868091c7)) (q (w 0xcb41738b0f0f32 0x15cc29e85550bea 0x1dc4291852f0aea 0x142c2e1888b04a2) (w 0x256a484c1c10f72 0x177c193856b8ad6 0x170c47189091262 0x2d12471c2970f4a))) (q (q (w 0x238c3d7892d060a 0x1ef430c872904a2 0x238e0e085ef16ee 0x54441f81070375) (w 0x130426187990682 0x14b4297850f14fa 0x32454349098a62 0x112431c8023020e)) (q (w 0x148c41486251402 0x6243104a418ee2 0x9442ba4a878c9e 0xb8c5668b42955f) (w 0x1f0439486131666 0x3a43e84abf91c6 0x169c3cc8757159b 0xc845b24ad98b4a))))))) (q (q (q (q (q (q (w 0x1f4407487571623 0x2cce56c852f0a66 0xff6394818b07f9 0xb1c1fe89090f5d) (w 0xcb417183210eae 0x2ccc3cc8999060a 0x142c47187c115b2 0x9440e087b90e52)) (q (w 0x298c52a49098e52 0x2d2c0c5836300ca 0x168c3ab87af11ee 0x2b661fc87710b4e) (w 0x3a45208857053d 0x238c3e083210eae 0xf4429e853f0a6e 0xc1419682e70ae6))) (q (q (w 0x7043dc87290a16 0x14bc2998ad90c1e 0x14f429b88e30f82 0x7043dc87290a16) (w 0x27043ab485788ea 0x292c5208321020e 0x183c182832d05ce 0x14cc42b83c915b2)) (q (w 0x14dc47187c10a5e 0x1ca4285853d0a7e 0x242423a81c10f72 0x2afc3de85370f4a) (w 0xff434087ae90af 0xb8c1908757058e 0x16944cc8305065a 0x1f0429788570f32)))) (q (q (q (w 0x14dc3d281c111c6 0x1ca41288abf0f7a 0x1a062d2899887fb 0xff43c584650db5) (w 0x1e9429c879887fb 0x15d41f289091666 0x2afc3de850b07fa 0x1f0439481c10f72)) (q (w 0x1b6c232878b11c6 0x1e2a29cc72904a2 0x1a24232865913f6 0x1dc429186db08fa) (w 0xf442ba89cd11c6 0xff4394850b0ae2 0x7043dc8abf0f7a 0xff639482510a72))) (q (q (w 0x1f4429cc1011495 0x38c073862a8cb3 0x1ebc28b88fc8e53 0x13fc47e87ae8f7b) (w 0xfd4051485789ee 0x70442b87b891c7 0x264c26a485787fa 0x24140a0857701ce)) (q (w 0x148c18487bd0a9a 0x215c14983fd0362 0x1ef615d87ca8283 0x502104c2091051) (w 0x170c18787571116 0x169c5b2414191da 0x1f04182852f0a66 0x20a242bcb790282))))) (q (q (q (q (w 0x13441b085710a7a 0x2e0444587af09fe 0x10bc247857907fe 0xc1c572830b0866) (w 0x148c42b875701d2 0x1f040e087b90ee2 0x5061948b790282 0x169c29785331621)) (q (w 0x1fc43e0875710af 0x5065bc81410f9e 0x10dc17682bb0e81 0x68458d87a51256) (w 0xff429789050f5e 0xc144cc87c10b86 0x2de40a087990b5a 0x1f3c42b87c0886f))) (q (q (w 0x1e6221bc43716f2 0x10dc3ab814103a6 0xff428b8b5a8fe3 0xa6c12f859891fb) (w 0x14cc20288e901be 0x14745b845338a62 0x1f7449587410f4a 0x1e92484c78b07fa)) (q (w 0x5c40ed851d111e 0x110c0d7866100e6 0x1d040fe83fd037a 0x1e9440d84c6837b) (w 0x1b6c4c481bc8887 0x23f448482ed0e82 0x1d5c2d284870a66 0xbbc127832c837b)))) (q (q (q (w 0x1d040b984c68cc3 0x941a2889f0f4a 0x28d406384190682 0x15ec2bc85c70fa6) (w 0x1dc4298852d0a46 0x19841a2c1bd07fa 0x14cc3c588fd0f5e 0x1f3c3e084870b4a)) (q (w 0x5043cc8b79131a 0x5063f884370eae 0x13dc27f8a7d0f5d 0x7043dc85310a5e) (w 0x14be1a0883e886f 0x3a4021804111a5 0x1e2c1a085ec8fe3 0x2b142608741086e))) (q (q (w 0x14143d787a516e2 0x1eba21bc4f709fe 0x18ac1af83631662 0x40406080c709c6) (w 0xe6c52583fd0ee2 0x170c23c8477112e 0x1dc429188570f82 0x1e641fc8b790282)) (q (w 0x225c5a8829e8bdb 0x148c2e1830d08ee 0x3a41fc8b790ee2 0x31c0608141079a) (w 0x1dc429189e291a7 0x14dc1a084429213 0x8040fe89cd1402 0x2de41fe85310a5a)))))) (q (q (q (q (q (w 0x187c2bd8afe8887 0x11f44848689112e 0xf345bc877111a6 0x3040a083f911ee) (w 0x1d5c5258443018e 0x110e3a087990bda 0xb8c3d2815110c9 0x9b454e8ae1051a)) (q (w 0x17b65bc83fd0576 0x99c3b8c64b0c85 0xa6c2aa8049032a 0x2dd4496895b053e) (w 0x148c2e1830d1116 0x148e5bc83fd0362 0xf445ba83290ae5 0x17923d2c3c9079a))) (q (q (w 0x1b6a469c53d064e 0x25922f6c5ed01ae 0x14dc17183271036 0x7f42e289cd0bc6) (w 0x7f65bc83fd0402 0x14f446987eb0bbd 0x1b6c06b81fd1212 0x3a40a085230f4a)) (q (w 0x7f65bc85ed0eae 0x1ebc1e683d111d5 0x80623a8b811212 0x110c3a081fd0f15) (w 0x24c43e041fd8f32 0x7f45bc82ed10ae 0x17b62e285e28887 0x2cbc29188d30402)))) (q (q (q (w 0xbb4221875701d2 0x7f45bc87990282 0x80629e85de83fb 0x1ebc221c3051259) (w 0x215c56b87bd0f82 0xaec13685ad01f6 0x23f2291cb7907fa 0xd143c546db8b52)) (q (w 0x24b43e085a50a66 0x19844c686db0f5e 0x11d4291875703a6 0x5060fe8b790282) (w 0x24c20e9c5370add 0x5043a0834585da 0x1dc40ca452396f2 0x16b407d88e88a67))) (q (q (w 0x4043f581bc8db7 0xbb442b87570e3a 0x148c3e08681060a 0x2de40fe81410e82) (w 0xff4298852d086e 0x1f9a0a0c1c10f72 0x1c0427141bd924a 0x7f61fc88968383)) (q (w 0xe061c0837f0991 0xa7a1fec18309b1 0x15dc26a44378306 0x14b607686208a47) (w 0x6ce19681b310d9 0x13521d4c1910751 0x2382298c22d0462 0x2f420b468184ea))))) (q (q (q (q (w 0x194a3abc3f90e83 0x4223b8c65b02aa 0x6e23c5c06301ce 0xd9c3ccc0430092) (w 0xf441e485728f4b 0x175c18b82e08f5f 0xbd41018017021a 0x214044808b0d0e)) (q (w 0x1ee60a086e504da 0x25b23dec48f135d 0x41c0dc47c18c26 0x15c41d88a549037) (w 0xd8c40d84d11012 0x31c1fc81010862 0x10c240dc2510182 0x215e394862b06c6))) (q (q (w 0x199c1cd83491401 0x6e401f84e2912f 0x6b2469c18d06c6 0xc8409d8055047a) (w 0xb3c19648e1959e 0x1052167c65105a2 0x112c33a82d18686 0x4043e88431079a)) (q (w 0xb3c2c1852b07f2 0x31c1fc86270c42 0x234e25588d30182 0x234c47ec1010669) (w 0x7b4326858291a7 0xd2420a464d8a56 0xd844ec49098cce 0x123c470485990b2)))) (q (q (q (w 0x7061b181c091c3 0x188432688590ce9 0x6d242cc3f9000a 0x9444694925845a) (w 0x10c2469ca4b04f2 0x1e66394862b0f32 0x1f4421883cd0f49 0x1e64337810107f2)) (q (w 0x259606080c707f2 0x193a326c5290c99 0x9444b2499993a2 0x292c47e8a4b11a6) (w 0x1724328858291a7 0x2384274872f13be 0x187c31388590c86 0x1c6438d80df01ce))) (q (q (w 0xfe425582d10996 0x7a44cc872c89d3 0x1cbc32889af03ca 0x189c22584770b06) (w 0xd841b1839b0c42 0x13a43e8843108ea 0xfe4255885705a2 0x79638c87270e36)) (q (w 0x13a629b867d0ae9 0x5a33ec7270e36 0x4d405d808b081e 0x2964343810d08d2) (w 0xfd433e82471352 0x273c585803d0d56 0x11d41e6846b0e5a 0x79429c87d10862)))))))) (q (q (q (q (q (q (q (w 0x31c05e827907f2 0x292c363871b0182 0x504469871904da 0x193c0aa882a83cb) (w 0xc1c185852712aa 0x1a7459e89030c42 0x31c1e68b0a8cfb 0xca40dc469d8182)) (q (w 0x1a740c48063053e 0x292c06380c10cfa 0x1f441fc88f714de 0xc2c4c0467d81d2) (w 0x1cb44fe888b0d3b 0x112c2c1846b04ce 0xd8c42b82d10736 0x23dc1e68a6f0956))) (q (q (w 0x31c07487d107f2 0x1c9c52586c70182 0x2c2a42cc1e50cfa 0xfe447b83cd14de) (w 0x30406380e90fa2 0x216642c81e51496 0xca423584e90e59 0x2164024829f05a2)) (q (w 0xf3433e87270d8e 0x29bc07488f70fa2 0x65a0f2c3f903ca 0x13a60db81bb044e) (w 0x18c2188049036d 0x9440dd485981ce 0x171c2f048d3804a 0x6e40f1819691fb)))) (q (q (q (w 0x206c2748a6d02d2 0x187c31386430c7e 0x9e452580c70206 0x39c07180e903ca) (w 0x10b419987d10207 0x8ac08141e387f2 0x18ac53688588207 0x2162274c6410f32)) (q (w 0x193431e800502d2 0x13442fc464183ce 0x92419481b70b96 0xcb2124c63f14da) (w 0x5a42c1820b0be6 0x6e40dd82cf099e 0x189c585863f0492 0x9443d24249879a))) (q (q (w 0x10c41e6824906c6 0x92632084e90cde 0x62458542cf820e 0x172e18681cd053e) (w 0x11f431fc391112d 0x30419a82ce8f4b 0x19043d283f9018e 0x13a43488431079a)) (q (w 0xfe406380c1066a 0xf3419a85ca859f 0x18fa2e5c3f90862 0xb3c2e5847d0732) (w 0x1a440f18431079a 0x304081833509d2 0x9e40f28a4b018e 0x11ac396410387f2))))) (q (q (q (q (w 0xe441d9847d10fe 0x69431a41e3871e 0x13c426084c50596 0x16ac257850f04d6) (w 0x112c19b87250b06 0x225c332866306c6 0x1c6c1fc834912fa 0xd7c39186e50e4e)) (q (w 0x50438c8341079a 0x12bc2d18a888597 0xd8c23b87250e5e 0x1c6c4be8665007a) (w 0xf341af87230e4e 0xb2e13c82cb0526 0x80c3dc88f10d0d 0x1aac0d2821d02f6))) (q (q (w 0x143c27884c1098a 0xf439285ab095e 0x1a24348861f10ae 0x11d4372871b03c6) (w 0xeb41a0843106be 0x134414f41e38282 0x1a2423e830d1612 0xcd61e6861f1616)) (q (w 0x287c18685a30e5d 0x1c9414f84af0a1e 0xcd401e83630092 0xb2c1c881e30e32) (w 0xd7c3e887230e36 0x31c0f283f90862 0x14e452586c70182 0x40e1fc84150206)))) (q (q (q (w 0x78e292852b11ad 0x1cc43a287bd0e8d 0x1cfc39486bb03cb 0xcde23b81e48597) (w 0xeb61cd82510f31 0xb4419b873f0e66 0xfe40808431079a 0xcde33e80c90182)) (q (w 0x21642e5c6270ca1 0x274425984b90b06 0xfe422589cd082a 0x40421883cd075a) (w 0xfe433e8337139e 0x32439f87330182 0x18c40d8366866f 0x13a433781e50492))) (q (q (w 0x10c41e68733066e 0xfe406480c10202 0xa7c0c4836680c7 0x3a4337830d039a) (w 0x7361fc88f7079a 0x1a4439f87330f49 0x18c47b83cd039a 0x324399833709d2)) (q (w 0xe6a031c3f90182 0x11dc23c85c303fa 0x32408082ce839b 0x292c0818659066e) (w 0x23dc1e687a483cb 0x1cfc03181cd03ca 0x196419b84e90d22 0x30408180c90e66)))))) (q (q (q (q (q (w 0x1062031c3f91496 0x1941fc80c711a6 0x57c140406380c6 0x32420b41e585d6) (w 0x40c1fc87170493 0x2bf4307410380c6 0x281c12e42cf8276 0xeb617388fc866f)) (q (w 0x13c2274c2511305 0x840dd46358352 0x11ac365401d803a 0x14ac29485828043) (w 0x54c17582808c7f 0xf3c2e4839a8c83 0x17f2337c5fd0bf6 0x21402f467d8aaa))) (q (q (w 0x1aee2d382b880bf 0x2952179c2e905e5 0xc456e471b871e 0x5340a582b08f33) (w 0x13660c584d88f4b 0x5f23dcc0eb1315 0x504101481b8a8a 0x21660a0885e8407)) (q (w 0xbe242fc14110e5 0x50417a42f98282 0x21760a0885c85eb 0x20e23f7c1410fdd) (w 0x50418c48398282 0xbf60a082fc8633 0x32439c14112b9 0x504009400d8282)))) (q (q (q (w 0x5e0a080168027 0x27e20bfc14102fd 0x50448d48d38282 0x246e0a08a9091e3) (w 0x2be24aac1411549 0x504589495d8282 0x21ee0a0887a92cb 0x22724c5c1411655)) (q (w 0xa542c141418282 0x22761068168852b 0xaba4ccc00d0d45 0xc2c32949c181ee) (w 0x18e0d8806293b3 0x9ae43f826b132d 0x74a4cbc03f0371 0x278a0e9c3c907a2))) (q (q (w 0x5c34f49f995de 0x5c34949fd801a 0xfa44ae800d1403 0xfa44d34a0787de) (w 0x215c1cd4a4187de 0x105411580c10686 0x29561fc8a3d082e 0x200252cc5170705)) (q (w 0xd0c4f183cd07a2 0x29b61fc84150456 0x27344f183c91361 0x4c4cc49b18a6e) (w 0x5241464999802e 0x289c1474a89829a 0x131426485950a6a 0xe3c1c8847c944f))))) (q (q (q (q (w 0x3400b86869523 0x2a961918202953b 0x1cf255fc0c90e61 0x30442b4a5594aa) (w 0xea562c3f90e7a 0x29dc3ad4ad980f2 0xc9c3f54add8e62 0x10541d981fd0bca)) (q (w 0xaec08147eb87f2 0x2bbe21a89e295cb 0xa7c02489811615 0x1a743274981864e) (w 0x93c29d85748d3b 0x18841f382670d3a 0x12ac0e086830b06 0x1f643d981c190ae))) (q (q (w 0x3a41a08a0700ea 0x30435f88f706be 0xfe420a8a4b0046 0x133c32a86708d3b) (w 0x298c2c1830b0966 0x1faa338c0a90f72 0x222c4c047eb81d2 0x2be64f1844b0bda)) (q (w 0x199c57fc9b10691 0x2bbc1e684310e52 0xfe420a8023086a 0x5cc47f4b119496) (w 0x14d417185370ea2 0x2f458889cd0bda 0xfe420a83411496 0x198c57f48ff8206)))) (q (q (q (w 0x10c405380ed0c36 0xfe420a8023079a 0x19c44c040a79496 0x17b444580e90862) (w 0x29c4f1844b139a 0x1054011843511fe 0x186e4e88a4b07f2 0x198e14785950989)) (q (w 0x1c640b9851d05c6 0xecc3f587510bca 0x2f4031861b0686 0xfe420a83411496) (w 0x19c603a83868c37 0x2b1a47fc51d140e 0x23fc35f49818a22 0x111c225869d0f52))) (q (q (w 0x10541a0843515de 0x1cb447b83cd06be 0xfe430d875b00c6 0x1ecc1b183348d3b) (w 0x5cc28e84c5095e 0x1a741c883430f52 0x1d6c06088f701d2 0xd04011861b0e5a)) (q (w 0x18c1fc8a4b082a 0x4c500461b886a 0x14443a9469d801a 0xf341e884c909a6) (w 0x54425c89e30ea2 0x17b42bd857704f6 0x2b7417685350bc6 0x10d403187190e62))))))) (q (q (q (q (q (q (w 0xfe430d84150682 0x23dc0748af887a3 0x105401180a70182 0x10d41e883f9082e) (w 0xecc3f58adc814f 0xfe430d8415014e 0x18bc103832c814f 0xbac32943d184f6)) (q (w 0x3243a2462f85ca 0x186c20b80a70fd7 0x20343da40a787f2 0x2b5c333834914da) (w 0xf3421880df0e52 0x1054011822b13c6 0x2b941368a4b07f2 0x152c2b7461b814e))) (q (q (w 0xb8c148816b1316 0x1eac2f285c10b4e 0xebc1d981fd1512 0x40c570861b0686) (w 0x105452580bd08ea 0x186e0538ae507f2 0x2f457288690bc5 0x186c225826d1496)) (q (w 0x74c4f1461b814e 0xfe420a822b0686 0x10c4073897c83a7 0x8ac06089e3079a) (w 0x292c1fc84150046 0x1a44548486983a6 0xd7c57b8ac511ff 0x10c439488fe92fb)))) (q (q (q (w 0xecc53b873b12fa 0x8ac05381d310d2 0x292c1fc84150046 0x26c20e9c1030c36) (w 0x21a60e983910456 0xd7c57b8ac51211 0x242247fc73b07f2 0x21a447f84310e52)) (q (w 0x40c0e983910192 0x1054011822b014e 0x74e30d8a4b07f2 0x66434982f50f99) (w 0x1e9415880f701e2 0x9b42d38321101a 0x1f1c031872d0dbe 0x29e0538ae503a6))) (q (q (w 0x74c05382490e89 0xfe40e040a787f2 0x233448741c181d2 0x2c2c2d1804903a7) (w 0x11ac0e0822b8dae 0xf344f1844b0c26 0x173c01088f701d2 0x30451e8435014e)) (q (w 0xfe420a8343082e 0x112e23586e08383 0x198a0e0c0a70382 0x186e0b982ff0a3a) (w 0x13142a585871309 0x1b5428e81730ade 0x278c1d783b308d6 0xfe420a834108ea))))) (q (q (q (q (w 0x215c1154663814e 0x3a41fc88f7112e 0x173c1c8861308d6 0x10d405380210cc6) (w 0x105420b80c10046 0x186c370466387f2 0xf3447b461b8f56 0x186c01086630e53)) (q (w 0x105c20a80bd0682 0x40c05383f90382 0x52430988f08383 0x20f414688b30dc2) (w 0x9b45728417017a 0x29c23a83f90382 0x66e0cd81dc8383 0x1cea30dc3f5094d))) (q (q (w 0x11ac45b46638192 0x29c1fc81c1082e 0x168c1918a9a814f 0x21a60b989808383) (w 0x26244bc3f50d59 0x5cc18a48f18112 0xc7418b820291ff 0x243e0b583149213)) (q (w 0x3400b80130031 0x26c6010875a92fb 0x1962338c3f50ce1 0x57c13d40a7814e) (w 0x4c54e465985d6 0x27f600989fc9403 0xfd403a80890135 0x922091c12305ea)))) (q (q (q (w 0x9b456b424987f2 0x29b62ca86f2947b 0x1bce35085170de5 0x29de09c8053026d) (w 0x80a4e0c19f1381 0x19b41b34a9b85c2 0x124324c1950c92 0x2c2414f84d1045e)) (q (w 0xc3423c83f90862 0x192254ec063014e 0x230c1e784d1045e 0x11c031830d0bfa) (w 0x29c3e883f9085a 0x304063862a879f 0x19944e8826a8c93 0x11dc52580c1018e))) (q (q (w 0x10c419981cd08f2 0x29c2e181fd07f2 0x19420e6c3f9082a 0x21fc25985830152) (w 0x170c011866513a2 0xcfc37940a98cb6 0x1ecc41e86d684d7 0xf413580f1147a)) (q (w 0x3041fc864910ae 0x20f436a44b38ed2 0xb441cd46518f52 0xfe432880c70966) (w 0xccc053847908ee 0x40c5708ae506be 0x10c40e689b11496 0x2a72081c53907f2)))))) (q (q (q (q (q (w 0x1d5c08181cd81d2 0xb462aa85f88207 0x170c0fe83f90151 0x17c40c989108153) (w 0x1f42226c44d061e 0x40652581030202 0x16ac57b89171635 0x1ccc0548a4a8207)) (q (w 0x29c23b8479027e 0x19c435640a98202 0xd7c1a08a550a2e 0xecc3b0856e8967) (w 0x1cec3328af7075e 0x11e4399835f0966 0x404031871708ee 0x2cd43b044b3814e))) (q (q (w 0xecc39d856f0a96 0x10c41658343075e 0x1ccc1fc80230966 0x11dc39880630e2e) (w 0x404054813f014e 0x11341cd40a99496 0xb2e30f86431616 0x68428b8a6d0571)) (q (w 0xb2c1b0873d0b56 0x37c1a1866f060a 0x18dc085864906be 0x105c02380230c42) (w 0x1c5c398842d0e66 0x38c1fc8063027e 0x2a44ef87d10202 0xecc4ba410b814e)))) (q (q (q (w 0x1c6c1a48b0b075e 0x8c32486670216 0x11c09f80e3082e 0xfe405487d1085a) (w 0x29e0808733014e 0x29e05381cd079d 0x80a054c20d04f5 0x15c2071c909112a)) (q (w 0x92405341018aaa 0x9f41058166814f 0x14ac551410b84fe 0x1eb20e6c0a70a4e) (w 0x1a1426a80f1147a 0x172c323801b0326 0x149c0f581ed0c9a 0x1cfc393876f0a52))) (q (q (w 0x34c3b4401b8eaa 0x29605286850db2 0xd8c3d18af70f59 0x59421889cb06be) (w 0x6c31e800101ce 0x1d5439381e70c9a 0x17e418289c1014a 0x149c29583f90b06)) (q (w 0x2b9403187270a52 0x29c39f81cd0eaa 0x68426a87ac8037 0x2b5429485270306) (w 0x1efc2d380630e4e 0x1d54572826d0036 0x19ea031c0a70e7e 0x15bc1f3847d0ce6))))) (q (q (q (q (w 0xe641c983970a4a 0x2b34053801b0a4e 0x1c3200dc24900c6 0x18e0a486e91146) (w 0x22cc17a89091471 0x29613685a10516 0x29e07b80f10ef1 0x5ac41189090f95)) (q (w 0x29c4a982f50522 0x13b2052c769014a 0x185440140e7922e 0x1324111803a8327) (w 0x120c23486ee8077 0x18e03180a5091a 0x18a052c0f10031 0xbd448740638036))) (q (q (w 0x29c157831d1212 0x3340698779033e 0x18e00d870d00c6 0x209c031801b0db9) (w 0x73649086d480c7 0x1d0a0f3c51f03b1 0x1d0c2d0801b1062 0x4e2031c01b00c6)) (q (w 0x5bc46041eb95fa 0xafc15d874283db 0x3fa031c01b00c6 0x1174377420d809a) (w 0xd26171892a8597 0xd861f683f30ddd 0x23dc1e689cf13c5 0xd8e2e287d107f2)))) (q (q (w 0x25fa1c9c2e31256 0x1af21cbc2031112 0x210402c81d704aa 0x5ac14880ab01fe) (w 0x3fe213801b0362 0x145c0e0855f1161 0x5921ccc19d0b46 0x12ac53584bb004a)) (q (w 0x189431c83990f62 0x89449582e705de 0x1f340d880ff072e 0x10d43ac80df0726) (w 0x18c386848f0a6e 0xd8c00d82970f8a 0x18c3ac843501be 0x7fc01b052e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,15503909011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,85771705958532),(13,66527433515093),(14,468400752277233669),(16,16980033590),(19,936845489248256133),(23,936830645841281160),(26,1182075622925584638699248678375628351238979588),(29,623991905946860888497117528197),(46,122060220457095),(47,7305658333200229924999),(49,6752269496495165317172),(51,2435150371610964312068),(74,113260906021007),(82,824244503850303620),(83,1116993323036344440),(84,490925348289396781),(86,8781695141208258961583),(113,67102135280663800927461526),(114,1787965339640979460),(115,628947897455209185316324098214),(127,22655327293579776826368743536501261692092656820276),(128,572016533283668015),(129,9371986446864738533545),(133,88255274419400942389723140),(138,7748474781954932375699),(145,57128423459343319367327889),(159,5839167556),(160,1040433780048076967),(161,1040457422433869993),(162,9076843046387410321543),(163,1067480668794552456),(178,10773132750418941878276),(179,10773348923201055662084),(180,10773348927599370608644),(182,8560068465856640852101),(190,810742502202318980),(191,631425893781140035533712720034),(192,1026919682631049348),(201,140204444156073),(202,10847144907794660253702),(203,10847144912193109417990),(205,70124486727690471777304711),(213,819750800968704134),(214,1035923583082487942),(215,1035927981531652230),(217,2287666511357753499685),(222,4685968447862754295870),(224,1148555359436914863),(225,262463237744594295481530769412),(226,269902968825080357342314709038),(229,69827377856572),(230,1026906485471109158),(231,135254360342726),(233,77380661420849009516658710),(234,1652879341253935148),(241,8389484597),(242,55528894341140),(243,9187307307807158878372),(245,1076486769678467226),(246,9335097462319832473769),(247,38085074311363111413989420),(251,2251609940426824538008949281472556),(254,563017029469773901),(256,8389607501),(257,102266259734690),(260,2150158270771006118243477641109550),(262,963870385950048393),(263,468429893160902701),(273,16913375373),(276,69827176046639),(277,2854842514967718296089439957263664709839765508),(285,9076626847213997645974),(292,5839167541),(294,468429889603969032),(301,11879645328),(302,1071984270166769830),(309,59848580340443732211957862),(323,8560320698774741164228),(330,4501446951832817950759),(331,8523849829),(340,950360688592978068),(342,9335097462319832539309),(343,855785096552431766),(347,828761848849604741),(357,1117005970977038456),(359,77078245480481431733387414),(360,69827176153135),(364,981889732597473426),(366,1108009767241474203),(367,12950091770787864870978),(377,68723436593188),(378,851279847053607069),(380,1139514621251829917),(382,1139514621721690274),(384,3837386693623106936873),(394,846777347407683748),(396,1148522920622260386),(399,136351858475049),(407,80273342496835),(410,1927051763014848574811943567671300),(411,70126220825214540153864254),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(418,8523849781),(419,1747442840008957956),(420,103912238432357),(423,112713230590085),(430,1026937276964839556),(432,1117012568382251128),(434,1468220762757849094),(435,1468229558850871302),(444,1035945575865442438),(446,74357535088955371967389858),(448,1062975419496824969),(457,257274407268726765983894685934450335211542),(459,77075957791451526288654493),(460,1148544913472086185),(463,923326993851793540),(465,932334193106534532),(467,986377388634980484),(468,468430991934283783),(469,119860593524899),(470,8389492795),(481,563010433540988976),(482,1121518367436087446),(483,1468229559052197894),(488,2028404387190916764624879892971526),(510,752161617890566214),(513,14757800630218742456338),(520,981902380739747986),(525,454910297112158228),(538,1491011),(539,91813382119446),(542,122060220711062),(545,105011884302439),(548,52232909922324),(549,17047724158),(553,102265051635858),(559,64382900871881107077906564),(566,616568497283720817802066059390),(567,45633759518740),(575,135254628819142),(598,824258248953725061),(607,3837377684775725506565),(620,4058752127206894788649),(622,131407277514926),(624,17047396478),(625,47834460635158),(628,7181500457),(631,1121514516997644423),(633,136348636741672),(657,554003234286264358),(662,119989097627488584571437060),(663,108307734503444),(664,468430992672546863),(665,262474118076930293647676858374),(672,68726255427661),(673,13429788191944442740780),(676,138554371571884),(685,13503584176538181550126),(690,139654017630414),(691,131407076245678),(692,139654017433774),(693,572025879468318782),(694,4686036011750017957937),(727,97318457409577),(729,14160666644),(732,77380439978821254500040758),(733,136904768413865),(742,15053110685878018850874),(748,1144052860663316666),(750,37783470230429187420225597),(758,8389353532),(771,117110270566547),(773,5704810549),(774,564557484106178380711255556244),(776,1148557009912447198),(781,17181687953),(782,1148555359906676919),(783,1769950938648330244),(785,8389304373),(786,1751958533056086060),(787,1823994134176776196),(788,3318039),(789,1842008532686258180),(790,7748447747163028619411),(791,1819512527668027438),(793,25994340335139282386731012),(794,74357498236005667501957255),(797,3252517),(799,7181320242),(800,29140078370836),(802,3252519),(805,1769972931565568044),(807,1783483730447679532),(808,68915560944111235617488996),(809,1819512527466643500),(810,1842030525603495980),(811,14352044320389790793794),(812,55528894382125),(813,14942340130748496445506),(814,1026918033095172228),(815,9408947493957323702462),(816,8389115949),(817,1026919677798555669),(818,262473514794756239832709087236),(821,3252551),(822,3318087),(826,14610298737421724516418),(827,3318097),(828,3318111),(830,69825297104943),(832,7748456756011550802067),(834,80273342496875),(835,756685010740740136),(838,1026900988382969956),(839,954843394345042004),(841,1134987379439861884),(842,1143994578694602878),(844,13540387581146570522690),(845,963850593599782998),(846,1135026966690889852),(847,819735405523927094),(848,1035908187637710950),(849,810728206269186100),(850,80274013601924),(852,3984965149811403989012),(856,2150098844208105591415719610859524),(861,9408695262138332397718),(865,96767560523909),(871,68915560935102388437680265),(877,122060220833975),(881,140204444664037),(883,982955826990441485484213551110),(885,936844941103079560),(887,1117012568181407864),(888,8560329705973257527462),(890,544992186539229222),(892,544996034964398118),(894,828762948495548566),(896,544992186538844167),(898,631423777755100336306609701014),(900,68727664844853),(901,9408960992110882447510),(903,136903627784342),(905,9224493560170953719986),(910,32989040254996),(916,427889798859579447),(922,828761848245551251),(928,9999917138),(932,1121531562649125033),(933,8449437547607555735699),(939,9999933525),(944,1035926878865449012),(946,7859141737249454235781),(947,138554371571901),(950,1026919679208005684),(952,17614319690372888063741565640026431525),(953,1144039658134380649),(954,1026920778719633462),(956,1116972980930379896),(958,1135032458745421929),(959,9371513495230343659596),(960,98966516506685),(965,47831507435527),(972,98967322140813),(978,1107989974287311011),(983,57180980633648),(988,47832917008403),(990,17114833079),(992,1148557009710989502),(996,1035927977974374454),(997,9076653869361651949718),(998,6936804533563372576901),(999,69827377741886),(1000,51682885672982),(1001,56628540227631),(1002,69825297276990),(1003,62871780360216891752513671),(1004,8523332619641111781512),(1005,46733271195701),(1006,46733271162933),(1007,1148536116574019782),(1008,3837386676579804168214),(1009,131401304367238),(1010,1071984270166614182),(1011,69827176489022),(1012,1153061708313116883),(1013,1135006070466060309),(1014,69825297047574),(1015,918843738142515350),(1016,47832446869511),(1017,34088551882774),(1018,140202162667670),(1019,846776246285262988),(1020,14430101654),(1021,117112082432133),(1022,117112082702469),(1023,1121531562716209321),(1024,495453140528439366),(1025,140754199969961),(1026,1148553160883421371),(1027,140204444549304),(1028,544996034964226096),(1029,1148519072331514006),(1030,1148519072331612310),(1031,8523726907),(1032,9076843046387410722982),(1033,127008023134358),(1034,572013784303329321),(1035,69825901404230),(1036,1153061709319864508),(1037,76473302878739515617616004),(1038,14899929223),(1039,8389607487),(1040,140754199945385),(1041,1112492474403037332),(1042,30240126828564),(1043,136901547188393),(1044,262470492037476332793191841836),(1045,544994935452770340),(1046,846777897163399315),(1047,69822679760934),(1048,136905707946153),(1049,9408695262688423854230),(1050,1319612968828518444),(1051,127557107761288),(1052,105015844151461),(1053,8781695141206178586793),(1054,9334881264245931221140),(1055,47834460618772),(1056,9150242661430939549736),(1057,950360688727212182),(1058,382843355748802580),(1059,17114800312),(1060,17181958352),(1061,7932928714643804045462),(1062,968375085894385718),(1063,1108009767845380243),(1064,454896551270432809),(1065,1044961022799683748),(1066,9076816018191502762162),(1068,76170886956420413016080517),(1069,17614360195764021198591594200123359236),(1070,9298203974172413624516),(1071,74355727132377067843403924),(1072,32989040255012),(1073,1130533264211607716),(1074,563007134804443172),(1075,828762948898160788),(1076,1040457421158785193),(1077,4058752127206357917734),(1078,34088551882790),(1079,9371945888628964769934),(1080,486445941139349572),(1081,77380661402821424854696098),(1082,9224412492627606724791),(1083,3837377660034230853670),(1084,55528894308390),(1085,75262642858011976906588310),(1086,9334881264245931221125),(1087,8523849836),(1088,69822679785510),(1089,68725181440053),(1090,1026920778988101686),(1091,833265998501306502),(1092,1148555905367113890),(1093,8389607469),(1094,135254628819094),(1095,8389607525),(1096,15905824890),(1097,8560320698771720609914),(1099,14027227188),(1100,9999917124),(1101,846777897297813668),(1102,10773389486384832880644),(1103,46732935602212),(1104,8449437548707872874653),(1105,1121496924677243028),(1106,67623992074260),(1107,67625669853237),(1108,810740300292726824),(1109,68726725189652),(1110,4612172464368527114300),(1111,68725181546556),(1113,828761849185280148),(1114,46732801359908),(1115,98966516178965),(1116,846776246755033139),(1117,1121499673590669476),(1118,9224227824150620029085),(1119,1121500773102297238),(1122,77380661434351023514378446),(1123,9224480046622621188243),(1124,13221142610),(1125,563016480653590596),(1126,105007051751446),(1127,30240126844950),(1128,45633423851542),(1129,8043748802220791185540),(1130,8560320698775009263749),(1131,68727664902197),(1132,7674638263315883761806),(1133,8389099571),(1134,68723503702036),(1135,9224480046622218576019),(1136,9408875406123427233942),(1137,96766755176584),(1138,76169374120719644240347284),(1139,122055791108238),(1140,1108007568553975958),(1141,4058752127208035762198),(1142,69827377741879),(1143,130857387729111),(1144,792729751416569992),(1145,140754200355045),(1146,1044961022799618212),(1147,47834259308599),(1148,47834460635191),(1149,1044949475913932933),(1150,68726724984891),(1151,1031427681043259561),(1152,1148539964663128218),(1153,495452590638030889),(1154,69827176489054),(1155,1121523316177813670),(1156,105015642783906),(1157,1108003719927685318),(1158,118210789040275),(1160,495453140528439334),(1161,136905708314808),(1162,9076694401758298259591),(1163,139654017376430),(1164,262460819671553603842240454660),(1165,9187519004480523124904),(1166,16711999672),(1167,569516195697485668369336287366),(1168,69825901404198),(1169,454893802491289620),(1170,3837206520499544596516),(1171,69827377872990),(1172,17181630672),(1173,68727664844860),(1174,69827377815614),(1175,136904701681848),(1176,8523849788),(1177,846777897163235461),(1178,105014636109975),(1179,1035944471051493460),(1180,9076843046387410083975),(1181,9408884439714383601799),(1182,140202162569366),(1183,74355727132375417770549383),(1184,999903582626168977),(1185,74961075454361527884324984),(1186,1135011021691650204),(1187,8449437547608159715461),(1188,9076874545743393079471),(1189,8523251547150365401238),(1190,1044962121102721159),(1191,572016533284118576),(1192,9408965512753543889007),(1194,9187519006129790566568),(1195,97318457376933),(1196,1071978770998018193),(1197,69827377872958),(1198,14631444615),(1199,16711606441),(1200,68726255165481),(1201,131400163344446),(1202,119860794368133),(1203,846777897163571333),(1204,563009334029361188),(1205,2150190453584585897409895756611588),(1206,9445881522749001416894),(1207,131398888128560),(1208,131407545172016),(1209,752191854459879465),(1211,454892702778163205),(1212,64079746868077093224218708),(1213,1130538760830238870),(1214,119860593524892),(1216,1040457421158686884),(1217,7181500464),(1218,1148557009711120606),(1219,968371786755506323),(1220,118209647976595),(1221,631424986976139917556459077794),(1222,4161200147),(1223,81919321194564),(1224,136354743525417),(1225,262460819745340580137078677510),(1226,391851654649405462),(1227,3837138962656239214599),(1228,981897982156111924),(1229,3837386691973973729321),(1230,140202162667727),(1231,69825968529475),(1232,5839044627),(1233,3837377674879047172133),(1234,136904567087273),(1235,1144034165945630846),(1236,936845490053587077),(1237,6494033123002691944583),(1238,7181500496),(1239,140204712902839),(1240,12214829110),(1241,47832446959624),(1242,138553766772803),(1243,16912310332),(1244,69827377799228),(1245,1024107),(1246,8389099579),(1247,9408965508355497582782),(1248,855785096552456327),(1249,9150431836806961201300),(1250,1044949475913965713),(1251,127008492937429),(1252,1026940575633997924),(1254,8389492827),(1255,563007134804648013),(1256,1024059),(1257,563007134804615245),(1258,468430992672219143),(1259,486445941273698340),(1260,14905446627756328017964),(1261,105007051849766),(1262,486445941273698372),(1264,9408979012556504359090),(1265,38085074455495893286748226),(1266,108312969494662),(1267,846776247694688277),(1268,468429893161033796),(1269,468429889805295621),(1270,127008023158934),(1271,9076766462650871070886),(1272,118207567093831),(1273,1108007568553697430),(1274,58830852235332),(1275,69826370846779),(1276,2150170653798250262905154383044652),(1277,68725181653069),(1278,981897982156128310),(1279,981902380337037398),(1280,981897982156013608),(1281,136904567349432),(1282,1044962121573073032),(1283,138553096544380),(1284,1148536114828992690),(1285,1148536114828992693),(1286,103366442524835),(1287,1130504673687797908),(1288,609136625549340423124380074134),(1289,117110136283270),(1290,7859209291242790887558),(1291,77380661420849021262217422),(1292,127557107327109),(1293,135254360342735),(1294,8560316187477793636484),(1295,609136625549358428175966994566),(1296,127557309087877),(1297,8560316187478465282246),(1298,959382182505652371),(1299,70126147029239294881595517),(1300,122060220588167),(1301,8523395679379461947524),(1302,139654017458350),(1303,60480119504937),(1304,1468220762757849127),(1305,463901001544548359),(1306,17614360195764928077450771906454241284),(1307,1112492474403037348),(1309,140202431144134),(1310,8523224525002711048342),(1311,9408961004756541432034),(1312,139652608172158),(1313,17181688015),(1314,2097359),(1315,69827377815646),(1316,139104933036216),(1317,5839167508),(1318,8389435452),(1319,8389435445),(1320,1026913082138239016),(1321,69825901346878),(1323,1121526065091354820),(1324,1040445876421034153),(1325,6678478045741919027240),(1326,9187519006128649724039),(1327,609136019573626447386241253544),(1328,1044962121573073092),(1329,47832447107091),(1330,743162665241477221),(1331,1035925232349929606),(1332,8449437547608159789189),(1333,59380540940324),(1335,5839020087),(1336,5704802357),(1337,9224480049372071608498),(1338,7268863942938726662278),(1339,122058542628999),(1340,69823015346224),(1341,1148545463832297679),(1342,1071984270166999255),(1343,68723033915428),(1344,125908377288852),(1345,1040449725517054102),(1346,101717040758837),(1347,17613609726801645310645872814238875652),(1348,101167217795220),(1349,140754603065534),(1350,1044962121572974728),(1351,70125593703468927250366550),(1352,192422991355981),(1353,468429891080462377),(1354,51682885427238),(1355,17181909223),(1356,117112082899092),(1357,619027450555899340452879679642),(1359,17114800360),(1360,140754200477925),(1361,69827176546359),(1362,1148522920823586978),(1363,1044961021927227590),(1364,1108007568553951367),(1365,1761415),(1366,1044962121103302792),(1367,59380607877161),(1368,9372022477312031572104),(1369,752158315597078536),(1370,69822679760918),(1371,69822679785494),(1372,77380661420850670529659086),(1373,69827176489015),(1374,69827377815607),(1375,819754093932625941),(1376,69824827285557),(1377,1108007568822427798),(1380,70126220762173494038659208),(1381,4161241129),(1382,51682885673015),(1383,1148518522240155798),(1384,572025879065829424),(1385,7932955736241568268438),(1387,8523224525002509721750),(1388,59243416400319521383055493),(1389,1153061709118619831),(1391,122060220211335),(1392,1031424932129874068),(1393,936857587298738309),(1395,981901280825409620),(1396,139654017433777),(1397,8523251547150365376678),(1398,9408911461862038323398),(1400,887308094182588581),(1401,727940178971584252433408524294),(1402,140754199961769),(1403,1040457421293019305),(1405,68723033915437),(1406,16040902799),(1408,17614380564842425028692158333682303012),(1409,15503941847),(1410,959381083127947397),(1411,69826371084375),(1412,572017629976780822),(1413,30830486412040401280090116),(1414,139104932520117),(1415,2576128491667288936085707345477676),(1418,9187523484987318648886),(1419,252559716987521837668862312452),(1420,262463237744553761983627837444),(1422,572017631654699070),(1423,136905774579814),(1424,4058752127205888016406),(1425,122060220588179),(1426,116558701961237),(1427,572024230133956687),(1428,8560329705974398263431),(1430,7859137233649826865285),(1431,47832917008437),(1434,1071983720276615337),(1436,262474119257666047147430658054),(1437,463904850171043881),(1439,46732801130504),(1443,2535571103424878000936832075251758),(1445,3837386668332997222408),(1446,4685972946511357853718),(1449,1071984270166507591),(1451,9076653869361651949734),(1452,47833453879334),(1454,71335183677961894102401192),(1456,423386199232012307),(1457,819750800968704151),(1459,815249400095998013),(1461,9371945897975350673543),(1466,47833453936695),(1473,74357129229043508522041494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a1b1c72913c5 0x1af41cdc3f504aa 0x6c0b58291019a 0x434047877882d7) (w 0xe5c19181370276 0x123c1c987cd02d6 0x6c07487c50e1a 0x18c3ac843501fe)) (q (w 0x6c36e801b052e 0x3fe23586dc811f 0xe4e00d816b8f86 0x8340eb408f811e) (w 0x2bf411f82390276 0x162c2c881c10c1e 0xc8c0b9874b051a 0x47453b8778841b))) (q (q (w 0x123c10680cd01a6 0x47638682f50646 0x47417189310f89 0xa4208ec6dd084e) (w 0x5cc1fc811d0e82 0x22ba08ec01b0f4e 0x18c08e420d8682 0x1a44d5408f811e)) (q (w 0x23e047839280d3 0x152208ec2f5072d 0xe4e26284c3077a 0xe741e9835d0719) (w 0x8e412e43b3943a 0x10b60248b0a879f 0x1ed2226c59d0e91 0x12ce3d987a1052e)))) (q (q (q (w 0x1d6c3ae888510fd 0x23c0c988030c2e 0x14dc53544bb80c6 0x11e423b8b008a73) (w 0x3a418689f70fa2 0x1b7c17a82250b97 0xa2c0a8854d0a72 0x12ac05e8a89051a)) (q (w 0x63c1278b0e8be3 0xfe44908ad10836 0x1b7c09186be8837 0x28dc146841b0e22) (w 0x27dc07487d10b16 0xa7a091c54d061a 0x48c0a885cb031e 0x153425580e9061a))) (q (q (w 0x185c418858b0be2 0x54453541239006 0x66e036819a8837 0xbd406680d30d2a) (w 0x1c542c58a37051a 0x1f1c29b86e10836 0x20c40c9851f0246 0x1ea2091c8030c2e)) (q (w 0x12ec09187ab157a 0x247440186170966 0x23c03184350326 0x1a612a80688247) (w 0x1d9a20dc10d0271 0x131425dc4c3069a 0x147c4188587146e 0x63c26a45cb82e6))))) (q (q (q (q (w 0x14f45a3418f8aa2 0x48c2e5808e8a7b 0x17c630b88028247 0x5a047c08f0246) (w 0x1ab2091c45d08d2 0xd041c6862180ea 0x1d0c28f8897027e 0x23e04786378036)) (q (w 0x1b7414b846b0f85 0x6c04782c10f4e 0x14dc4e683628c7b 0x10d41fc84150686) (w 0x23c16080630eb2 0xf2c2b843638036 0xd8c3e846478aea 0x23c160875901d2))) (q (q (w 0x18f40b580630036 0x23c160801b0f4e 0x91c27981da86c7 0x97c5b381b1065a) (w 0x18f614f829b0306 0x192620a8341144d 0x18f628e81730c79 0x1af41fa8085005d)) (q (w 0x33406988410ef2 0x1b7407481b10c7a 0x9c41cd402f8582 0x1bac17a8397051e) (w 0x6c435e84f307ea 0x105c3e280bd0e1a 0xbc186801b07f2 0xb043ac86dd02e6)))) (q (q (q (w 0x158c307402f8036 0x18c0178362872f 0x16da017c637011e 0x18e2cd86150a3e) (w 0x23e2ae85a31309 0xba165c4690595 0xbc17688a70e12 0xbb445288d686c7)) (q (w 0x18de01780c90737 0x6c3e183630f4d 0x40612581008c7b 0x18f2326c2ed1371) (w 0x152c12e4667904e 0x19c6560875a8cdf 0xd8c3e3802f0cce 0x19c2333c63d0c2a))) (q (q (w 0xd8c3e38667057e 0xd8e31e8615005e 0x1d44130866304f9 0xbc1768279104e) (w 0xafc56087508cc7 0xd8c3d487ab0cc6 0xd8e31e8615005e 0x14740ba83550991)) (q (w 0x18dc29a80a70c7b 0xd341c346378036 0x210402b80910026 0xe6407140578ef2) (w 0x1fbc1ee854706f2 0x1cc1aa863d070e 0x1c340d88057000e 0x434088813b0a3a)))))) (q (q (q (q (q (w 0x15e2478321026e 0x15c1f483ef0ddd 0xc8424781370222 0x109c36e86190c6e) (w 0x15e00d87c306c6 0x1f0c02b88830eb1 0x211202bc02f0036 0xbb438e4091804a)) (q (w 0xe1e311802e86c7 0xe1c3e3895f0ce1 0x15e01780570c2a 0x10b21ccc5870989) (w 0x10c43e8829d079a 0x18043f2442d87f2 0x18060d08ad7055e 0x180231bc9150675))) (q (q (w 0x8cc0d746018a2a 0x198e0c1829c8c7b 0x199e07880f70d25 0x16f2338c5111591) (w 0x12dc20c46738a36 0x19ee29a88d6896f 0x40c375c31d0571 0xe1c3e146f38342)) (q (w 0x186c35f47098036 0x1d6c07487d108ea 0x1c2402b838715ea 0x6460c88b1880af) (w 0x24ea1c3c35f0cdd 0x19bc3d8461b8a3a 0x59e41a81668cdf 0x1bba379c5ab0de5)))) (q (q (q (w 0x2762384c45b08ce 0x151440c471b860e 0x1b7423580568a8b 0x15e02b86170036) (w 0x21ba394c30d1675 0x15862b083df07c2 0x12f23a0c5190ea1 0x1514439474982b2)) (q (w 0x15164b6832305fa 0x131210dc21b013d 0x13123a5c4c11036 0x13c23b4c35502f6) (w 0x142c528476f80b2 0x206628586c68fcb 0x1b9240dc50b0e5d 0x157c27648418a16))) (q (q (w 0x2256285871690af 0x2602453c50b0e49 0x972458c35502ea 0x13fc3d048c186d6) (w 0x80c0a088569187 0x13f44eb48578b46 0xe1e0c18386921f 0x242218dc31b1549)) (q (w 0xfac04d491580fa 0x254e23586c69277 0x1b22317c6270c5d 0x25fe124897588d6) (w 0x2b2375c1a50dd5 0x153c0fb49ab8abe 0x272e0a9827a83ef 0x1042375c5ab0dd5))))) (q (q (q (q (w 0xb8405cc0b908ae 0x2cb2170c27310ea 0xaec51e445784da 0xc0627e830093af) (w 0x13a2480c49d1201 0x13fc4a749d98a16 0x278e2818b4a93bf 0x28424c5c5a71315)) (q (w 0x16b45c14a118b52 0x28e61998b0a944f 0x172a300c2bf0c01 0x2a2442f45cb8be2) (w 0xcc6198866490bf 0x1582332c3331671 0x149429e45618aba 0x71629281c48a7b))) (q (q (w 0x21da0fbc52703ed 0x29bc2164a3d89fa 0x8ae199822a885b 0x172a199c3330669) (w 0x185c54b43358582 0x2946586897e8b97 0xa7a2a2c48f0a89 0x17c252ac6d70316)) (q (w 0x164415c4a6d8582 0x153451c4a6f8b0a 0x17441704a778aa6 0xab417e89090406) (w 0x143c13684af0dd6 0x24244a080e29513 0x69e0d383ce9283 0xf3e1f783e90019)))) (q (q (q (w 0x2a7624e855d12b1 0x156a552c5010369 0x44409b41d583aa 0x2b1e0ab827e958b) (w 0xe5a564c48b1485 0x24ea1cbc49d0646 0x157451f493b8116 0x1b2a51fc4af0a1a)) (q (w 0x2952528c46b14a2 0xc3436385cb01d2 0x29462358a510dc2 0x3a436b818b03a5) (w 0x172c2cd85cf0c2e 0x1b1c0bf86cb08d6 0x15120bfc46b0d8a 0x185c0bf846b0d8a))) (q (q (w 0x3fc4bf8a510b36 0x74e29187e682ff 0x28e2291c36b1539 0x3a447b829f0092) (w 0x15163dc83f9018e 0x3fc0bf8a6d12fd 0x3dc19d84f082ff 0x16ac54482a701e2)) (q (w 0x13fc45384af0ed2 0x109c16482c70fca 0x210427b85b10826 0x2292420c17f0036) (w 0x142c39348a5864e 0x2956285871894a3 0x5fc00d846b1031 0xaec282865094db))))))) (q (q (q (q (q (q (w 0x230e28288c28ca3 0x1db405e85db0ca1 0x168c3e046518192 0x1514182830d0ee6) (w 0x2b3447b8475079a 0xfe452586510eea 0x6c46184cb14da 0x9cc42b465182fe)) (q (w 0xc6457582738b2a 0x141437f47738342 0x2a76282801a9513 0x1cf2081c2410205) (w 0x14bc4344ad589fe 0x2b5e536865112fe 0x9c419c81410289 0xa3c458858b04de))) (q (q (w 0x5cc37686cb05fe 0x13dc25781ed10d2 0x1b820a0c0bd15c2 0xbfc2f585e70456) (w 0x97c2a2828f061a 0x31c47b842d079a 0xfe456680c101d2 0x13dc25784c30996)) (q (w 0x25fc05e814102e6 0x6c56b8a6d0ca2 0x22e4216414182fe 0x30407480c705fe) (w 0x1f240b984ff0dae 0x25fc52580bd15c2 0x50400d8a6d0ca2 0x118c3c6414182fe)))) (q (q (q (w 0x5fe30b85b6828b 0x1d320cbc041032d 0x5040a2422b88c6 0x3dc035805e828b) (w 0xad217fc1a906e6 0x1b422a2c14d0296 0x5042f3c46308d6 0x4ac4b2809a8bd7)) (q (w 0x22c09d412b8222 0x214a45cc48d0ca3 0x80a429c4af0a1e 0x5d446a4965846a) (w 0x40c59a497f895e 0x4ae03c812a8207 0x9f2536c32704f9 0x2d4c5ba4ad784c6))) (q (q (w 0x10dc0748b090a96 0xfd41c64add81d2 0x192a577c35115cb 0x2c5c32184010c7e) (w 0x1fc410582cd032a 0x26cc38e822d003e 0x9844128b2f053a 0x18fe0748293086a)) (q (w 0xeac00980170671 0xd257cc35b06ae 0x10d4130815902a6 0xb404d40358526) (w 0xffc217402d8066 0x10045b0403388ee 0xc4c0c2886c87ff 0x100612886aa8627))))) (q (q (q (q (w 0x4a57fc0850135 0xa721dac3b507ae 0x272580c2610316 0x198c278409d80c2) (w 0x2c2e0c58b588cc7 0x129a047c48b011d 0x22c09c448b8916 0x283650686e8961b)) (q (w 0x5a2588c18b1641 0x25442b84169803e 0x23360c188cc92a3 0x198a075c0eb0a59) (w 0x2ab2296c35f0856 0x10a4269466387d6 0x13fc36b44298afa 0x2c4e006833c955b))) (q (q (w 0xae2298c57f0a61 0x17cc14a4b1981ee 0x3ac51942959612 0xc1c38d864f0c4e) (w 0x23ac2fa843281d7 0x2b722f9c0e916ea 0x6a458c45f5861a 0xaec2d58b5691d7)) (q (w 0xc3438c4a338342 0xb9413d47198e5e 0x2c5c32181630c96 0xa6c0768659032a) (w 0x3b6130886d0f72 0x1e8a0b1c4870875 0x65652885050286 0x13c213dc7490f45)))) (q (q (q (w 0x16e23a4c36f0a2e 0x16e628a82bf0c02 0x117a300c2bd108d 0x11040068013002e) (w 0x1c2c2028a990922 0x2f40648789078a 0x1e2420287fa88bf 0x3d407e86850192)) (q (w 0x180439f845f017a 0x1efc3aa87970b5a 0x149428386a888bf 0x1aa62868a9e8923) (w 0x16e439384910f46 0x1d5407d87bf0eaa 0x16e615e891c8923 0x1d5422f84910e7e))) (q (q (w 0x50c393445f8f2e 0x1edc3d1819509d2 0x1d543cb87ad08be 0xf941b78a58832b) (w 0x27d41a087ad135a 0x6543cb84e90e4e 0x117c28287b68923 0x65624881950f5a)) (q (w 0x282222fc0fb0fe9 0x12463aa845f0b2e 0x1efa274c0fb0ea9 0x1a12248c7970922) (w 0x1c2e009800d002e 0x160a4d6c8d70e7d 0x3434244038806 0x2c8c56184670026)))))) (q (q (q (q (q (w 0x26141ed84870b5a 0x160e49e84870b5a 0x1edc393850309a5 0x14a429382bd0576) (w 0xd7c2c187bb135a 0x1d542958525127a 0x1c9e202843a8b07 0x1e5c24884e90b05)) (q (w 0x1fe20cac1950f7e 0x12463aa879701f6 0x60c26d836f0f59 0x10fc1af85970572) (w 0x256c18280fb087a 0x1eec2d685290a4e 0x6563aa8797032a 0x65422d84670e15))) (q (q (w 0x6563cb84890922 0x15c2237c46f082d 0x13aa248c2510a02 0x61454344db8a26) (w 0x14dc283857089d3 0x13a4072829c8b07 0x1c2e13080bf018a 0xc92462c6131189)) (q (w 0x50434743258482 0x288419e49ad88c6 0xda450d8a291646 0x27d624285ad07d2) (w 0x2b9a521c4851485 0x13d2528c9ff0282 0x29662d4843b0b26 0x58a4c2c5a51309)))) (q (q (q (w 0x16144bd41638b4a 0x3f407a83388b0b 0x5860b084bc92f7 0x2a1e17782e7161d) (w 0x1f062d284870f81 0x1674257850d09d5 0x272e17889ca9533 0x2b0e2c585970875)) (q (w 0x2c6619d833d0875 0x2c6e3a781410e99 0x150e32a86970a85 0xcb234bc50d0989) (w 0x168456d4b2b85da 0x19ec2644adb8c2a 0xa0413e81510af6 0x53c2784b2d85da))) (q (q (w 0x11741d54b318296 0x1e0449843ab88d2 0xb7e16f847a8f03 0x2c224c2c4871309) (w 0x13fc00d4b09861a 0x2cd625c85e49667 0x16941ee83e10e09 0xbb450647058276)) (q (w 0x52447a4b3785c6 0x23d62618549029e 0x5418689ef0d3d 0x52c008800b029a) (w 0x7cc47a4b39860a 0x134a47ac14f0292 0x23d2518c4d51462 0x1d43524b3b8a32))))) (q (q (q (q (w 0x2d0623280da967b 0x241c2768a9f122d 0x24aa5a1c59d0a1a 0x170c59885b5166e) (w 0x185c38a89170e22 0x2a5c2ce81f90c2a 0x53c0fc8b430d1a 0x4400580150296)) (q (w 0x7e428984ec83f3 0x7e60a7814b0b3a 0x2c00a84650031 0x170455c4b378022) (w 0x18541f4849f0bbe 0xc0c06e828e893f 0x2c0a6801503e6 0xeaa06ec1ff0292))) (q (q (w 0x1c5430a849f0916 0x1a1c34f818b1242 0x7e435082c1057a 0x14dc008800b002a) (w 0xeae27c894e83ff 0x91c12881e70dc9 0x7fc423871515a2 0x52c0a48b3701ba)) (q (w 0x2c00a81f90d42 0x1c5206ec7110022 0x2584372864d00c6 0x5438880dd0d46) (w 0x1bfa06ec0110016 0x6206ec0dd1676 0x4406e81e788d6 0x2a2206ec0150016)))) (q (q (q (w 0x620fcc4f711ea 0x7fe00880150016 0x52c0a680fb159d 0x152410684c6893f) (w 0x7cc52686ff08d2 0x1bdc0ff814f0292 0x147416341f38bb6 0x1954348847a841b)) (q (w 0x1f3c16884490f5e 0xc9c24f87150b86 0xbbc17384270e0e 0x83418a868704a2) (w 0x23d4506828f017a 0x1bdc13c8149029a 0x5400580dd0bb6 0x8360f982e30022))) (q (q (w 0x5344f385371155 0x5434682e30292 0x7cc10680110016 0x11ac38841498dee) (w 0x1d220a4c1ff0292 0x1c0c37281f38b52 0x53c0a584ff0a16 0x5400580dd0ef2)) (q (w 0x11940a4414f8022 0x29e20a4c1ff029e 0x53e2e1830d0ada 0x7e400d84650d1d) (w 0x7fc0a486fb135a 0x5400580dd0ef2 0x2cdc34741498022 0x1c4417688da83f3)))))))) (q (q (q (q (q (q (q (w 0x2c0a486a3135a 0x7e20ffc011002a 0xbb40ff827d0192 0x52435189ad0e22) (w 0x7e600880150016 0x1a7a0ffc0c90c7d 0x2c00a871d093e 0x11ac362420d8022)) (q (w 0x83417683158e22 0x52435186f70192 0x5400581f90d36 0x422106cb370022) (w 0x24b4350449f8082 0xae459c82c90206 0x1a7c07d85ad109a 0xbb4495814f0dfe))) (q (q (w 0x1a6c0a5814d0b86 0x1a8c106871503f2 0x5400580dd0292 0x250206ec3150022) (w 0x167c21d414981f6 0x53e235897c829b 0x1694350892d0d29 0xcf419d843b0b52)) (q (w 0x12240f3869301ba 0x1a7c186869483cf 0x11120fcc5ad0b4a 0xc3434f80fb0912) (w 0x37419e833b0d2a 0xcec0b181e703f2 0x27820f3c0dd067a 0x14f42ef41f984da)))) (q (q (q (w 0x13ac11f8568841b 0x21744e4431589e2 0x287a263c4f70a0a 0x1f4094456d8a26) (w 0x193628c885c8c7f 0x1a3c23280db1501 0x19343bc850b0036 0x27fc19e8339067e)) (q (w 0xe9c1cf83a303ce 0x2584346470381ba 0x1c0e13c85db0e06 0x1c0c349846314a1) (w 0xe9c1cf83a303ce 0x2d04212470381ba 0x37413c833d0672 0x9ac0ff869e8e0f))) (q (q (w 0x27fc19d801b09fe 0xe7c1d183a703ce 0x1a3c381868701ba 0x2cf41c441ff8e0e) (w 0x1a1c0ff86ef0a3e 0xe9c19d83390e06 0x7fe06e839f0746 0xce441084a50705)) (q (w 0x1a8c06e851f0676 0x284c212426b83fe 0x131c017868f0e07 0xcfc1358779135a) (w 0x27fc19e83390d0a 0xe7c1d183a703ce 0x9ae0ff86a301ba 0x1a3c19e83390e05))))) (q (q (q (q (w 0x27fc0ff86a30036 0xe9c1cf83a303ce 0x144c27844c781ba 0xcfc0c1818b0d42) (w 0x5540ad80ea8e0f 0x298c14c830b097a 0x79c4ff832f0d0a 0x15b435086870e0e)) (q (w 0xe9c13582930b36 0x37419d839f0746 0x14dc2bd8577067e 0xce42ed864d0d1a) (w 0xe8c1d384c70dde 0x223c19f80dd073e 0x131c377864d0d1a 0xe8c19f83390bb6))) (q (q (w 0x3ae06e83a7073e 0x1a5214cc59d0ad9 0x193434680eb052e 0xe9c2ed84c70dde) (w 0x37419c839f0746 0x170444740eb867e 0x1a7c2d0826d0b32 0x1bbc326868d01d6)) (q (w 0xcf419c833f098e 0x3741cf83a3074e 0x3ae2ed81ff0d46 0x3ac349870314a1) (w 0xe9c0f3833d0672 0x1a8c06e839f0746 0x7e418a40eb83fe 0x1a84326859d143e)))) (q (q (q (w 0x141c28086ef1392 0x1a1c07584f70a16 0xcfc0ff86a304d6 0xe8c19d8339074e) (w 0x3ae06e833d073e 0xe0c0fcc28710b9 0x1ebc2a9892683ff 0xa1e05f861e84d7)) (q (w 0x5c197c00d01d5 0x2bfa1cfc3ef12ba 0xdac51143a780d6 0x13843c844c78a26) (w 0x1a161288aa48adb 0x1a5234fc2511655 0x2be2350c0f301f2 0x28ac220844f07b2))) (q (q (w 0x10f21ecc5a9080a 0x287a227c3db07be 0xdd448546ef8ede 0x12bc37847038b52) (w 0x1d262048a248e0f 0x1a5a3b7c26114fd 0x15dc2ee4697895e 0x2c7c2368a988bbb)) (q (w 0x1464553446d895e 0x234c1b4800c9043 0xe741eb84c6909b 0x193226dc4db062a) (w 0x22ae2c3846106a2 0x2c62469c9750e89 0x236e51580f901e6 0x1a8a47ac30d0e61)))))) (q (q (q (q (q (w 0x2662485c0fd01ea 0x167c20284611436 0x136c2c981ce9283 0xdbc289859f0962) (w 0x2ac20e7cb031282 0x241c477819d038e 0x144c0e7873b1406 0x27d418a41cf86de)) (q (w 0x144c2cf8955095e 0x288435149ad86de 0x3f407a84a313cf 0x2474409843b0586) (w 0x26b426d85930b6e 0x2c0c1b78941039e 0x73e2cf86e90a26 0x3ec21e84690fdd))) (q (q (w 0x24b4182830d0e62 0x2506364873d11a6 0x26b629b84f913b9 0x13a2506caa10e75) (w 0x137421d4a2584ce 0x44409c44dd8b6e 0x2a26088899894a3 0x1662552c10f0251)) (q (w 0x2ac057843f08aa 0xf6405a8598815f 0x1014057842508a2 0x1a8a057c4af0b52) (w 0x16b422240b581e6 0x2c0c4cc43d981f6 0x7ac3074aa787d2 0xf4c3f487de83d7)))) (q (q (q (w 0x167c39343d387ae 0x1f7e29b8aae8e4f 0x2a041a885930c99 0x1fa625588ca8c9b) (w 0x130a0dec54d0379 0x8c1984ab992e6 0x22c645880ea8663 0x12bc287823f09e1)) (q (w 0x15942b485a906de 0x2c7e1fa88488acb 0x129a462c4871189 0xddc5414b37912e) (w 0x83e10789189507 0x2a2205ac0f90169 0x246609d81370116 0x285a544c085013d))) (q (q (w 0x9042b44a178ba6 0xd4c4bd89ec9673 0x13c41bf86969677 0x12bc28c81c703a2) (w 0x3141434b3d8b3a 0xb4c1098964850f 0x222c2bd89ca92cb 0xfc61f883a69683)) (q (w 0x165c1af83fd13dd 0xff607d843f087a 0x2d163bd84630ebd 0x2d1e2d583730c69) (w 0x13b242ac40f10a9 0xa2c15183191672 0x2d2613685ab05c2 0x9b414582a70c59))))) (q (q (q (q (w 0x2b412082b88c5b 0x2d22056c5ab034a 0x1bc415c83db05a6 0x5413684af0b56) (w 0x1034204858f03ea 0xa2a5a4c0b70162 0xb4e13682d30546 0x252c17b82830725)) (q (w 0x163c0fa84af05c2 0xa0e05b840d0812 0xa0c1698b4909d9 0xa0e25785ab0162) (w 0x166444480e70de1 0x16ac257826d0506 0x39e0fa81fb002a 0x2ac4a582850725))) (q (q (w 0xb5416d80e70c5a 0xa0c2cc82dd0ba2 0x9b425785ab03ea 0xe9453d85d881cf) (w 0xa0c22880168507 0x88414780b10b32 0xab426284c3077a 0x16ac0d2820302f2)) (q (w 0x39c00a826d095e 0x16643018b388507 0x9b405580b10572 0xa0c27686f107b6) (w 0xa3a055c5ab095e 0x2c60bc84c30442 0x2c410180f10159 0x12bc00a80e70156)))) (q (q (q (w 0x6a41d140ab84da 0x1da431b84f1062a 0x2ac13684af0b56 0x8862578b4681cf) (w 0x88434788410d35 0x39c3b482bb0156 0x1da419d40e7895e 0x13ac0a581a90507)) (q (w 0x2ac25785ab09da 0x2e417e8a9a850b 0x27842e7855f0632 0x9b425782ad01ce) (w 0x2d1c4f240e7850a 0xe842a4885d0986 0x16ac44485990822 0x39c055826d095e))) (q (q (w 0xdc5a3833881cf 0x12bc0bc80b1098a 0xc52142c0ab04da 0x16ac110833b0746) (w 0xa1407380ab095e 0xa0a073c4af0ed2 0x69405686f100b6 0x2ac13684af01ce)) (q (w 0x235419c40e781ba 0xcec0bd8221898a 0x12bc27684eb0352 0x16ac07380dd0156) (w 0x8840bd80ea8507 0x2c421084c48443 0x180c18c859902f2 0x16c05682b9122e))))))) (q (q (q (q (q (q (w 0x12bc11081a90de2 0x39c06e80ab04da 0x18d2056c2830b56 0x1522073c5ab06ee) (w 0xd6414784c305ee 0x12bc19c803713ca 0x13140bd81e6806f 0x6941428203006e)) (q (w 0x9b42d584f11662 0x12bc05680e70156 0xde28780ad06de 0x2ae08884830269) (w 0x2b62ec83a50ad1 0x3aa0f3c5ab11d5 0x1c82141c0cd01a6 0x1302142c71f0282))) (q (q (w 0x6c39c42b995f2 0x1e6a169c7370e86 0x2a1a16ac78d0282 0x1f7c495855513a6) (w 0x175442b42db8b86 0x143423642dd8b1a 0xa2c13880ea85c3 0xa7a17bc29102f6)) (q (w 0x8f40d5433981d2 0x9741f185ab00aa 0x43c09c435989d6 0xdde27f88a6821f) (w 0xb821c9c51112fd 0x122436d42e18996 0x108613c802e8823 0x27ba1e9c49707a5)))) (q (q (q (w 0x127438244518b5a 0x150e292854288db 0x2a9a2c6c5a911b5 0x12bc5a145d187de) (w 0x131e1ce84c68bab 0x1cb226dc59d09b5 0x13fc3d945d98a16 0x3242978b2c8c07)) (q (w 0xa2a297c01b09ee 0x14b417a825f0eae 0x206c57685a30abe 0x2b3447b85f506be) (w 0x225401b82c714aa 0x13dc1fc88190a5e 0x5042ec85b101ba 0x6c3f28377095e))) (q (q (w 0x2c412f842c8a5b 0x3a405e80c70182 0xd343ad8a4b0a92 0x5cc43480370986) (w 0x180c25784ff09ee 0x14be00d81410efa 0x292a2eccacf0de5 0x14be0a0852f0fd6)) (q (w 0x1dd2301c52d0c46 0x230c06f80e913ae 0xfd446487d88c5b 0xd7c28286b700ea) (w 0x230c3b6862d09c6 0x180c29683f90036 0x15ec40f829e8c5b 0x30451c842d0092))))) (q (q (q (q (w 0x21a43988a4b018e 0x1f441e6813f0682 0x138c1af8af70996 0x18b4301852d0a5e) (w 0xfe405e86488183 0x105c0b9801b09ee 0xfe400d80c115aa 0x18b4301852d0a5e)) (q (w 0xbd40cd82828183 0x5cc47f82bb15c2 0x13dc5568ad50f92 0x232443440c781ba) (w 0x180c07480c707f2 0x4fe316801b0a5a 0x22c20cdc1a10bb1 0x2d1c0cd842d84ea))) (q (q (w 0x31c257813f0e62 0x13dc06080df01d2 0x18b4301852d0036 0x105c4dd83308183) (w 0x139446340c7882a 0x31a09fc3730676 0x43419740c783fa 0x7c44a2419b8222)) (q (w 0x28642da89288663 0xb0441844e587de 0x5043c2452d8b3e 0x13122dac7930a5f) (w 0x20422ecc50f06aa 0x180e2d484af0a1e 0x11321f8c07f07e1 0x133447b444d8582)))) (q (q (q (w 0x23dc0fe8664899b 0x11e423b818b0312 0xfe418688ed053e 0x118c3c341fd81d2) (w 0x1d4a31ac1410c5b 0x150c2b746498b5a 0x1b6e22482de8ccb 0x43409489650271)) (q (w 0x147c16146f191ce 0x1eca379ca9f108e 0x147c289872d0e52 0xfa43938a228e0b) (w 0x1a72393c39d06d2 0x1c9c36f846908ba 0x1b7a393c7050912 0x1d435f475788ba))) (q (q (w 0xe8a3bec34d071a 0x28841c5840d00da 0x1df434e884d1436 0xb0c3888757140e) (w 0x16f4393829304f2 0x1f1a382c59f0e0a 0x9e414987050de6 0xf4e1e984a68de7)) (q (w 0x121c2cf871106f9 0x1a721beca9f11a6 0x121c30a845d07a6 0xf1444684728e0b) (w 0x21340a643c58b3e 0xa94304858f0ba6 0x121c30a859f108e 0x11cc379837c8e4f)))))) (q (q (q (q (q (w 0x1c141e287270eb6 0x13721bec711090e 0x174c30286090482 0x18542cf837d0816) (w 0xedc253437d890e 0xdf630a848706fa 0x1cb415f86f30eb5 0x3a4413875a878b)) (q (w 0x1d12239c79d0e5a 0x13e43d48335156e 0x1ecc3e380570eb6 0x24740c988030b76) (w 0x1e3c39687bb0a3e 0x76202bc4730f3a 0x119436f4193848e 0x110202bc05708e7))) (q (q (w 0x10443ad444192f6 0x15c2cf883089bb 0xf143a240578e5a 0xf1639680570582) (w 0x1e741608ac10e89 0x15c15f875b078a 0x18c3e340578e5a 0x13a202bc72d00ae)) (q (w 0x94428389eb049a 0x164c244814c849b 0x6c40a6c91b06de 0x20ba1e2c29300ae) (w 0x15342fc86058af6 0x4e2304c30d0316 0x904349813b0166 0x175427683730112)))) (q (q (q (w 0x12bc289859d09e2 0x90637785608167 0x1da405981830671 0x288a059c513095e) (w 0x23da379c3830776 0xfd405986f306be 0x3a43e886bf08ea 0xf14161879d07f2)) (q (w 0x18243d9891d0a26 0x1e3c14981b1061a 0x1afa059c05708e6 0x2cc3e38615163e) (w 0xb6045802c8167 0x2c7a1e2c2bd10bd 0x292c3ce47058c2a 0x1d5e239878e8e4f))) (q (q (w 0x14044a747278e4e 0x3ec48f870e8efb 0x1c4415e891d09de 0x2cc3ad80570362) (w 0x132429a84908e1f 0x146402b869d069a 0x1a4c1a688fa8923 0x2c8c503869d0922)) (q (w 0xdc407d8489111a 0xdf43e3854d0b42 0x1d6c388851913ea 0xd341c143718166) (w 0xdc423f8a070d3a 0x1684388851913ea 0x1afa1b8c0b30eb6 0x289c34e869309ca))))) (q (q (q (q (w 0x122444687f91646 0x28f40c18aab01f6 0x1d6c2d083710f52 0x94438787450166) (w 0xe0a1b8c72700ae 0x281c2c98a210882 0xdbc58189f5062a 0x1d6c2d087110a26)) (q (w 0x1eca1bec37d0166 0xdc6393837d06e2 0x228c36780390709 0x288428c82bd04da) (w 0xdf63f587568073 0x6c401c844186e2 0x2f4059875b00ae 0xfd435f403986e2))) (q (q (w 0x2cc3ad86670072 0xe41e284408073 0x2f4059875b0b42 0x16e41be403986e2) (w 0xdc61b880b30eb6 0x244c2a688010f51 0x110430082bd0f8e 0x1ecc280803906be)) (q (w 0x2cc3ad85a106e2 0x62c3f0403980ae 0x11a442640578a06 0xe406087c28167) (w 0x174c08881ea86e3 0x1d942cb87fc83d7 0xf16136884a86fb 0x2772220c36d0715)))) (q (q (q (w 0x25cc276449189f6 0x139628784af10a6 0x1b22333c48f166d 0x195c1a3469388ca) (w 0x17940ad85c50bba 0x14dc2838969111e 0x8c43b884bc82b7 0x24ac19685770b8a)) (q (w 0x9442c183cb11fa 0x141c29b8aaf13a6 0x160c1e5815a868f 0x14dc55789d304a2) (w 0x1ccc39f850711a6 0x1845598a5882b7 0xd042c183850a96 0x94429b850710e2))) (q (q (w 0xb4c24385d106de 0x141c46985b10826 0x1d1a030c73d02b6 0x1864698061052e) (w 0x29820adc6930e6d 0x2b6c16143cb8a26 0x1d1c2e086150b7e 0x14dc0d8887f0bbe)) (q (w 0x1843a1851311a6 0x273441440618e7a 0x199c3a343af875e 0x234c5688060897b) (w 0x185425e85dd84a2 0x6c416485dd0e8e 0xbbc1d78aae897b 0x141c248834705ce))))))))) (q (q (q (q (q (q (q (q (w 0xd1e2a8854f0a6e 0x1cfc1a388470e85 0x1d1c03084bd0e66 0x234c2c188d30bba) (w 0x1d842fc406184a2 0xc34030873b125e 0x6c416187310b86 0x18439d434791a6)) (q (w 0xd1c3a3859b1226 0x1cda1a3c1b10586 0xe2c1af88f908ca 0x1cc428f807507ea) (w 0x1b2435683470e2e 0x1c5c0308a0c875f 0xebc2d0861515ea 0x1f3c1008a868923))) (q (q (w 0x12f62e1832d05a2 0x24643f787e31531 0x1d1a2eec4690276 0x1cfc1288491097a) (w 0x1c5a248c8d30e66 0xebe1d7849112be 0x2a7c2dd88f50e8d 0x15c2248c3af0a3e)) (q (w 0x297a32bc4770a7a 0x11e432b46679292 0xc3c1848761148e 0x9441d788d30e66) (w 0x124438b873d0a02 0x195c37187468caf 0x18439d83470b42 0x177232bc4910e2e)))) (q (q (q (w 0x152c27682a70942 0x14342578b470b42 0x177638b80610e76 0x2c1c49384790419) (w 0x170c47987330bba 0x1d1c3648309061e 0x234c1a3892f153e 0x1cec32b850d060a)) (q (w 0xebc248871700c2 0xfe4266829e841b 0x2cda1a3c30d01d2 0xebe10687390912) (w 0x83439c84891281 0x73c1d786150e8e 0xebc30a820d0e72 0x836039838c839f))) (q (q (w 0xee426443af86aa 0xd3441b838303a2 0x15dc254889283a3 0x1246060815a8773) (w 0x249a254c1cf0e86 0x80459389cd05be 0x1db42e1854b0a6e 0x145c3a2883b0e76)) (q (w 0x1cfc4ba836f0286 0x73c3a187390e66 0x1ab2266c7470952 0x2bc40db8211013a) (w 0x27638b81510f32 0x130a0dbc5c31121 0x1d0c44a885d013a 0xe742ed81b7039e))))) (q (q (q (q (w 0x15a451683e111a6 0x12bc0c181a509be 0x1ce43018747099a 0x1cec477873b0952) (w 0x279a04ec4a90e72 0x2720d2c5d1121a 0x276266871700c2 0x76433882170701)) (q (w 0x2bdc288877302de 0x3c456741b78342 0x7660d0809d04ea 0x145c5a38595159d) (w 0xe0607b809d0342 0xe04351816d0d59 0x5b628b81a103b2 0x10e41af84330e71))) (q (q (w 0xb744c5883b08ea 0x145c13986bb01be 0x1ba40b683190342 0xc405141d9813a) (w 0x91c1f281db0d5a 0x1cec29b85710ade 0xc60e782d30726 0x152c018836f0349)) (q (w 0x145c4ba874503b2 0xc603980070342 0xd7c39c84e30e6d 0x37c57b81430726) (w 0x68428b82730d76 0x274374816d0632 0x1a8c05b8a728287 0xb742d5861b0286)))) (q (q (q (w 0x68428b82730d76 0x274374816d0632 0x91c31081da8287 0x14dc01885710302) (w 0x152c0a1873b0eda 0x1d1428b81a103b2 0x5b40e7874312ea 0xc403087168063)) (q (w 0x80c44488748287 0x73c44a874282db 0x25c426041818062 0x944287835109ca) (w 0x1c5c2d5818105a6 0x1cec25781cf0062 0x143c0d241438286 0x1c5c1b780610e76))) (q (q (w 0x183a018c0070062 0x50a030c44509ce 0x1ba451540318062 0x126c0a180311216) (w 0x1cea018c143013a 0x6fc37c84d50772 0xacc0c182c90392 0x1d84496830515a6)) (q (w 0xb4c07d85ad0e7a 0x104c3a1803115aa 0x2762cb88d3039e 0x50e190849b059d) (w 0x16b42c7809d0e8e 0x2b5420982d301f6 0x2760e787430062 0x1d1c5238475087d)))))) (q (q (q (q (q (w 0x3ec469809d08be 0x104c56a82d30b5a 0x73c3a180310e7a 0x27623287808063) (w 0x180a018c03102b5 0x124439c41818306 0x285a0d2c1cf0e86 0x2b8c35141c9874a)) (q (w 0x6943748aab0166 0x105c1a088b703b3 0xfdc206840b082a 0x762139c897034a) (w 0xb44cc41d988ba 0x1b24234845d03b2 0x9cc3fa80f3016a 0x56c3a38897034a))) (q (q (w 0x2d3454a402d8d5a 0x11d459b40b581d2 0x176c18686190f9e 0x17bc018873111a6) (w 0x134a016c1cf005a 0x118c2974031879a 0x120c24689c882b7 0x25e04b83e2834b)) (q (w 0x4c02683ed0fad 0x14404b41cf8d1a 0x76603f81a4812f 0x175c13b81271179) (w 0x2144e482030d1a 0x1f437f808b0112 0x80a093c07900fe 0x4ec088810d039e)))) (q (q (q (w 0x1bfc0938139021e 0x76403c807f00fa 0x25c1f680a0824f 0x24241018325046a) (w 0xf8a04bc6ff0636 0x1ea42e183ed12c6 0x21bc07c87930282 0xc1404b81fb16d6)) (q (w 0x1bfc18d87ab1212 0x1fc22e89c8812f 0x7642328785012e 0x271204bc07d024e) (w 0x7f41fa87230a3e 0x5043d485c30f46 0x3cc3c980c10f4e 0x25c346810d026a))) (q (q (w 0x1fc232835d0f0a 0x24243a881d900f2 0x1f4093831b0f56 0x49405d40978dfe) (w 0x80c346840f05ae 0x224042812d1392 0x49c04b812f0116 0x1bfc03e807f00f2)) (q (w 0x2ee0458122812f 0x4d2092c1b310c1 0x43405d8469034a 0x27c1f681228177) (w 0x2ec09781310de2 0x4e205dc0970dfe 0x434091808b091a 0xfb41d340bb8176))))) (q (q (q (q (w 0x49e22e84691392 0x1bc404d80710d19 0x22c04b83ed013e 0x11a40d2845d1392) (w 0x25e04b81270dfe 0x68457581b70205 0x49e59d83888207 0x2892096ca8301d5)) (q (w 0xdc43c7412f84d2 0x3543fd41318f3a 0x6ce55580ea834b 0x434474858b130d) (w 0x3aa067c0f3019e 0x101440e80cf034a 0xa741168190819f 0xe120c8c2610fe6))) (q (q (w 0x3aa0dbc9e50056 0xf8a0e7c0fd01ea 0x1e420ecc369090a 0x1bea0fec79f0182) (w 0x1b4211ac6f70182 0x2b9a134c6d30182 0xaba139c9ff0182 0x213213bc04f009a)) (q (w 0x16b407a890d111a 0x1e54060878681eb 0xb3e01483a28567 0x1e52169c0c90f0d) (w 0x56c3c942d78c6a 0x71c47186ae82b7 0x85c11181f10baa 0x12bc0f6816f0986)))) (q (q (q (w 0x15220b7c92f0a1a 0x12bc34b84c306ae 0x19ec15c41ed8a1a 0xb43ad85c308b2) (w 0xf6c354875d0582 0x24bc0df84ed120e 0x85e257859d0a1a 0x2bc4fe83c10571)) (q (w 0x17ac3a78b2901d6 0x241c27683db042e 0x1434257859d037e 0x2be1c9892f0dda) (w 0x2bc26185e903d9 0x5bc479850d095e 0xef430b8548815f 0x143425786970986))) (q (q (w 0x2c6a0b7c16f11e6 0x5bc0df80af03e6 0xa020dfc4af125e 0x5440df875b05da) (w 0x2bc3a68abf02de 0x2be49782c1005a 0x27f41b5824106b1 0x1284234845d094a)) (q (w 0x23cc28684af0b3a 0x1f6a057c6cb015e 0x215400b416f85ca 0xd6c1e08a56837f) (w 0x3ac28684af10b2 0x7b6257859d11be 0x7ce2e9840f0e25 0x5b40be80b710f5))))))) (q (q (q (q (q (q (w 0x295c34b85470632 0x26ac0f98017069a 0xdc28684af147e 0x15245ae40b784ea) (w 0x9d4206871282db 0x143425780e713ca 0x7ce24a8ac481cf 0x8740be802b1519)) (q (w 0x143401b8a570d2e 0x88e0f8816c842f 0x90628684af14f9 0x7c42c285ff122d) (w 0x12bc2618b5d01ce 0x39e47980370a1a 0x5b418a81f1122d 0x39c1de8617153e))) (q (q (w 0x3ec12088f3089e 0x1434257859d042e 0x4f2073c0af006e 0xf840f685990172) (w 0x297415082a307be 0x245c2ea8569015a 0x5b4056c1f103ea 0x24bc257859d0c2e)) (q (w 0xef447980370a1a 0x2e40568b5c8173 0x23cc257859d0c2e 0x2b601b850d125e) (w 0x2b205cc57b11ad 0x88a056c8f30c2a 0xcec05b89170c2e 0x241c02d834d06aa)))) (q (q (q (w 0xdc25780ad054e 0x24bc479850d01ba 0x12bc0a3885c80b7 0x8740be802b0a1a) (w 0x2b634b803714ae 0xdac19d884f002d 0x12bc2ce834d06aa 0x13ac0d482a101ba)) (q (w 0x185c056805b09da 0x12bc2ce88f3125e 0x16e05780e70a1a 0x3740818b470859) (w 0x1434057805b057e 0x14542dd405b895e 0x16c4dc8750815b 0x1d6c160802d05da))) (q (q (w 0x1d72057c0ad0b96 0x2b428a80af153e 0x2b628a84cb162a 0x1bba057c4650d95) (w 0x1214381843d0b26 0x5343a740b786ea 0x21fc3ae40e7815a 0x1d4429b8513153e)) (q (w 0x39c0a0837100b6 0x1cba073c0af0e9a 0x235c4dc85c115b6 0x40e4b082ed0a6e) (w 0x40c23286230f09 0x40e07380ad00b6 0x39c08185b90059 0x39e2dc80e68207))))) (q (q (q (q (w 0xb409ec9610da9 0x40c056805b0d8e 0x504369405b81ce 0x172c01c40ad8da2) (w 0x73c096405b80b6 0x3ac0d4884281cf 0xb9442840e781ce 0x25843ce410384c6)) (q (w 0x51e13c88a8825b 0x320a6c5931025 0x25e20b6c46908ba 0xdc20bec6d101a6) (w 0x16c0d4c1411106 0x14543ff879f005a 0xf0442e41ed8b3a 0x144c3cf814114ae))) (q (q (w 0x13c55841f1895e 0xa4c4838299047e 0x4e210bc4af00b6 0xc9410184550486) (w 0x6fc08980b1027e 0xdac07589a704e2 0x20fc05e821706e6 0x7c41a0834d0dc2)) (q (w 0x167425782e10ed2 0x1e7c0f687150526 0x160a058c51300b6 0x27343bf411384a2) (w 0xfe4074842f0a82 0xf340a083710a6e 0x1e7c1fc80e9085e 0x10c405887ab00b6)))) (q (q (q (w 0x1e7c1fc805b01d2 0x4fe4fd88288163 0x2c401681a90f3d 0x2434a40b180b6) (w 0x2904510838b00da 0x2c41b785131606 0x10ec2508a96837f 0xa4c0df891b0b26)) (q (w 0x2c41b7859d00b6 0x6fe03a86c08163 0x1a52058c0b10ad9 0xe2a0f6c07100d6) (w 0x7c61c4825d076a 0x17f2076c22701d9 0x152c186843b08ea 0x16c2ce836f04ba))) (q (q (w 0x37c0c18a10843b 0x872111cab71102 0x4bc14f421d8b26 0x4be14984350536) (w 0x26e20a7c467029d 0x2cd4432423f85c6 0x2532120c537115a 0x53448d42639272)) (q (w 0x4e20a6c05b0526 0x18fa150c0890646 0x434150811d05ea 0x1f408e42a3819a) (w 0xcba15cc2a10252 0x85c54c42dd8026 0xa5c3c942178a26 0xc66058821705c3)))))) (q (q (q (q (q (w 0x1da4191c1230675 0xdcc14b8793095e 0x2c4369831906d6 0x144c22686fb153e) (w 0xc8a18cc5cb0262 0x3741b5837302da 0xc961e78a208647 0x3ac4ae84691445)) (q (w 0x4342898111064a 0x4cc59c825c8223 0x134025804f098e 0x144c1928a1d12ba) (w 0x183411f80ba8097 0x12c141833f00ee 0x44422e8325143a 0xc8c10b84db0b2a))) (q (q (w 0x144c0588131089a 0x12f2025c02d0b96 0xc3414984350db2 0x172c098805b04a2) (w 0x12c058802d0632 0xdac10b84c68097 0x117450040bb87d2 0x1b1c23480bb0223)) (q (w 0x12e016844d0096 0x2ee28982171445 0x12e54b86150095 0x2ba42b48243013d) (w 0x221c11e809e842f 0x1dc10b825d16c6 0xe2c05d83bf009a 0x2dc25183250796)))) (q (q (q (w 0x164c21d8a9f1606 0x12c48d836f029a 0x2a5c226805b0526 0xb42ce85130b7a) (w 0x118422c80128097 0x116400b40b78096 0x1ff423080b701d6 0x6aa05bc02d0096)) (q (w 0x23612e83e3011a 0x2ee2a585c31545 0xa4c03b84a1011a 0xe454b844d00b6) (w 0xe2c54f80b10b96 0x2361b5851307d2 0x23402780bb04b9 0x2dc1f4836b0716))) (q (q (w 0x2c42e580390ffa 0x12c02d8513153e 0x2574589408d805a 0x3205bc3ef07d2) (w 0xcf414c846106d6 0x101c20480b704c6 0x167406e808d0b26 0xb4226805b0526)) (q (w 0x7c2006c04b0a26 0x20a025c04d00b2 0x166050809b042a 0x11a4091845d05b9) (w 0x23600b82dc8107 0x14f205bc5c905bd 0x28ec04640bb8aa6 0x6741c583d7145a))))) (q (q (q (q (w 0x23bc30181d1167a 0x16c149836f12aa 0xb0a091c92f0a26 0xf5412e838b038e) (w 0x3413c829307be 0x10ec28985bd00b6 0xf2a0a6c59d06de 0x2c20d5c34b076e)) (q (w 0x2cbc02d830d153e 0x746006851300b6 0xbb40e887dd0f05 0x172c01c805b001a) (w 0x119456086d283a3 0x342898a9f0162 0x2320e8c1d100b6 0x2c0c0d58405029a))) (q (q (w 0x2c40e3821c829b 0x16f454f82c309b6 0x9e402d82930b3a 0x48c0a68a1d001a) (w 0x7441b78b03064a 0x2a42f0400d8a26 0x1c2c327405b85e2 0xa4c21a89cb0e3a)) (q (w 0x2b2404140a984c2 0xf4c46240b18c2a 0xb040164123890e 0x6ae55e86d6829b) (w 0x71e02482271325 0xbc19a84f90f55 0x343da81a9005a 0x1b020d4c0630f7e)))) (q (q (q (w 0x18c28f838d07ea 0x29041bd847e83a3 0x1eac1d786a083e3 0x116c4468039149e) (w 0x14b4016859f0a3e 0x8541dd89a6842b 0xe2c1b4859f03e2 0x7c628f859f03e2)) (q (w 0x1e440f881a90f3d 0xe20d4c1d100c6 0x1ed44d681f188c6 0x6a41a887ab001a) (w 0x6a603181d10682 0x34616080d10e69 0x6a603181bf0351 0x18c0d485bb0eb9))) (q (q (w 0x60c0c940638a3e 0x10fa0c9c92115a2 0xe20d4c40d01e6 0x11ac05641bf8c46) (w 0x6fc30b85b70b3e 0x1d5421041bf8a3e 0xba0e8c4f9157a 0x7443d18751068e)) (q (w 0xa5c3d0402f805a 0x17c401c82e1005e 0xb0419a852d12be 0x18c00681bf005a) (w 0x1d3455e8038805f 0x1e1c160895f0be2 0x5440c941bf801a 0x147c2f880390a72)))))))) (q (q (q (q (q (q (q (w 0x746560874c8327 0x343c38193057e 0x74210ac1bf005a 0xb410a8785134a) (w 0x64c3c241bf837e 0x2af43a682bf134a 0x1e0c2cf817f0072 0x340178787037e)) (q (w 0x18a017c0630a3e 0x77a031c02f013a 0x86402c81af04b2 0x29d4068837f0662) (w 0xdf450a83a3084a 0x147c00680630582 0x119406e85db12be 0x2341ee836d07d2))) (q (q (w 0x18e017846108b2 0x147c1c580750d4d 0x107c10680ea813b 0x2741b680630812) (w 0x118422c808d07d2 0x7c428f802f08ca 0x57c535402f805e 0x62c34240638a76)) (q (w 0x34654f872e813b 0x286a0c9c5a50391 0x7220d7c59f080a 0x6fe006859b0902) (w 0xb20e4c0df0fe5 0x127432841d192ce 0x7c640e868683bf 0x10a459084cf0529)))) (q (q (q (w 0x3a42a689050be6 0x15f425b88b4841b 0xb210ac0c90afe 0xbb446e40d781ae) (w 0x86645f802c842f 0x8764ce858f072d 0x66a113c2710059 0x4dc09d8469010a)) (q (w 0x118c3c4419b9172 0x134405a42438f76 0x1e1c07485f31612 0x5043c384ff0282) (w 0x1c7c032824c816b 0x99c02483330f0a 0x1ee4287851708ee 0x1fb44ca829b053e))) (q (q (w 0x1e243af830d0bea 0x50405a824d81d2 0x96617d802c816b 0xb20bbc1770059) (w 0xa3401642718512 0xa3615b802c8513 0xb214ac7cb0059 0xaf4016428b8516)) (q (w 0xa3e147802c8533 0xb2148c2910059 0x1f34016429b8fee 0x36e13c80da856f) (w 0xb2069c0d30059 0x36401640cd819a 0x5c60b8802c81b3 0xb215dc2bb0059))))) (q (q (q (q (w 0x9bc016426d84da 0x5ce0b9802c84df 0xb20bcc1790059 0x9e4164417b82f6) (w 0xb0613c82c4857b 0xb2161c83d0059 0x22ec01642c59136 0xb7642f802c8593)) (q (w 0xb216fc87d0059 0x228c01642e185ea 0xbee499802c85eb 0xb218cc8b30059) (w 0xbf4016432391ca 0x8ee11d802c85fb 0xb2197c9470059 0x1b3c01643339312))) (q (q (w 0xcee4e1802c866b 0xb219fca130059 0x282c01643478c1a 0xd66277802c86af) (w 0xb21adca5b0059 0x29a4016435d9142 0xdae433802c86d3 0xb21baca150059)) (q (w 0x28dc016437b88ae 0xdfe4a5802c86fb 0xb21c0c279116d 0x474016438993ae) (w 0xe4e416802c823b 0xb21cec8ff0059 0x9e43a543a59046 0xab6156802c875f)))) (q (q (q (w 0xb21dac7690059 0x1d2401643b99466 0xefe300802c877b 0xb213cc2790fd5) (w 0xa0c01642218442 0xbde17b802c8507 0xb201bc0370059 0x283c01643c1878a)) (q (w 0xaa6154802c878b 0xb21e5c4ad0059 0xa8c016417d82fa 0xb615c802c8547) (w 0xae63c6800d0f0d 0xebc1e7c4af0bb1 0xebe4c084af0a1e 0x24606580910501))) (q (q (w 0x1a6a065c1530501 0x70a1e9c0f701e2 0x70e130829d0626 0x70a14ec0c5158d) (w 0x55c0a9886d0622 0xc462f6853c8387 0x273416682290411 0x256c0e58b270ae2)) (q (w 0x2c6a104c5c30402 0x173c56d42298246 0xae40a08794859b 0x123c308854b1206) (w 0xbc00682850b6a 0x8a4091803908c6 0x2a8401c8463059a 0x8a600686150b36)))))) (q (q (q (q (q (w 0xa164c2855d0e11 0x48a166c6130245 0x118c30982d5050a 0x1de2091c2290f86) (w 0x1b72114c06b160a 0xfa41cf428588ca 0x18540df8849073f 0xa46532829087ab)) (q (w 0x14dc4e689cf1051 0x26c03880a687b7 0x20c08f81df0116 0xb414882c70642) (w 0x264406e8a4d05c6 0x14dc39586dd12c2 0xfd424781230f4e 0x6ca091c3d50d7a))) (q (q (w 0x8f405041b38666 0x64a0efc2e10466 0x121c253839f1606 0xa4652182ca8327) (w 0xdd411085931501 0xef41c1838d00a2 0x296449a860e80a3 0x10f453d855d0a2e)) (q (w 0x16a421d85930b1e 0x137c510422186de 0x17449a8b190c1e 0x10ec206858f087a) (w 0xb8202ec36f0b52 0x2272016c02d0542 0xdd629b853f106a 0x26720afc15f0a71)))) (q (q (q (w 0x1fa43e343bd880a 0x26b43ad43df8f56 0x3cc3fc43e18ea2 0xf8e2308459002e) (w 0x2b7c014822900ed 0x2a040ff83850a3a 0x1f0c14b87a706a2 0x1de1de84050f8a)) (q (w 0x7fe1c28adf059d 0x8a620283511502 0xf7a0ffc42303fd 0xef403b83e11612) (w 0x10941a080dd0452 0x7642a584b3080a 0x10941a980eb00a6 0x161c2d6822903fe))) (q (q (w 0x12143818a1b01be 0x21340d783bd0ff2 0x101406e808d073e 0xf8c230845908c6) (w 0x116c233884c80a7 0x6be27f820c80ef 0x170c0d7824d0f0d 0x152c4ad41af8f06)) (q (w 0xa5c3c241d991de 0xc340d7878703b2 0x132c49b895a83b3 0x1e720ecc30d03b2) (w 0xdc20ffc78f09ba 0x9a436e420d8282 0x1b4c235879c8453 0x9b2167c2ed049b))))) (q (q (q (q (w 0x24440c182b511ae 0xd4e29b854d0b86 0x21b21b8c34115b1 0x59a117c22f0462) (w 0x2bec2f285c70a6e 0x161c32f41678bc6 0xf7e03880ea877b 0xf8617081770675)) (q (w 0xa3a1f1c4650d8d 0x5e414743e982ee 0xfbe024899282f3 0x2a82172c2e515ad) (w 0x2542203c59f0c2e 0x14fc127831b0b82 0x1b8a127c2051116 0xc3c33e44098b36))) (q (q (w 0x81e10388608817 0x2c0c243839f00b9 0x287c1a680f480bb 0xc9413183830d0e) (w 0x12bc3728b03073e 0x3d61b785a90a1e 0x28c21a6c5ad07f9 0x17e432585770cd2)) (q (w 0x158c4c543fd93ee 0x24c42f1872f0b82 0xcec17182e104b2 0x1b94591868702f6) (w 0xcee1f1871f028e 0x11643680450fe5 0x1c92207c899051d 0x3442e1800d120a)))) (q (q (q (w 0x834060872b0a32 0x31a20ac3e30e3e 0x12c4063c20d07f2 0x11e423b820d0b86) (w 0x1cac28c80d1082a 0x3461f1871f0182 0x1c8407a834d0e49 0x11d438c830501a2)) (q (w 0x17bc1bb895b124e 0x1c8407a87250a9a 0x1ac19e434d81a2 0x286c192838b081a) (w 0x1b1c22e80830166 0x167c55084a50d56 0x1b941a6872b0a32 0x1cb21a6c0d10e42))) (q (q (w 0xcea1a6c34d12a6 0x28a4363808306b6 0xb343968487058e 0x3d41a6872f0812) (w 0x44207ac0d10e42 0x3cc0f8411188d2 0x2b0c1b480d10e42 0x44442687f9090a)) (q (w 0x3d4363846908ba 0x34606887210dca 0x1c7c23581470e59 0x34636380d107c6) (w 0x88437980b10a41 0x11a422e8083109a 0x121c06883e30dca 0x13e429b857481e7))))))) (q (q (q (q (w 0x2c0c22d87250e5a 0xf941fa839f0802 0x3ce068872301e6 0x1c8c23582970e59) (w 0x3ce079872f01a2 0xeb40808b2707b5 0x3d629b85c31116 0x1cac1ea887f0e5d)) (q (w 0x34439185370182 0x1c7c0798721041a 0x53a068c6c707c6 0x70c44f40f388b6) (w 0x51e02285328223 0x1de20a7c045162d 0x1bf4170839303a2 0xaec4e0826d0e1a))) (q (q (w 0x29c06983ca83e3 0xc3c58741f183e2 0x24b45238201101e 0x8062e1888b0a9a) (w 0x134a163c54d03a5 0x71e2b884d5038e 0x1e7a19dc39d01a1 0x1d3a1a6c7910282)) (q (w 0x58a1adc74d0182 0x50435a436986de 0x11ac36941418d66 0x7860f080d086ef) (w 0xa2a0b9c17301a1 0x19cc068428b8b22 0xf2e285801a873b 0x21b20eec1dd01a1)))) (q (q (q (w 0xec405b40ed81da 0x21dc0cb81ba816f 0x343ca419782b2 0xac40cc82e087c7) (w 0xfe615d826d0f4a 0xb4200c0710255 0x7441988a5e805b 0x9b4470441584da)) (q (w 0x107c15d880c883f 0xb841f4441f84da 0xadc0754421823a 0xc842d382bb07f2) (w 0x5b42b18420856f 0xfe6069800b1516 0x24c122812b04b5 0xac0bd811d068e))) (q (q (w 0x34c005828f02ee 0x2404200825a868f 0xd1c1708093048a 0x472049c00b0bfe) (w 0x2c049839707c2 0xa9c0b683f901a6 0x3ac15b826d0532 0x107c2d380f701e2)) (q (w 0x48409c40938642 0x297c30e823d0516 0x34c04982b10cce 0x3dc07882b701d6) (w 0x169c136848f0642 0x93883e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(4,15503909011),(6,2040039),(9,119860593524871),(11,119860593524883),(12,85771705958532),(13,66527433515093),(14,468400752277233669),(16,16980033590),(19,936845489248256133),(22,5172564143275907319105147989172276),(23,2039977),(24,4058752127208774164559),(25,69825095983126),(26,17614035657403322253988199937570127876),(27,127008962437172),(28,16913473660),(29,623991905946860888497117528197),(34,34088551882759),(37,8560329701575210754183),(40,70126147105815334101467188),(41,1761493),(43,4464575975085928947734),(44,62871669594184056575164548),(45,563017027187785773),(46,9408879927314569552034),(47,7305658333200229924999),(48,42374213577181429352227435052864430230),(49,56631627259949),(51,2435150371610964312068),(52,779215654804922503),(59,139102650949794),(65,1687709),(70,14631420108),(71,140204712976591),(72,46733271146501),(73,1148544361098879028),(74,113260906021007),(75,125354862846052),(78,56628540153892),(82,824244503850303620),(83,1116993323036344440),(84,309517048569435384261571362857),(85,120407060562062),(86,139102583947420),(87,14295679030),(88,17114800285),(89,981902929622745245),(90,9335007334245144911927),(91,2576170585860566069520446570217538),(92,68726724927539),(93,314474553006017673191443873838),(96,8120885333),(99,4501455963431730061390),(101,270245117720600596),(102,86321663205428),(103,122060220833949),(104,1376296),(105,86321663090740),(107,117108525670452),(108,117107988668468),(109,702643465285042229),(110,163),(113,67102135280663800927461526),(114,1787965339640979460),(115,69823399011459476764115076),(117,9798992004),(118,17614340000019892293831591029203410984),(121,2072782),(122,38388006936221645569433666),(127,16980574328),(128,69826236973103),(129,55529297059881),(133,88255274419400942389723140),(135,999903583431532686),(136,314468809648950137843664363558),(137,68726859538473),(138,7748474781954932375699),(142,9408623198495906701364),(145,1148543260580544632),(146,279256165937225769),(147,574474001627558519667703431304),(149,5792975780109901430917),(150,9298122839000980299817),(151,32038821863774984626946052),(152,138552828133500),(158,1026906485336481833),(159,20771337592412197324946041076980236332),(160,139102583947408),(161,77078245480481431263568022),(162,139104864895063),(163,17614339903451804111510816558892253223),(164,67103315912816914985099409),(166,136901614182452),(167,16948995738812707946740435164724346884),(173,139103523487844),(175,563006585048571949),(176,3984965149814423920645),(177,140202162667718),(178,10773132750418941878276),(179,2535563661880630177908208678772740),(180,10773348927599370608649),(181,16644014200),(182,13825712261),(183,5704736821),(184,92919806599220),(185,125905154768936),(187,95118829854772),(188,8449455560357066211380),(189,125905155432500),(190,954845043612090420),(191,139104933036264),(192,127008962699303),(199,468430992672481327),(200,17614360195764928077464281604348329988),(201,17181958359),(202,7181353014),(203,5963285945833097349437124338106409),(205,999903581418209425),(210,117112082505861),(211,8560329690578685386887),(212,135254830145683),(213,1035913684726030391),(214,1035923583082487942),(215,64685353340895793970315319),(217,118208037158964),(219,7674737338108901113989),(222,572014334193483838),(223,140754603155675),(224,1148555359436914863),(225,314468808947924322346483367973),(226,32946955232168386186657838),(227,18279075704754511833114395856261709864),(228,83017289097269),(229,69827377856572),(230,1026906485471109158),(231,118209782145156),(232,846777896961876020),(233,4685968447862754230310),(234,311994441502579288907440308268),(236,7821991513133123534903),(238,8560118003803140194344),(239,515040184249637175666559483956),(240,8560118009300698333224),(241,8389484597),(242,55528894341140),(243,1040435979809603719),(245,77078097834466849771208861),(246,1143994579432841342),(247,38085074311363111413989420),(248,74960411403106669539819572),(249,1148538314254688406),(251,33551491928950896100589612),(252,9298203974172413665476),(254,1144031967324389497),(255,1134975281590337590),(256,4686036002956676620354),(257,102266259734690),(259,270246217769164845),(260,38388006954238243437871170),(262,8322211925),(263,144297005587189137069596036043523271991300),(266,55531981676597),(267,8389042196),(268,1121500773102043188),(269,7674638263316420632718),(270,1148553159339794607),(272,1148544913472413903),(273,574474001885821943895132921909),(275,12013690932),(276,136353804877980),(277,139100435415094),(279,61026586763311),(282,117661972586617),(285,9076626847213594787892),(287,103912372674661),(288,68726456885308),(289,8322375764),(292,5839167541),(294,14362312790),(295,77078097798405061094473773),(300,103915459944500),(302,1071984270166769830),(305,9076843046387410665607),(308,117661972529273),(309,572025879132758064),(310,12282388532),(311,12550823988),(312,846777896962129972),(313,8043744303019680432249),(315,855785096552194183),(316,1134975281522974741),(317,68912756696696125531791401),(321,86321663098932),(322,16644743288),(323,1769950940997263366),(324,828760198978109492),(325,1130506872912248884),(326,828757449729155124),(327,846774597487591476),(328,1153057858478383224),(330,9076653869361651695668),(331,8523849829),(332,136901614297140),(333,846763051474583604),(334,29140413915141),(336,1148539962515472529),(337,77077212084470798091427892),(340,950360687451996212),(342,9335097462319832473652),(343,855785096552431766),(345,1035945576267456614),(348,116556286443604),(349,101717107875892),(350,136351858360373),(352,136351858475061),(353,9334881264244320534580),(354,846777897297674292),(355,572014334193418278),(356,1121499673590530100),(357,136353267556472),(358,140204712968407),(359,117653516034101),(360,69827176153135),(361,1035944469373296661),(362,1139547059529613432),(363,139103657705574),(364,981889732597473426),(365,21104030009140725034102822315689001001),(366,9076626847211917049908),(367,9334881264244320411700),(368,851275997957562420),(370,3959857172),(377,68723436593188),(378,1121496923536261172),(379,8449455563653923258420),(380,1139514621251829917),(381,846777894210412596),(382,1139514621251829812),(383,127005875118215),(384,463926291520200745),(392,37782953604482289237442606),(393,571987392802971689),(394,76775866388575340004491462),(396,828760199582089268),(397,140200551743650),(399,136351858475049),(401,76169374120717993496444980),(402,127557980176517),(407,8449437545956878884916),(408,138551150108828),(409,118208037281844),(410,68915560921586090655162420),(411,70126220825214540153864254),(412,47832917008422),(413,1031427681042202664),(414,950348591616016516),(415,117107988676660),(418,8523849781),(420,103912238432357),(422,1144053407936053374),(423,112713230590085),(425,4989928379746658786849463435321445),(427,1148536114828992564),(428,1121514516997267508),(429,963886880704634934),(430,8449437548707335872564),(432,1117012568382251128),(433,68723168157716),(434,1468220762757849094),(435,1468229558850871302),(436,140203236450514),(437,828762947757178932),(440,49571751548451409533902917),(442,309517956960900548364993863684),(443,16980295766),(444,1035945575865442438),(445,959367337286344756),(446,1112492474402897972),(447,8523251547150365147188),(448,85767611654165),(451,1044962114592628775),(452,1040432130579152948),(457,846777895552704564),(459,1148555360443424943),(460,1112516666678870180),(461,68726724927508),(462,1121531562514907176),(463,1786065),(465,932334193106534532),(466,1112492474402766900),(467,114358941220999),(468,468430991934283783),(469,572016533216993328),(470,8389492795),(471,9335092958718191763509),(473,8560316187478397616260),(474,1044961022799028276),(476,1040435979809529908),(478,1148548762098712766),(479,140204444147764),(480,7932928714642998607924),(481,563010433540988976),(482,1130504672546816052),(483,1468229559052197894),(485,66526292647977),(487,127008962281605),(488,2028404387190916764624879892971526),(489,963870935705747542),(490,2089209),(492,999917328870719671),(493,20771337627079354275789099880530952236),(495,80274080735366),(496,5030468437131526111485522659549236),(497,136903559790678),(500,6936777507566152359988),(503,262464748901864310168371920935),(504,112710479126663),(510,21103725760616665366321801553984733228),(511,51682885427219),(513,990388907281769675807300927506),(515,139104932896983),(516,17114800357),(517,8523595823),(519,6936777502614121644084),(520,14430150839),(522,41875671909497197144326904988413501492),(525,999903581418184846),(527,1148544361098821684),(538,1491011),(539,91813382119446),(542,122060220711062),(544,1044949476651892871),(545,105011884302439),(548,52232909922324),(549,17047724158),(552,968378385771675814),(553,102265051635858),(566,1148536116372553878),(567,46733271146516),(569,16913178748),(581,140754602819791),(591,21441953300487),(601,1144052859254112358),(605,76170886956420411942215844),(607,3837377684775725506565),(620,4058752127206894788649),(624,17047396478),(628,2150098843603716459575852614696964),(633,136348636741672),(657,140203236384913),(664,468430990323638319),(665,262474118076930293647676858374),(670,37782953658532082238308398),(672,68726255427661),(673,37480722248663321169739820),(674,1107986675685154966),(685,13503584176538181550126),(688,1076487318427582614),(690,1144045712361316558),(691,131407076245678),(693,572025879468318782),(694,17046683732),(710,1040453574143000708),(727,97318457409577),(729,14160666644),(742,15053110685878018850874),(755,2072660),(757,2072663),(758,8389353532),(770,69827243204646),(771,117110270566547),(772,69825901027369),(773,5704810549),(782,1148555359906676919),(783,1769950938648330244),(785,8389304373),(786,1751958533056086060),(787,1823994134176776196),(788,3318039),(789,1842008532686258180),(790,139103656788052),(791,262463237855265752722788368388),(793,25994340335139282386731012),(795,609126650177158998776142250116),(797,3252517),(798,1035927981732978822),(800,29140078370836),(802,3252519),(803,59380607868976),(804,1112515566226948150),(805,1769972931565568044),(806,9298280535365206507668),(807,1783483730447679532),(809,1819512527466643500),(810,1842030525603495980),(812,55528894382125),(813,14942340130748496445506),(814,1026918033095172228),(816,8389115949),(817,1044962121035686024),(818,2515291169097210935354792943665196),(821,3252551),(822,3318087),(823,74961960997161203802169446),(826,14610298737421724516418),(827,3318097),(828,3318111),(832,7748456756011550802067),(839,954843394345042004),(844,13540387581146570522690),(845,963850593599782998),(847,68723637919785),(848,1144032512986611838),(850,80274013601924),(856,2150098844208105591415719610859524),(861,9408695262138332397718),(865,96767560523909),(877,262472003489939295253937274900),(883,982955826990441485484213551110),(885,1040432131183337622),(890,544992186539229222),(896,544992186538844167),(898,17114800273),(899,8560329707622524969126),(909,1819512527802261548),(910,32989040254996),(916,572013781216305193),(928,1121524412534521910),(947,138554371571901),(951,68723168157732),(954,1026920778719633462),(956,1116972980930379896),(958,572016533216559145),(965,47831507435527),(983,57180980633648),(988,47832917008403),(990,17114833079),(992,140204712845502),(996,1035927977974374454),(999,69827377741886),(1001,56628540227631),(1002,69825297276990),(1006,46733271162933),(1011,69827176489022),(1016,47832446869511),(1017,34088551882774),(1020,14430101654),(1026,1148553160883421371),(1027,140204444549304),(1028,544996034964226096),(1029,1148519072331514006),(1031,8523726907),(1034,572013784303329321),(1035,69825901404230),(1036,92369446707305),(1040,1121522215592526022),(1042,30240126828564),(1045,544994935452770340),(1047,69822679760934),(1049,9408695262688423854230),(1052,105015844151461),(1058,382843355748802580),(1059,17114800312),(1069,17614360195764021198591594200123359236),(1072,32989040255012),(1073,1130533264211607716),(1077,4058752127206357917734),(1078,34088551882790),(1081,77380661402821424854696098),(1084,55528894308390),(1087,8523849836),(1088,69822679785510),(1089,68725181440053),(1090,1026920778988101686),(1092,1148555905367113890),(1094,135254628819094),(1095,8389607525),(1103,46732935602212),(1106,67624193400852),(1109,1135044011872788693),(1111,68725181546556),(1116,113812205387921),(1120,1071984270166843558),(1121,126459139006569),(1122,1148557008637190350),(1124,13221142610),(1125,563016480653590596),(1126,105014568083478),(1127,30240126844950),(1128,45633423851542),(1132,7674638263315883761806),(1139,122055791108238),(1142,69827377741879),(1143,130857387729111),(1144,792729751416569992),(1156,105015642783906),(1158,118210789040275),(1159,486445391383175204),(1161,136905708314808),(1162,7047480483959836647565),(1168,69825901404198),(1169,454893802491289620),(1170,3837206520499544596516),(1172,17181630672),(1173,68727664844860),(1174,69827377815614),(1176,8523849788),(1179,1035944471051493460),(1181,113809185407112),(1182,140202162569366),(1183,74355727132375417770549383),(1185,74961075454361527884324984),(1195,97318457376933),(1196,1071978770998018193),(1197,69827377872958),(1200,68726255165481),(1202,105016045478050),(1205,2150190453584585897409895756611588),(1206,9445881522749001416894),(1207,131398888128560),(1211,454892702778163205),(1214,119860593524892),(1217,7181500464),(1218,140204713033943),(1222,4161200147),(1223,81919321194564),(1224,136354743525417),(1226,391851654649405462),(1227,3837138962656239214599),(1229,3837386691973973729321),(1231,69825968529475),(1232,5839044627),(1233,3837377674879047172133),(1234,136904567087273),(1236,936845490053587077),(1238,68726389776452),(1239,140204712902839),(1240,12214829110),(1241,47832446959624),(1242,138553766772803),(1243,16912310332),(1244,69827377799228),(1246,8389099579),(1247,9408965508355497582782),(1251,127008492937429),(1253,562979093835259945),(1254,8389492827),(1256,1024059),(1258,468430992672219143),(1260,8121049129),(1261,105007051849766),(1263,572023680378134576),(1265,4464575966839121977352),(1268,468429893161033796),(1270,127008023158934),(1272,118207567093831),(1273,1108007568553697430),(1274,1044953324942975138),(1276,2150170653798250262905154383044652),(1277,68725181653069),(1281,136904567349432),(1282,1044962121573073032),(1284,1148536114828992690),(1288,70126220933327874010955926),(1293,135254360342735),(1296,127557309087877),(1300,122060220588167),(1303,60480119504937),(1304,98531513050719486512644174),(1306,17614360195764928077450771906454241284),(1310,3800484171886811750438),(1313,17181630671),(1314,2097359),(1316,139104933036216),(1319,8389435445),(1320,999919526551462030),(1321,69825901346878),(1329,47832447107091),(1331,1035925232349929606),(1333,59380540940324),(1334,34638173454356),(1335,1130507972356915350),(1336,5704802357),(1339,4685972933314735030276),(1340,69823015346224),(1343,68723033915428),(1346,101717040758837),(1348,936845489248239751),(1351,70125593703468927250366550),(1352,192422991355981),(1353,468429891080462377),(1358,66527232188501),(1359,17114800360),(1360,140754200477925),(1361,69827176546359),(1362,846779544820154508),(1364,1108007568553951367),(1365,1761415),(1366,126454307168361),(1367,59380607877161),(1370,69822679760918),(1371,69822679785494),(1372,584377824689863829335480598569),(1373,69827176489015),(1374,69827377815607),(1377,122060220711091),(1381,4161241129),(1383,1148518522240155798),(1384,572025879065829424),(1387,32989308690452),(1388,59243416400319521383055493),(1390,8560329651539981877303),(1394,127556503347336),(1397,8523251547150365376678),(1399,1044961021926711432),(1401,727940178971584252433408524294),(1405,68723033915437),(1406,16040902799),(1407,936828446482432135),(1408,463901001746030614),(1409,15503941847),(1412,69826370789398),(1413,463918595073040425),(1414,999912929481670801),(1416,4058752127205888040982),(1419,252559716987521837668862312452),(1421,1139528367697477686),(1422,572017631654699070),(1425,122060220588179),(1426,116558701961237),(1427,572024230133956687),(1429,68723637919792),(1430,8560320682276428357652),(1431,47832917008437),(1433,66527366406229),(1439,46732801130504),(1440,68723033874473),(1442,8322187331),(1466,47833453936695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a4013837b04ad 0x201430a84a515fa 0x1b142d3820310e6 0x4645864121891e) (w 0x8a4230845912fa 0x4660fa817705ea 0x5de0fd84530541 0x46419f87050451)) (q (w 0xc8424781770242 0x3ec07b80f10032 0x24e20f80930d4e 0x201411281190405) (w 0x44c323854b03aa 0x364128824f075a 0x1b7c11488190a6e 0x1a9c36c86dd0daa))) (q (q (w 0xdc26585a70bde 0x9b40f380eb01ba 0x34400687bd091e 0x36604983210772) (w 0x201411283e10405 0xeb4323854b03aa 0x9442f785370226 0x4662d3824f01a2)) (q (w 0x276408c84650f09 0x37401b84cb0182 0xa0c1dc80d1001a 0x9b419081e7091e) (w 0xa0c1dc80370246 0x466136832103ce 0x462090c4650261 0x34401b800d1322)))) (q (q (q (w 0x1ef419083b90242 0x46401686b48233 0x37407580d90506 0xc840f380fb01e2) (w 0xb6049826d091e 0x8a408b8461002d 0x123c006813701b2 0xc8435388b90126)) (q (w 0x2b3c0a5805d005a 0x24c016838904da 0x4341f480ea802f 0x4dc07182e10506) (w 0x1bac567848f0296 0xb4136832103ce 0x1aca00bc0170126 0xb635a86bd0182))) (q (q (w 0x24c202ec5a105b9 0xe94098809385c6 0x5c23281fd0586 0x3040be40d98b5a) (w 0x1a6a071c0f707a6 0x2bfa08bc17d0182 0x4cc009811b07e6 0x1174155804f1172)) (q (w 0xfd41d34013810a 0x4c157890900fa 0x38c08b8011005a 0x119406c80d3019a) (w 0x2bfa06cc5b10b5a 0xa6c34780f7127e 0x9b4146825900fa 0xbec095812881c7))))) (q (q (q (q (w 0x4661a4811780f2 0x5f4347832f0f0a 0x242414a80f701e2 0x179c09885c301c6) (w 0xa52071c26d0dee 0x4c448485c30232 0xcbc16f828d0f26 0x46637d826d01a6)) (q (w 0xe4c34d804f15fd 0x8ec48482e100fa 0x4641e98295056a 0x9b407180c10df6) (w 0x16c40fe802d07ea 0x38e232801701b2 0x242414686370879 0x12241998545052a))) (q (q (w 0x9b406c80e301f6 0x2241fa802681b3 0x3dc11980eb004f 0xcd404d40e381e2) (w 0x7c4069832f00f2 0x168422e80a706c2 0xc7404480e30562 0x34c08b40a784da)) (q (w 0x3c407b82e101d6 0x29e06c80a701ba 0x242415881831241 0x34c197828d0d6e) (w 0x168435286b90016 0x1b0407b80f1001a 0x5c13680a70d7a 0xd4c106400b81b2)))) (q (q (q (w 0x3441ac84fd0d6a 0x1acc35286b7033e 0x34c06b80cd06ba 0x1ae42a282b51212) (w 0x342d0821900ba 0x5c13686bd0d82 0x262053c00b01b2 0x1540cf8957122a)) (q (w 0x33406980eb009e 0xad411d82e10592 0x168410c805d0a8a 0x176053800b04da) (w 0xb8414683930ef1 0x266386831d1212 0x299c34080270ef1 0xabc0f88589035a))) (q (q (w 0xa0c04c829506fe 0x4c0ef83a4804f 0x4e14a82af04ee 0x1a446c865d04e1) (w 0xc7448482e106ba 0x21405583610026 0x1743868027000e 0x9b406c800b014e)) (q (w 0x27c41c82c48017 0x4d4246897d0102 0x242407b800f05b2 0x3e04283170022) (w 0xad41be82110435 0x3c1d08059009e 0x242407b800704da 0x27a003c0850022)))))) (q (q (q (q (q (w 0xfd40038213043e 0x4448486a7010a 0x11844be40078016 0x4ec246848304d2) (w 0xabc2d686dd00aa 0x3dc00382950432 0xdec00c40078016 0x3e07d80f104d2)) (q (w 0xe9400c81150605 0x9a419f837b0632 0x3c14a85890b5a 0xcfc1d2400f84da) (w 0x16b40d682690662 0x742008c295055e 0x4407880190126 0x3e2ed800f04da))) (q (q (w 0x3c400c823f03a1 0x3c01b837f0daa 0x2c370800704da 0x118c134400f802e) (w 0x16b407d82948023 0x2c00786df0022 0x7445918018801f 0x4e362826d05fa)) (q (w 0xdc36a850901e9 0x1b6436680d1035a 0xe2449686d68033 0x1b4400986df0032) (w 0xc1424484110782 0xcfc1914013863a 0x4a00cc2690022 0x1b84007801901f6)))) (q (q (q (w 0x1c005801704da 0x1b5c2218414801f 0xad411d81ac8027 0x4c01c401984da) (w 0x2b2009c5a1001a 0x4c052402788c6 0xbc2d0800d0032 0x60c0e64013804e)) (q (w 0x3ec1e08019134a 0x168437086d70026 0x1c00786dd001a 0xc42003c0170016) (w 0x277c407830f064e 0xdc36b854d125a 0x94413580f50daa 0x1b3415d80d10a16))) (q (q (w 0x5c37086d10db2 0x104400382990dba 0xb6c19387ce8017 0x1b54284892b0226) (w 0xaec06886d7006e 0x1b4c2e186d90d9a 0x1b7400b86e10016 0x1b4c10080070532)) (q (w 0x1b8436c86cd0016 0x1fe44be400b802e 0x4407d846708b6 0xa6436e800b0dbe) (w 0x3e235800b800e 0x4609c82a50269 0x26c1d380710745 0x22c008810d023e))))) (q (q (q (q (w 0x2c04183f5091a 0x1ada005c00701ba 0x21fa008c6b9006e 0x4e49883270ad6) (w 0x2abc2a685370021 0x1afc2858013145e 0x3c00586bd0d82 0xaec0688299002e)) (q (w 0x118c58d4007800e 0x22bc171840e8017 0x461068b44801f 0x5f200bc20d0485) (w 0x18540df4019867e 0xbe24b8220804f 0x87201bc4630169 0x54151404f8b4a))) (q (q (w 0x1562aa80ba802b 0x7aa02cc52506e9 0x168c030405d892a 0x1a60e780e680c3) (w 0x34201ac1570069 0x146c068408184aa 0x26628f80d08127 0x34204dc51101a1)) (q (w 0x145c068409f8a3a 0x29e15f80d0814b 0x342055c25301a1 0x1bc068407580ea) (w 0x1b603680d080df 0x342056c17101a1 0x66406840b58576 0x3360ce80d08177)))) (q (q (q (w 0x34206bc1a301a1 0x5d406840d98342 0x1ce03980d081c7 0x342073c19f01a1) (w 0x75c06840f5829a 0x3460ed80d0821b 0xaf2089c1b10359 0x6c454241158362)) (q (w 0x4660b984c4822f 0x29fa08dc0d909e1 0x16ac08d40b98172 0x47e0d7878e8237) (w 0x314084801f04fd 0x1c040208b3e8243 0x20403780a28083 0x27cc35d406f80f6))) (q (q (w 0xf6203dc3210b56 0x139c21e412386de 0x16ac091858f0c1e 0x47203dc07b0642) (w 0xa341e28123872e 0x343d6412981a6 0xd5401d412b8f6e 0x214089403b81c6)) (q (w 0x98c51080ea81c7 0x143c257856507ae 0x44e1b785a911de 0x4ce05f826504fd) (w 0x10e02180470211 0x152c2bf89db137d 0x11e0c584d91336 0x35e1b980d704b9))))))) (q (q (q (q (q (q (w 0x49e052836f024d 0x4d604c80f50b79 0x4de52989f10379 0x4e605380990b79) (w 0x52e0f0863d03b9 0xf420a6c17306d5 0xcb43dc87d301da 0xc2c1308125008a)) (q (w 0x5c61748ad681db 0x5d621883cd085d 0xbcc3b781ef1655 0x1c1a05cc0b90a7e) (w 0x4e20bbc0d90136 0x55c0dd41398b42 0x62c435417d80ca 0x22604480e28333))) (q (q (w 0x38e22c848d0119 0x6762538459073d 0xf020a1c5a70285 0x39e05a80e701fa) (w 0x3f63a6801b0e9d 0x2320cfc0b506ad 0x1d6a0d0c46d03e6 0x11ac36b41a3833e)) (q (w 0x2320d8c7b3035b 0x2a24050807f010e 0x2d4141814c810f 0x152c4df414d81ce) (w 0x2040c1810c8377 0x374182831b10da 0x6fe01d80ea821b 0x11ac50d83810b65)))) (q (q (q (w 0x6820e6c5a5118a 0x1d6c19080fb08d2 0x6860e686230dbe 0x2cc49e83270391) (w 0x220c3ee86df08ba 0x68606e81cd0342 0x3ac03781490da1 0xfd406e8a291646)) (q (w 0x2bec0c8406f8d66 0x4340cd80df13a2 0x1b4406280bf02a2 0xb04130871d10c2) (w 0x1acc03a806f0e9a 0x1e242d882cd0f1e 0x6843c384870ebe 0x4362f3878e80df))) (q (q (w 0x1be0d0806f05da 0x1f7409887bd01f9 0x11ac13441498c46 0xbb40cdc1310323) (w 0x1bc15984ff0292 0x6861aa8ad88293 0x5c413e853103dd 0x1fc04582728393)) (q (w 0x43a03fc0a30142 0x2224101861d15fa 0x17403f80810156 0x1acc1fa80750da2) (w 0xc8424785a701ba 0x5d423e405d8e9a 0x16c2bc85c5085e 0x2fc1438a350d12))))) (q (q (q (q (w 0x1f4c1d48121060e 0x3a41308b2f06c6 0x17bc2f3878f00ba 0x1e0c3c3875f0f12) (w 0xea02dc06f0292 0x13fc02d405d813e 0x3aa02dc1490f0e 0x165c11383b51552)) (q (w 0x83a037c09f0b2a 0x12ac4658025031e 0x43e1a189e880ff 0x1d41c5845d0165) (w 0xea0a4c0dd07ea 0x2aac0d9828300e6 0x159c1de403b813e 0x121c04f83b513ea))) (q (q (w 0x2d415880bb01ba 0x78205dc26d0b4a 0x27c19d80bb12ca 0x2b403980b501ba) (w 0x191c09f8574816b 0x165420740bb939a 0x4fe26484c30682 0x5340bac1490d5d)) (q (w 0x2d4075414d813e 0x2d624380e71646 0x2d605a814d0d95 0x179417781f7038d) (w 0x150425589cd075a 0x6543a98751110a 0x2d40cf89b50036 0xfdc46440b58346)))) (q (q (q (w 0x2cc0398163070a 0x1b7c22e81b3073e 0x14d409f40e781ba 0xe341a0800e829b) (w 0x1bc35383f500ea 0x3e04f81730076 0x2b0c02782e1051d 0xa0c059808d015a)) (q (w 0x11a4555845d0366 0x260a037c0dd090e 0x17920cfc9b70656 0x14dc41583ad00fe) (w 0x67c03786d70daa 0x169405a80e7001e 0x3e02d82cd090e 0x1f405080ab0239))) (q (q (w 0x1be03a83a7010a 0x540378283037d 0xb41fa809f00ea 0x9a424782350b62) (w 0xa0c56c80ea80ff 0xfd403a801500de 0x29ac1a08151005a 0x1fc3c98537135a)) (q (w 0x6440988269091e 0x1e5400d82350b62 0x3e02d801b001e 0x16c461803b1559) (w 0xaca01dc2cd001e 0x3e007803b09fe 0x123c00c8015037d 0xfd403a85e700de)))))) (q (q (q (q (q (w 0xee04f86f70d66 0x3ac46580ad06e1 0x1bc00a878f0032 0x123c1fa80750bce) (w 0x1e1425586f70d66 0x3c3c3805b0076 0x3f2007c00f0da2 0xb8c0a640198f92)) (q (w 0x16e07d807a8077 0xc94206804b0679 0x2c0c1b78369127a 0x1ee04780f28097) (w 0x29402586230262 0x12a03fc0dd001e 0x1a642ad408f814a 0x1b403980ea816b))) (q (q (w 0x1f404080a280db 0x39e0e0811c8147 0x3c047c0dd011d 0x47405586c281e7) (w 0x1d403780a301d6 0xb4247801507ea 0x16c4134807f01ba 0x148c041406f81e6)) (q (w 0x3c36886b301e7 0x22404a400f80de 0x50c236813b14de 0xd7c023406f81f6) (w 0x169421f843d0b1e 0x226190806e808f 0x26ba04ac2cd0eb5 0x121c044413b890e)))) (q (q (q (w 0x2540a6c00f0287 0x1a7c06481c8812b 0x2542f782ed1682 0x3040ca800f0a06) (w 0x2c0406f8046812b 0x3c2818487012a 0x1a7c182806e812b 0x3c243813b0f66)) (q (w 0x220c0d8406f812a 0x1be04a806f0ea6 0x25b418282cf1595 0x72434f40958c26) (w 0x19043de813105da 0x1e5c2f780190192 0x1bc06082b30a06 0x11ac0984019801e))) (q (q (w 0x7c0a9885b06c6 0x278c04e8269007e 0x64130818b1602 0xacc3b1879704a2) (w 0x6600780c100de 0xfe405859700c1 0x1d44030c50f0095 0x4ee03d801880df)) (q (w 0x6409d805b0eb5 0x164401f405b890e 0x1bc01fca0901f6 0x258408a869f060a) (w 0x3c24380dd0b62 0x1ea202dc01900b6 0x4ec13c892300c2 0x3c02d801901ba))))) (q (q (q (q (w 0x189c4cb88ce80c3 0x30c183871b09d2 0xd8c34f89d90122 0xa4c21a825105da) (w 0x16c13080611396 0x187202dc00f0a16 0x2cb44318aeb09be 0xd6c1a0825f02a2)) (q (w 0x9f41408535060a 0x2cac1b18793108a 0x4c409682ed0736 0x454064848f012a) (w 0x3c2d883cb04a2 0x6602d80190b46 0xa7c58883050375 0x191c1f3405b8316))) (q (q (w 0x278c083841680c3 0x7c02c80ba80df 0x66404e89e30aa2 0xb9c285866104a2) (w 0x233427a401f9596 0x164c2c785a5137e 0xd7c2c7816280b3 0x37c243805700b6)) (q (w 0x5e2023c487008e 0x2cc0b1405784b2 0x48a02dc58f0ba6 0x11740d9808d051a) (w 0x2242d28091863e 0x3742d8846900b6 0x256243800f0032 0x25604a814d0d95)))) (q (q (q (w 0xac14480fb063d 0xe1402680eb0052 0x10341cf808d0776 0x2c0c0178ac3127a) (w 0x16c404a836f06d2 0x2562438019001e 0x16c4234805b0121 0xa4c2d2801901ba)) (q (w 0x1b5a02dc00f012a 0x142c04a805b008e 0xa0c17b405b801e 0xa2c14680e68123) (w 0xaa204ec28301d6 0x13407580290056 0x23418f83bb070a 0xbc21e840d073e))) (q (q (w 0x16c1b783691606 0x3c2d880950526 0x682026c4870032 0x1c60bd805b80e2) (w 0x234204ac4690119 0x62c4f1806f020a 0x3ac113805680df 0x157c1b9811d0506)) (q (w 0xed42d184ed09e2 0x1d3a02bc4af0a1e 0x6400783cb000e 0x143c55c40c3809a) (w 0x6d202bc4af00ae 0x61431d81b902d2 0x273432380bb0cea 0x1be128806e8177)))))))) (q (q (q (q (q (q (q (w 0x191c2b889fb0169 0x1e4a05ac251155e 0x15e29a853700ae 0xc2c0378795016a) (w 0x3742f78acb0bda 0x66c13482510ec6 0xf2c00c80c30f2e 0x1be026800f0a16)) (q (w 0x27ec33a86e70175 0x9444e68aaf0c8e 0x1e5404e803d00ae 0xbbc173801f131a) (w 0x5403782e3064e 0x123c0cd8269005a 0x9440618293063e 0x142c1e587630f2e))) (q (q (w 0x6400780dd0b62 0xfc0a14019809a 0x16c408a869f060a 0x1d343de878f090e) (w 0x1d340038019001e 0x6643c3401f8032 0x1f0403d854b060a 0x64285878f130a)) (q (w 0x25ba01ec00f003e 0x1e1402c853704a2 0xda449e850f01be 0x11c3c3836f0096) (w 0xf4243850b01ba 0x7e0078019003e 0x27e201ec0190219 0xffc54885ed0f5e)))) (q (q (q (w 0xc1c38d80350cf2 0xbb434f876f01da 0xd613089cb0a16 0x37c33483c70861) (w 0x8c4419861f145e 0x7bc12f858104ca 0x5c43c581c904fa 0x2d04176850b0bde)) (q (w 0x1a7c18285b1022a 0x3dc02d80ea807f 0x60c158880b04ea 0xfc05e81070372) (w 0x169c285815102ae 0x1a7c18285b1022a 0xfc49280b8807f 0x1a7c3c286d10d66))) (q (q (w 0x1d7c3c485ef12c2 0x7c3c1803d0a16 0xd400c874d001e 0xf43af87890bde) (w 0x3c00c801f0f06 0x179201ac00f04a2 0x1d3201fc2ef0a7e 0xd601a8019000e)) (q (w 0x76032801d1365 0xffc4d087af06cd 0x9440c5818909d2 0xfc38d866d060e) (w 0x6e43f88626808f 0xfc38d804714c6 0x4bc2858251003a 0x142c128803f003a))))) (q (q (q (q (w 0x1e2401a803f81d2 0x7c3c1803d0ebe 0x26f2007c00f0032 0xbb4054401985d2) (w 0x49200fc30b060e 0x14c007403585da 0x7e00f8034807b 0xd2c1b783b70705)) (q (w 0x149c5518194806b 0x22942fe40478a56 0x114317404b8bee 0x136189830d024a) (w 0x28f202bc09b0985 0x944081806312d6 0xfb41f9808c80b3 0x1d6444187c280b7))) (q (q (w 0x1be243808908d6 0x32a03dc0ab11e1 0x2642df408985e2 0x132429a8570813b) (w 0xae1aa838d0056 0x146401583e50ae5 0x1fe4446808c8153 0x176039805c816b)) (q (w 0xbe2039c0dd0405 0x37417040b981ba 0x2f606e82fc8177 0x472061c0dd1211) (w 0x3744fa40cb81ba 0x3b606e858c81cf 0x2ca082c0dd0635 0x37403b40b381ba)))) (q (q (q (w 0x14606e805080ef 0x4a2086c0dd024d 0x293c3d340dd81ba 0x1f0c35e8149013e) (w 0xb2a07fc6dd01fe 0xa4430c806f005e 0x1b7407f80530f1a 0x24a2017c6dd08d6)) (q (w 0x2a94039406f8c32 0x28d203dc07b0172 0x2e6130898d02de 0xe7207fc18b0221) (w 0xb4c1b14111814e 0x1d4572411d957a 0x4743ee87908247 0xd1401c412585da))) (q (q (w 0x4a604c817f024f 0x29c4898a4f0f55 0xe409281290eba 0x167c006805302fe) (w 0x2a7a053c02f0132 0x29e01780a70132 0x21e2092c45d073d 0x4a63da87ab0316)) (q (w 0x1e8452489610071 0x280c094800d0e52 0x167c0068293022e 0x4a62038126822f) (w 0x422096c46b0da9 0x164011806501de 0x18c40998a930602 0x28f40c3818d0c96)))))) (q (q (q (q (q (w 0x4b40ac810300c6 0x65400681ad0a02 0x4a41288427022e 0xbc093802f014e) (w 0x3ec03b843c8047 0x20c37040598912 0xe2031c51901ce 0x18c3d5896100b2)) (q (w 0xbc08b80230eba 0x18540c94023814e 0xbc1ea802280b3 0xbe25780568047) (w 0x12bc06c809b09d9 0x8c124879a80af 0x2302031c2850f1a 0x168408840658aba))) (q (q (w 0x26e4558aa080ef 0xf7401488e701b5 0x20841c6864d011a 0x26c1cf84a108c2) (w 0xa628c845906a2 0xe4369820d0bcd 0x1b8204dc0630046 0x4e454f86cb157a)) (q (w 0x18c00686d70132 0x176c01440a78136 0x18c053809b027a 0x1e2c04486b08053) (w 0x24b41878b2502fa 0xa428c8a9f0dc2 0x29c09e82510a02 0x1b3436c809b05da)))) (q (q (q (w 0x3401186d30dae 0xe4235802380c6 0xfac220402980c6 0x3aa044c3f1011a) (w 0xc241f7409b81ee 0x205c4968921061e 0xf543d540a782be 0x39e232802281b7)) (q (w 0x20a07bc4590119 0x29c3c24103948a 0x1e1c55e874d00ee 0x1e4203bc789001a) (w 0x18c31180770162 0x1de01480e70046 0x29e02d848b0105 0x39c00686230f0d))) (q (q (w 0x26a058c02900c6 0xac04188b901e2 0x1d3428c86b307ea 0x3408e89610f0a) (w 0x24b4182854d0a02 0x8c058862304a2 0x18c014807701ce 0x1e1420487908047)) (q (w 0x258407380230c46 0x8e031802900ee 0x1eca014c5ab00ad 0x118c36f402b85ae) (w 0x18e2d4864880af 0x13655b80e10099 0x1a7a03bca710ebd 0xfbc26a409b83de))))) (q (q (q (q (w 0xf43ca40b189a6 0xf43ae40e18f6a 0xf43ce40e78e9e 0x14a413d40f18f8e) (w 0xa7402641118a4a 0x4762f381fe822f 0x49e3cb803d0f7d 0x29e2005c00b0eb5)) (q (w 0x1d42094c2eb040e 0x4b63a9874f11de 0x1ad435c88ef0d6d 0x150c0308574825f) (w 0x4e60a7886c80c3 0x4ee37084710f21 0x4f606c822b0eb5 0x50e18681471101))) (q (q (w 0x294581839f1409 0xa609680290f26 0xa60148075025d 0x2941b7813d04b9) (w 0x4be23286d2825b 0xa02096c12d0f06 0x17ec19383291346 0x196c1f386db0b92)) (q (w 0x4b43058215021e 0x6c42a585530052 0xe3c1e48664825b 0x53608e844908f6) (w 0x196c3d7832b08dd 0x47410a810f0892 0x50c096804b029a 0x195432986830d22)))) (q (q (q (w 0xc3409c410f85ca 0x32406280bf023a 0x51c43640bf821e 0x316172871d064e) (w 0x43e09d8463001d 0x8c062812d8192 0x1eac01e8792818b 0x104c03f844a8273)) (q (w 0x3c4062807f823a 0xb4205fc023017e 0xc3c2b987af016e 0x92c08085550816) (w 0xe542e68402816f 0x18ac002867f07ce 0x9844bb84b501ca 0x4e425c841d0762))) (q (q (w 0x15cc0a88535005e 0x1144c688250ae2 0x7a4185822f0fe6 0x3c2002c0230496) (w 0x4b4011800500fe 0x2fc05b80e101e2 0x2403640058046 0x294581839f140a)) (q (w 0x6545518126805f 0x8c002852b0a4e 0x1b4086875e800b 0x1d8c1b7890d14e2) (w 0x1d32022c4350ed6 0xd4046406d82ee 0xd64e384990926 0xcda036c06d0f09))))))) (q (q (q (q (q (q (w 0x2204111818308ea 0x5d4365407f861a 0x36407d8a10817f 0x152c0258475017e) (w 0x14c03680c90052 0x8c1b7807f0a0a 0x11400281b109ee 0x281403a86c08053)) (q (w 0xa40708b03073e 0x1427b8023007a 0x15a002c24d008a 0x116098802988ca) (w 0x1600284270bd6 0x12e412820b0e39 0x4ea02bc0c90c59 0xf402580c900fe))) (q (q (w 0x6c41b780a50046 0x29401a40bf800a 0x30e0618450818b 0x6c40f2846f00d9) (w 0x97c06140e585d6 0x1b43a6813d0cb2 0x81406280e50192 0x2fc00281b106de)) (q (w 0x46c2ca80c280db 0xd43c740bf81b2 0xd6052804b0192 0xdbc01a80bf0eb5) (w 0x8140d8806d014a 0x5445474035800a 0x1e0c175865910c2 0x294002804b0192)))) (q (q (q (w 0x98401a802b0bd6 0x1e406a807a8097 0xeba036c60701d6 0xa041a0879302a2) (w 0x1e0c064884503ca 0x1ad403a82ff00da 0x1d3c17582050da6 0xac002804b0bd6)) (q (w 0x1601a8045006a 0x15c41281570099 0x8c21387ad01c2 0x45a015c293086a) (w 0xd6149843504c2 0xd427b850f0221 0x14015836f00fe 0x27b40d286a0806b))) (q (q (w 0x1a842b0404b880a 0x23bc28783cf062a 0x248c0a88139095e 0x12c3c880c9113e) (w 0x16a41b780350dc2 0xf421380050056 0x472015c2930046 0x3ec05a4035884e)) (q (w 0x12e4868069069e 0x105c2c08a6d0fa9 0x1841c7839108f6 0x19dc33c8645032e) (w 0x94405b86530c9e 0x8c17281950a16 0x1dc2138035009b 0x32401a405780a6))))) (q (q (q (q (w 0xac0028057006b 0x45402586c080af 0x15c07080e706de 0x8c01e80050b62) (w 0x12e0158063084e 0xac00280350c81 0x6043d4402b8096 0x32444f89230386)) (q (w 0x1eec3bd80530f1e 0xd6011842701e2 0x1e3c06486410099 0x1ecc078803500a6) (w 0x8c213802b0ef6 0x17ac1bb4005800a 0x160028045000a 0x1e5a015c0170329))) (q (q (w 0x10437a4035802e 0x10601180c90086 0x15640c3830f03a5 0x15dc01840458a06) (w 0x11c55183fd0bfa 0x155c1b24031861a 0x15fc025c0b115e6 0xc00080ef0242)) (q (w 0x190c329866d0c52 0x602382e50c96 0x10c4ea849f09ad 0x15fc13286270007) (w 0x189431c80010216 0x617280470ca6 0xc31980670211 0xa042bf826502ba)))) (q (q (q (w 0x600082eb04fa 0x190c329866d0095 0x19ac34540038c96 0x134c1e68a3108f6) (w 0x17e42fe85770b92 0x1f52021c559061e 0x19e420c83fb08f6 0xc432980250aae)) (q (w 0xc34094889f0172 0x5bc0648043008e 0xe0f280028063 0xc400084ab0082) (w 0x10c2f380c902de 0x11e0028427008e 0x10425582e50005 0x32401880430002))) (q (q (w 0xd42f380c10003 0x13fc0028023008e 0x1d7a001c0050046 0x44538876300a6) (w 0x20241d880608063 0x140c128854d0efa 0x5bc32086530cee 0x11401585e70192)) (q (w 0x189a01ac0230e52 0x12ac25f80410266 0x1904329803502b2 0xc42f380c902de) (w 0x140c394802b008a 0x1401880030046 0xae08780228007 0xac209800f0895)))))) (q (q (q (q (q (w 0x38a001c0230006 0x16c430c819d08c2 0xc3c780230bde 0x13dc0a486be8057) (w 0x1eec3bd86df0002 0x62098131041a 0xc607d84690169 0x3fc3ad85ad0dbe)) (q (w 0xac20981310002 0xc3dd877b000a 0x3ac03580868003 0x11cc00740059352) (w 0x8c00180010f8e 0x1b8401e86d28003 0xae00787908007 0x1e1c01ac489019d))) (q (q (w 0x44a01ec6d70f2a 0xd2c04640098012 0x36403280f68083 0x119437086d7014a) (w 0x30401580af08c2 0x802021c3450046 0x8c27f81e3133e 0x1d404f8aee808b)) (q (w 0x90423286a70daa 0x13fc59980450056 0x10e17680230086 0x3a4185812102cd) (w 0x10c130876f165e 0x10e00081e305da 0xc2022c053025d 0x1e0c3a680318b5a)))) (q (q (q (w 0x8c02281d90da2 0x11600080430192 0x11400184650055 0x85c06480430046) (w 0xd1400040438002 0x11e23286d4808b 0x8b40dc8107042d 0x94400f8acb0136)) (q (w 0x142c00c8b4105da 0x8c02280010086 0x12000c00103c6 0x10ac0de400580b6) (w 0x12453b401994a6 0x2c245ba898d053e 0x94400e80e9061a 0x7e4028401d8a16))) (q (q (w 0x425783510a1e 0x2c2406f8136803f 0xe72011c54d061a 0x142021c00101ea) (w 0x27c022c459073e 0xa025c00106a2 0x2aec01e404d88ca 0xa4209804d0b86)) (q (w 0xa42ed801e807b 0x276401f401f807a 0x7c0148293086a 0x119436b401f8096) (w 0x7e00f8284807b 0x2ba025c53d155d 0x4003401f803e 0x3aa00fc01f000f))))) (q (q (q (q (w 0x146402240518352 0x7e000801f06a2 0x21fa022c001027d 0xee00089310076) (w 0x14e186818b058d 0x93202bc00100e1 0x1ac1ef4061841a 0x256411c80ca80c7)) (q (w 0x2bfc046807d06da 0x400a806307e2 0xa0c02b80ea80c7 0x400a800500c6) (w 0x4147400580b6 0x16e000816480af 0x5ea031c00104dd 0x405d40658002))) (q (q (w 0x1a600080bc80cf 0x742036c0010665 0x41be40718002 0x1ee00080ca80ef) (w 0xed203ec0010559 0x41df407f8002 0x560008014810f 0x34a04dc0010505)) (q (w 0x40d940b18002 0x2de0008118816b 0x5ca05cc00101e9 0x405640bb8002) (w 0x2f60008134815b 0x24205fc00101b9 0x12ec1cc40018002 0xce2048c58700ee)))) (q (q (q (w 0xec0ec40c38316 0x1d9c02b403b803e 0xd5403f84c90b2a 0x2d4234809b00ca) (w 0x167c021407f9556 0x6c427f8022818b 0x27c05d803b0047 0x186414886dc8193)) (q (w 0x5ac065c5db0bde 0x17bc00480c50192 0x1ec420387b28193 0x33e01180c90c12) (w 0xb42069c0390f85 0x35618681850c0a 0x33e2f78009019d 0x2436b8a430129))) (q (q (w 0x2abc02a84470c32 0x256c56582e70026 0x17bc21a85b10a16 0x32455d830d0bb6) (w 0x1fa02ac0cf0b86 0x1ec436b807f8a32 0x170c55d80550bb6 0x1562f78009019e)) (q (w 0x7c3c18037023d 0x152c06f8b088193 0x1e541b980d700be 0x11404d853513be) (w 0x1a4031805704d2 0x91c055808100e6 0x1d404f80bb01a2 0x11600f80c10282))))))))) (q (q (q (q (q (q (q (w 0x1a41a0898f00ad 0x1e5425780cd016e 0x97c2bd85810fce 0x4c40228183105e) (w 0x304186809f0076 0x2ec02a801f0192 0x1dc30b84ba8077 0x10c2df85870732)) (q (w 0x7c3c6809f0172 0x24402140458176 0x10e04f80bb0172 0xc34551892d0cdd) (w 0xc344ca835f0b86 0x1e6c03080e9013e 0x1e6c074830d086e 0x10c01d804500aa))) (q (q (w 0xec02280610bb6 0xdc098403b80aa 0x6bc00f80550f06 0x16ba01bc055003e) (w 0x2141b980a1034e 0x9a41fa800100d6 0x4c403e831f0282 0xc3456582e30b62)) (q (w 0x14c3ca850f095e 0x30400f803b0a16 0x2322000c055006e 0x14d429e84c107f6) (w 0x170c13582e70bbe 0x1e54257850f0002 0x94402980d51596 0x142c01b80c1061a)))) (q (q (q (w 0x601d8055086a 0xde00f86090571 0x31a022c3e30f35 0x12c4476847708f2) (w 0x1842e18abb008a 0x15401d8001006e 0xae015878c8003 0xde078846b0005)) (q (w 0xee05a80b100b9 0x401b85db0006 0x23c166803a808b 0x11436e80010f8a) (w 0x1e6c007879e8077 0x400f803b008b 0x41411b8a508077 0x28c002894300f6))) (q (q (w 0xb41fa848f002a 0x30411487c509e6 0x109c00f80010056 0xd34021403b8076) (w 0x24c05c80c5100e 0xee000801f0076 0x1ba021c00f03f9 0xdc2ed86c107ea)) (q (w 0x109c00f8001001e 0x117405f809480ab 0x169424381a901d6 0x19436e805f9556) (w 0x2aac0d4831f01d6 0x1543e285a5090e 0x1202ac0010076 0x123c114802d08ba))))) (q (q (q (q (w 0x400f80430f8a 0x11ac03f400580aa 0x10e00086e1000a 0x10e02184090009) (w 0x20c0f6808b0835 0xfd4081838b0942 0x1b8406186c1060a 0x1ed4585851906be)) (q (w 0x1400680010f3e 0x14204803b0086 0x26c235805c8003 0x43658aab016a) (w 0x39c2048758800b 0xee21380010eba 0x1864021c1030d95 0x8601085b10bde))) (q (q (w 0x1d642cf80a900a1 0x9442448aab0042 0x1d4c2a680050a02 0xec00085ef0012) (w 0x2a7c100875c800b 0x1d5421a84b10e82 0x1d3c006875300c2 0x141ad87590e9a)) (q (w 0x60038001003e 0x15a002c59f0179 0x10f456180f90136 0x40ad87a88013) (w 0xa7c1c3895a803f 0x14c3d04021932a 0x1b5a01dc0010ea2 0xbc011405180a6)))) (q (q (q (w 0x2b0c03840239362 0x6c41b7848901da 0xc340298acb05c6 0x4011831f1322) (w 0x12ca011c16b1362 0x2af42ed85ef005e 0x1d3202ac0230002 0xb9c177803507b6)) (q (w 0x72c59386cb0aaa 0x1d443ba88850412 0x42e18435032a 0x1adc04b86d480af) (w 0x26440098aaf0a6e 0x4011805700aa 0x8e00380230196 0xae2018c0310db9))) (q (q (w 0x24a202ac74d00a6 0xe430b845b073e 0x15e00280228073 0x43a88abb0f41) (w 0x154c1ed893680bb 0x4ac17780350aaa 0x14c4dc80510786 0x94429b83ad0a0e)) (q (w 0xd45688752806b 0x10d402b825100ba 0xe42e185b1001a 0x934011c0070046) (w 0x40118793052e 0x189431c805a8047 0x2c241868018806b 0x7c2a685050046)))))) (q (q (q (q (q (w 0x2a00cc023084e 0x109c00c800b800e 0x154c58e40198046 0x7140b040398046) (w 0x15fc1338533162e 0x2ad414f80490aaa 0x3a45ba80331612 0x1ee400c80170022)) (q (w 0x109c00f85050072 0x8c00e830d0046 0x2e01184270016 0x29456e4011852e) (w 0x2af401180110f42 0x46000830d0016 0x2b2c17380130095 0x1f3c135855508ee))) (q (q (w 0x44285825112b6 0x2e0058023061a 0x2c3ba80af01f9 0x40118427086a) (w 0x140401d400b800e 0x2c3d3800d0f42 0x2c14240118002 0x2c0d580d28027)) (q (w 0x3423280178d96 0x1d4a009c4630026 0x29401040198756 0xc340748abd0f62) (w 0x109c16a875901a6 0x76009800b0046 0x2c06986170139 0x25c35b401f8172)))) (q (q (q (w 0x7c2e1888f0002 0x7c2ed8017003a 0xf6a00bc01d001a 0x7617785550aa6) (w 0x10d43db89b90786 0x83429b8251075a 0x2c009850700aa 0x7e00b80110046)) (q (w 0x83429b82510031 0x2c009850700aa 0x3400b80110046 0x4ac00e4019803e) (w 0x6440a89b90786 0x1541068537075a 0x5c12880110a0e 0x10d400580230026))) (q (q (w 0x11c007400b800e 0x2c00087a70f56 0xac10680368023 0x1ea009c00b0052) (w 0xb3200bc0a30156 0x1e6c3e187c50996 0x1f0c0a2800b0026 0x2c02640138026)) (q (w 0x186409289288033 0x6400780450006 0x7600580130bb6 0x2200bc0171285) (w 0x234056804f00ce 0x117405a84690166 0x743cd87c5090e 0x2600e86dd0016))))) (q (q (q (q (w 0xeb401a82ef0bc9 0x29ac0c780250a6e 0x13ec25585371196 0xac05784650db2) (w 0x4400984fb0036 0x5a004c00b0012 0x1af427983f5002a 0x1b7400587c5091e)) (q (w 0x2600380090023 0x1ed4005802f0f3d 0x1eaa009c00b0012 0x56000800b153a) (w 0xac00bc00b09c1 0x4e0058013002a 0x10200ac03d001d 0x1d4331812308b2))) (q (q (w 0x5405284650d4e 0x440098009001e 0x211c005856c8013 0xeca008c0090172) (w 0xe2c0a58379015a 0x1d41fa845d0112 0x104c00686e10d82 0x2e404c80050022)) (q (w 0x201c00580010012 0x1c00480b90132 0x140400687a0800b 0x400289910a0e) (w 0x6401f80ae8013 0xa14002843513b2 0xf5400b40118052 0x1e42008c0070022)))) (q (q (q (w 0x2c008802b07aa 0x142400d80028027 0x2c00980050f56 0x290c0b640038002) (w 0x2aac235861901d6 0x6c022800300da 0x2c3e287ab0a12 0x4400080050026)) (q (w 0xe7c05981b68007 0x2aac0d4805f016a 0x169418f86dd08ba 0x14001800f090e) (w 0x3c01840158022 0x5600180150022 0x153c487815507b5 0x12ac0c584d50aa2))) (q (q (w 0x4c00280090a6e 0xb2004c537075a 0x243d8822901e6 0x1e9c3bb87b70eb2) (w 0x4c008800f00c2 0xc00a80070002 0x1e449d80828007 0x1b8407586c103da)) (q (w 0xc2cf8aab0352 0xc02c84890016 0x406d8002801f 0x149c26a40018016) (w 0x62c14984350012 0x3c03084ab09fa 0x600280130002 0x1b5c01380a70d71))))))) (q (w 0x3400087b50c2a 0x1d72000c00b0006 0x160058001000e 0x1430a80870085) (w 0x10006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h110 h112 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1073 85),(R u57 Z2080 57),Z3246⟩,⟨Z289,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2411 112),Z3694⟩,⟨(R u16 (R u12 Z566 12) 16),Z1546,(R u56 Z2654 56),Z4003⟩,⟨Z934,(R u100 Z1854 100),(R u57 Z2928 57),Z4102⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2152,Z3321⟩,⟨(R Z404 u80 80),Z1369,(R u112 (R u110 Z2464 110) 112),Z3866⟩,⟨(R u110 Z707 110),(R u79 Z1598 79),(R Z2695 u120 120),Z4024⟩,⟨Z971,(R u101 Z1891 101),(R u121 Z3029 121),Z4141⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),(R Z2220 u108 108),Z3496⟩,⟨(R u12 Z463 12),Z1435,(R Z2588 u122 122),(R Z3917 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2770,Z4045⟩,⟨Z1020,(R u110 (R u101 Z1939 101) 110),Z3105,Z4161⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u112 (R u110 Z2366 110) 112),Z3613⟩,⟨(R u12 Z515 12),Z1496,Z2630,(R Z3960 u14 14)⟩,⟨Z902,Z1782,Z2851,Z4082⟩,⟨Z1041,(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R u121 Z2100 121),Z3260⟩,⟨(R u79 Z334 79),(R Z1336 u122 122),(R u112 (R u79 Z2415 79) 112),Z3752⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2662,Z4008⟩,⟨Z944,(R (R u100 Z1868 100) u108 108),(R u121 Z2937 121),Z4118⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),Z2181,Z3326⟩,⟨(R u1 Z414 1),Z1384,Z2488,(R Z3899 u8 8)⟩,⟨(R Z718 u80 80),(R u32 (R u16 Z1614 16) 32),(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨Z982,(R u101 Z1901 101),(R u121 Z3039 121),Z4146⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R u37 Z2287 37),Z3505⟩,⟨(R u12 Z475 12),(R (R Z1446 u76 76) u96 96),(R Z2593 u122 122),(R Z3944 u14 14)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1735 u36 36),(R Z2803 u120 120),Z4051⟩,⟨Z1024,(R u37 Z1960 37),(R u57 Z3117 57),Z1024⟩⟩,⟨⟨Z173,(R u57 Z1251 57),(R u112 (R u110 Z2370 110) 112),Z3644⟩,⟨(R u12 Z522 12),Z1507,Z2640,Z3984⟩,⟨Z908,(R u100 Z1796 100),(R Z2856 u120 120),Z4088⟩,⟨(R u21 Z1050 21),(R u112 (R u100 Z2042 100) 112),(R u110 Z3198 110),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),Z2112,Z3291⟩,⟨(R u79 Z344 79),(R Z1340 u122 122),Z2420,Z3757⟩,⟨(R u79 Z648 79),Z1566,Z2677,Z4014⟩,⟨Z956,(R u37 Z1875 37),(R u121 Z2941 121),Z4123⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u65 Z441 65),Z1389,Z2541,(R Z3905 u8 8)⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z4034⟩,⟨Z989,(R u37 Z1908 37),Z3052,Z4151⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1200 32) 56),(R u110 (R u101 Z2310 101) 110),Z3522⟩,⟨Z495,(R u21 Z1458 21),Z2613,(R Z3950 u14 14)⟩,⟨Z883,(R u100 Z1752 100),(R u56 Z2813 56),Z4057⟩,⟨Z1029,(R u37 Z1972 37),(R u121 Z3138 121),Z1029⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1271 121),(R u110 Z2374 110),Z3661⟩,⟨(R u79 Z550 79),Z1518,Z2644,Z3991⟩,⟨Z923,(R u100 Z1800 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4092⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),Z3226,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z400 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3820⟩,⟨(R Z669 u69 69),Z1592,(R u100 Z2687 100),Z4018⟩,⟨Z967,(R u37 Z1885 37),(R (R u121 Z2945 121) u122 122),Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2214,Z3488⟩,⟨(R u65 Z450 65),Z1393,Z2560,(R Z3911 u8 8)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 (R u65 Z1692 65) 101),(R u56 Z2765 56),Z4040⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R Z3100 u122 122),Z4157⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1232 u96 96) u120 120),(R u112 (R u110 Z2356 110) 112),Z3560⟩,⟨Z505,(R u85 Z1487 85),(R (R Z2619 u59 59) u179 179),(R Z3955 u14 14)⟩,⟨Z898,Z1757,Z2824,Z4062⟩,⟨Z1037,(R u101 Z1995 101),Z3155,Z1037⟩⟩,⟨⟨Z284,Z1288,Z2399,Z3670⟩,⟨(R u79 Z556 79),Z1536,(R u56 Z2648 56),Z3997⟩,⟨Z927,Z1817,(R u57 Z2924 57),Z4098⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R Z1075 u69 69) 85),Z2086,Z3252⟩,⟨(R Z298 u69 69),Z1325,(R u112 (R u79 Z2412 79) 112),Z3696⟩,⟨(R u12 Z567 12),(R Z1550 u96 96),Z2656,Z4004⟩,⟨Z936,(R (R u100 Z1865 100) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u110 Z2161 110),Z3322⟩,⟨(R Z405 u80 80),Z1372,(R u112 Z2469 112),Z3868⟩,⟨Z714,(R u79 Z1599 79),Z2700,Z4026⟩,⟨Z972,(R u101 Z1894 101),(R u121 Z3036 121),Z4142⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),(R Z2221 u108 108),Z3500⟩,⟨Z469,(R (R Z1441 u76 76) u96 96),(R Z2589 u122 122),(R Z3941 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,Z2778,Z4047⟩,⟨Z1021,(R u110 (R u101 Z1940 101) 110),(R u57 Z3106 57),Z4165⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1242 57),(R u112 (R u110 Z2367 110) 112),Z3632⟩,⟨(R u12 Z516 12),Z1500,Z2636,Z3981⟩,⟨Z903,Z1785,Z2852,Z4083⟩,⟨(R u21 Z1044 21),Z2009,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1081 21),(R u121 Z2102 121),Z3261⟩,⟨(R u79 Z335 79),(R Z1337 u122 122),(R u112 Z2416 112),Z3753⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1558 32),(R u56 Z2665 56),Z4011⟩,⟨Z945,(R (R u100 Z1869 100) u108 108),(R u121 Z2938 121),Z4119⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),Z2188,Z3327⟩,⟨(R u65 Z434 65),Z1385,(R u57 Z2490 57),(R Z3900 u8 8)⟩,⟨(R u79 Z761 79),(R u32 (R u16 Z1620 16) 32),(R u37 (R u21 Z2720 21) 37),Z4031⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4147⟩⟩,⟨⟨(R u65 Z115 65),(R u56 (R u32 Z1191 32) 56),(R u37 Z2290 37),Z3517⟩,⟨Z479,Z1447,Z2594,(R Z3945 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1749 100),Z2806,Z4052⟩,⟨Z1026,(R u37 Z1961 37),(R u57 Z3118 57),Z1026⟩⟩,⟨⟨(R u100 Z174 100),Z1256,(R u112 (R u110 Z2371 110) 112),Z3645⟩,⟨Z528,(R u32 Z1511 32),Z2641,Z3985⟩,⟨Z920,(R u100 Z1797 100),(R u56 Z2862 56),Z4089⟩,⟨(R u21 Z1052 21),(R u100 Z2044 100),Z3199,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),Z2117,(R u112 Z3293 112)⟩,⟨(R u79 Z346 79),Z1341,(R u79 Z2421 79),Z3765⟩,⟨Z651,Z1571,(R u100 Z2681 100),Z4015⟩,⟨Z957,(R u37 Z1876 37),(R u121 Z2942 121),Z4125⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u65 Z443 65),Z1390,Z2547,(R Z3907 u8 8)⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨Z990,(R u37 Z1911 37),Z3085,Z4152⟩⟩,⟨⟨(R u65 Z125 65),Z1214,(R u110 (R u101 Z2311 101) 110),Z3524⟩,⟨Z502,(R u85 Z1475 85),(R (R Z2615 u59 59) u179 179),(R Z3951 u14 14)⟩,⟨Z894,(R u100 Z1753 100),(R u56 Z2814 56),Z4058⟩,⟨Z1032,(R u101 Z1985 101),(R u121 Z3143 121),Z1032⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1274 121),(R u110 Z2380 110),Z3663⟩,⟨(R u79 Z551 79),(R Z1525 u14 14),Z2645,Z3992⟩,⟨Z924,(R u100 Z1801 100),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4093⟩,⟨(R u85 Z1061 85),(R u112 Z2052 112),Z3227,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3317⟩,⟨(R Z401 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3823⟩,⟨Z702,(R u79 Z1595 79),Z2688,Z4020⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R u121 Z3026 121),Z4130⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R Z2217 u108 108),Z3491⟩,⟨Z455,Z1422,(R (R Z2562 u58 58) u178 178),(R Z3913 u8 8)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 (R u65 Z1698 65) 101),(R u56 Z2766 56),Z4042⟩,⟨(R (R Z1015 u28 28) u148 148),(R u110 (R u101 Z1936 101) 110),(R (R Z3101 u108 108) u122 122),Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1233 u96 96) u120 120),(R u112 (R u110 Z2358 110) 112),Z3561⟩,⟨(R Z506 u76 76),(R u85 Z1488 85),(R (R Z2620 u59 59) u179 179),(R Z3956 u14 14)⟩,⟨Z899,Z1758,Z2832,Z4063⟩,⟨Z1038,(R u101 Z1996 101),Z3158,Z1038⟩⟩,⟨⟨Z285,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2404 u15 15) u48 48),Z3689⟩,⟨(R u79 Z557 79),Z1543,Z2649,Z3998⟩,⟨Z929,(R u100 Z1845 100),(R u57 Z2925 57),Z4099⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u121 Z2093 121),Z3258⟩,⟨(R u79 Z331 79),Z1328,(R u112 Z2413 112),Z3703⟩,⟨(R u16 (R u12 Z570 12) 16),Z1553,(R u56 Z2658 56),Z4006⟩,⟨Z941,(R (R u100 Z1866 100) u108 108),(R u121 Z2935 121),Z4116⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R (R Z2167 u108 108) u122 122),Z3323⟩,⟨Z406,Z1373,(R u112 (R u110 Z2475 110) 112),Z3872⟩,⟨(R u110 Z715 110),(R Z1601 u96 96),(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨Z980,(R u101 Z1895 101),(R u121 Z3037 121),Z4143⟩⟩,⟨⟨(R u1 Z102 1),Z1180,Z2222,Z3501⟩,⟨(R u12 Z473 12),(R (R Z1443 u76 76) u96 96),(R Z2591 u122 122),(R Z3942 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,Z2797,Z4048⟩,⟨Z1022,(R u101 Z1941 101),(R u57 Z3111 57),Z4166⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1245 57),(R u112 (R u110 Z2368 110) 112),Z3635⟩,⟨(R u12 Z520 12),(R u32 Z1501 32),Z2637,Z3982⟩,⟨Z904,(R Z1787 u36 36),(R Z2853 u120 120),Z4084⟩,⟨(R u21 Z1046 21),Z2011,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u121 Z2106 121),Z3262⟩,⟨Z336,(R Z1338 u122 122),(R u112 (R u79 Z2417 79) 112),Z3755⟩,⟨(R u79 Z645 79),(R u32 Z1560 32),Z2675,Z4012⟩,⟨Z946,(R (R u100 Z1870 100) u108 108),(R u121 Z2939 121),Z4121⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u65 Z437 65),Z1387,Z2511,(R Z3901 u8 8)⟩,⟨(R u79 Z764 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4032⟩,⟨Z985,Z1905,(R u121 Z3041 121),Z4148⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),(R (R Z2299 u46 46) u173 173),Z3519⟩,⟨Z491,(R u21 Z1449 21),Z2604,(R Z3947 u14 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1750 100),(R u56 Z2811 56),Z4054⟩,⟨Z1027,(R u37 Z1969 37),Z3129,Z1027⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1265 121),(R u110 Z2372 110),Z3649⟩,⟨Z532,(R u32 Z1513 32),Z2642,Z3986⟩,⟨Z921,(R u100 Z1798 100),(R u56 Z2863 56),Z4090⟩,⟨(R u21 Z1057 21),(R u112 Z2046 112),(R Z3206 u122 122),(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1105 85),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u112 Z3296 112)⟩,⟨(R Z349 u69 69),Z1352,(R u79 Z2424 79),Z3774⟩,⟨(R u79 Z656 79),(R Z1579 u15 15),Z2682,Z4016⟩,⟨Z959,(R u37 Z1879 37),(R u121 Z2943 121),Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R (R Z2196 u59 59) u171 171),Z3428⟩,⟨(R u65 Z446 65),Z1391,Z2548,(R Z3908 u8 8)⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R u1 Z1677 1) 37),Z2753,Z4037⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),Z3096,Z4153⟩⟩,⟨⟨(R u65 Z126 65),Z1220,(R u101 Z2316 101),Z3525⟩,⟨Z503,(R u85 Z1482 85),(R (R Z2616 u59 59) u179 179),(R Z3953 u14 14)⟩,⟨Z896,(R u100 Z1754 100),(R u56 Z2815 56),Z4059⟩,⟨Z1033,(R u101 Z1986 101),(R u121 Z3144 121),Z1033⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1277 121),Z2382,Z3665⟩,⟨Z554,Z1532,Z2646,Z3995⟩,⟨Z925,Z1808,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4094⟩,⟨(R u85 Z1062 85),(R u112 (R u100 Z2055 100) 112),Z3231,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3318⟩,⟨Z402,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3825⟩,⟨Z703,(R u79 Z1596 79),(R u100 Z2689 100),Z4021⟩,⟨Z969,(R u101 Z1889 101),(R u121 Z3027 121),Z4131⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R Z2218 u108 108),Z3493⟩,⟨Z459,Z1424,(R (R Z2563 u58 58) u178 178),(R Z3915 u8 8)⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1703 65) 101),(R u56 Z2767 56),Z4043⟩,⟨Z1016,(R u101 Z1937 101),(R (R Z3102 u108 108) u122 122),Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1234 u96 96) u120 120),(R u112 (R u110 Z2359 110) 112),Z3602⟩,⟨(R Z507 u76 76),(R u85 Z1490 85),Z2626,(R Z3958 u14 14)⟩,⟨Z900,Z1763,Z2849,Z4064⟩,⟨Z1039,(R u101 Z1997 101),Z3167,Z1039⟩⟩,⟨⟨Z287,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2406 u15 15) u48 48),Z3690⟩,⟨Z558,Z1544,Z2651,Z4001⟩,⟨Z930,(R u100 Z1847 100),(R u57 Z2926 57),Z4100⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R u121 Z2096 121),Z3259⟩,⟨Z333,Z1331,(R u112 Z2414 112),Z3750⟩,⟨(R u16 (R u12 Z576 12) 16),(R u32 Z1554 32),(R u56 Z2660 56),Z4007⟩,⟨Z943,(R u100 Z1867 100),(R u121 Z2936 121),Z4117⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),Z2170,Z3325⟩,⟨(R u1 Z408 1),Z1375,(R u112 (R (R Z2486 u80 80) u108 108) 112),(R (R Z3896 u8 8) u14 14)⟩,⟨(R u110 Z717 110),(R u32 (R u16 Z1609 16) 32),(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨Z981,(R u101 Z1898 101),(R u121 Z3038 121),Z4145⟩⟩,⟨⟨(R u1 Z103 1),Z1182,Z2276,Z3503⟩,⟨(R u12 Z474 12),(R (R Z1445 u76 76) u96 96),(R Z2592 u122 122),(R Z3943 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1734 u36 36),Z2798,Z4049⟩,⟨Z1023,(R u37 Z1959 37),(R u57 Z3112 57),Z4167⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u57 Z1248 57),(R u112 (R u110 Z2369 110) 112),Z3641⟩,⟨(R u12 Z521 12),(R u32 Z1504 32),Z2639,Z3983⟩,⟨Z906,(R Z1788 u36 36),(R Z2855 u120 120),Z4087⟩,⟨(R u21 Z1048 21),(R (R (R Z2033 u8 8) u36 36) u48 48),Z3193,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u121 Z2109 121),Z3263⟩,⟨(R u79 Z343 79),(R Z1339 u122 122),(R u112 (R u79 Z2418 79) 112),Z3756⟩,⟨(R u79 Z647 79),(R u32 Z1562 32),(R u100 Z2676 100),Z4013⟩,⟨Z954,(R u37 Z1873 37),(R u121 Z2940 121),Z4122⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u65 Z440 65),Z1388,(R u121 Z2516 121),(R Z3902 u8 8)⟩,⟨(R u79 Z767 79),Z1659,(R u101 (R u85 Z2742 85) 101),Z4033⟩,⟨Z988,(R u37 Z1906 37),Z3050,Z4149⟩⟩,⟨⟨(R u65 Z117 65),(R u56 (R u32 Z1197 32) 56),(R u110 (R u101 Z2304 101) 110),Z3521⟩,⟨Z492,(R u21 Z1452 21),Z2610,(R Z3948 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1751 100),(R u56 Z2812 56),Z4055⟩,⟨Z1028,(R u37 Z1970 37),(R u121 Z3132 121),Z1028⟩⟩,⟨⟨Z179,(R u121 Z1268 121),(R u110 Z2373 110),Z3651⟩,⟨(R Z538 u15 15),(R u32 Z1515 32),Z2643,Z3990⟩,⟨Z922,(R u100 Z1799 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4091⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 (R u100 Z2048 100) 112),Z3211,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u112 Z3302 112)⟩,⟨Z392,Z1358,Z2425,Z3817⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),(R u100 Z2683 100),Z4017⟩,⟨Z962,(R u37 Z1880 37),(R u121 Z2944 121),Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1158 85),Z2213,Z3445⟩,⟨(R u65 Z447 65),Z1392,Z2551,(R Z3910 u8 8)⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),Z4039⟩,⟨(R (R Z1013 u28 28) u148 148),(R u110 (R u101 Z1933 101) 110),(R (R Z3099 u108 108) u122 122),Z4156⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1230 u96 96) u120 120),(R u101 Z2320 101),Z3559⟩,⟨Z504,(R u85 Z1484 85),(R (R Z2618 u59 59) u179 179),(R Z3954 u14 14)⟩,⟨Z897,Z1755,Z2823,Z4060⟩,⟨Z1036,(R u101 Z1987 101),(R u121 Z3150 121),Z1036⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1280 121),Z2394,Z3668⟩,⟨(R u79 Z555 79),Z1533,Z2647,Z3996⟩,⟨Z926,Z1811,(R u57 Z2923 57),Z4097⟩,⟨(R u85 Z1064 85),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1110 85),(R u110 Z2148 110),Z3319⟩,⟨(R Z403 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u112 (R u110 Z2463 110) 112),Z3854⟩,⟨(R u110 Z706 110),Z1597,(R u100 Z2693 100),Z4023⟩,⟨Z970,(R u101 Z1890 101),(R u121 Z3028 121),Z4132⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R Z2219 u108 108),Z3495⟩,⟨(R u12 Z462 12),Z1429,(R (R Z2565 u58 58) u178 178),(R Z3916 u8 8)⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R u56 Z2768 56),Z4044⟩,⟨Z1017,(R u101 Z1938 101),(R (R Z3104 u108 108) u122 122),Z4160⟩⟩,⟨⟨Z139,Z1235,(R u110 Z2362 110),Z3610⟩,⟨Z512,(R u85 Z1493 85),Z2627,(R Z3959 u14 14)⟩,⟨Z901,Z1765,Z2850,Z4081⟩,⟨Z1040,(R u101 Z1998 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z1040⟩⟩,⟨⟨Z288,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2409 112),Z3691⟩,⟨(R Z562 u76 76),Z1545,(R u56 Z2652 56),Z4002⟩,⟨Z932,(R u100 Z1848 100),(R u57 Z2927 57),Z4101⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),Z3239,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
