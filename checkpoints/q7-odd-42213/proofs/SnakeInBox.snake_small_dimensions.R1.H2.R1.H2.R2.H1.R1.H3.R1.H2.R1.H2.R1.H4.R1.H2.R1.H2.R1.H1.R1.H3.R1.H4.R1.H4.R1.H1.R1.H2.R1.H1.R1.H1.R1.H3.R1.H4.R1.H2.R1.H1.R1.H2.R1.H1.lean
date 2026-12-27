import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2744009 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 15101305051) (lf 3178765)) (node (lf 7674638256168252850312) (lf 69823350956079) (lf 57731139018789) (lf 3342663)) (node (lf 55528894275589) (lf 1044953874094915720) (lf 69826438291503) (lf 123157382692916)) (node (lf 4094009381) (lf 1712273) (lf 8523833403) (lf 4094009381))) (node (node (lf 11074084997) (lf 3355754518) (lf 69825498701915) (lf 3277083)) (node (lf 14295408787) (lf 35738221944865) (lf 61029942616135) (lf 3277151)) (node (lf 25841275035655) (lf 5167947789) (lf 16040960177) (lf 123159664394326)) (node (lf 7449485359) (lf 50583239802948) (lf 68726725247036) (lf 7449485359))) (node (node (lf 11208351879) (lf 1548349) (lf 17114603743) (lf 3227943)) (node (lf 1532059) (lf 55531042021381) (lf 7047274597) (lf 3211631)) (node (lf 57727112241189) (lf 7449747535) (lf 679987) (lf 57727112241189)) (node (lf 1450033) (lf 47834259308566) (lf 69827176415294) (lf 1450033))) (node (node (lf 13758505101) (lf 16980091067) (lf 123710025212065) (lf 3244351)) (node (lf 158336117121040) (lf 15503843527) (lf 68726792429645) (lf 1474612)) (node (lf 128105521160357) (lf 53331750412305) (lf 1728691) (lf 128105521160357)) (node (lf 12953460909) (lf 6376087635) (lf 17249050817) (lf 12953460909)))) (node (node (node (lf 1106053) (lf 6936804533563976614036) (lf 123709890928845) (lf 3244303)) (node (lf 3422724115) (lf 12953575611) (lf 468429893160960036) (lf 3260747)) (node (lf 99517413531813) (lf 745549) (lf 17114718439) (lf 139650057355316)) (node (lf 7315365933) (lf 6107603027) (lf 16980598971) (lf 7315365933))) (node (node (lf 13221666949) (lf 12416614568) (lf 69825364451415) (lf 3211553)) (node (lf 14295670933) (lf 35738154827808) (lf 61029808136231) (lf 3162467)) (node (lf 56627600613383) (lf 14832771277) (lf 15906513073) (lf 125359358771296)) (node (lf 4228243471) (lf 121510599237781) (lf 9445872513900345131228) (lf 4228243471))) (node (node (lf 1122313) (lf 35738221977645) (lf 140202699579599) (lf 3195179)) (node (lf 990895282853200020) (lf 15369609413) (lf 1621353597059760168) (lf 3342703)) (node (lf 57727649128485) (lf 7449862223) (lf 2007267) (lf 57727649128485)) (node (lf 35737416605737) (lf 9076798002144061571222) (lf 9445881521099734106302) (lf 35737416605737))) (node (node (lf 9731956871) (lf 12953559213) (lf 9445746397716005126304) (lf 3350935)) (node (lf 1843361) (lf 15503777927) (lf 16980484325) (lf 1835104)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 16980549813) (lf 8560118009301034123400)) (node (lf 11879653521) (lf 9224371956933029675162) (lf 3162371) (lf 11879653521)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 15101305037) (lf 3293461)) (node (lf 3025491222364862709779) (lf 17114341567) (lf 9003074085041039229124) (lf 3293521)) (node (lf 125905424130181) (lf 1794255) (lf 17114718383) (lf 125357211287616)) (node (lf 12684992677) (lf 14430150867) (lf 2072701) (lf 12684992677))) (node (node (lf 1543577607) (lf 8254890043) (lf 123710025195735) (lf 3326241)) (node (lf 5838659591) (lf 7121298999747529801888) (lf 495453140528185382) (lf 3342691)) (node (lf 96218610196615) (lf 13758931085) (lf 1153052362329948336) (lf 126459138850916)) (node (lf 11879702695) (lf 9003002018649834406036) (lf 9335178535360133824700) (lf 11879702695))) (node (node (lf 9731907719) (lf 11658630518499585720364) (lf 1843297) (lf 3326251)) (node (lf 14966595739) (lf 125908377182341) (lf 1908967) (lf 3219847)) (node (lf 468400752277372936) (lf 14027448519) (lf 2023651) (lf 468400752277372936)) (node (lf 11215908654132681342992) (lf 123709622509781) (lf 9408965512754617893054) (lf 11215908654132681342992))) (node (node (lf 13892706439) (lf 139100905971885) (lf 6913040483) (lf 3260741)) (node (lf 15101075617) (lf 14564335815) (lf 16980484269) (lf 2080894)) (node (lf 483375) (lf 14027448465) (lf 17114783975) (lf 483375)) (node (lf 3557187603) (lf 68725718605909) (lf 3252619) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 3422871575) (lf 16980353237) (lf 3326231)) (node (lf 46732801122309) (lf 1581121) (lf 9003074083391570215076) (lf 3277149)) (node (lf 810742502202318980) (lf 6241787981) (lf 1144045712428351662) (lf 123159530176596)) (node (lf 15906218125) (lf 14430134419) (lf 68727664902236) (lf 15906218125))) (node (node (lf 4765048839) (lf 12819341499) (lf 140202833862871) (lf 3260709)) (node (lf 155035032051730) (lf 9445602264933327044768) (lf 8781695141208057757862) (lf 3178861)) (node (lf 126455515504774) (lf 8707854109071898083468) (lf 1007699) (lf 139653412798566)) (node (lf 11745419407) (lf 1761367) (lf 69827243532351) (lf 11745419407))) (node (node (lf 11342585993) (lf 12953559227) (lf 436900847076114464) (lf 3178813)) (node (lf 999903581619536014) (lf 56630687883271) (lf 15638241449) (lf 117657408552976)) (node (lf 92919941079177) (lf 16040845519) (lf 2056403) (lf 92919941079177)) (node (lf 12953460911) (lf 123159866687700) (lf 17249067233) (lf 12953460911))) (node (node (lf 2951623176328392572936) (lf 4362592315) (lf 59930162520133) (lf 3211591)) (node (lf 29139809902597) (lf 14564335753) (lf 139104127393965) (lf 123156577386536)) (node (lf 1417261) (lf 15101206733) (lf 8523849851) (lf 1417261)) (node (lf 12148170899) (lf 68725718556749) (lf 3350935) (lf 12148170899))))) (node (node (node (node (lf 155653) (lf 32988906012692) (lf 139103053766869) (lf 3244301)) (node (lf 7674638256168252833928) (lf 8523341883) (lf 59930162274341) (lf 3162443)) (node (lf 10773132750418941878276) (lf 1044953874766020744) (lf 1648386740300070990) (lf 125356405981236)) (node (lf 3020201997) (lf 15101206673) (lf 13946306041455445753914) (lf 3020201997))) (node (node (lf 13221568645) (lf 4161060886) (lf 53332690001999) (lf 3293467)) (node (lf 117110136283283) (lf 35738289143856) (lf 57731273252903) (lf 3293535)) (node (lf 56628003282983) (lf 7315628109) (lf 17248919785) (lf 125358687682646)) (node (lf 4228243495) (lf 50583239802900) (lf 139105067180253) (lf 4228243495))) (node (node (lf 11208417415) (lf 35738222026805) (lf 140202699612375) (lf 3309863)) (node (lf 1794203) (lf 1459212463857246212) (lf 57731273498665) (lf 3244399)) (node (lf 26940786663433) (lf 6375989319) (lf 67076786634802) (lf 26940786663433)) (node (lf 35737416622121) (lf 51682885550102) (lf 69826371108926) (lf 35737416622121))) (node (node (lf 11610988677) (lf 106115557138605) (lf 9445746397716005191888) (lf 3277119)) (node (lf 158336117375009) (lf 13893165191) (lf 68726792429613) (lf 1572928)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 9224480056518695862450) (lf 8560118009301034123428)) (node (lf 11879686289) (lf 8255168603) (lf 141304224555201) (lf 11879686289)))) (node (node (node (lf 1204359) (lf 9002857885867424759972) (lf 139103322218709) (lf 3178773)) (node (lf 5570207763) (lf 140200686117051) (lf 486444291670442020) (lf 3293515)) (node (lf 125905692598437) (lf 745551) (lf 16040911055) (lf 116561118134336)) (node (lf 11879686309) (lf 5704933395) (lf 17114816731) (lf 11879686309))) (node (node (lf 13221798021) (lf 12886417576) (lf 69825364418639) (lf 3244321)) (node (lf 117110136283269) (lf 106115691389105) (lf 495453140528414790) (lf 3195235)) (node (lf 6912598055) (lf 15906513101) (lf 1153052362330144976) (lf 126458870415456)) (node (lf 7449600047) (lf 121510330671253) (lf 9445872513900345131196) (lf 7449600047))) (node (node (lf 22541129293831) (lf 68723839311925) (lf 14967038159) (lf 3244331)) (node (lf 990895282853200012) (lf 15369674949) (lf 15638257893) (lf 3252619)) (node (lf 216195324652584968) (lf 6375989263) (lf 2007251) (lf 216195324652584968)) (node (lf 26941055115281) (lf 9076770979996205891734) (lf 9445881521099733975230) (lf 26941055115281))) (node (node (lf 11745239183) (lf 139101174472877) (lf 9445746397715736690848) (lf 3178821)) (node (lf 12953329809) (lf 127008023109831) (lf 15906676941) (lf 1867876)) (node (lf 8560118009301034107016) (lf 1712335) (lf 16443547861) (lf 8560118009301034107016)) (node (lf 1466419) (lf 1810525) (lf 3187075) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 16980386013) (lf 3326229)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 9003074085041039229092) (lf 3342673)) (node (lf 99517413499013) (lf 14631420108) (lf 16040714415) (lf 126456722931776)) (node (lf 11611185293) (lf 14698586323) (lf 68727732019293) (lf 11611185293))) (node (node (lf 4764803079) (lf 4228341787) (lf 140202833862875) (lf 3178789)) (node (lf 1252047976952643590) (lf 9445602264933595545776) (lf 495452590436827174) (lf 3178857)) (node (lf 127005338443943) (lf 15906611405) (lf 1153052362061512880) (lf 138553766936676)) (node (lf 12819243183) (lf 9002984002601856041108) (lf 9445872510601273245884) (lf 12819243183))) (node (node (lf 11342520455) (lf 11658900736126696767532) (lf 53332690051105) (lf 3178801)) (node (lf 999887088542466190) (lf 1026937276964839556) (lf 15638257833) (lf 3309947)) (node (lf 468400752277356552) (lf 14966989007) (lf 2023635) (lf 468400752277356552)) (node (lf 106114751783081) (lf 14564384981) (lf 17249067261) (lf 106114751783081))) (node (node (lf 927837190414786694) (lf 16980091061) (lf 194620404039779) (lf 3293509)) (node (lf 1351717) (lf 14027382921) (lf 15906480301) (lf 98967321215016)) (node (lf 163831125229612) (lf 15101206733) (lf 17114783959) (lf 163831125229612)) (node (lf 483379) (lf 53332555767885) (lf 3260675) (lf 483379)))) (node (node (node (lf 4630683653) (lf 4228177943) (lf 16980353229) (lf 3162395)) (node (lf 1243022085866012676) (lf 35738356260913) (lf 9003074085041038983332) (lf 3342685)) (node (lf 1026915284316102788) (lf 7315529805) (lf 16040960233) (lf 125358553464916)) (node (lf 1433647) (lf 14698569875) (lf 68727664902204) (lf 1433647))) (node (node (lf 10134560903) (lf 12685107355) (lf 15101321431) (lf 3309861)) (node (lf 155037179535378) (lf 9445602263833815416992) (lf 9076843046387410583718) (lf 3244397)) (node (lf 1384489) (lf 1695823) (lf 1007667) (lf 139654889193596)) (node (lf 16040583343) (lf 52232641372183) (lf 69826438225983) (lf 16040583343))) (node (node (lf 1207006484530044932) (lf 139101174472891) (lf 53332622934048) (lf 3244349)) (node (lf 1318945) (lf 1468220762757849094) (lf 15638241449) (lf 125353990062096)) (node (lf 101716705222823) (lf 16040714383) (lf 2056371) (lf 101716705222823)) (node (lf 11879702673) (lf 1794139) (lf 17249067201) (lf 11879702673))) (node (node (lf 2951695233922430500872) (lf 69823350956091) (lf 59930162520101) (lf 3227975)) (node (lf 55528894308389) (lf 1044953874766020804) (lf 1135037413527748780) (lf 126455112319016)) (node (lf 3288703013) (lf 14027432081) (lf 8389615707) (lf 3288703013)) (node (lf 12550824083) (lf 12839492374438441861196) (lf 3178761) (lf 12550824083))))) (node (node (node (node (lf 155655) (lf 29140413874196) (lf 14832853205) (lf 3326221)) (node (lf 1204243) (lf 8523341871) (lf 486445941139456068) (lf 3195211)) (node (lf 10773348923201055662084) (lf 1044953874766004360) (lf 1648378493358686254) (lf 126455917625396)) (node (lf 7315234853) (lf 1728595) (lf 17114833147) (lf 7315234853))) (node (node (lf 11074117765) (lf 106115288703145) (lf 69825498701911) (lf 3326235)) (node (lf 12147925125) (lf 35738289143840) (lf 61029808365639) (lf 3318163)) (node (lf 2751782919) (lf 6241755149) (lf 15906709681) (lf 126458199326806)) (node (lf 3154436111) (lf 46734747664404) (lf 141304224522429) (lf 3154436111))) (node (node (lf 13356032135) (lf 68723839311931) (lf 14967070935) (lf 3326247)) (node (lf 14698111123) (lf 1459221259950268420) (lf 7047274537) (lf 3285391)) (node (lf 57727649128487) (lf 7449731143) (lf 2023669) (lf 57727649128487)) (node (lf 26941189333009) (lf 9076798002144061571270) (lf 572024230268092478) (lf 26941189333009))) (node (node (lf 918828891648401540) (lf 12953559221) (lf 8302034753247350751392) (lf 3309887)) (node (lf 1319057) (lf 15503909063) (lf 1639370194458083372) (lf 1736788)) (node (lf 8560081976655523119240) (lf 1513262256791076940) (lf 16980549861) (lf 8560081976655523119240)) (node (lf 106114751733905) (lf 4501428942933745877018) (lf 17248821441) (lf 106114751733905)))) (node (node (node (lf 9798992004) (lf 9002857885867424759956) (lf 15101305045) (lf 3227925)) (node (lf 1812127763) (lf 12953575599) (lf 486445941139210276) (lf 3342667)) (node (lf 99517145063557) (lf 181425459019852) (lf 16040911023) (lf 117660629778496)) (node (lf 12685025453) (lf 6107619411) (lf 17114816699) (lf 12685025453))) (node (node (lf 7231862348606289805445) (lf 4228358203) (lf 12913288357932669026382) (lf 3277089)) (node (lf 1237015) (lf 106115691389089) (lf 495453140528414758) (lf 3228003)) (node (lf 6912532487) (lf 14832738501) (lf 1153052362330144944) (lf 138553498501216)) (node (lf 7449468943) (lf 9003002018649834406084) (lf 9445872513900345000124) (lf 7449468943))) (node (node (lf 1188959098322862084) (lf 68723839311917) (lf 17114587351) (lf 3260715)) (node (lf 990895282450497676) (lf 14295801989) (lf 15638257893) (lf 3187075)) (node (lf 468400752277372964) (lf 7449731087) (lf 2007219) (lf 468400752277372964)) (node (lf 35737416605713) (lf 9076798002144061472918) (lf 9445881521099197104318) (lf 35737416605713))) (node (node (lf 13892722831) (lf 16980123837) (lf 9445746396616225063072) (lf 3195205)) (node (lf 15101075617) (lf 1035945575865442438) (lf 15906676909) (lf 1884262)) (node (lf 385069) (lf 14027448465) (lf 16443547829) (lf 385069)) (node (lf 434227) (lf 53332555817045) (lf 3195139) (lf 434227)))) (node (node (node (lf 4630585349) (lf 4228276263) (lf 139103053717709) (lf 3211543)) (node (lf 1220629) (lf 17114325167) (lf 8707908163813707907236) (lf 3178845)) (node (lf 125906229502117) (lf 1679437) (lf 140203773452495) (lf 138551351017536)) (node (lf 15906218149) (lf 14295916691) (lf 68727731888189) (lf 15906218149))) (node (node (lf 2617434119) (lf 8254906427) (lf 15101321435) (lf 3195173)) (node (lf 14429642899) (lf 9445602264933595545760) (lf 9076870068535266394310) (lf 3211625)) (node (lf 127004935774343) (lf 14832738445) (lf 1153051262549885104) (lf 139653278580836)) (node (lf 16040468655) (lf 9003002017000365523092) (lf 2089087) (lf 16040468655))) (node (node (lf 9731907717) (lf 11658900734477227950124) (lf 53332689952801) (lf 3244337)) (node (lf 999903581619568790) (lf 1630279) (lf 15638257833) (lf 3342715)) (node (lf 97318121824421) (lf 16040730831) (lf 2023603) (lf 97318121824421)) (node (lf 97318524493969) (lf 15101272279) (lf 141304359002337) (lf 97318524493969))) (node (node (lf 1187857) (lf 16980091053) (lf 15504023779) (lf 3342661)) (node (lf 29140078370853) (lf 14564335813) (lf 139104127590605) (lf 105564391079976)) (node (lf 1532077) (lf 1712333) (lf 16577781975) (lf 1532077)) (node (lf 417811) (lf 68725987057749) (lf 3293443) (lf 417811)))) (node (node (node (lf 4630814725) (lf 4161159206) (lf 1826911) (lf 3195163)) (node (lf 1243039678052057092) (lf 35738356260897) (lf 1892455) (lf 3211615)) (node (lf 1368103) (lf 6241755205) (lf 17248936173) (lf 126458065109076)) (node (lf 3288719399) (lf 1744981) (lf 68727664771132) (lf 3288719399))) (node (node (lf 11208302727) (lf 12819325083) (lf 140202833862863) (lf 3326245)) (node (lf 155037179789339) (lf 1613893) (lf 9076870068535266164902) (lf 3309933)) (node (lf 26940786663461) (lf 5436465223) (lf 811091) (lf 26940786663461)) (node (lf 16040452239) (lf 51682885648454) (lf 69827176546398) (lf 16040452239))) (node (node (lf 9731940485) (lf 12685107381) (lf 53332622835744) (lf 3326269)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 1908905) (lf 126453501706256)) (node (lf 101716705222821) (lf 8781650092566125265038) (lf 1859795) (lf 101716705222821)) (node (lf 106114751766697) (lf 6376104027) (lf 141304358772929) (lf 106114751766697))) (node (node (lf 2951695242168969052172) (lf 4362592303) (lf 55531981545509) (lf 3260743)) (node (lf 55528088969221) (lf 972891882010476680) (lf 1957999) (lf 139649252048936)) (node (lf 4094042157) (lf 1843409) (lf 8389615675) (lf 4094042157)) (node (lf 1482805) (lf 123709890978005) (lf 3211529) (lf 1482805))))) (node (node (node (node (lf 141838207991812) (lf 32988905898004) (lf 16980353243) (lf 3211535)) (node (lf 1543675923) (lf 11732696719620923932718) (lf 486445941139456036) (lf 3244363)) (node (lf 10773348927599370608644) (lf 647245) (lf 1648386740299874350) (lf 138550545711156)) (node (lf 4094009357) (lf 5839167571) (lf 16980599003) (lf 4094009357))) (node (node (lf 11074183301) (lf 12886417588) (lf 69825498701903) (lf 3178785)) (node (lf 14295408773) (lf 35738289045536) (lf 56631493189671) (lf 3342687)) (node (lf 6912548903) (lf 14027432133) (lf 17248919761) (lf 138552827412566)) (node (lf 7449468967) (lf 50583239688212) (lf 139104127525053) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 68723570860085) (lf 17114587355) (lf 3162411)) (node (lf 846764701211852940) (lf 14295867589) (lf 7047258153) (lf 3309935)) (node (lf 26940786647049) (lf 5302181903) (lf 2056437) (lf 26940786647049)) (node (lf 35737416622097) (lf 8191327264458147414166) (lf 9445881521099734106334) (lf 35737416622097))) (node (node (lf 1216014783430647814) (lf 139101174472885) (lf 9445746397716005191840) (lf 3326271)) (node (lf 1581217) (lf 14430036103) (lf 1639378441399271468) (lf 1753174)) (node (lf 8560118005452542083208) (lf 1513254010252525584) (lf 16980549845) (lf 8560118005452542083208)) (node (lf 12953460905) (lf 14967087323) (lf 1157564759124213952) (lf 12953460905)))) (node (node (node (lf 1089541) (lf 9002839869819446395028) (lf 139103322218701) (lf 3277077)) (node (lf 3422740499) (lf 140200686117039) (lf 130307497435301) (lf 3211601)) (node (lf 125906229469349) (lf 1695949) (lf 17114718415) (lf 123158187999296)) (node (lf 15906250925) (lf 5839151123) (lf 16846119099) (lf 15906250925))) (node (node (lf 1105927) (lf 4094124083) (lf 12913288357382577635406) (lf 3293473)) (node (lf 5838659603) (lf 141300197744825) (lf 468430992672604198) (lf 3309923)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 1071986469257216176) (lf 139653010145376)) (node (lf 4058562945784431820814) (lf 8117540287063797563540) (lf 9445872513899808129212) (lf 4058562945784431820814))) (node (node (lf 1188972292462395396) (lf 68723570810925) (lf 17114587343) (lf 3309867)) (node (lf 990895282853150860) (lf 15369543813) (lf 128108608659625) (lf 3195259)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 2056439) (lf 468396903785332744)) (node (lf 35737416572945) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 35737416572945))) (node (node (lf 11745222791) (lf 12685058221) (lf 1859683) (lf 3227973)) (node (lf 15100813457) (lf 14564253893) (lf 16980484301) (lf 2064508)) (node (lf 483373) (lf 15101206735) (lf 16443416757) (lf 483373)) (node (lf 3959857203) (lf 68725987057755) (lf 3227907) (lf 3959857203)))) (node (node (node (lf 1409392645) (lf 4228276247) (lf 14832804045) (lf 3277079)) (node (lf 46732801122323) (lf 1144019871287689390) (lf 9003056068993060733092) (lf 3244381)) (node (lf 125906229436549) (lf 5436448837) (lf 140203773452463) (lf 139650862661696)) (node (lf 15906349229) (lf 14698602707) (lf 68726792364093) (lf 15906349229))) (node (node (lf 4764917767) (lf 4501284810151336230938) (lf 123710025162959) (lf 3227941)) (node (lf 14429642887) (lf 9445602264933595480224) (lf 9076870068535266394278) (lf 3342697)) (node (lf 95668787273862) (lf 15906480269) (lf 1007715) (lf 138553901154406)) (node (lf 12819226791) (lf 9003002018649834291348) (lf 69827243663455) (lf 12819226791))) (node (node (lf 11342520453) (lf 11658900736126696718380) (lf 53332622934096) (lf 3260721)) (node (lf 999903581619568782) (lf 56630687948871) (lf 1908965) (lf 1179664)) (node (lf 101716168335525) (lf 13893165199) (lf 2056419) (lf 101716168335525)) (node (lf 11879702697) (lf 15101272277) (lf 141304359002305) (lf 11879702697))) (node (node (lf 26940249612297) (lf 1564735) (lf 1876069) (lf 3162439)) (node (lf 55528357437477) (lf 14027366537) (lf 139104127590573) (lf 117659019165736)) (node (lf 12483674284) (lf 14027432081) (lf 2056315) (lf 12483674284)) (node (lf 12550840499) (lf 68725987057741) (lf 3326211) (lf 12550840499)))) (node (node (node (lf 10000343173) (lf 4161159190) (lf 53332690034775) (lf 3244315)) (node (lf 12147925139) (lf 35738356162593) (lf 61029942616163) (lf 3244383)) (node (lf 3154452519) (lf 7315497029) (lf 16040960209) (lf 139652204838996)) (node (lf 4228259887) (lf 51132995510293) (lf 563017030879117372) (lf 4228259887))) (node (node (lf 13355786375) (lf 9224227824150620029082) (lf 15101321423) (lf 3211559)) (node (lf 1269907) (lf 55531042086981) (lf 1908841) (lf 3342701)) (node (lf 22542605918217) (lf 6376005711) (lf 811059) (lf 22542605918217)) (node (lf 8781505959783715618958) (lf 51682885648406) (lf 69827176546366) (lf 8781505959783715618958))) (node (node (lf 11611021453) (lf 139100906021045) (lf 53332488618016) (lf 3211583)) (node (lf 158333969637392) (lf 14430101703) (lf 1941613) (lf 1376296)) (node (lf 101716168319113) (lf 1712209) (lf 1859763) (lf 101716168319113)) (node (lf 11879686313) (lf 8255152219) (lf 17249050849) (lf 11879686313))) (node (node (lf 7674566190327676371080) (lf 8523358271) (lf 59930430971973) (lf 3293511)) (node (lf 55528894341157) (lf 1044949476048404616) (lf 69826438291535) (lf 105565196386356)) (node (lf 7315267629) (lf 15101206673) (lf 8523833435) (lf 7315267629)) (node (lf 33538661720085) (lf 139103322218715) (lf 3227913) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf616b84230779 0x826104854d0425 0x44e052811304de 0xefa109c5790b81) (w 0x14e41d0473f870e 0xa3c0bb47418b32 0x14e42e0428b8516 0x16cc2a385ae851f)) (q (w 0x15cc22483c48b5f 0x12bc29f82208b67 0x12542a4849a8e87 0xa1408f821c892b) (w 0x18cc325810502e6 0x17a42f785eb0be2 0x157c25b449b800e 0x15642e347458aaa))) (q (q (w 0x14ec10f47478aa6 0x1d2e2a083be8e93 0xebe1db854b075d 0x87a1dbc5590761) (w 0x16142d4474d83da 0xe1c1d1474f8ace 0x1d4e2bc859c8ea3 0xf1e1e385530799)) (q (w 0xf3605582cd0765 0x1d5638384e90e05 0x1d5e144828d02ed 0x16b23acc4710955) (w 0xef23adc5850bae 0x14440df475d870e 0x1d7e3688684837f 0x1d6a3b0c5850b59)))) (q (q (q (w 0x16b23b1c2670ad2 0x1d962ea858504e2 0x1baa3b3c29502ed 0xb941e5476989b6) (w 0x1dae2bc85bc8797 0x16f23b6c1ed0409 0x1dc61de876f8a72 0x1dce36f82250dc5)) (q (w 0x16fa3bac2c70759 0x16142d547778af2 0x1dee17383c68ef3 0x1d823bec27f0b81) (w 0x130439447618baa 0x1876368861c8eff 0x5da3c0c6150165 0x69410e478383ba))) (q (q (w 0xb1c1d741a58352 0x1e1e0f382ba8f0b 0x16ba3c4c277054d 0x15dc2e0478b89d2) (w 0x193c352868a8f1b 0x5da3c7c173061a 0x7e410647918a22 0xd1c1a687708f27)) (q (w 0x1dc60f382b2869b 0x16b2173c2e70019 0x1e5e2b4879584ce 0x19460b985f90ca1) (w 0x12223ccc3870749 0x15a42d6479b8a7e 0x16240bb479d84e6 0x10642b383b08f3f))))) (q (q (q (q (w 0xc0419383028f43 0x18662fc86188f47 0x106c3d2c4ef0b5d 0x105c05083ae8f4f) (w 0x16143ce47a9858e 0x1eb61fa86ee8f57 0x16ba3d7c4710911 0x15fc2e047b189be)) (q (w 0x1ed62a083a48f67 0x5a2327c64f02e5 0x1e723dbc4d5026a 0x3141f447b98826) (w 0x77c29a40c58736 0xa3c1df47bb89e2 0x13740f381688f7b 0x1f0620b87848f7f))) (q (q (w 0x125a3e1c27f0439 0x163c2b147c58596 0xc343af86c08b1f 0x171a3e4c5050f8f) (w 0x1b2c2f747cb8b0a 0x1f3e003864b0f9b 0x97e12f827102ed 0xc3400387cd0d0d)) (q (w 0x1f460f682008f9b 0x121a3e9c6cb0d0d 0x10941de47d58a6e 0x30c20383e88faf) (w 0x1f6e27a84908fb3 0x5da3eec1ed0439 0xa5a13ac26104ea 0x34e06c80d3047a)))) (q (q (q (w 0x121214bc5f90bed 0x12422fbc3a10a7a 0x1e4a2fcc3a1057a 0x9dc3c64793813e) (w 0x1f7e07d814c8f1b 0x1f723f0c5790b31 0x13cc18947e384fe 0xd46299852d06a2)) (q (w 0x1f96299818f0a55 0x4da3f3c52b09f6 0x5da0adc1b102b6 0x9a43ab47e98b1a) (w 0x1fae07382bb0572 0x17be2f885ef000d 0x17c610285410745 0x14b4299832b09f5))) (q (q (w 0x1fbe06080d48fdb 0x1b223f8c24b0b39 0xc7c2cc47f38ca2 0x1fde04a83a68feb) (w 0x5ca3fcc13302ed 0x14ec10147cf8f9e 0x1ff63f8824b0ff7 0x872325c64b02e5)) (q (w 0x14e42cc47ff8a7e 0x14dc24248018746 0x1a1e343830c9007 0x9be137825d02ed) (w 0xe84402c5390b39 0x111c06183e8900f 0x64410648098b16 0x203627b84929017)))))) (q (q (q (q (q (w 0x1a407c53b0b81 0x1d722f4c5eb0bd2 0x111c2e845eb884a 0x204e20e845a9023) (w 0x88a40ac5850b91 0x7b4110481784ee 0x206e16884969033 0x167240ec0bf0191)) (q (w 0x1b3430d481f8a76 0xb4616883ae8c37 0xec2410c2930ba1 0x30c06448238832) (w 0xc343af869c904b 0x1634410475f885e 0x1ce0dc80729043 0x1192413c1cf0551))) (q (q (w 0xaf41d748298876 0x20b629f84869057 0xcac296482f840a 0x1ac04048318a66) (w 0xe5c21883c49067 0x20de07880ce906b 0x96612c826902ed 0x19b241cc4710959)) (q (w 0x14043c7466d8da2 0x14f4257483b89fe 0x20fe1b9846c907b 0x7843ab4841881e) (w 0x11aa421c2b50576 0x10dc23548458876 0x1004233484786de 0x156c10648498862)))) (q (q (q (w 0x20f641e83c09097 0x82211fc0c1047d 0x12d2426c01f0042 0x304064484f89fa) (w 0x214e27485aa90a3 0x1a42ac03f0975 0x10e41e34297852e 0x132c2ba84ba90af)) (q (w 0x202c107485988ea 0x216e23884ae9017 0xc0a42ec7e90b91 0xae242fc37d09a2) (w 0x1fa2430c0ed0eae 0x96c0bb4863836a 0xb54427486584d6 0x219e23a84b4909f))) (q (q (w 0x1fa242fc2e910bd 0x21a62e785cb0a22 0xb1418687d30cdd 0x20843b388688fa7) (w 0xaea410c5710a12 0x1262131c26303c2 0x172a24cc5a90aae 0x21ae3f481770526)) (q (w 0x17362e6854f0b9d 0x1d92039c04100e5 0x14c3db45cf8ad2 0x1ede2b587c48ecb) (w 0x206a3e2c5651019 0x159424c480d8ad6 0xd36215834c8933 0x1a2fac5f5000d))))) (q (q (q (q (w 0x17cc00345ed8bda 0x17ce3238172800f 0x5ca323c64902e5 0x1a0c18641738c9a) (w 0x1936342830c8c93 0xc32341c6890619 0x1a3418646858d16 0x1a263568472861b)) (q (w 0x11ca345c6b108e5 0x1abc239468d8d56 0x11ce35484728d57 0x160a354c6d50b05) (w 0x1b4c2c146ad8d9e 0x19de36686768b07 0x19222f9c6cd0be5 0x1b3423946498d9a))) (q (q (w 0x18d6368863488e7 0x191a2f6c6d10bd9 0x1b4432646478da2 0x1a36368868c8c9b) (w 0x17fa356c6d10d59 0x1b2c30645ff8d96 0x18de36586368c1b 0x19ba320c6cb0c81)) (q (w 0x1b2c33d466f8d96 0x1a2636586888cf7 0x19c231cc6c50c71 0x1b1432b46718d8a) (w 0x19f6362867c8caf 0x5ca003c6c5000d 0x1b1434141738d8a 0x184635286108d07)))) (q (q (q (w 0x18ba311c6a50c45 0x1a94339462f8d4a 0x19fe352867e8ce7 0x1a8a348c6a50d21) (w 0x1a942fa46a38d4a 0x1a1635286848beb 0x18f2333c6690ccd 0x19a4312463d8cd2)) (q (w 0x191633486448c4b 0x1972309c6690c25 0x19a4302465d8cd2 0x18c633486308c0b) (w 0x1232334c0fb105d 0x1e6c10046a581f6 0xb3400646af81f6 0x1b160f682028d63))) (q (q (w 0x1b2e26985090a59 0x10f4366c36f08c5 0x17340c688628d9f 0xa4415c82b50b96) (w 0x802368c573089a 0xaf41da46d381f6 0x121c29b85988dab 0xe2c1c487cc8f37)) (q (w 0x20be20e83ce9037 0x1e7a431c7b50405 0x63e2d785ad031e 0x1f3a3cfc7fb0b39) (w 0x172a3fdc1230252 0x196412a486d8b0a 0x49c25642558be6 0x1ece21087b290df))))))) (q (q (q (q (q (q (w 0x20e2046c08d0175 0x7dc11f4871824e 0x11141cb87d890e7 0x2d404947d98b0e) (w 0x27c05f81f90732 0x3ae07586da8127 0x87a43ac31f074d 0x11e42a1487783ea)) (q (w 0x21ee05d823690f3 0x116a43ec3ed0741 0x21b243fc3ed0842 0x220e2b98881889a) (w 0x16b2442c57310d9 0xa4444248878b12 0x12ba444c5d7089a 0x2a41d8488b824e))) (q (q (w 0x223e19985ac911b 0x1dd22d9c2df0b65 0x14ec10e4775882a 0x224e09282209123) (w 0x225602e80550105 0x1dea44bc291056d 0x1964128477b816e 0xa1c0b986629133)) (q (w 0x150a44ec22d1137 0x15f42ce489f83e6 0x228e2b985d09143 0x16fa1e6c56f0799) (w 0x1de2452c19f0342 0x13f429848a78bae 0x8ac10448a98b7e 0x176c07388969157)))) (q (q (q (w 0x192435c84e6915b 0x2292458c17f115f 0x22460cf819d1122 0x194a44bc5db112d) (w 0x1232459c1d10be6 0xb941e248b58036 0x5fc27348b78aea 0xb0c14b86749173)) (q (w 0x174c3e548bb8036 0x22fe2e98884917b 0x88a460c53f095d 0x872461c19f033a) (w 0x11c42a148c5833e 0x23260be85a0918f 0x17de27082bf0bed 0x150a465c2451141))) (q (q (w 0x113438b48cd8432 0x234601b84ae919f 0x234e0d0819d1071 0x121a46ac5090e6d) (w 0xafc40d48d788e2 0x12aa46cc3a3074e 0x234246dc3430692 0xc5c16148d1806a)) (q (w 0x2376226873a8587 0xa1a46fc2770439 0x142429948e1846a 0x22d607e88b491c7) (w 0x239618e83230919 0x239e108855b0b59 0x22e4474c6510d7d 0x23b62c085c091d7))))) (q (q (q (q (w 0x178438b48ef84f6 0x176c39d48f18ba6 0x1212478c8f10e2a 0x15a447348f38646) (w 0x23d628485cc91cf 0x134447bc2e50969 0x174c44048f98a12 0xd042de48818ae6)) (q (w 0x150a47dc42708ba 0x166a23dc59308f6 0x640a748039006 0x23260bf88c891fb) (w 0xf2a47fc5090ba1 0x16b21e5c39107a6 0x24062b485850ba6 0x1c5447887ab0e2d))) (q (q (w 0x240e079848c8f57 0x1702482c22d043d 0x16042df4907884e 0x242e28787ca9213) (w 0x9c4486c4f10ef1 0xbac1ae42718ad2 0x112c03683710a16 0xc5c18d874085d7)) (q (w 0x21a40f082b6921f 0x24462ed829101ce 0x244e34286bd09c9 0x167248ac6c90a09) (w 0x72432749178af6 0x9cc48049198386 0x24762e982709237 0x12d248fc4190e4d)))) (q (q (q (w 0xb9428483cf0aba 0x155c2e8492189a2 0x24961c483a09247 0x1df2493c5890b61) (w 0x21a2494c21f0a76 0x2172495c5db0516 0x176c0f081d90516 0x24b6363850490bb)) (q (w 0x130c4388345095d 0x20c2497c12708e2 0x121a498c4d10a12 0x2174498493382fe) (w 0x22da498c5db0a12 0x16aa45bc3d30722 0x11fc2cc49358b12 0x6ec43549378742))) (q (q (w 0x24e613888850f96 0x5dc12f84f10b55 0x24f614a88689277 0x108621384210d09) (w 0x170a43ec38910f9 0xd8c22f493f89fa 0x7840ec81769283 0x9c6138828a9287)) (q (w 0x251605682d5079d 0x251e1e7855d0975 0x324a4c2df0625 0xe441e6494b8146) (w 0x25362bd8598879b 0xf124a7c24d0551 0x24a24a8c2df0896 0x8c17d492984fe)))))) (q (q (q (q (q (w 0xb4c17d40238606 0x255605183b292a7 0x255e1e380ad0445 0x1d3a3f3c50f0fcd) (w 0x17223a7c4ef082a 0x8324acc511052a 0xa9a4adc0a904de 0x11724aec27d11a6)) (q (w 0x19cc35e48db91b6 0x6c4afc4e5058a 0x1d024b0c3a30312 0x8724b1c4e1057e) (w 0x8824b2c27d0256 0x4b416d4967825a 0xcf425549698956 0x236e46d896b8682))) (q (q (w 0xaa24b6c5090a5d 0x110c1e241cd839a 0x2d605a800c92df 0x23e2081c1850205) (w 0x92c2cd48f98ae6 0x25ce13f82a492e3 0x1de24bac5df0b51 0x102c1d74977832a)) (q (w 0x25ee27485a892f3 0x21762b8850910b9 0x14d242ac03d10a9 0x175c40a497d89d6) (w 0x2606095883892ff 0xb1249bc579126d 0x20a4c1c5e90cd6 0x454249405f80be)))) (q (q (q (w 0x11d4249498589da 0xd3e1a6834e930f 0xaa24c4c37d0a69 0x11aa4c5c24d1192) (w 0xe8a4c6c3d506fa 0x1e1a1f0c3dd07c2 0x10ec4c64787844a 0x150a4c7c5e501e2)) (q (w 0x14442e6499183da 0x17340de80d89327 0xdf41ea8462837b 0x29c16683ae932b) (w 0xe0e1c18468932f 0x12d247fc57111fd 0x15c428a899985c2 0x15c428485c68a2b))) (q (q (w 0x2676118889e9337 0x17324cfc57511ed 0xeca4d0c50f087a 0x4621d9c56b0596) (w 0x9b42d749a3832a 0x123e24783b4934b 0x17324d3c4410b99 0x22b24d4c50f089e)) (q (w 0x8c4a949ab83ce 0xdf41ea84ef12a7 0x16143dc49ad9312 0x26be2c289588f73) (w 0x1df24d8c1cf054d 0x3c423449b38af2 0x26de2748492936b 0x26ca4dcc0e908cd))))) (q (q (q (q (w 0x159c3ba49bb884a 0xc123bac39107a6 0x112c3bd49bd86d6 0x25ee2b2897a937f) (w 0x1dee21d83d50ef5 0x11a24c6c4391319 0x79c29a49c186fa 0x271604a87989387)) (q (w 0xec24e3c1b50a55 0x13a449a49c9872a 0x272e0d98530926b 0x11924e6c475092d) (w 0x178c3ca49cf887e 0x214e2b288528f2b 0x17324e8c27f0545 0x12f21a9c35306aa))) (q (q (w 0x11924e9c57505ca 0x87a4eac41101d2 0x8024ebc1ed04fe 0x18404149d98496) (w 0x9cc3c549db86f6 0x1614139885293bb 0x27861b5853293bf 0x278e29a83550a59)) (q (w 0x26ba4f2c60d0cb5 0x279e2b989af8ba6 0x125249cc5d31271 0x4d40b349e981e6) (w 0x27b61fa83a093d7 0x157424b89a30921 0xdf418249a38a96 0x27c62ef878a93df)))) (q (q (q (w 0x161427485d30b51 0xfac2d849f38aca 0x242e21e890a93eb 0x1f9a0c9c1930231) (w 0xc3e2ec830f06de 0x21ca3a5c74b0441 0x5dc3f4826f0526 0x78e0f181db0fcf)) (q (w 0x88413c80870f9d 0x1e0a439c21d12ca 0x75c296478383a6 0x27de2d782750a1a) (w 0xb4a4fcc3870781 0x12d2014c0290756 0xf7418643ab8ae2 0x15d41e549fb8646))) (q (q (w 0x14242b884bc8797 0xa0c142878e93fb 0x2806015811893ff 0x1b42501c0ed112d) (w 0x249a368c5dd01da 0xa5a493c17704ea 0x201a502c0970132 0xdcc1894a0787ea)) (q (w 0x8e40bb437386d2 0x28262d685a9032e 0x166c00c829713f5 0x282e100859d0406) (w 0x25be2b9839712dd 0x1b12506c24f0b39 0x224c0824a0f873e 0x192c2fa86370162)))))))) (q (q (q (q (q (q (q (w 0x6142d04a118c9e 0x285612782011427 0x2c411080390781 0x286619e82dc942f) (w 0x1ef613f84250f79 0xf3250dc6850b05 0xb9442c43cd87a6 0x28764fa83a090b3)) (q (w 0x23e23b7c76f077d 0x15c440a4a1f88ea 0x11d447b4a218a12 0x288e2ac83ce91ef) (w 0x10942de4a258ba2 0xfd43a84a278af2 0x28ae272859a9453 0x2482516c5710b95))) (q (q (w 0xb2c1da49218ae6 0x9044564a2f8ad6 0x278628789e09463 0x12ee09a82e90975) (w 0xb723d8c2410f61 0x37c22e4a338cf2 0x90420c85ac946b 0x20ae04a882a946f)) (q (w 0x150a51cc42508b5 0xf5c2364a3b8afe 0x14e43eb4a3d86fa 0x117247dc8fb067a) (w 0x2544114a3f86be 0x216e260885a9047 0x14d2520c3550a31 0x214a521c4ef06f2)))) (q (q (q (w 0x9b43d34a4584da 0x292626f852a948f 0x1db2411c5671045 0xcb40144a4b812a) (w 0x28862e98a208053 0x1b3a523c5e1148d 0x159449a46cf8bb2 0x1e562b48794926b)) (q (w 0x235a4efc5d313bd 0xfe44b14a4d8982 0x24c62b8893092c7 0x9c24adc56f12b5) (w 0x15a449d42718bb6 0x26b62ef89ac9277 0x12f24fbc4d313ed 0x21c225cc4b90aa2))) (q (q (w 0xfe42fb44bd8986 0x21c61fc890e8bef 0x1cc2487c5731271 0x1b7249cc4c5098e) (w 0x1db236dc6db0982 0xfcc18646dd81f6 0x3ec2444a4f87da 0x104c4ee4a5188e2)) (q (w 0x239c2ac848e94a7 0x9cc20c85ad0b5e 0x144c189448f8152 0x5840ae82f50a66) (w 0x5dc015832f0236 0x6541d883b5041a 0x15642ad85890b0e 0x9cc3ce88e70b5e))))) (q (q (q (q (w 0xae2b384190152 0x8b404388d10f9d 0x5341028201033e 0x49c0f687dd0442) (w 0x5340be820082bb 0x57609381ed02ba 0x8120b0c8d30299 0x53c0f6815d0022)) (q (w 0x11c409384c302bb 0x150a197c0fb05eb 0x40410248d38d16 0x29562ea87ca8203) (w 0x8821c1c5d90705 0x1a4435e4a57824e 0x8b4117821c94b3 0x1ffe3ff84ac94b7))) (q (q (w 0x28b252ec1a1033e 0x118a516c5850bae 0x11b2231c37d07ae 0xdf41eb840d01e2) (w 0x131c37e446d8bca 0x193434e842c94bf 0x2ae055894a94c3 0x2ac1da82ef0761)) (q (w 0x15cc1cb83ce8157 0xc341f883a0872f 0x298e14b89831297 0x299605781f50441) (w 0x299e1fc87f50741 0x29a62f4860b0135 0x41a535c17b020d 0x145c2e84a6d8c66)))) (q (q (q (w 0x2bc0588a6894df 0x15cc21c83ce94e3 0xde4208846894e7 0xda421e846894eb) (w 0x29e6126859c94ef 0x87c10e80350165 0x15d4172883494f7 0x15fc21485bc906b)) (q (w 0x29fe3a485be94fb 0x1e3a540c68105b9 0xed2541c4290856 0x116a542c5490aba) (w 0x32543c45d0632 0x190c0974a898142 0x133447b4a8b8bea 0x6540c5852e91ef))) (q (q (w 0x2a362f485fa8317 0x2a3e08285f50c75 0x286a548c42b0b85 0x286e2a188d907be) (w 0x14aa549c4250b85 0xc4a54ac4ef06ea 0x246254bc41b080e 0x2a6615282a904f2)) (q (w 0x82c42681f90019 0x1b7c3b987708417 0xb0c22c47718532 0x1074230866b0dd2) (w 0xb642e685e911b2 0x12f449784af09fa 0x844373809514ca 0xfac2b485550ae6)))))) (q (q (q (q (q (w 0x49c06d84710986 0xf9c1ac83128587 0x1d8c199892b12fe 0x9c41338569114e) (w 0xea417d4461923a 0x236429285290dca 0xb0c16a82d9056e 0xa4242892f095e)) (q (w 0x3cc07e8211012a 0x15cc3738127149a 0x130c23884610aaa 0x9c451087710dda) (w 0x137c3b183eb0bae 0x1bac1338569114e 0x99c2c285d710a6 0x88429f84ac8053))) (q (q (w 0x13a429a4271824e 0xfd42d886ee8587 0x34406743a987d6 0x3ec10240cd819a) (w 0x80c00c8a8e81a3 0x69c3ee44618402 0xfc44ff878f0eee 0x1496127824707f2)) (q (w 0x29a207fc0ff0401 0x107c3434771810e 0x684282484d8846 0x24761fa83a291b3) (w 0x12da547c4250425 0x19ec16e4a9b8996 0x49c10e4a9d8d0e 0x2a860938150953f)))) (q (q (q (w 0x1f3254fc1ed153d 0x135c2484aa38162 0x2a9e2b885c8954b 0x1242554c2971501) (w 0x150a555c4931402 0x1a242a14aad871e 0x2ac62dc8542955f 0x25fa559c0af077d)) (q (w 0x203c10e497f8ae2 0x3fe12480fe956b 0x216c55bc3bb0445 0x6040c484869573) (w 0x49c46087c29577 0x1e062f687809183 0x2a340264abd83ea 0xb64058883c951b))) (q (q (w 0x15ec1f88598907b 0x2b0620e8ab4957f 0x9fc4608ab71569 0x3cc1004ab7824e) (w 0x2b162bc859a9587 0x1702563c27f0b85 0x20ea564c27f084a 0x3cc1034acb87de)) (q (w 0x2b3e2128456959b 0x802568c0270231 0x13fc2de4ad383de 0xf442324ad5884e) (w 0x24921e8c40d0876 0x12a40a7446587e2 0x3dc0e4815295af 0x3f4160848895b3))))) (q (q (q (q (w 0x4a416c885a95b7 0x20a61ea882895bb 0x150a47bc57511ed 0x4942f74adf83ea) (w 0xf742cc4ae18c96 0x91c2cd4ae38af6 0x120c1004ae58afa 0x2ba60be878e95cf)) (q (w 0x1a0e341869907f5 0xc743414aeb8856 0x8ce11980bc95db 0x2bbe09786470c7d) (w 0x9ee140827b0c9d 0x54405880130bdd 0x299a578ca65029a 0x104c4d24af3870e))) (q (q (w 0x29c16849a58bc6 0x2bd629b84ac85a3 0x2bde2f9865904a5 0x1e3a57cc12714c9) (w 0xfdc4a04afb883e 0x2bf605885ee9283 0x12b257fc12d1079 0x23fa580c1a30356)) (q (w 0x4f41004b03889a 0x7b41518b058fba 0x29ec0038616960f 0x3ec238815c8c2f) (w 0x26c606e89b082bb 0x2c2613b811d0fb9 0x542585c0990bdd 0x2c3616e80330072)))) (q (q (q (w 0xef4587c0370ee1 0x27e2588c3870e7e 0x19ec04d8b0d010e 0x2c4e18686870c26) (w 0x3f600880fd02a5 0x54a58ac6a10859 0x17544364b17803a 0x2c6e4c183a09633)) (q (w 0xc3416283dd1249 0xc44fc4b1d8cea 0x4a416c8151163f 0xafc47983a08253) (w 0x19d4162894a91e7 0x2c861a2876a9297 0xbb2591c42b077a 0xbfc040835700d2))) (q (q (w 0x2c9618583fa86af 0xe0a593ca190779 0x23644844b298882 0x2cb613d842b1657) (w 0x1b0e3618b2b0c95 0x236447985370b7d 0x1932595c6c9061a 0x8dc360853f11e6)) (q (w 0x2ec48485810a0a 0x2cae59586250ca2 0x298248bc3f1122d 0xfb43434b2b9656) (w 0xef4543845b067a 0x166a543c38708ba 0xafc1d04b2f89c6 0x49c53287cc9663))))))) (q (q (q (q (q (q (w 0x11a406183728f9b 0x3b422085dd01aa 0x2cd61a186489667 0x270259bc039029d) (w 0x2ce607885e30826 0xfea516c2911459 0x177c16146958d2a 0x177c52942c389ae)) (q (w 0x28aa529c7350e5e 0x1e3c515c6b90afa 0x166a59dc3f10c92 0x2cec34a4b3d8afa) (w 0x49455446958c92 0x2cee13f8ab70446 0x2c7259fc27f0b7d 0xd0c59d4b418612))) (q (q (w 0x54259dc3870782 0x17325a1c14f14d6 0x175c45382b70a42 0x1ccc07382910ad2) (w 0xa1a290c2650e6a 0xc744c148a78356 0x2d1e00a8982968b 0x2d262ec84411381)) (q (w 0x21a257bc17d15ed 0xc32488c91104d2 0x10a4215857915e6 0x2d061858b409697) (w 0x24b25a6c77d0dc5 0x2d32496c2dd0cfe 0x9345974b4d87be 0x3dc499814c965f)))) (q (q (q (w 0x160410d82850c9e 0xd142de8a910a6e 0x2bc2fa8297061a 0xb041c383bd006e) (w 0x2d3e07b814c9267 0x24ce39f831d1265 0x19ec04788c705b9 0xd141868687052e)) (q (w 0x231e01b876b0af2 0xe941d18b4d1265 0x17543dc4933870e 0x1b8437486f10dde) (w 0x145c14a88148f73 0x17644e048158ae2 0x1bc40748b48969b 0xe8c49983eb0dd2))) (q (q (w 0xdf417d4933870e 0x7cc3274b4989a2 0x12f42a180f70a02 0xc4a5a8c471149a) (w 0x2d44554833b09de 0x161c26f80af0bea 0x1e5437885af0aee 0x1bbc2f1802904ce)) (q (w 0x1cfc01b86e10dd2 0x2d461608387077a 0x2cce37882911665 0xfc44638b538dd2) (w 0x1cfc056893316a2 0xe8c18e83eb077a 0x231e1c383a50582 0x29f416e84a50a85))))) (q (q (q (q (w 0xfec185c30b07be 0x19ac33786770d2e 0xc744c182c5011e 0x260a047c3bd006e) (w 0xe1c047466f815e 0x135c29a408f8e7e 0xdfc161493389d2 0x54c0e081cf0dae)) (q (w 0x1bbc0478015003a 0x23e4d986eb0dd2 0xc4a161c0370cdd 0xe0c2758b518866) (w 0x176426b853514ee 0x73c36b837f01de 0x5400e81530382 0x1cfc04786f10586))) (q (q (w 0xe9418e83eb077a 0x1bac37483870746 0x99c2f1878a811f 0x7456b8a9c8587) (w 0x1dac1a287d3002a 0xfac16186ef07e2 0xe1c1de8037063a 0x2ccc37586e10e7e)) (q (w 0x2b4374808f0dc6 0xe8c1f583a50e7e 0x24fc25c408f870e 0x17542c2897a86ff) (w 0x1c0438387090e06 0x24fe26689fc8707 0xfc43c782450d29 0x29de1228b3c8d2b)))) (q (q (q (w 0x49c4c1801d029d 0x19cc1624ad7968e 0x231c047463b8c76 0x149c29182fa811f) (w 0x15a41f583a90f3a 0xea61fa86ef04e6 0x148e16b81230f1d 0x86c32780f7029d)) (q (w 0xd1454882850506 0x2bc14b85f5149e 0x1cfc1c383bd006e 0x86c5a7864a8ce7) (w 0x2a4403b82850506 0x293c19e834508ba 0x2bc54682970bde 0xe1c1de80370ce6))) (q (q (w 0x121a339c2c10e7e 0x8dc10e8537027a 0x246414f82a103e6 0xa8c11885428f3b) (w 0x86c10c847d0c9e 0x1e740a88153023e 0x2a343cecad909ce 0x2343d58a8701ba)) (q (w 0x17bc2fa86bf0c3e 0xc741f580af052e 0x1cfc1c383bd006e 0x19cc16083f507da) (w 0x374026879c8ce7 0x187c54385fd011a 0x17bc2f685f50d7e 0x19cc37f80af052e)))))) (q (q (q (q (q (w 0xef401b831d0582 0xfd41f6873f070e 0xea42bb877c8c3f 0xf6437182d5057a) (w 0xea6228839d0772 0x1bbc1d489df0de1 0xef41fa86e10dd6 0x86c54843a9870e)) (q (w 0x2a7400e8345029e 0x2bc56b8b471306 0x5458b4673806e 0x1ccc49f87368f3b) (w 0xea630f83a8918f 0x192c07b81cb0299 0x37c14182850436 0xcf41a2845d1522))) (q (q (w 0xa5c2f78a4f0c56 0xe1c1de8037015e 0x1bc230fc2990e7e 0xa637086ef0052) (w 0xea41fa82c10c3e 0xa433983bc8c3f 0xe1c39f83a90c3e 0x23c1fa83ed063a)) (q (w 0x23e1c383a3074a 0xea62d6878d0569 0x16bc47384df1205 0x19ce00888fc8c3f) (w 0x640a9478d8436 0x1fcc46c48e78022 0x69c58888e70392 0x9fc2e18ab5068a)))) (q (q (q (w 0x23bc1c383bd156e 0x187a47ec08f0dc6 0x1cbc52982730bbe 0x3bc59449039236) (w 0x3be37486f10dae 0x3ba49fc4d113f9 0xfac58888e7039e 0x23c47e86e301df)) (q (w 0x27f648d86f091fb 0xb0c2f1861f0dd5 0x84a161c2670dd2 0xb0c0a786ef0436) (w 0x25458880110032 0x1cfc047839f07d6 0x192a161c1fd11fa 0x6c58741c5838a))) (q (q (w 0xe1c39f83a1077a 0x7f447ec08f0c3f 0xa6c40742c38586 0x74102820702a6) (w 0x9244e84a53802a 0x17bc2fa864b1232 0x26452983a495b3 0x2bc3f1811f15b2)) (q (w 0xb0c37086e311de 0x1cfc1c383bd006e 0xd142bf830c91df 0x260a2bfc5c30b82) (w 0xdc057876d01f6 0xe9418e873f077a 0x1b82529c3870746 0x62427342c38586))))) (q (q (q (q (w 0x3ec334820709cf 0x1db407c8a5295b3 0x2c3e03e8a8c94a7 0x5f40c38b1782a6) (w 0xa0c2c085c49653 0xd141a38b2904a6 0x17bc32d8a191552 0x3ec17a82010b8b)) (q (w 0x802599c1ed0b22 0x192c03380f51652 0x2aa454f82850506 0x19d41628307062e) (w 0x2642f78609140a 0x23b259ec1ed012e 0x3d424d48ed8506 0x49c2e24b4783da))) (q (q (w 0x804129817d029a 0x38c59988ed168e 0x1a04315865b03da 0x26404b8a050bde) (w 0xe1c1de803714a6 0x23bc14c85910e7e 0x3ec5a345c58586 0x17162e286ee91df)) (q (w 0x84c12782850c95 0x23bc10085c51667 0x294c04c85ef11da 0xdc16181ed015e) (w 0xb0e1c3873f077a 0xd1434286c711b1 0x86c09383f30b86 0x239c0a783a110fa)))) (q (q (q (w 0x2c44008801b0032 0xe1c1de873f011e 0x8b42e042c38586 0x5f40a645c58b02) (w 0x2d1e13f821b04a6 0x2a7c2e183451551 0x23bc1008b33168e 0x2642f7865b11da)) (q (w 0xb0c0f680af14a6 0x1cfc1c383bd006e 0x142423a83aa8587 0x19c41624b478996) (w 0x19c618e83fb0d32 0x1f4c33582d708e5 0x19c42ca8543058a 0xd9403e4473863a))) (q (q (w 0x1a1a03ec151009a 0x71234cc3f907e2 0x104c39441c58396 0x13a426b84948397) (w 0x674546814e969f 0x2d562f7864b038a 0x2c92569c24715a5 0x1e40e84b25860e)) (q (w 0x5425acc36516af 0x2d540a64b0f961e 0x165c5924b5b8ff6 0x1a9452886af1552) (w 0x281434d8099073e 0x2d760a38b5694a3 0x5345afc11f0c95 0xe8c5a283a496c3))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e0938872968b 0x2c6e1838b251635 0xf7e1ef82310d51 0x1db25b2c11f0299) (w 0x2d125b3c09901f2 0x2da65b383870dba 0x924121891916c1 0x2c6a5b5c1ed0402)) (q (w 0x1f258dc2970d36 0xc64587407d80b6 0x69403ec07d064a 0x17bc30182970d26) (w 0x1f25b6c5ed0bfa 0xa5c3498b6d00ce 0x17f42f786090c06 0x1f655481270bda))) (q (q (w 0x2d5a2fec05b16b1 0x19c2fe83250632 0x1a4c03e8a5d028e 0x19543048603052e) (w 0x18ac0718aa9024e 0x6a4033407d8bde 0x2c3c52e8b5c828f 0xe844c183170642)) (q (w 0x3d45b180e300fa 0x49c32a862b03da 0x2c6c5548a9f028e 0x1f62f78609070e) (w 0x51e0be8a5b16a9 0x49c03e814d0402 0xe1c0f68b1b1552 0x2c5c0a18b5680fb)))) (q (q (q (w 0x2d5e0b88a5b0353 0xd1c594805b04a6 0x2aa450c80e3057e 0xbd41008b6b0742) (w 0x7b403e80fb14a2 0xa5c34085f5070e 0x196c32a862b0c06 0x9f4325407d8bde)) (q (w 0x73c2a182a3046a 0x2a645b180e10d56 0x7b45b5824b01ea 0x2d7c5874b598c56) (w 0xd1c2a1805b0afa 0x2aa450c86ab060e 0x180c14b86810bea 0xc7c2d04b5d8bde))) (q (q (w 0x17bc34c8a630742 0x2d7e0cf864a94c7 0x150c09e857d0fba 0x298c16b86ab16ba) (w 0xe1c0f680f503fe 0x2d72531c5f50bde 0x91c1278b5516b6 0x2d640718a630402)) (q (w 0x18ac2fa838703da 0x2d5458b4a638bde 0x16c12380e3068e 0x2dac50a8aa91432) (w 0x294417a89630402 0x2da403e8a6301f6 0x17d434086030c56 0x7b45b382970bde))))) (q (q (q (q (w 0x208203ec0b1015e 0x294639a87310882 0x85c10c81af0c95 0x8d42a14a6383e6) (w 0x14ec2cc4b5d843a 0x1f4588808e96d3 0x2db639f8387077a 0xfac0778b530dc5)) (q (w 0x23c5b6801b0742 0x1cfc05683bd00fa 0x294a03ec2c3070e 0x86c15140ef873e) (w 0x2a345b5815103fe 0x17d42f78a8701ba 0xef401b80870132 0x2c12529c73f070e))) (q (q (w 0x2a1c0f78243053e 0x2642fa85ef1232 0xe1c1de8037010e 0x3bc1d2873f14a6) (w 0x1ec51a41ef870e 0x8043ee805b027e 0x1aa41ef823502de 0xd1c35581ed0a86)) (q (w 0x180c2fa873d067a 0xdc04385ef0c56 0x8d45824347877a 0x7b42a186a907be) (w 0x293c39e83470d56 0x26450285f503de 0xfcc07783a5010e 0xe1c1de803707da)))) (q (q (q (w 0x113c18940ef8e7e 0x32406a840703df 0x9b415b89430182 0x115a1a3c7350e22) (w 0x21c04c8983062e 0xdc07783a30742 0x1f439f8387077a 0xc5c4a540ef8586)) (q (w 0x115c04c8a05067a 0x3bc1fa83a30742 0xe1c39f83bd006e 0x27cc38340ef80fa) (w 0x1cea4a5c7090e06 0x252c09389fd118e 0x53c1de811d05aa 0xe1c58880110032))) (q (q (w 0x1f41fa83eb0586 0x1b8a463c0ef011e 0x3bc47e494b8052 0x1afc56c40ef918e) (w 0xfd416081f1052e 0xe8c1d2820507e6 0x17bc5b548c781f6 0xe1c1de80370bea)) (q (w 0x139c35748fd8e7e 0x1afc1f9839f0d4a 0x1cfc01b88c7140a 0x712273c387077a) (w 0x209251ac14d14b6 0x294e5238313080e 0x294c39d893f0e6d 0x37c3718a35023a)))))) (q (q (q (q (q (w 0x90419d845901b6 0xbd41008aa91432 0x25416a82c303da 0x17bc3158a050d02) (w 0x231c04c809711fa 0x3ec1de873f006e 0x3bc1c3807d09ce 0xc3412389168587)) (q (w 0x138c19e8a1916b6 0xfd44b1879b08ae 0x281404b86810586 0xef401b88c70132) (w 0x1f41c380fb0e7e 0xa8422e42c381de 0x86c046823704ae 0x1ae435f861b0cba))) (q (q (w 0x22c445c88eb067a 0x14fc29b817f033a 0x3f456d88b5029e 0xfcc58880110032) (w 0x23c077807d07da 0xe1c1de873f0586 0xbd650c845684af 0x95c1d082c11621)) (q (w 0xe1c161808f01de 0x95e1fa861e81df 0xb0c047807d01de 0x904566849880fb) (w 0x1e42047c4e90f16 0x154443487cb0472 0x135c5a784910322 0x161442984e90aca)))) (q (q (q (w 0xcc59b40ef8ba6 0xd4018814e8587 0x382161c2c30782 0x9ec15182a5039e) (w 0x270222cc0f503fe 0x1784387449981d2 0x940c944e78bbe 0x64e2f1872e804b)) (q (w 0x19762eb85d50e1d 0x64e32e81930e2d 0x1f4a32ec0af0121 0xc7433888b18846) (w 0x2d9c1d183a507c2 0x2c6c2164671870e 0x11641f188c78d4e 0x3d45b1868b0a86))) (q (q (w 0x17bc2fa8a0516d6 0x19c404b85e90c4e 0x2d9c1c381ed142e 0x8840938aa888b3) (w 0x150c11a86a891d7 0x7b43ee84b10d16 0x28145a088c691fb 0x8da51ac387012e)) (q (w 0x7fc24d82830b02 0x12c224dc1ed01ea 0x294e0938a9f0b76 0x94c0b680671651) (w 0x294c34585430462 0xc5c24d820104a7 0x10a421580bb061a 0x7b40718a35167a))))) (q (q (q (q (w 0x19643138a05070e 0x181c00386210bd2 0x231a51ac0970bda 0x231e04b8a05070e) (w 0x87c09385b911a5 0xeec12948d38442 0x2ec24d820111a6 0x2c9418c88c701c6)) (q (w 0x28d41d083dd07f6 0x189c502869b08b2 0x1c31085e90cb2 0x19c404b85ed0c0e) (w 0x7b450b8b6700fa 0x4f415140bb870e 0x140c1e088fd0436 0x3d40ff8b6305ba))) (q (q (w 0x1b2434085f516d6 0x2814211841f084a 0x2d9c33880970bde 0x94e1c381ed142e) (w 0x1c4222cc3bb11d5 0xa441a3449b969e 0x126c522873501d6 0x142455340eb815a)) (q (w 0x1c5439b8291068f 0x1ec47880eb0e76 0x1f74079813f027a 0x8c411a80670402) (w 0x150c2bb86a902e2 0x141a075c1ed0d16 0x49c54f84b10356 0x94c22c83c101d6)))) (q (q (q (w 0xe8415e83170642 0x107c4268a4f062a 0x181c05d8423084a 0x28142f685ef0d92) (w 0x1f43388095012e 0xe1c0f68a1716ce 0x2c5c0a185fc8177 0x18041b28b2900b6)) (q (w 0x1caa075c5e90ca6 0x15142b885ad0826 0x3aa09ec5850b96 0x181c07d811f00ce) (w 0x189c07182bf0bda 0x51c3ef40eb8bd2 0x1a4c075413f81f6 0x16c0d440eb827e))) (q (q (w 0x3ac19f834b1652 0xafc071813f023e 0x189c3008a0501f6 0x3ae04b85e90ca6) (w 0x4fe47283dd07f5 0xe1c09f80eb0741 0x3ae502869b01f6 0x108c4268a4f1661)) (q (w 0x17d42f78b6b01d6 0x1db41008097140a 0x2d9c50b80bb01f6 0x2ee03e838703da) (w 0x3ae2d0831f09c9 0x4fe35f824b142a 0x2a6a0a1c3e30a85 0x51e2b884750a12))))))) (q (q (q (q (q (q (w 0x166c27286890d75 0x19bc1e041718a86 0x80c1fa83f908e6 0x2d9c1d183a507c2) (w 0x6a61c381ed142e 0x2c3a118c1270961 0x284408f87dd033e 0x18040f680f500b6)) (q (w 0x165410042358bd2 0x1a2c2a1857d046a 0xd245ac80e30462 0x1a641a1833f0696) (w 0x17d450283f507f2 0x25c2f486270bde 0xe1c0f68a170352 0x2d9c5a0423596ce))) (q (q (w 0x7b450b81a9140a 0x2d943274253870e 0x37c0ff8247038a 0xc7c22f8a150b42) (w 0x7b4186842d062e 0xc1c16243fb8d4e 0xe8409f825307f6 0x19d45a58627046a)) (q (w 0x28142f485f50bde 0x2ec03e81a9012e 0xe1c0f68a1716ce 0x1f7c0cf87dc827f) (w 0x93c2fa864f023e 0x1db41008097048e 0x2d9c50b813f01f6 0x2ee1c380bb03da)))) (q (q (q (w 0x2d0a09fc9c10dd1 0xf0401880350c76 0x1f4c0d4c0010686 0x6c3e942358002) (w 0xfee2ab849084a7 0xf841f58aeb0705 0xe1c1d183a5063a 0x15c428b8a548707)) (q (w 0x25ec528445984be 0x16142d685a9032e 0x25ec39441978ad2 0x65e2c285d3032e) (w 0x13a4239c4cb0921 0x65c39a873908ea 0xd0c1a482310ad2 0x2bc43b419794c2))) (q (q (w 0x72459689188937 0xa5c00e801502a6 0x8d4342830d0d8e 0x9fc55b849b0856) (w 0x1c4a0cbc2bd032e 0x15a43b1876108b2 0x1d8c38744598de2 0xd2411884590e5e)) (q (w 0x116620e8a610686 0x12c60fa8ab10935 0x1e5c2d484e90e21 0x8641e045038ad2) (w 0x7400a814f05ba 0x1aac2588543052e 0x53a2fec42b070e 0x299414b801d002a))))) (q (q (q (q (w 0x15dc27385028c03 0x19e430081270bfa 0x8d4342864d061a 0x65c22c842b070e) (w 0xc741f583e10706 0x1bbc1c383a3074a 0xe0e00d8aa8832f 0x49422cc0331685)) (q (w 0x49422c83c089cf 0x116631a85ed0162 0xb72281c0bb0dc1 0x180433b8607824e) (w 0xb1431e866b09ce 0x6c31dc309163a 0x14fc46f85cc8ca7 0x49c11884af09fa))) (q (q (w 0x19be53883c08cb3 0x2ec03e83870ca6 0x181c1e046538036 0x19f400280af14ca) (w 0x10b434e86a108b2 0x2ec03e83870ca6 0x21c4c146078036 0xc1c1a181a90782)) (q (w 0xe1c00d86070353 0x181e03e80bb032e 0xe841f580951205 0x2ec3038197070e) (w 0x2cea281c50300fa 0x29c4303c27f0936 0x72432346538036 0x141453486c111ce)))) (q (q (q (w 0x29fc0f98125023e 0x19c613f821f0446 0x95431680e10549 0x1a242a1858102e6) (w 0x7240e782190d86 0x64473814f0386 0x2adc3388a710022 0xe1c215827f0936)) (q (w 0x18ec216462d832e 0x19de1c384590d3a 0x2ec31685030ddd 0x9cc382450380fa) (w 0x9dc436813d0ae2 0x6c20e86770936 0x2c5209ec6f10326 0xb6453280070c76))) (q (q (w 0x19bc00d813d024e 0xe1c0d4801b070e 0x11d423940078036 0x7140bd88b2827b) (w 0x2c340f986371186 0xe0c50b82c309ce 0x6c1c384590cf2 0x6a633f82dc8327)) (q (w 0x64c00284b10d56 0x1c1dd842b070e 0x27c43754007832e 0x2ec37082730dd2) (w 0xb661c383a107d6 0xb6400d80070cdd 0x140c05d8197070e 0x29a2003c07d0b22)))))) (q (q (q (q (q (w 0x299441e82d98ce6 0x65c0038473824e 0x1e2c880bb00fa 0x29a2273c1f316b9) (w 0x19de05d862d8036 0x19dc05881930781 0x1c21180bb070e 0x28b4382419380fa)) (q (w 0x150a33bc6ff0e12 0x1a34333869391c2 0x47c16e86790d02 0x224532849b0782) (w 0xe1c0c98005015e 0x1f400384250846 0x299441e8a688327 0x64c00d81270176))) (q (q (w 0x148447889dc8327 0x26a290c5910f56 0x19da354ca650ce6 0x1aa4290c1270a42) (w 0xfac1f986490c16 0x2ec1c381930742 0x107c2128423083a 0x18020c9c07d000e)) (q (w 0xfcc11a8a4f0a42 0x64c1d183a507d6 0x108c20e80bb070e 0x1f4003841f084a) (w 0x117c14f8b0c8327 0x8d41e08223062e 0x19e431680b1024a 0x108c05d838708b2)))) (q (q (q (w 0x1c0c9807d083e 0x150a22cc01b073e 0x9e4519868d0d5a 0x2bc044849b0782) (w 0x16441c38459000a 0x1c20f84250846 0x150a22cc19300fa 0x24642c182a7042a)) (q (w 0x2a643548521933a 0x293c34286130d56 0x11641d0845307e6 0x107c21180bb070e) (w 0x164400384250326 0x1484300445980fa 0x1a1411a86ab1532 0xe9422983f3149e))) (q (q (w 0x2ec1c384590746 0x107c21284230b22 0x64e003819300fa 0xe8c1d283f315ad) (w 0x49c532883d05b2 0x2ec1c380070326 0x224349849a800f 0x6c3008297023e)) (q (w 0x1a2411a81938cce 0x1094211830d109a 0x2a041e042d9883e 0x14dc50b8a710326) (w 0xe1c3778af30a76 0x109421180070176 0xe1c16c801b00fa 0x41a16cc0bb00fa))))) (q (q (q (q (w 0x1bba22cc60f0c72 0x1c1c382d913da 0xd40188b4285b3 0xb0c5358b0d0782) (w 0x1a4e16e83c08a43 0xf02356c3431539 0xe1c05882350c76 0x167231dc0bb00fa)) (q (w 0x1a2c3338287045a 0x1aee53083e30a86 0x1d4c3f0818913fd 0x126c08f86bb0852) (w 0x18ec534808914ca 0xe1c53883c10686 0xe7c16c80bb00fa 0x18ee00386ef0036))) (q (q (w 0x1a3433e85210325 0x1a7435086a70c6a 0x1bba290c01b085a 0xc2418f85210fc2) (w 0x1f41c3863b060e 0xe7c16c80070176 0x29841fc87b88a43 0x23642df463587ba)) (q (w 0x150c534821511ce 0x1a2409286c70962 0x1a6430986a90d0a 0xe1c5a5857907f2) (w 0x85603e83dd0176 0x2ec03e86350dde 0x14841d082d9000e 0x51c37642d9870e)))) (q (q (q (w 0x19cc08e86f10dd6 0xf0421580bb14e2 0xe1c03e82d90686 0x12c62be889e85b3) (w 0xb0c094863914d5 0xe1c04d8a690c1e 0x11ca094caf90176 0x1ba216cc2d90176)) (q (w 0x49c2fe40ed81da 0x4fa239c6010cf6 0x1ba437885dd01e2 0x28a4371807d083a) (w 0xb641c383a307d6 0x11ca078c0070dde 0x2d2c34c8685046a 0x10ac21480bb070e))) (q (q (w 0x11ce1fc857900fa 0xb641c38751074a 0x3c4212819701e2 0x3c605d807d05b2) (w 0x126c11181250c59 0xb6620f88b0832f 0xc7c22f829d0b41 0x29c40cb82d9062e)) (q (w 0xe1c1fa89ed0036 0x65e07880bb00fa 0x1416184590135 0xf041a18a6085b3) (w 0x1a240a1842c88b3 0x47c0b9864b0d42 0xb64534808914ca 0x50e53883c10686)))))))) (q (q (q (q (q (q (q (w 0x245c2d0831f14c1 0x232c0cb8143049a 0x29c41e083430252 0x3c405d83a10036) (w 0x11620a1c07d070e 0x65c05d838714e2 0x50c1fc807d07ba 0x1654557864a85b3)) (q (w 0x18bc48c4521848a 0x5c4152857d01c2 0x5c610c821b0a42 0x49c34a83430782) (w 0x19cc0e181c9039e 0x50c1fc82d911ce 0x65c078807d070e 0x2adc10a83a08287))) (q (q (w 0xe1c0a1842b0ca6 0x50e07880bb00fa 0x65e32f866d0589 0x2d1210ac27d0c9d) (w 0xf0405780bb046a 0xe942398a610686 0xe8c1fc8a2907c2 0x8661c3807d0286)) (q (w 0x70c0e481cf02e1 0x7400a8153029e 0xd241e082310432 0xe942398a610686) (w 0xe8c1fc8a2907c2 0x1f40a180f1070e 0x1cdc16a8b468287 0x6c53881290782)))) (q (q (q (w 0x2ec1c383a30742 0x140c212873b0e66 0x50c003807d01e2 0x49c0a387368253) (w 0x5c639d8733023a 0x1aa41d282350c01 0xfcc527861302e2 0x108c212841f0252)) (q (w 0x1c07881430a06 0x1e05d807d070e 0x3c60a880310781 0x1e3a094cabb04a1) (w 0xd0c54e852302c2 0x138c16187710782 0x16742d0857d0906 0x17dc05d807d122e))) (q (q (w 0x1c1c383a10582 0x150c0448a688287 0x2b8c24184790586 0x21c22c416187c6) (w 0x69c0d1877682e3 0x8d62c988788433 0x13216cc5f31131 0x20e40a881ab1362)) (q (w 0x2c4c32880050246 0x183448c824d0136 0x232c16081430bfe 0x28a4426830d0d0a) (w 0x108c20f83f513da 0x17dc05d807d070e 0x4840784123800e 0x19242f989190686))))) (q (q (q (q (w 0x26c534860b0c22 0x15e443c87e081e3 0x584078808902e2 0x232c0a182c1049a) (w 0x1f41c387510742 0x48c00385f70176 0x1bc42ec813e8243 0x11e4116859e8247)) (q (w 0x10a43338193050e 0x49c54e8a8107c6 0x14532849b023e 0x1c1d083a30bee) (w 0x4fe03e8343070e 0x88c07b8b5f02a1 0x494161803303e6 0x26c534860d142e))) (q (q (w 0xb0453883c1027e 0x2ec1c383a30742 0x27fc530413f800e 0xf0409386ac8287) (w 0xe1c00280af14ca 0x1f41ee80070bee 0x12c45aa8a6282c3 0x17bc23c84e3046a)) (q (w 0x94402d8b5682e3 0x1954301859b1652 0x121c29b85ef0cb6 0xd241e080e302e2) (w 0x1a641a1833f0696 0xe1c16185ef0c56 0x2ec1fa85f700fa 0x1c160813f02c2)))) (q (q (q (w 0x87429d859a82e3 0x47c0718b0f033e 0x16c094833f0696 0x18ac32d86990c96) (w 0x17dc03e85ef0c06 0x4fc0b080bb07ea 0x12c424180f70582 0xe1c003817108fa)) (q (w 0x88c1a181428253 0x4a405881250782 0x17dc1c3817101ee 0x4fc1ee83f5000e) (w 0x50c595412980fa 0x1c2fb807d070e 0x1e607180788287 0x38e32788b30c5e))) (q (q (w 0x195c313807903a1 0x8dc04686210c36 0xd2c1e0821b01c6 0x47c0a18343067e) (w 0x4400b80fd0ce6 0x165c29f847114d2 0x1224161859309c6 0xf741fa80bb091a)) (q (w 0xe9409f816100fa 0x1e600383870252 0x26c1e08b350c15 0xe9403c801914e2) (w 0x4fc1ee81610252 0x17dc05d807d070e 0x2d545b04079800e 0x11e427184b1011b)))))) (q (q (q (q (q (w 0x17bc04640e38bde 0x4860908078811b 0x38e24182c301c5 0x166c122824d0119) (w 0x23616184870a6e 0xd2408f827d035d 0x1a6432589190696 0x1162094c5ef0bea)) (q (w 0x12c409480b10c0e 0x38c04680f708fa 0x1c2fb83870582 0x1f41ee83f500f2) (w 0x191a046c12102c2 0x384314861d10f6 0xd0c1e0821b054a 0x19cc0e181cf0286))) (q (q (w 0x14fc2388a6901fa 0x1e405d84890586 0x58403e83dd07ea 0x164c1c3808d074a) (w 0x4842cb800709c6 0x11ec0f980f081c7 0x2ec27180e30032 0x1f41ee80790bee)) (q (w 0x2341d2812102c2 0x3c2071c007070e 0x200c45a8245049a 0x58404683a501c6) (w 0x1f41c3812107ba 0x1e400385f70176 0x2bc3e6869280f3 0x67c327408d800a)))) (q (q (q (w 0x7cc11180f7161a 0x4941618add0782 0x2342f780b1142e 0x107c42686850cf6) (w 0x19dc383408d8846 0x2a7421487b881c7 0x29941e081270686 0x3c61c38005015e)) (q (w 0x49c27388a71571 0x252a090c471097a 0x2a0a094c0bb00f2 0x7cc11180f7050a) (w 0x2c450b81250586 0x10a421586870bde 0xafc04680f10252 0x1f41c383a10582))) (q (q (w 0x3c603c80070176 0x48407180290f55 0x108c2128a4f0cce 0x1e420e80bb070e) (w 0x1c03e80f107d6 0x23cc56d87cc81c7 0xe1c238892f15ba 0x1e43774121800e)) (q (w 0x4a607186e8824b 0x161c19583690625 0x178c3ca84690b5e 0x107409282670252) (w 0x1f407680f107d6 0x1b8c05d86e101c6 0xb0415f808c81c7 0x1c03e83870742))))) (q (q (q (q (w 0xe1c160808c81e3 0x3c41f9800700fa 0x3f445c88b48253 0x1af409483a5011a) (w 0x107c07883f30d0a 0x1c03e83870846 0x12f4376408d80f2 0x21b42e6857109fa)) (q (w 0x5dc4bb88aa81e3 0x3c414a829304be 0x1ba437885690baa 0x1f420e80bb0dc2) (w 0x4940468299000e 0x38c1c383a3012a 0xfac48d40fd8276 0x21aa094c7010e5e))) (q (q (w 0x173c2b880f1052a 0x1b8437886ed0baa 0x48405d808d0252 0x49407e83eb07ba) (w 0x3c603e841d000e 0xb0415f8aa30c0d 0x1f42158429000e 0x38c078827f0936)) (q (w 0x29c400c88e481fb 0xe841d286710d06 0x9fc55b849b01fa 0x23407884290856) (w 0x2ec03e838701c6 0x1b7c003c079000e 0x1f602c82fc80f3 0x2814046c1ed142d)))) (q (q (q (w 0x79c13188608177 0x144412c40e38bca 0x176c0f385cd115a 0x1bc420e80790522) (w 0x42c276849481e3 0x3c437140fd89b2 0x1d5c3c182b081e3 0x49614a89928243)) (q (w 0x147c52a412984be 0x16142d685af0a8a 0x1e442e8413f88d2 0x2ea0a1c55b03ee) (w 0x2c446140bb870e 0x9f424d82a70bde 0x5c64c5864e82c3 0x1641c084dd0609))) (q (q (w 0xaf422f80dd0dae 0x232c0b841938742 0x1a140b086ef02e3 0x108c18b8455109a) (w 0xe1c1d0801b083e 0x1e41c387510326 0x11441ce83b907b2 0x5860b081708327)) (q (w 0xf0404380b10c59 0x74627185a082e3 0x193c12985430b06 0x9e414e812f094e) (w 0x7d424d8a6504fa 0x1834320809b000a 0x107c211884d0d0a 0x92c2d042358036))))))) (q (q (q (q (q (q (w 0x168414e8748846f 0x64c078426395e6 0xe8418f82628327 0x14ec1004263870e) (w 0x1bbc3f886e08657 0x11561a1866e8697 0xe42f9827d0445 0x116604d8a690c16)) (q (w 0x11e425386510d15 0x126c532854304fa 0x1a8c0b040898112 0x29c421682630d3e) (w 0xe8418483070036 0x6c22a4161870e 0x98e3a883870742 0x29c41e0808908b1))) (q (q (w 0x29841f18ae314f2 0x6c0fe819304c6 0x232c3a883870742 0x64c078816101e2) (w 0x2732044c75103fa 0x2243774161899e 0x80424184608113 0x7b411b824b142a)) (q (w 0xe841d18097011a 0x22400386e1070e 0x5ec151408981e2 0x4ba0c9c20108c2) (w 0x9243274263894e 0x22437743e38486 0x8dc1258ae68113 0xd2e1a586e10a76)))) (q (q (q (w 0x120c195c32b0b39 0xd7c26e82fa88ab 0xb5411a845f08b3 0xf640b882bd03fa) (w 0x1ee40fe83b908a2 0x7f42c88007073a 0xafc1d180790112 0x3c61c380f10742)) (q (w 0x5c626c84e90929 0x1bac08783a1057a 0x3c403c8089070e 0x6f614a81bc81e3) (w 0xc3415f80ef0dd5 0x108c20f86e10176 0xe8c1d082bd083a 0x3a42344235870e))) (q (q (w 0x175420e849888e7 0x1bc411a86e90826 0x29ba044c08901e2 0x1bba078c571052a) (w 0x2241fa83eb1236 0x174c0948900846b 0x11ee07481228253 0x3a45a644878dd2)) (q (w 0xfac20e84868a07 0x107428144878112 0x8d4243450387d6 0x121e12282a4846b) (w 0x5862b6810f02c1 0x4fa11ac2350dc1 0x1ba209fc5d504ea 0x5da290c08907ea))))) (q (q (q (q (w 0x594291c1d703be 0x8cc32e455b89ba 0xe9400e85ef0936 0x2340f680bb040a) (w 0x286a119c625070e 0x17bc0f882030486 0x160e1d282c108e2 0x293c1f982330d0d)) (q (w 0x2241ee82350846 0x1a9c50283a48b27 0xf74530842d063a 0x1a6c1198696885b) (w 0x2341ee842d164a 0x2242908593070e 0x2260448503046a 0x1ea119c6330209))) (q (q (w 0x150a11ac18302f6 0x224378426384c6 0xbec2c187688113 0x28143cc82bd153a) (w 0x2a1c1af833d149e 0xe741dc83d908ba 0xe1c1de82d508a2 0xc02216c3f307da)) (q (w 0x1e6415e805909ba 0x1e422c84568a07 0x11441ce83b907b2 0xe1c1d082bd05aa) (w 0x1e0c2a6823e88b3 0x175c13682b70b5a 0xfac1fa86ef0b0a 0xa441de80e708b2)))) (q (q (q (w 0x116603c83870dc6 0x14861c3861f0745 0xfac1fa89fd0ddd 0x160e04486e10a42) (w 0x3741af807d0dad 0xe8422d8457057a 0xe741dc83d9070e 0x32203ec2d508a2)) (q (w 0x111c06180f104ea 0x135402c87a30626 0x293c19d873d0dda 0xf641c380950176) (w 0xb54228839d0772 0xfd4377858507d6 0x36c06e86d70a06 0x160c03e83f5085a))) (q (q (w 0x1cfc05883bd05aa 0xe7403c83d908b2 0x114404483870772 0x11f41ef854280fb) (w 0x111c0f740f1852e 0x80c08080f083df 0x11a078c3a5040a 0x9d2023c13100de)) (q (w 0x18404180cf03aa 0x2c24510406f86ee 0xb4c1ab4083927e 0x29400641d5912a) (w 0x15ec1f24357813e 0x14841f5847a86ef 0x22403e86e90882 0xf960e0878887b3)))))) (q (q (q (w 0x10b61be84dd0a65 0x193a22cc07d0dd1 0xada230c4610486 0x6f412c80c10f06) (w 0x3b4148844101aa 0x1b8c39f85dd015a 0x1e422c807d0112 0x8dc18f82c488f7)) (q (w 0x7f41c383a10696 0x15943b0434b8b22 0x80c07882410dd6 0x3c637783a307d6) (w 0x1f41a583eb0245 0x19d422c80e90882 0xef401b8099140a 0xf6423d873f070e))) (q (q (w 0x6f409f407d8112 0x1f437785d50826 0x11640748441015a 0x3c203ec0890e7e) (w 0x2bc03e82030496 0x1cfc1de803703da 0xf64044838708f6 0x1ec070407d88b2)) (w 0x1f603e86f08113 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,57180443811881),(17,1044953874766020741),(18,98967322140813),(20,106111328813108),(21,1153060608130326709),(35,7305698876042572267655),(47,7674638263316085088392),(55,626464158362407490232370995336),(57,113260906021007),(60,92365956767829),(62,69276212584533),(65,1148557008704159797),(68,713082479799745032160612024328),(70,47834259169287),(71,77380587539282838314983444),(73,14429888659),(85,73752592523266994566766726),(90,118207634522244),(93,1842020082055028757),(98,1126021967399051411),(102,1004423675800354956),(104,454892702778335252),(105,76774980764684476340158606),(113,8301904129064598577312),(117,110016861721360227189096492),(118,12953329760),(119,1148557008570138820),(126,125907236135081),(127,454899300049502253),(128,454892702778163205),(129,10773389459995748507652),(137,101167217877125),(144,58337607609948269775757472),(146,140754602934447),(148,1148557008100360373),(158,1099008066954502340),(161,77078097798420458015973548),(163,140203236565158),(173,101716705206406),(174,3837386693622100205606),(176,1040457421158785193),(184,1139536612960837796),(185,220455974060076),(197,1071984268623061157),(199,77380587606836832189685934),(201,2028401911310838193864330094723078),(203,1436703261813415940),(210,3355828239),(212,1824013929413140486),(223,9408695258289840373902),(226,1783457341564592145),(229,1139536064882180192),(230,292766964148076561),(232,563005484933021741),(234,315820256432429002475495823508395256848520),(241,140199880695953),(247,17114587340),(260,846777897163456660),(261,73751411801025942693945478),(265,69827377741886),(266,1819489987813916716),(268,69827377356839),(280,495453140528185385),(281,14315123785353289572356),(282,2951681734118866010120),(283,563009333223759925),(287,1126004373065261234),(297,3689754181594427990037),(298,4575067281746565644332),(299,37782510954693660795895829),(300,12953559214),(303,139100905971886),(305,5963330505628775702391204922843142),(311,12685058222),(312,495453140527947798),(314,16980091054),(317,1819524072808636460),(325,140200686117036),(327,69825297276990),(331,224851335888900),(353,3837314625581896466439),(360,1031445275444158597),(364,2361457992901419450412),(371,118210855846020),(373,127008023109777),(378,98531217871284161563123718),(389,6612379995671306050116424070217734),(390,224306412503116),(391,9408974512256620175567),(405,563000534983155748),(407,56631627259945),(419,1153061709118496958),(422,69824827482127),(423,38387453479846891496267846),(424,77380034150470326601253037),(425,1153061706366836926),(427,12147925126),(441,15101280465),(443,4612109407376003186714),(447,70126220825214540153864254),(449,30830486412042050748956678),(459,9408839397120100843670),(468,42540427918928269018173453686568640606),(469,9408911461862038323398),(471,990910679573102740),(473,1031443076219551892),(475,9261364524272049627284),(483,999917878962077846),(485,127008023158934),(486,118211795656837),(488,1013428127954239648),(495,15053110685878018875453),(496,52232909922324),(497,1819489987679658030),(498,105015239254048),(509,9261364533069216522436),(528,1824027674583752780),(534,1153052361591488681),(554,37782953708079374922121269),(560,67128042189046841967775577988491526150),(561,1153045214564942037),(562,68725584339012),(566,15101239489),(569,1153045214564942032),(579,562985691710447648),(583,9445872510600803426485),(586,1062977070777794724),(588,140752589668572),(589,5838979091),(600,68726054076475),(604,1071984270166769830),(605,9076843046387410346119),(606,60480052568105),(627,53881573171238),(650,1148545463832297679),(657,12483698857),(658,38388006877664403509452853),(685,837762450564874376),(703,15053115172981817532478),(711,74357940935341590908985522),(727,1153060608667254972),(729,1148536666665402575),(738,69825297096763),(742,1153061708313116862),(756,213856219611140),(757,572010484829167686),(758,216055242866692),(759,218254266122244),(760,414377898519330836),(761,213858904293420),(762,222652312633348),(763,563007134804648013),(764,604186074354943536038968729682),(767,3252489),(770,3350797),(774,3252501),(777,3350805),(779,3173119231343938551812),(780,3350807),(781,3186971),(785,3318043),(792,3350817),(795,3252517),(798,3350821),(800,3252519),(802,3350823),(803,216057927548972),(804,213861052039244),(805,217707194990636),(806,216060075294796),(807,222105241501740),(808,224854020571180),(812,77380661294670157846200361),(820,3984965149811403989012),(822,3219781),(829,3252551),(830,3285319),(831,3318087),(833,4575224926977527496780),(834,222657145061452),(835,217709342736460),(836,218259904036963),(837,224307217989731),(838,216060880781411),(840,3318097),(842,20771215912812273885561248038315737132),(844,1783494178157273166),(849,3318111),(850,3984965149812410720297),(853,222108194734179),(855,3837377668281373466665),(856,117111210000518),(866,4026966036),(869,9445881513402145570985),(870,9445746397716005191887),(871,1148541614803321039),(872,1148541614467588280),(873,454896551270432809),(874,9003002017000365129797),(877,1035953268285317136),(878,55528894308372),(926,463924093772251215),(927,51682885672982),(928,563009333223923780),(929,468430990793293846),(930,1071984270166614182),(931,1153061708313116883),(933,51682885287958),(934,4161183766),(935,1153061709319676109),(936,50583374045204),(937,69827377725500),(938,1067452076055625780),(939,12953575596),(940,495453140528439366),(941,9408979022452780179644),(942,51682885673030),(943,4649007398023202455628),(944,9408979022453115945148),(946,1040432680804884615),(947,140200551858348),(949,69827377872990),(950,3557064724),(951,572017632124526614),(952,234199826416320516),(953,101716972797992),(954,139102651064525),(955,69827377872958),(956,9445881522748867313852),(957,15101255815),(958,69827176415297),(959,1026943867390058592),(960,387322213545590788),(961,106115355779241),(962,990910679573176468),(963,9445602263833614033056),(965,1153060608197492924),(966,3837206516649643122693),(967,3320765255823988736044),(969,1098981675520925843),(971,9445872513898734166197),(972,47834460618772),(973,4612172464368527310884),(974,468412297619251205),(975,563000534983155732),(976,1139529467276443796),(978,1153060607593390268),(979,140754468577468),(980,118761551667347),(982,138544975421525),(983,468430992873914404),(984,1153060607592603709),(985,69825498669118),(986,46733808001044),(987,1044961022799683748),(989,9445872504002324045993),(990,572010484829003798),(991,869295894495019144),(992,118761551667348),(993,69823350849574),(994,9335097462319832473764),(995,201766424133708),(996,4095636601008770613294),(997,9445881522749001547998),(999,2140029502323630850052),(1000,4026966052),(1001,3689754181594427990020),(1002,554002134774620196),(1003,572010484829143110),(1004,16980336855),(1005,76473561146694288360972484),(1006,4161183782),(1007,3837377660034230853670),(1008,69827377856604),(1009,69823350874150),(1010,1153052362061512877),(1011,140199880671404),(1012,140204578291884),(1013,140750441873584),(1014,77380550686333686760472748),(1015,999903583431557270),(1017,201764276387884),(1018,563017029805252677),(1019,81919790981188),(1020,1040433780048076967),(1021,31131979875570177766735876),(1022,563000535318700052),(1023,495453140528119846),(1024,563009333223923732),(1026,68725651431484),(1027,563000536661000252),(1028,140202498285778),(1029,9002839869819446468756),(1030,8560320698775009263749),(1031,69825297104947),(1032,9408965512754617868478),(1033,122602056810528),(1034,1153061709319823535),(1035,12818104342),(1036,3557081110),(1037,3136320334185749331972),(1038,990895282853150867),(1039,68725651243059),(1040,1153061707843354796),(1041,1139529467276443669),(1042,990912327162527892),(1043,292766963879641105),(1044,1013430876867526816),(1045,990910679572062229),(1046,486445941139071012),(1047,9076766473646993752159),(1048,1153052362061488304),(1049,7674638264415596716168),(1050,1040455223679320279),(1051,8302025731202809495692),(1053,38387490413869084560539692),(1055,9445746396616225038496),(1056,9445872500154570481824),(1057,1153027620096901280),(1058,9445746394417134698656),(1059,9445746394417134690464),(1060,9445746396066469306528),(1061,9261364506677715837076),(1062,1783478785128718412),(1063,9076843046387409870919),(1064,990895284665188500),(1065,1153060609606852796),(1066,9076843046387410083975),(1067,9408852906269715513494),(1068,127008962699430),(1069,56631627399206),(1070,140203236270257),(1071,1040455223477338247),(1073,382843355748802580),(1074,139101174472878),(1075,9076870068535266418886),(1076,9445881518899099844780),(1077,9445881518899099713708),(1078,9445881522749001416894),(1079,495453140528414761),(1080,68725181653069),(1081,255035294982229660999998291972),(1082,490942942623146004),(1086,53332421550148),(1087,572010485097603104),(1088,140204712845502),(1089,1153061709319692478),(1090,9445881522747390746814),(1091,9445872510600199241915),(1092,140204712845505),(1093,468430992672604201),(1094,9003002018649834406069),(1095,77380587633871627382005948),(1096,8523227183),(1097,27490542338055),(1098,936845490254913669),(1099,1148524020469465248),(1101,4648867771589467684908),(1102,4648867771589669011500),(1104,68725651243067),(1105,9408965508355497582782),(1106,69827176046639),(1108,77379960255384546129690686),(1110,140200686092464),(1111,4575283472122610548780),(1113,2361444477154332344336),(1115,127008492937429),(1117,3099395315889445421062),(1118,1148557009711120606),(1119,1148557008100319422),(1120,4685941425713019625513),(1122,27491079413798),(1124,68725651152941),(1125,68725651284027),(1126,549493036112207895),(1127,1004420927289540672),(1128,468430992672219143),(1130,1148556459484610662),(1131,486445941273698340),(1132,1648378493358686257),(1133,3837386691975785865248),(1134,1135029716073300092),(1135,12818202662),(1137,9445881511203122577584),(1138,468429892825489444),(1139,468400752277233669),(1140,200664764760108),(1142,8523595835),(1143,314454301358410541687518576644),(1144,141295700901952),(1145,3837377684775725842509),(1146,1153061707843354814),(1147,130857387729111),(1148,140203236540631),(1149,4685909891720273322016),(1151,1148555359436914878),(1154,33539064479766),(1155,572024229395554366),(1156,69826370846779),(1157,9445881522749001441487),(1158,9445881522748866920621),(1159,1148557008100319413),(1160,9445881518899099869374),(1161,4021840617514677665836),(1162,1837529677708247086),(1163,68725584339004),(1165,140204712886453),(1166,563003285440184340),(1167,995413179688255574),(1168,1148544913472413846),(1169,9408947493957323702462),(1170,50583642480708),(1171,9335151509363248971948),(1172,69825297129494),(1173,1148553159809441964),(1174,4095636594411230838790),(1175,56631627472937),(1176,140203236368577),(1177,1153060608197394608),(1178,1153060608197230779),(1179,38388006931716396070641746),(1180,126459138875433),(1181,9445872513896452366510),(1182,9445881518899099721900),(1183,140203236311206),(1184,563003284902903825),(1185,12953534641),(1186,9076798001593969074199),(1187,609136625549340423124380074134),(1188,119861197504711),(1189,69277554573364),(1190,68726725247067),(1191,562985690770808864),(1192,1108004270019068111),(1193,70126110225840185393381574),(1194,73752444949314404689027219),(1195,8191327264457340993574),(1196,1153061709118619823),(1197,959367887847833774),(1198,3837386693622905561120),(1199,4021840609817492029444),(1200,269901155104287026273338302525),(1201,68726255427661),(1202,56629211316271),(1203,56628204453895),(1204,807170154911494033511581073447),(1205,468430992672694351),(1206,9408902454662783434928),(1207,1148538315999994054),(1208,563017030878896181),(1209,69823350931488),(1210,9335178535360133865692),(1212,9335065929974743072916),(1213,1153060609606852828),(1214,9445777926760882086064),(1215,9408979019154983493822),(1216,495453140528439343),(1217,3689691126247949647876),(1218,9003056068993060610221),(1219,9003074085041173471396),(1220,1153051262550024368),(1221,563000535318634528),(1222,1153061707440644256),(1223,15101255873),(1224,67076786634805),(1226,1153045214564942039),(1227,120960776315013),(1228,9076870068535266394319),(1229,1153061709118496990),(1231,1071984270166999255),(1232,1153061707440578750),(1233,70126147096801536703266948),(1234,139104060448961),(1235,1153061708313141438),(1236,140754602811582),(1237,140200686092457),(1238,626467785988668793330532401328),(1239,140204713099439),(1240,436884902143926289),(1241,69827377741889),(1242,9445746397716005126337),(1243,9335151507164830122148),(1244,1153045214564942040),(1245,572025878663061569),(1246,1044953874698895496),(1247,118761685901447),(1249,9445795942808658911401),(1250,81919455436868),(1251,9445795942808658780335),(1252,9003002018649833898131),(1253,9445804952206936891567),(1255,8302025743848535875744),(1256,69823350931504),(1257,1071984270166909094),(1258,1013431976446263501),(1259,69823350874134),(1260,562985691106394148),(1261,923334691372802184),(1263,140204712960181),(1264,1153061707910340784),(1265,1153051262549876912),(1266,2597141),(1267,140204712845487),(1268,1062977070777794597),(1269,70126220762165797121491079),(1270,563003285440184388),(1271,1044958823105200264),(1273,140204712960220),(1274,9335178535360133562461),(1275,9445872506202891190441),(1276,47834460635158),(1277,1837528577726980174),(1279,4685878361574743728172),(1280,887308094182588581),(1281,1148541612991152304),(1282,1842018980395655174),(1283,563003285440069692),(1284,77380587633871626241040558),(1285,2535603286540910613948541442342918),(1286,563017029805056045),(1287,418881499220639797),(1289,563000534983090213),(1290,563000534513369133),(1292,1468229559052197894),(1294,626473226745202394264494555204),(1295,140203236565207),(1296,140204712976574),(1297,9261373532570748764310),(1298,631423777755100336306609701014),(1299,572025879535558743),(1300,563003285574426644),(1301,117270416639039205540323372),(1303,1031445275242807444),(1304,140200685994045),(1307,9445872513900344942653),(1308,572010485164728352),(1309,572011034853392434),(1310,1153045214430666912),(1311,114905475432480),(1312,1144045712428376238),(1313,9445872504003465158832),(1315,16980222145),(1316,1153052362061512813),(1317,9999654948),(1318,59380540940324),(1319,1837521980522930254),(1323,56628204609558),(1324,2990417),(1325,4094124070),(1326,468430989384081446),(1327,1144006672785416293),(1330,5838782483),(1331,563017029335531597),(1334,14315123789751604518916),(1336,391841756427231236),(1337,9408852905719624155286),(1338,1153045214564819104),(1339,68726725025851),(1340,563017029805154349),(1341,1252047979570151442),(1342,69826371084375),(1343,69826370846742),(1345,38386900045993434027507756),(1346,1022438075987951764),(1348,117107988676740),(1349,30829305680793252013326340),(1351,572025878663061566),(1352,572017631654699070),(1353,572017632325853246),(1354,1153060608801571021),(1355,16980353230),(1358,3763541157889266212870),(1359,56629010014249),(1360,468430989316923400),(1362,1099008066820260036),(1364,3763487110841554223108),(1365,604186074354943536044875022504),(1366,549493036447842323),(1369,51682885648403),(1370,69825297104934),(1371,4685941425714160476201),(1373,468429893160902701),(1374,387337607043923972),(1375,68726725238869),(1376,122604069830694),(1377,90713736257586),(1378,69827377856572),(1379,69826371108929),(1380,572024229395619905),(1381,2576175538225075449395465706487852),(1383,572010485164728400),(1384,810742502202318997),(1385,68723436593188),(1386,572024229798355023),(1389,3837377684775725506565),(1391,67076786634771),(1392,17531121683047830522052612),(1394,68726724976693),(1396,27203708975711765798461486),(1398,4575224926977527496773),(1399,30829748429675369062522886),(1400,119989724911358835788398615),(1401,563017029469773901),(1402,554003234286264358),(1403,4575080794195117875246),(1405,240189082819664412155060797484),(1406,1787976882365546500),(1407,57181517570055),(1408,468430992672546863),(1409,1148555359436857534),(1411,292768064666509353),(1413,14647097629632178044934),(1420,9408979023552627589310),(1423,391859901523107847),(1424,572025878461669447),(1425,572025877991931983),(1426,1567320846489067599),(1427,98531217857769513719308294),(1431,563017030409134125),(1433,119688342177844645083955253),(1436,139103322226881),(1439,69827176546369),(1442,30226281806164425760096260),(1443,140203236565190),(1444,1040455223477846212),(1445,15053115190025522962517),(1447,139103590449316),(1448,1148541615004565708),(1453,2109625631958914394985129966616580),(1459,46732801286149),(1460,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744009,get4 s2744009 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744009 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c13a885102ed 0x48e0d1812e81e3 0x95a09fca650936 0x178415941bd884a) (w 0x7dc08487830eae 0x15a4133820d0412 0x1b8c3b981bd0dde 0x1e400380950dc2)) (q (w 0x17841d441bd80fa 0x1dcc132856901ce 0xfac37086e30dde 0x10940de83a31452) (w 0x6f603e8007070e 0x1e437480ed01c5 0x482071c6e3037a 0x6f606481218182))) (q (q (w 0x1dca071c0e30dc1 0x38e07186e1000e 0xac419a81e500c9 0x4843ab81bd018e) (w 0x31e1048109021a 0x8842dc828504c5 0x212c3cb4121843e 0x14b20dec56904ce)) (q (w 0x796381875509b2 0xe409786451229 0x29fc11184a9034e 0x9fc21583870782) (w 0x190a12bc00700fa 0x12a40d3812f0352 0x9fc2e18ab5068a 0xe1c1de8037000e)))) (q (q (q (w 0x1ba20d4c07d0e7e 0x40a131c07d084a 0x11c424484850032 0x2742081c6eb0dda) (w 0x123424e859711b2 0x2742081c6eb0206 0x15e4126859b02fe 0xd2e2808694866b)) (q (w 0x7ac0cd826f0421 0x1aac25885431506 0x11dc2b6810f0696 0x6c00c83a10206) (w 0x109403c8007070e 0x2d2c14b863d0eee 0x95c058827f0936 0x15e457986850d8e))) (q (q (w 0x38c19a842b0852 0x11d4376410380fa 0x15b408784db092e 0xaf416086eb0696) (w 0xcd40818751074a 0x2bcc3bb8b4b052e 0x109403c83870af2 0x1f413f849b0856)) (q (w 0x40e07182570162 0x7ae375810f169d 0x6c14b830d057e 0x11c0694335857a) (w 0x3403882e300a6 0x32406180bf0626 0x3a41398315001e 0xe841f5868314e2))))) (q (q (q (q (w 0xa642da8387066a 0x10a4212841d00f2 0x9fc24d82630856 0x1bbc03e80b1015a) (w 0x11e07182570206 0xc3414b82c103d5 0x1d441d282bd063a 0x2c408186ef008e)) (q (w 0xe1c13f849b04ae 0x10ac214807901c6 0x16dc466404780fa 0x11d437684ab095e) (w 0x15b4087849708de 0xa5c16086eb09b6 0x95c24d83bb0162 0xaf418e830d04fe))) (q (q (w 0x11c04a8751074a 0x10a403c80e3070e 0x23ca023c07d0856 0x11c0d4407988e2) (w 0x1dda023c6e101c6 0x236415140bf84f6 0xdbc23440e38b7e 0x10a457641038bbe)) (q (w 0x7ae03e84250856 0x25c04c85ef0d31 0xc4a12bc3a50742 0xd2e21a8335887e) (w 0x19fc2a184a705b9 0x88410f86430b72 0x48621583bb0242 0x22440d28089054d)))) (q (q (q (w 0x92423043a984fe 0x4bc03c83bb8326 0x17ec31f804f0752 0x17d418c83250c56) (w 0x1a0c2f785e90bda 0x1f8c1d282570132 0x283a03cc1ed04fe 0x10a403c81eb0a4a)) (q (w 0x4841e080af0856 0x1c03e81ed011a 0x282a03cc387008e 0x4be0f685790a4a) (w 0x17bc32582850afd 0x171400e8181052e 0xc74507820503d7 0x2ce43774297873e))) (q (q (w 0x2bc371812f0633 0x10ac09083c100f2 0x7b403e8007083a 0x11440238387011a) (w 0x1dac1a2825680f3 0x2ce418a834a8243 0x48459286ef0d06 0x2ec340869b0616)) (q (w 0xe1c04681ed074a 0x2bc14b875d08a2 0x1d740d4873f0dc6 0xe1c04681ed00f2) (w 0x98c03cc04700fa 0x80c18e81ea8243 0x4be0f683a5040a 0x61e0c3817d00f5)))))) (q (q (q (q (q (w 0x37c0c382350401 0xa14141845d0c96 0x293c2bf833d069a 0x18ac3ae81ed07e6) (w 0x17a42fd804f0dd2 0x4bc04c80bb0bde 0x1d740d4873f015e 0x23400380790242)) (q (w 0x1e6023807d070e 0x7b413f83a90775 0x1ba418c86e28243 0xafc19083170242) (w 0x10ac5a5830d009e 0x1c20e84250852 0x17d405d83a100fa 0x17a42fd85ef0c56))) (q (q (w 0xe8c04b808d0132 0x1e023838700f2 0x84c3a982831665 0x33419b83128243) (w 0x2694136843f086a 0x1b8c3778b390826 0x28ea066c0950dd2 0x2864162830d08e2)) (q (w 0x33422b833d062e 0x1c3ae81a90242 0x2ec2f786750d02 0xe841d180970132) (w 0xe1c04681ed00f2 0xada003c04700fa 0x62416c40479286 0x1f1203ec1ab00f3)))) (q (q (q (w 0x99406340cd8216 0x42e28684b6818f 0x14c2081c43f0205 0x97c2d381d70a26) (w 0x4be22385cc8243 0x124a0c3c5df12f5 0x5da0d4c4e909b2 0x6cc06c41eb89ee)) (q (w 0x95e26a89ea846b 0x95a131c0391551 0x66c0bb425780a6 0x10042088312852f) (w 0xc6649e886a8617 0x1252090c36f0241 0x148a190c4eb0592 0x14443f643258526))) (q (q (w 0x792134c25904d2 0x98413a85230a22 0x13f425c41e58b22 0xd2e00e886284c3) (w 0xd362a28551092d 0x1cfc110834304c5 0x1d72131c3870782 0x1e3a17ac84d05ea)) (q (w 0x22721d4c3f907e2 0x23a427243bb8346 0x116614987ee87b3 0x14d2234cb2708ad) (w 0xb5417f447b86ea 0x4b43e7447d8092 0x98616a8260890b 0x8145a2801d0749))))) (q (q (q (q (w 0x2f430d86328913 0x924121810507da 0xe8c00180af0122 0x7b42448203040a) (w 0x1b40404091870e 0x1be20d806e817b 0x6a2082c2790429 0x61e2b281870aae)) (q (w 0x16b210ac1d3031d 0x113c435448984ea 0x16b42d58a9709e2 0x12362c2895904ea) (w 0x63a07cc0f911dd 0xd6443641b38366 0x63a253c5850b92 0x1ec4334418f87d6))) (q (q (w 0x142c25c44ab840e 0xb4e16982fe8a07 0x1de4290c4f10515 0x142c29945259442) (w 0xadc11f89428aff 0x2884290852c8b07 0x125a290c85d0a12 0xc4a2c9c2cf022e)) (q (w 0x14b42c385978a16 0x280413581e110a6 0x13a424984910592 0x131c375856508ea) (w 0x14b22cfc4bf0dbe 0x1d5c2e184f109fa 0x9b407382b704ee 0x219415b45ab884a)))) (q (q (q (w 0x10b43dd850d0eae 0x16ac37480ed06fa 0x1bb40fe859f03ce 0x1bc22cfc007097e) (w 0x12fc376859f0a42 0x28143404521800e 0x11a61c383a308d2 0x250c16489e30625)) (q (w 0x1ca22cfc4910b0e 0x26da2d5c6f9098e 0x155c2cf45b78aca 0x13a42b28853126a) (w 0x16e652f87348b3f 0x12da2e7c51712fd 0x131c37545178a2e 0x12fc36f859f0bbb))) (q (q (w 0x1c0c26386f28bfb 0xe0e1a283828c03 0x14b22fec5fd000d 0x219427489430a1a) (w 0x17f412d82670c02 0x17f62908007097e 0x28e41f583570379 0x16241ff8796837b)) (q (w 0x142c28681770626 0xdf4521842d0f76 0x36c3b281bd0dd2 0x1b843b981e70f0e) (w 0x4ec2908007097e 0x99c37041bd8bfa 0x1bb429081bd04cf 0x17842c885211296))))))) (q (q (q (q (q (q (w 0x12fc2cf86ea837b 0x1c26085e1000e 0x17e20dec26d037a 0x1e2c42983eb0aae) (w 0x173a1abc56509d2 0xa2e432826b0516 0x24ca290c4d70b3d 0x1d5c023459f86fa)) (q (w 0x85610a82b68b9f 0x1c3b684810f31 0x17e6286842c8903 0x140a0dec1bd0dc5) (w 0x1fe428b450385c2 0x1f6a28bc57102ee 0xdac2bf45fd8592 0x180627881768aff))) (q (q (w 0x26620edc1db1065 0x130c46b46038a16 0x144e289852a8c0f 0x9d2026c0dd0099) (w 0x15942c2877912b2 0x101c2d8460f89d2 0x47413044078b0e 0x1846149876684c3)) (q (w 0x261a30dc4130ec1 0xd8422e461d8996 0x18962fa83e28c3f 0x16a20f5c58903d5) (w 0xc4a20dc4f50836 0x7ac2d74629888e 0x7ae20982750b5a 0x20d2315c0f50401)))) (q (q (q (w 0x110c1cb462d87aa 0xf7e2ca83de872f 0x140a190c4d70641 0x1754485450389a2) (w 0x123e2b6848e8b2b 0xf422eac5df1485 0x15940d443d181d2 0x164e2b685928353)) (q (w 0x180a2cfc5df0b3d 0x159420d460389a2 0x18be226890e8837 0x251a319c4c51541) (w 0x15940f546358aea 0x2ae2b780aa83d7 0x50a31cc4c70299 0x89406341438aaa))) (q (q (w 0x183e2e9860e818f 0x297231dc59f1359 0xa44488463d8256 0x4fe002813e8c7f) (w 0x792037c05900dd 0x177c09041e58ba6 0x12362e9848c8243 0x1e4a134c5db04d1)) (q (w 0xaa322c56904e6 0x39c063402b891e 0x123e2ed863e818f 0x9a20f2c27303c9) (w 0xa4c49d426984da 0x194e2c282950c7f 0x16b42d785890c01 0xc942e6460184ea))))) (q (q (q (q (w 0x1802192c50f13c2 0x155c2d84655824a 0xaf41fd85b08caf 0x18fc51043fb87d6) (w 0x18fe2e98585102a 0x34a32ec88f0ef1 0x1bc0ea40d3846a 0x1be1c080e500b2)) (q (w 0xe8a0eaca8b0fc5 0x12fc1c3879907f6 0x13143954235800e 0x131437643fb8df2) (w 0x1b7a334c6df0ccf 0x131439c466f8bba 0xfb454e46718dfa 0xefc01b846907e6))) (q (q (w 0x9842e143ed870e 0x11a621287d7156a 0x17f4203c4070625 0x12fc55581910c06) (w 0x13a430e8475000e 0x180c18946738aca 0x287233bc54f0b0e 0x8d2341c4e90aca)) (q (w 0x170c2bb86830706 0x9fc3be80af04e6 0x1f5c01b84e90aca 0xe1c0de8425077e) (w 0xe0c2508ac68707 0xda61b489ce8707 0x1a349c27f08d1 0x153c34146958cde)))) (q (q (q (w 0xe1c55586730322 0x11d424882bd0c3a 0x12fc34a84e90aca 0x17f433b4673800e) (w 0xaf433982730d06 0x12fc1c384750922 0x1a542748565000e 0xdc18b89828ce7)) (q (w 0xefc1de8457010e 0x6c15e80ef083a 0x27cc1f583a30742 0xe1c33983fb0ce2) (w 0x3be34a8477000e 0xd1425083ed0e09 0x10943eb8ac7000e 0x3bc003867307f6))) (q (q (w 0x1a0a1f6c387037a 0xfb2341c2bd04e6 0xfec21287d70706 0x1c1c380ef0ce6) (w 0xc4a077c695037a 0x14ac1ff840f0a1e 0x12fc338837d13e6 0x165a1c1c5df09d2)) (q (w 0x19dc295897507fe 0x11d424882c906fa 0x159400384bf0706 0x3bc2ef869509d2) (w 0x18740c88aaa8707 0x8ec06b419188ea 0x5dc1ac827701b6 0x14641ad82a30552)))))) (q (q (q (q (q (w 0x14ac0e0818d036a 0x12fc0c8837d0b3e 0x16d42ef84e90aca 0x271c2cf418d8482) (w 0xd5c0c6825f06fa 0x13a407785df0706 0x6f425f83870d2a 0xe1c34940ef800e)) (q (w 0x145a0c6c007097e 0x111c0c8c52306a2 0x14244cd82930756 0x8ee2c285d31442) (w 0x3bc00384bf0de2 0x5dc27886ca86a3 0x28844d782930a46 0x154407786f10ba6))) (q (q (w 0x130439c429386a2 0x130438243518e6a 0x7a403743578e06 0xa9c06e806f8db6) (w 0x4143ee8a8b033a 0x25c04c80ff0bea 0x120404681ed012a 0xe741dc84c10e56)) (q (w 0x3bc09d84bf070e 0xd660de800706ae 0x60c18b807b00dd 0x804027898302f6) (w 0xf8c2fd83a100ce 0x17a4527860908c2 0x26450285ef0bea 0x2444b28095012e)))) (q (q (q (w 0x1ca439e808d03da 0xe741dc83590e62 0x3bc09d84bf070e 0x6f4003829306ae) (w 0x1be3bf872a80cf 0x1c048c4c10dd9 0xdf40e584728307 0xd442e984410306)) (q (w 0x1c149806708a2 0xe844fd848a80cf 0x7fc1868537057e 0x29f42e18a910b7e) (w 0x2a2c44881a713a2 0x23424d8099140a 0xe1c13f87e30902 0x1a4c38041cb893a))) (q (q (w 0x72c3498728862f 0x1c25f8387062e 0x6f403380ef0276 0x104c07480f08397) (w 0x126c04a80991516 0x9fc3f18481011a 0x6f4077813b070e 0x1c25f837d0f76)) (q (w 0x72c24e85df01de 0x60c37586e100ce 0xf7c4c840678dd6 0x2ec1d082010d16) (w 0x12741c3879903da 0x2340cd81d481e3 0x2641d083eb124e 0xe1c0788799012e))))) (q (q (q (q (w 0x127423b813b037a 0xaf430e80f3019a 0x11d42b284e90922 0x33600384bf01de) (w 0x8ec06683170e11 0x3bc23a81bd070e 0x33600384bf00ce 0x177c274841313ed)) (q (w 0x33603380ef019a 0x1ce439e80bb149d 0x1e641d083eb13e6 0x3c60668067070e) (w 0x80404b80990c49 0x7b43b6808d12ca 0x1f420c1c3870e72 0x174c3bc81cb8482))) (q (q (w 0xaf40b880f30306 0x13a42b280ef01e2 0x3c60de80cd00ce 0x183a0c1cac30351) (w 0x7b412081830aa2 0x3c439785d30ef2 0x3bc03384e90aca 0x174c0f2877881e3)) (q (w 0x159423b80f10e12 0x3c6077806709d2 0xaf410380f302e1 0xe1c11a83a50482) (w 0x60e274856501de 0x2a2a0eac4a10779 0x1f8c2e184a3034e 0x1f5c494803704fe)))) (q (q (q (w 0x4ec0038387084a 0x64a0f2c1bd01de 0x7b4046812b0c4a 0x794395827f0fc6) (w 0xe1c0c180970132 0x19c23b80ef0276 0x60e0de80f1019a 0x9fc55a84a30fad)) (q (w 0x60c3828701084a 0x6f4003838701e2 0x75c0f540cd819a 0x19c06685df0b3e) (w 0x244375406781de 0x33600382930123 0x6f4066818d0dd1 0x1a0a066c0070122))) (q (q (w 0x43c0d481710aae 0x19c0778387019a 0x97c4438176819b 0x75c2fc40f18ad2) (w 0xdf43dd841301e2 0x19c0778007097e 0x1c04880cd0bbe 0x214c090831281e3)) (q (w 0x6a41ff840f0aae 0x177c078810f030e 0x19e0778067019a 0x3362ab85490b59) (w 0xc4a077c0fb0955 0x48620180f1882a 0x5c605083950f41 0xada0c1c28b0eb5)))))))) (q (q (q (q (q (q (q (w 0x61e136860103b2 0x6361ff840f0625 0x64e23a84cd0f6d 0x6a615a81b30575) (w 0xf8c0608063052d 0x29c2fa80c9019e 0x4444064063801e 0x9843b740a788ea)) (q (w 0x326050881c8183 0x3e400682570dbd 0x275c05880af00c6 0x186c07486f10192) (w 0x90c12080f30ace 0x18e03386e50832 0x15dc2c28ac90de1 0xa3c269869281f3))) (q (q (w 0x1bc20d9c27f084a 0x3e42d681b30ba6 0x90437184190dd2 0x3e603386e50ace) (w 0x1b740dec1930dd5 0x18c07c81e58dbe 0x1b943b680f30d8a 0x1b8411386e300ce)) (q (w 0x1bac0808a8a80c7 0x16fc27b8035034e 0x1d5c3ee821f0936 0x15dc09d821504ee) (w 0x6a42d685af0452 0x7b436280ed0482 0x1b8403386e50ace 0x6a6420831281f3)))) (q (q (q (w 0x102c0c180f90de1 0x159c24e84510bc6 0x3e603180670dca 0xb843fc84f90625) (w 0x16f427e84b5096e 0x153c2bb85890b0e 0x13542d685af019a 0x19c37285670832)) (q (w 0x794066c6e9084a 0x1db407980670dca 0x1b8407c86c50482 0x60c253812083cb) (w 0x79437885710522 0x18c03386e50ace 0x109414784688243 0x88401c83c28307))) (q (q (w 0x190409f41e58162 0xa14327864b0bea 0x1b7436f84d50306 0x64c375810103ca) (w 0x175c37884250b8a 0x3cc36281810242 0x18c07c86e90eda 0x7b403386e5093a)) (q (w 0x106424440638dc2 0x3a451e40f98ace 0x205407c41218816 0xb1c1da413f8b0a) (w 0x113c07841eb870a 0x266c4ac8a09088e 0x15c42c285d31442 0x8561c683be81e3))))) (q (q (q (q (w 0xb1c18980e906d1 0xf5c1d889790726 0x102c2b38063012a 0x18e03386e50dd2) (w 0x8d62f4860b0139 0x8ee11a80190401 0x6f607980fb0379 0x156a12bc38f1565)) (q (w 0x3cc29984b905e6 0x219410087f90a1a 0x334120826b04b6 0x3362f084d103ce) (w 0x36c0ec818f08b5 0x80412082b50566 0x33436f8229037a 0x9dc13f86e30bc2))) (q (q (w 0x10940f684d10306 0x1b942b3806308a2 0x18e37086f100ce 0x336142811f0fb9) (w 0x19c37285670919 0x1fa031c0630ae2 0xd54189407f80d2 0x2c4449418f864e)) (q (w 0x3ec41686d2837b 0x25ec2d4872909be 0x1abc04a86d484b7 0x81a130c56701de) (w 0xa4e07d86af1056 0x1b1214bc6511229 0xaee0f6823b8476 0x16bc2c484f10b9d)))) (q (q (q (w 0x7b436942f38b5a 0x81c0f888ba862f 0xa2e1458524864f 0x295a035c06b037d) (w 0x49407c41bf83da 0x3e62c2874f03de 0x159c20c80e705e5 0xa5450442f384da)) (q (w 0x155c42942958b0a 0x9842ac825a86a3 0xaf4352425b8ace 0x16bc2ac84df076a) (w 0x96c12082618b5a 0x3be2b380ef012a 0x159c1da8095011d 0x96e219899a811f))) (q (q (w 0x5721aac2911351 0x764432415d824e 0xd66141864e86af 0x1b4a1adc02b0e01) (w 0x4fc2b386fb146e 0x7bc4cd413f8b0a 0x16140f6813f0e62 0x111c094413f8e9e)) (q (w 0x194c4d483130806 0x7be17986f48253 0x95c11a8af711cd 0x6f421280cd0b8a) (w 0xbcc388438383da 0x90420c8260871f 0x16e436e86d3012a 0x9860f685670dfa)))))) (q (q (q (q (q (w 0x1be42d5841901dd 0x3e41798716876b 0x4a63a7812881f3 0x7b436e83830da5) (w 0xe0e26380670b22 0xe0c179802b0dfd 0x3e61c780f903de 0xd6c07c83b50e51)) (q (w 0x57436f40f981f2 0x4fe130813f0982 0x4a637e81290de5 0x1b0425e892f0a0d) (w 0xc4c27e812e82bb 0xa5438289a9097a 0x159c384874f01e2 0x4fc20c81290056))) (q (q (w 0x69c1a2892c81e3 0x203c10e87d70952 0x9fc058828f0b86 0x3c4094c4250f7a) (w 0xd6a078c6eb01f2 0x1ca42d586f901de 0x13442bf40ef81e2 0x3be20c80ee81e3)) (q (w 0x25ec2ac82cb011d 0x3bc20c802b0dc2 0x23e12b82348057 0x1b8a077c4191235) (w 0x3e6228802b0bc2 0x3ec36983270d5d 0x109447d845c825f 0x16f40d58504827f)))) (q (q (q (w 0xefc01b8a9c83df 0x4a43784261877a 0x114401585d30253 0x90411d402b81f2) (w 0x7b42b380670b5a 0x17844e140f98b0a 0xa5620c89f28477 0x2bba193c0af15f9)) (q (w 0x1d34110827d04f2 0xc9626e832486b7 0x195205ec36d0179 0x3e21b6c41d0ba6) (w 0x10643768aff0ba6 0xdb412b81fd00c6 0x1b8207cc5670832 0xbca077c0f901de))) (q (q (w 0x31a07cc6e30bc2 0x19fc32140c78152 0x12a40d986ec85e7 0x2ad414785c3077a) (w 0xac378842504fe 0xbfa077c0f901de 0x1eda1b6c4db0596 0x1304388438389b6)) (q (w 0xa54094438f8e26 0x3be07c80ef0122 0x6cc378429580c6 0x3e407782950c7e) (w 0xe4c404402b8056 0xc1401f82fa81df 0xae01586e8807f 0xae01585df0241))))) (q (q (q (q (w 0x3e61b583750625 0x15742a984d50975 0x6ce04382348243 0x21543a281b502c9) (w 0x7dc00687f902ee 0xf120dac55503f2 0x23e211ac43907aa 0xa562ec899b0aae)) (q (w 0x209a1dac3f50b39 0x142c43343df81ba 0xfee2f289b487db 0x2b82201c4ed0231) (w 0x14f41de440b823e 0x4da20ac96b067e 0x106625b84b5008a 0x16ba1ffc3ff1371))) (q (q (w 0x1b32230c4f104d6 0xf544234437886e 0xffe21883fe88d3 0x3ba11ac5730469) (w 0x91454140ef880a 0x232c3254431849a 0x10e458c44819316 0x9ac3ab44898ae6)) (q (w 0x2d1c022814684d7 0x15d417083ec8917 0x1236127862a87db 0x532250c4df0b41) (w 0xfbc18641818302 0x12ae003870c894f 0x12ee033802b0e31 0x206c33c84e70c8d)))) (q (q (q (w 0x5fc0a644d585b6 0x191a273c0f70c0e 0x2344360822103e6 0x135600384d50a0e) (w 0x13de2c285d310a5 0x7b404b80990c2d 0x145e1a1878e89f3 0xe8a28cc0971615)) (q (w 0x102441f45238716 0x153e40283a28a4b 0x12b22aac2831211 0xfbc4a6455b92d2) (w 0x15fe1fa88008acf 0x119a2cbc32908cd 0x2b4417446787fa 0x16340c883aa8b3f))) (q (q (w 0x142426985570b16 0x1fa0c8c5d91336 0x207c369407f80a2 0x16360f689d88757) (w 0xc4a217c42f08ad 0x25522d5c417080a 0x102a2d7c3950ade 0xcfc1b345b9848e)) (q (w 0x2d222dec45f08b6 0x10141d845c385ca 0x173e2ec88e28763 0x17a61fa887108bd) (w 0x1daa23dc4f308f5 0x7cc20544f389fa 0xa0c14282d88bf3 0x35e06180d68c03))))))) (q (q (q (q (q (q (w 0x12d425b804502b5 0x1dac42783bc808b 0xef61ba897c82b7 0xeba303c4eb0279) (w 0x4441c142f785ee 0xe2c20582208223 0x9fc30043838a82 0x1806276813c875f)) (q (w 0x16b2304c8d112cd 0x267c2ac85b10a3a 0x204a2a5c54b0aba 0x15cc45e45ad87d6) (w 0x183e13f89b08b63 0x112628784490b61 0x17021f6c4cb07d9 0x1f43b541ef83de))) (q (q (w 0x84c3a9822d0b32 0x15cc495407d8af2 0x14c171836c8c2f 0x14962f2852486db) (w 0x23d230dc17d054d 0x6ec3e5462b8bb6 0x19062c285cb1412 0x1fca19ec33d0829)) (q (w 0x84c0f785c50356 0x7be2bc842914fa 0x13342b684751309 0xe6e1cd858e882b) (w 0xb22c7c56d1309 0x19c373402d814a 0x9419c46438dca 0xe241f88376804b)))) (q (q (q (w 0xd241ee87c88673 0xa8c2e085bf0342 0x1d4c2bc89710646 0x102418943778496) (w 0xb2c30043fd87fa 0xc6c3c746018ad6 0xaa415285a1033e 0x1e2329c98b1196)) (q (w 0xbcc0914079845a 0x14ec3e1412385ba 0x38c19187c685e7 0xf742bc87530b36) (w 0x84c1a485790b3a 0x5fc2cd46558eee 0x1daa0bfc24d0546 0x4da338c2130356))) (q (q (w 0x12e41ae80410372 0x6e62ed83548083 0x17f2053c4cf014d 0x174c48643558aca) (w 0xef626b83bc86bb 0xa2a267c3d50b85 0x1784290428b8bae 0xe601c81228a43)) (q (w 0x61a091c4c309cd 0xdf42e741878bc2 0x139e03386ee8987 0x8dc19584df13d1) (w 0xe7e12582bd073e 0x14242e785710089 0x271410740458de2 0x90456245c3857a))))) (q (q (q (q (w 0x1bbc3cc80950422 0x6d426f85c3008a 0x163c2c9861d057a 0x19c2b6810f02c2) (w 0x11d41be8007097e 0x1b8405d8798808b 0x1b842bc8990836b 0x170e1c380670dde)) (q (w 0x4ec26486b50d1a 0x1c022849d08ee 0x64428a8b508baf 0x11d419085d70de2) (w 0x1bc22ebc007097e 0x5540a345c38b86 0x12fc2eb85c30b9e 0x132435a868d06fa))) (q (q (w 0x127423b80070276 0x941904045808a 0x94c1d1402589d6 0x6d418641558742) (w 0xe841f8857915e6 0x137c09e41b5870e 0x9842a28abf04a7 0x127400384bf02b6)) (q (w 0x56e1c38b2308ea 0x15141a684030279 0x19440be814a8807 0x12dc117819b023a) (w 0x137c28e8ac50832 0x13f410b87768a8b 0x151424a81190316 0x150c54e89f90806)))) (q (q (q (w 0x7400a84990992 0x1acc344800f0002 0xc3434387d307d6 0x107421481550c92) (w 0x12fc0da82bd02b6 0x127423b837d000e 0x15e4579804508ea 0xfea0adc3871646)) (q (w 0x1074214815507d6 0x56c377418b870e 0xb84020415b80ce 0xdf4285843f0083) (w 0x100e1648606836b 0x10a6200843508e5 0x1d4032443f86fa 0xa9c12080e10196))) (q (q (w 0x18c436088d901c6 0x3a4061827f167e 0x1144371830d0c9a 0x2c8c2bc8af3093a) (w 0x5541f583db070e 0x15e45798b2307b6 0xf6c130818b070e 0x15e4579849d06fa)) (q (w 0x102032c3871646 0x98420e83130a16 0x12741be8007097e 0xe1c591857915e6) (w 0x2afc0c481ee8083 0x2c8c0328041122e 0x163c2c9840309ce 0x12fc1c3815b0ada)))))) (q (q (q (q (q (w 0x11d424e8477000e 0x25844924041808a 0xc241f88917157e 0x6d41894065870e) (w 0x38e0228007097e 0x100c2b684110049 0x1141be80e30592 0x17642c5825a804b)) (q (w 0x10401286f1008b 0x127c258883a804b 0x1b8c13f8b3f02fe 0x15e4579843507f6) (w 0x1c20086ef0dda 0x941be838700ce 0x10fa020c6f107b6 0x28aa020c0410bb2))) (q (q (w 0x1404324883b0862 0x1daa05fc685017e 0x163437140e383aa 0x43c07981e70dc2) (w 0x1764378415b8642 0x1bc44f08312836b 0x1c25f83bd03ab 0xc920f7c1b50082)) (q (w 0x56c3788313087a 0x6d4273804103de 0x13cc21640418dbe 0xdf42f281e70316) (w 0x9fc0bf80be82b7 0x1b7c0ad86e31366 0x1945798b230dda 0x11dc1c380410af2)))) (q (q (q (w 0x1c33384e7004a 0x11fc4924025804a 0x1c1f88abf00ca 0x1c01280908083) (w 0x25c4271827a80cb 0x15e404d80bf86ee 0x1b8c30680050002 0x1a643428a9d0de2)) (q (w 0x10741a1819107f6 0x12741be89f90e7e 0x1bac4b1804100ca 0xfac03386ef004a) (w 0x2fe2bc80be8003 0x141415381ad0111 0x5c13f8b3f11b2 0x1b8c05f809b0022))) (q (q (w 0x1a3c36083fb06ca 0x1a143068631083a 0x1a6418682610c9a 0xe1c22885791646) (w 0x104032849d06fa 0x1bbc01286eb12c6 0x404383eb00ce 0x5e22081908003)) (q (w 0x1ec0278033163d 0x1ddc15381ad01c2 0x10c402d827b114a 0xfec56286e3049a) (w 0x1e642ff82c108fe 0xdf41f580010d32 0x181434285790276 0x98420e830d0c62))))) (q (q (q (q (w 0x19343478365093a 0x9437589630082 0x19400b86f11646 0x11441c380670dde) (w 0x5c3788937000e 0xe1c03386ef0dd6 0x19bc0328025000e 0x173a000c025000e)) (q (w 0x6c425b401790ba 0x962b885570fd2 0x93c56281850fa1 0x18b41648312809f) (w 0x167202dc4cf07da 0x1c6a032c57b07ba 0x226391807b80ce 0x2fe38580010e19))) (q (q (w 0x125a070c8c50299 0x24120adc4cd059e 0x2844e4418b845e 0x6b625182628323) (w 0x6d621d85971089 0x7be033802b0e39 0xd0c590422f8e4a 0xd0419f876a84b7)) (q (w 0x9ee21a846684c7 0xb3e17d832d12a5 0xc2626281270e85 0xc96061840107d1) (w 0x126c4fc84a30071 0xe600380af14ca 0x2be2c584470b95 0x28ba196c5db11c5)))) (q (q (q (w 0x2ac5684341880a 0xb544ab4365945e 0x3e417e43779182 0x27fc30c8a7a85fb) (w 0x15041c4838b061a 0xf760e4894e877b 0x6660cc833709f5 0xcde2718abb1589)) (q (w 0xfa621283ef00f9 0x18aa1fdc4250ce1 0x176423144118522 0x10c622685c6885b) (w 0x15744d180210f6d 0xc342728abe8043 0x1e42ce443f8d7e 0x117a03cc5790fc2))) (q (q (w 0xc6c2cc44478ca6 0x11a231c3f708ae 0x194421f40478bc2 0x8844a284ae88cf) (w 0x11ce2a083850a7a 0x48a24cc27d0be5 0x126e4ff87c9024e 0x9fc09384c506ed)) (q (w 0x13f452487e086ef 0x47c070449f8eee 0x11d4265841881c3 0x1c9220cc5710a12) (w 0x134400b44a39442 0xc743fa401786fa 0x10cc21e8312863b 0x49c17985be887b))))))))) (q (q (q (q (q (q (q (q (w 0xac03d42f384fe 0x1ec4dd873280f7 0x132e202882480f7 0x982266c1f50bf1) (w 0x160a279c4251646 0x2902282c54d0a8e 0xaac29685350376 0x37c1b184e48377)) (q (w 0x19442f986bf0c4e 0xd8e41d82968557 0x27fa192c4350649 0x13c21ac21308c6) (w 0x22440d7450b8af2 0xa140d285010256 0x110c06282e68257 0x91c45040c58b16))) (q (q (w 0x6be1f583aa834b 0x120c296c31f12bd 0xe8450a832b0b42 0xed43cf85390132) (w 0x257a195c1ed07ea 0x20041d3801d0906 0x68c24245458eda 0x68e0f6874d0442)) (q (w 0x4ae0958ad50f1d 0xbea204c4090f09 0x7c455642e385c6 0xcce19984fa890b) (w 0x1b9a23dc1e108f5 0x153637284fb8002 0x1c72204c3d70811 0x244a2c1c7250002)))) (q (q (q (w 0xe8c1d3831d0712 0x16742f8818901f6 0x1b8218ec5791002 0x61410343899276) (w 0x21422c7c24f158a 0x39c0ec894304b2 0xd9c52c84e483b3 0x12ec390431b8636)) (q (w 0x12ee51f853086cf 0xc4a272c3f71595 0x934328439b8736 0x6be0d782928a63) (w 0xa4e0338a290ddd 0x121a10ac41f0429 0x63c181441f84f2 0x17d20c7c3010972))) (q (q (w 0x3fc08280b10032 0x88453282010406 0x13e2058c1ed0fba 0x7b410f821d006a) (w 0x2b408e86348407 0x88a181c9d70fc6 0x16e2243c21f099a 0x133604b8099049e)) (q (w 0x25c21d8c3930761 0xdcc01144f98faa 0xec021818e86e7 0x1c2c033870c8087) (w 0x7ee0fd839a831f 0x27b21cdc24b0d89 0x9e424c4597870e 0x16e613286e08933))))) (q (q (q (q (w 0x9940fb8289047d 0x11342b9848e847f 0x166423f815484cb 0x8820aac38715e6) (w 0x6c0aa853b035a 0x165c149803913f2 0x22b201cc3f5000e 0xe344c841559286)) (q (w 0x1e3c23883e9035b 0x1f8423184e3052e 0x17141fd8a270af2 0xfec2e282ab0ea6) (w 0x1f840c48acf08b6 0x13444e942898ea6 0xae41ab82b48557 0xd5e3b986e08573))) (q (q (w 0x84a1f4c483074d 0x109c22b447f93fe 0x163c23f442784c6 0x123e26884c288ff) (w 0x1722054c0a90dc1 0xc62261c5111396 0x7e43704319889a 0x11862f0846083f3)) (q (w 0x2a4c14784a90fad 0x42608486e0851f 0x1b82107c20f0dc1 0x83437041138226) (w 0x84610886e0841b 0x1b82104c2090dc1 0x27c37040a5814a 0x28e05186e0813f)))) (q (q (q (w 0x1b82254c5690dc1 0x15b437045698ade 0x89611286e08adb 0x1b82086c10d0dc1) (w 0x97437041f783ee 0x43e08786e084bb 0x1b8208ac1150dc1 0x7f41144117822e)) (q (w 0x89e0fe82268453 0x1b8208cc1fd0231 0x9bc370427384e6 0x15be40586e084df) (w 0x1b8212fc25f0dc1 0x18bc37040938126 0x17164ad86e08b87 0x268a2ebc9df0dc1))) (q (q (w 0xf3437045f183fa 0x78e0f186e0879b 0x1b82055c0ab0dc1 0x50c370420b8416) (w 0x5860b086e08287 0x1b822fcc7e70dc1 0x18fc37045fd8c8a 0x164e2c986e08bff)) (q (w 0x1b82031c1fd00c5 0xb437045af8b5e 0x860fe8020805b 0x1b82063c0c70dc1) (w 0x223437041fd882a 0x8fe11f86e0882b 0x40616087b50201 0x4861ca81210019)))))) (q (q (q (q (q (w 0x56a114c13b0451 0x11640aa415b88ea 0x2641a5820682ab 0x7dc12e8210840f) (w 0xd2e122853084bb 0x11661c883d30b65 0xf42298c9971511 0x3a453a43d186fa)) (q (w 0x1d2c06083c28b67 0x87429f888a8183 0x162c22185c68787 0x99c29045c78ae6) (w 0x200443a85448c0b 0xf0e09383c28a8b 0xb2616484eb1549 0xe8c1d3831f0779))) (q (q (w 0x275c0c582548747 0x247a0c5c27f054a 0x49c3f144eb8496 0x136c08784948c0f) (w 0x135c07c830489b7 0xae41358842860b 0x1264119426b8bc2 0x8ce04c82030fa2)) (q (w 0x1ff4125839f140d 0x6ac3ee42b987ea 0x13ac386439f834e 0x7c01083b289d7) (w 0xc4a00fc2cb00ae 0x341648053137a 0x6442ae83930be2 0xb2c2b583ad05a2)))) (q (q (q (w 0xdac1b6402189ae 0xe5418985f1001a 0xb8a0c8c4d70596 0xeca168c31306d6) (w 0x101416881911512 0xb2c26b8021082e 0xb8c00f830485c7 0x135c1658021080a)) (q (w 0xb442c9800c803f 0x1f041d983b10aba 0x16bc26b856b0152 0x1bc200fc2cb003e) (w 0x1b9c18980ef159e 0xe4c05483408043 0xf4c01042d18626 0x15e456a847e8043))) (q (q (w 0x28bc04a80ef0de2 0x1bb41fb83ef0726 0x114c16886ef0626 0xdd41b5802107d6) (w 0x1bc2010c01f06be 0xc4c22e842501de 0xdd41b580210dce 0x8600f83d306be)) (q (w 0x84171c02b0dcd 0x462010c01f07a6 0xfac51782d1004e 0x1bbc25a85530fc2) (w 0x1bc426f84e90a3e 0x64c5a3813d0c02 0xb2c2b5802108ea 0xbc41b5837509ae))))) (q (q (q (q (w 0x292c5174021803e 0x9e07987e107d6 0x13a409086ef0326 0x4f405386f109be) (w 0xb2c2b58161168e 0x466010801f05e2 0x137c0108027021d 0x2a1404a858e804f)) (q (w 0x2b3c513840509ca 0xc4c56986e70dda 0x135c2b580270922 0xdac1ba835f07a6) (w 0x3cc00f81190596 0xc4a013c021021e 0xdd418984051012 0x9e01386f106d6))) (q (q (w 0x1724148822705a1 0x5860548a2e8243 0xfac168c7e10de1 0x7b4095416182c2) (w 0x1bb437885790b1e 0x28bc04a82d107ee 0x4840b08ae5080a 0x147c29383db02d6)) (q (w 0x155c18984df0a52 0x9c1a687b7092a 0xbe41b5837509ae 0x7c08c82cb0042) (w 0x8417186ee8043 0xc4a010c01f07a6 0x8437440278726 0xf5c1ba836b004e)))) (q (q (q (w 0x14744084021803e 0x45424a4119815e 0xf5c374412189da 0x5f40c04161803e) (w 0x22ca0c0c1271076 0x53c0a6807702fa 0x30409f80f30436 0x60437687c90326)) (q (w 0x1de21288ed09ae 0x28bc04a82050151 0x13cc0798217070a 0x19a426281930182) (w 0xfec1098a2700ee 0xfac1fb83ef158a 0x1bbc36f89bb0fc2 0x137c0b084d7084a))) (q (q (w 0x7c1e986e709d2 0x13c572812a80ef 0xfbc1fb857903da 0xf4c373412b8fc2) (w 0xba417f413f803e 0x64c053815f001a 0x90437682b10192 0x1d5c0738ac50256)) (q (w 0xfac37181e7018e 0x8426b82cb0fc2 0x26ec03b84ed09be 0x13a43778161027e) (w 0x1c9c11d84ea80ef 0x31e01586ee814f 0x2b5421a40a7814e 0x1b9c3768425071a))))))) (q (q (q (q (q (q (w 0x29c2bc804f0a86 0x1db404a8a2f0402 0x7c1e984db03da 0x157409e81610042) (w 0x3cc2b5849108de 0x135c1658077092a 0xcf414486ee814f 0xac2128acf156e)) (q (w 0x1b9c36f86ed0cd2 0x1db404a8a2f07d6 0x4f40b0801f07a6 0x3cc2b584910aba) (w 0x135c1658077092a 0x11f4257412b814e 0x13140afc127029e 0x2a120c0c6f70e4a))) (q (q (w 0x26ec03e83eb0152 0x60401584250dde 0x11bc07980a70256 0x1dc248813d092a) (w 0xf4c26b82cb0ad6 0x7e0b08021003e 0x1b7c376866902bd 0x1de01084d70596)) (q (w 0xfdc1f78a5b15d1 0x3842cc859b029a 0x19a437781270e7a 0x124426f86df0dda) (w 0x14fc29b853d08de 0x135c165856b00ee 0x191a03bc02b02c2 0x176c36086e314ee)))) (q (q (q (w 0x18f40bd85330a0e 0xbfc02481510382 0x12b416a82d709fa 0x19a437781271116) (w 0x137c36f86f10dda 0x3cc3db849508de 0x8426b82cb00ee 0x158a024c02b003e)) (q (w 0x27642bb83e70286 0x2da42cc86e30626 0x6c40db83eb065a 0x15c40a3802706ca) (w 0x14542458b470832 0x1bbc07986f109be 0x64c201813d0c02 0xb2c2b5804908ea))) (q (q (w 0xac00f802109ae 0x1262a889228043 0x43a010c021027d 0x12203bc0f30b1a) (w 0x184203ec50f089e 0x1f4165802101fa 0x1f408c831280fb 0x154426b8321092a)) (q (w 0x8407e86110aae 0x26ac371407d8596 0x80412086ef00ee 0x1f408781ed01e6) (w 0x1bc409f802b0042 0xe4c0c8407d803e 0x28bc20281d4814f 0x1b8c04a81e70bb6))))) (q (q (q (q (w 0x29c37780770eda 0x44407986f1021e 0xac03e87b70592 0x15ac00f8021027e) (w 0x128424a401f89ae 0x1de09285f88043 0x1f62d2851304bd 0x2682053c2af0375)) (q (w 0xd2c0e640fd8bb2 0x4661cf85be8223 0x4ae2ef843b1329 0x17602e80a5019d) (w 0x2b7a067c33f087d 0x186c152413f8716 0x22940ce8af48287 0x1f7401a874c82bf))) (q (q (w 0x7b450a8232806b 0x28520b0c24b0ffa 0x1fdc108417b8a76 0x8dc22a8a068303) (w 0x9d20c8c3f50496 0xdd427787a70986 0x6c6283855a8327 0x8fa095c4130255)) (q (w 0x26408041bb8b12 0xc6413a835c8203 0xe20e6c57313ce 0xa4c538873f0846) (w 0x103c3d2403989ce 0x1b9c0158642840b 0xffc23481a8842f 0x114410b80ed07aa)))) (q (q (q (w 0x21c1ad41a98bc6 0x46210bc1ed000a 0x10ac1a74119850a 0x242119c26309fe) (w 0xd6211dc49d003e 0x8d211fc285009e 0xb24189428585ca 0x155c2c381030513)) (q (w 0x177c2b2841312f6 0x5ac36f410381d2 0xabe2dc820882d7 0x1b7a165ca6708cd) (w 0x109c1de410f821e 0xb8e00c814a85a3 0x17e2178c59709cd 0x17e0ed81e300be))) (q (q (w 0x1b7a0edc3170e51 0x1efc36f416782ce 0xbfe226841085f3 0x20c419683530625) (w 0xa442e4858b10ba 0x13442ed85090ae2 0xcb602488f8860b 0xcf62e483e51061)) (q (w 0x10c21a0c0fb09f1 0xa5a1a5c5850ae6 0x203c59f83498692 0x640d9434d8a76) (w 0xd3e3a680350367 0x8121a9c0dd0dd1 0x161432e42058bbe 0x281c120818086b3)))))) (q (q (q (q (q (w 0x137436f435b87ea 0xd4e1a986d686bb 0x139a1afc5690829 0x15cc18c436595e6) (w 0xdb61e8863a8633 0x139a1c2c5011301 0x6840af40418082 0xe36073850482bf)) (q (w 0x8ca03ec5a700f9 0x77436f423385ae 0x77e0ef86de83bb 0x1b7a084c1090dbd) (w 0x79c36f41d383a6 0xb5e26c86de83cf 0x1b7a1c9c4d30dbd 0x7a436f4225844a))) (q (q (w 0x75e0eb86de83d3 0x1b7a02cc0590dbd 0x43436f405380a6 0x4c609886de821b) (w 0x1b7a099c1330dbd 0x15c36f4135826a 0x55e0ab86de80af 0x1b7a0acc1590dbd)) (q (w 0x5a436f416382c6 0x5960b286de82d3 0x46a09bc13b026d 0x4ec115411b8276) (w 0x8ae26f8b688277 0xe7e2b6810f092d 0x4da1c6c7570719 0x150416141b7836e)))) (q (q (q (w 0xd32097c201025e 0x87c11181f3034e 0xcfc0328446834f 0x1f843af406588be) (w 0x19422d42018ace 0x2cfc59781a680cb 0x8420d3c57904fe 0xbbc1e442118ad2)) (q (w 0x75c0bb421f879e 0xfd411b42c383be 0xabe05482ae846f 0xbbe377802b0dc9) (w 0x3121a6c5ab132d 0x11641a6896f080a 0x131c12581ae818b 0x14fc46f88a2835f))) (q (q (w 0x49c118888b09fa 0xba409a84b88463 0x49c560837685d3 0xece0ef816a875b) (w 0x1db21dec4c70fbd 0xefa1e7c01d0036 0x1dda1a1c3c10686 0x145a140c2810a02)) (q (w 0x16fc3ac876b1602 0xefe2bc84711076 0x1cbc38782ff0e55 0xf9e02588b287cb) (w 0x101639685c306cd 0x16a412f83290985 0x12a42c284ef06b2 0x9dc54f872a86b3))))) (q (q (q (q (w 0xd9c22188851336 0x9040ed440f8b0a 0x103c18987a70836 0xd9c2248585080a) (w 0x64c18941db8e5a 0x14241a541938fb2 0xec27682d286cf 0xc4c22183970c2e)) (q (w 0x146c005800905ce 0x142417440098a3e 0x4240b5400b86ba 0xee098803d02ee) (w 0x42a01ec8dd0821 0x1ffa085c3930266 0xd442db4131824e 0x1f616b810f00fa))) (q (q (w 0xb5c27681df0a69 0xb5c087849483bf 0x963f2802485a7 0xc4a1a8c5090b9e) (w 0x10e407e85cb0b16 0x1d1c53943978ae6 0x88c16a84fd015a 0x10e409386590262)) (q (w 0xee01d8162880b 0x58a13dc27b0669 0x241cb8139055a 0x10e430b847b032a) (w 0x14444f08989002e 0xd741be81e70a66 0x149413d846a8013 0x4e6255870a802f)))) (q (q (q (w 0x5820b1c2770405 0x1920b0c19107ea 0xc4a032c24b07ea 0x194377419586b2) (w 0x184428e88a280cb 0xb4c09085570632 0x48616b844d073e 0x67410e831b16d1)) (q (w 0x194413e82a7038e 0x262c22f833f087e 0xfd4465845b0bd2 0x9ee15e8120833b) (w 0xab632085950319 0xc4a057c0af0625 0x1764156406d80da 0x17e2156c5730872))) (q (q (w 0x39c15881dd03a6 0xb4e11285b90522 0x228a18dc2411405 0x11240c9433589fa) (w 0x64e2b985850ba6 0xe5e0f68a150a89 0xee40b081930ddd 0x20a20b0c6e90dc6)) (q (w 0x3a4235419386fa 0xf5421c837d0bb2 0x5863728161081f 0x1b9a0d8c6c90361) (w 0xc7c3e94411800e 0x10417882370e7a 0x1c8a20ac4e7070e 0x92c27386ef09ee)))))))) (q (q (q (q (q (q (q (w 0x105437344178482 0x81e2608417040e 0x1cdc0c882b90e61 0x10443748207045e) (w 0x58427d816106ba 0xeca0b0c6e50dc6 0x2dc10f42078212 0x7e41cf8593001a)) (q (w 0x87e16b855f0ac2 0x11921cfc5c30ddd 0x117c19f875f04f6 0x1c2da85e908b6) (w 0x16402f427b87ea 0xece06d83530702 0x6c213dc6eb04f6 0x257424086510cf6))) (q (q (w 0x262c19f86ed08e2 0x232c003845b08be 0x9ec1d985b507ea 0x6c60b086e9073e) (w 0x48410f82bd06b5 0x4862b9810f0ada 0x1c37381b10dc5 0xaf42af81808363)) (q (w 0x6062b684950926 0x143c3f2421f89be 0x16cc21485f90626 0xdf41ae8441024a) (w 0x6c60b081b10bb2 0x1ba4048844d0241 0x5842e186ef0362 0xfd4402891c8243)))) (q (q (q (w 0x486207812084f7 0x8640382bd0041 0x175c1adc4c10e45 0x672033c067045e) (w 0x67623b86e90766 0xbc4149801b0071 0xd6c39240398082 0x1bbc0ce806f0072)) (q (w 0x4840d8816100ce 0x1c3401c870e80cf 0x19e090816100ce 0x77c190843d00ed) (w 0x1c8c1be85d9021e 0x19c00085830982 0x1b940b081b10242 0x1be221831280cf))) (q (q (w 0x19a03bc241043d 0x28c4195412184ca 0x48437384e70dd2 0x2632090c06703ce) (w 0x176c09084fb0012 0x19c16986e500ce 0xe64021800c8013 0xb94142885706e6)) (q (w 0xd2a033c3d50c5a 0x23c41b341218ba6 0x24820b0c5b50e2a 0x48440c88dd015a) (w 0x1424155811d0b6a 0xcac37441218012 0x1b8c090819d8496 0x20c17086288243))))) (q (q (q (q (w 0x1bbc2e987cb152a 0x241c985090ae2 0xafc17a4083833a 0x146434086b70992) (w 0x2341d083970176 0x1c3438a838707ea 0x20c3878139031e 0x20e004849d0242)) (q (w 0xd443f286110b91 0x1764284857106fa 0x20e00483930106 0x20e04183050011) (w 0x174c1ac85c70625 0x15c006408d8892 0x18dc32d40bb80a6 0x2b440b412184a2))) (q (q (w 0x47422689210092 0x5a2024c2ab11f2 0x4e61c981d70266 0x12600485090091) (w 0x14540bb81fb0019 0x15b4201815b0216 0x15c423a81fd021e 0x1b9a085c00b0726)) (q (w 0x1ba402480830072 0x17642ca81948073 0xcf406d80ca8093 0x8f411c85d9017e) (w 0xb0c19983470332 0x20c43f283510a56 0x42c187831306f2 0x1142ec80670092)))) (q (q (q (w 0x242b885090726 0x13ea004c0390106 0xe400482250da2 0x126430540098106) (w 0x85c00c809d069e 0x2600486e48033 0x2b416a8a230b95 0x2a7c0df865904ee)) (q (w 0x222438940398ae6 0x156416a8230808b 0x1262b983c9078e 0xed2041c0970a45) (w 0x2fe123809d8afa 0x20c2f781a50c95 0x9c413b83348197 0x1732085c1270446))) (q (q (w 0x1dc448e415b91ba 0xb542ac823482d3 0x2b421c83090216 0x13141ea84390092) (w 0x42e10d8af08093 0xe9406883f30589 0x25c1c5808303e2 0x128c37740038006)) (q (w 0x24e4510873281a3 0x7420cac009098e 0x994389419d849a 0x1e043358002834b) (w 0xc40a680f50932 0x2d9c31981bf024e 0x6c644087368007 0xc0d88a210ddd)))))) (q (q (q (q (q (w 0x6fe1dc82770012 0x13140ca8a1f0361 0xd6403741958012 0x15cc2e988bf0892) (w 0x6540df86ef00df 0xc7c1ec419584ee 0x64411b8a07091a 0x29b20c8c24b03da)) (q (w 0x93450941bf8932 0x49c0a68013037e 0x3ac50341d18c66 0x33c22f40eb87ea) (w 0x3ac14e85e908b6 0x9e424c86510d72 0x1bb2067c3f504fa 0x29e42bb81df9606))) (q (q (w 0xfd413b81d1019e 0x9e413e81950322 0x2b6c26a41d18012 0x24bc238885b0246) (w 0x1320f8c127097a 0x120c04d8153000a 0xaa450385a111ce 0x182c2fd83f50a9e)) (q (w 0x1e7409f809a800b 0x21f42bd83e108f2 0x117c19f878f0402 0x182c002829d08b6) (w 0xfd413e82790932 0x7440ce80058bee 0x6540c883f50772 0x136004827904fa)))) (q (q (q (w 0x47437685090555 0x184c04d80870442 0x6c18f82c50cea 0x9ec50385a10a76) (w 0x131c067824d14f2 0xfd40c8804d098a 0x9f413c8009032a 0xe2628002809b)) (q (w 0x9e4323815d037d 0x175c391415384fa 0x4c00181530246 0x13143198127029a) (w 0x16d427380d10dde 0xe026800904ee 0x9f40c88005019d 0x1aa002c00704f2))) (q (q (w 0x78c0a685f9023a 0xf7c2d086d9030a 0x1c0028179049a 0x6441fa804d04ee) (w 0x2413c827d0006 0x1c940a38722800b 0x21c1108343023a 0xb1433a86130136)) (q (w 0x14e400d831f0fa6 0x281c48b85a10a76 0x33c1268a7904f6 0x64400284c5098e) (w 0x9f4026800307ea 0x1c52001c00904f2 0x16d447882651106 0x1627386e704ee))))) (q (q (q (q (w 0xc43c0404d8006 0x33e0418b6700d7 0x52c19581ff072d 0x12342058819019e) (w 0x2d9c0f680bf0106 0x239c29640cf87ea 0xfd42a78a070b42 0x41e09081068247)) (q (w 0x48c11683bb029a 0x1e7447383a68243 0x120c070889a8247 0x281c2d0853b0afa) (w 0x15fa070c3f50b3a 0x8820a9c3f507d2 0x26a0aec1f5010e 0x54c0ae825113ca))) (q (q (w 0x38411683bb029a 0xfd409180cf0242 0xc7c0cb828681c3 0x48c090ca070b42) (w 0x54e0b6816f07ea 0xb141838871085d 0x197c332866d0d46 0x62455f8741050e)) (q (w 0xfd40918153030b 0x1e6a0a9c16d02de 0x3840a980f709c6 0x6c29640e187ea) (w 0xfd413d8a070b42 0x41e263810681ef 0xfd42bf852d074d 0xe842968b6882a7)))) (q (q (q (w 0x57403583830442 0xeec083814b02a6 0x3dc11680cf07ea 0x52a035c0e1098e) (w 0xb8a00ac01d002a 0x47c00a83a70022 0x3dc116806b05b2 0x38426380cf07ea)) (q (w 0xfd42da81208023 0x16d40c28009098e 0x2426383b907ea 0x281a00ac16d02de) (w 0x1d0200ec27b0036 0x740c4857f0036 0xee40708011002a 0xfd400180090b6a))) (q (q (w 0x5543894011809a 0x36c22b841d11fe 0x260c05685e910e2 0x2da42bb81bd0442) (w 0x14b41208a650b32 0x9dc2da80f70776 0x1c26384c507ea 0x2414982f10036)) (q (w 0xb7429d81bc802b 0xb141a183c106ca 0x1984336867d064e 0x5b4143865f0cc6) (w 0x131c00d801502de 0xe1c14982f1098a 0x13400886e7000e 0xe00485b50006))))))) (q (q (q (q (q (w 0x23fc27e886f0e55 0x462bb85370ba2 0x16742cd83f907b1 0x1cac284832c809b) (w 0xe00186e880d7 0x172c2c585b30625 0x3f42ec85730872 0x123c2688024819f)) (q (w 0xdf42ec8509068e 0x3861f58994804b 0x1bba07bc0490e6d 0x21cc08181bf0736) (w 0xcc29f87230026 0x196425684bd029a 0x14242c18633024e 0x33c22089a709fa))) (q (q (w 0xce00485d904ee 0x1cc2067c0f70011 0x151c00480490592 0xc4c2e685090aae) (w 0x15cc07e85cb0b16 0x176400086e70872 0x16740f0831a8093 0x2425e80e10e26)) (q (w 0x142427e857710d2 0x10e42b985cb0b9a 0x1242ec80010dce 0x173428480cf0093) (w 0xcc37384890872 0x9dc00185d90002 0x155c2c582888067 0x19c2e589390a8e)))) (q (q (q (w 0x176400485730872 0x160a067c4bf01fa 0x2426280cf004a 0x15cc21c8868804b) (w 0x3d42fc40cf8bb2 0x20842c18127029a 0x5e40678441024a 0xc2ec80250066)) (q (w 0x6c2001c00904ee 0x1bbc510806f153e 0x5a2019c0090006 0x18cc093803108e6) (w 0x1bb2037c3f50246 0x38603780cf9242 0xfd40918487015a 0xa8c019824b0ae6))) (q (q (w 0x2892019c0030012 0x88c27e82d5015a 0x15cc09381310786 0x24019806b01eb) (w 0x1732019c44d0006 0x1ae45f80f511aa 0x242da88f1089a 0x2fc041840a81ef)) (q (w 0x33a07ec3f50fba 0xfd40918487015a 0x242da80f507ca 0xce001803301ee) (w 0x2d9c54f80fd07c9 0x3d6132870e819f 0x1bb2019c44d0065 0x16c44cd84fd0262))))) (q (w 0x11342e985850012 0x51c24581b681ef 0x92c2b980e08207 0x2415180f70dde) (w 0x121c22680ad0006 0x3dc37783f50246 0x70c0030012 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,1148534458916790320),(2,1148486080405176383),(3,6980034645),(4,17114497064),(5,140203235794984),(8,5172623583138541473741316417126441),(10,5172539373290343882510468790083628),(11,77379554463064067940032672),(12,252565157854744927846522986517),(14,563003285440004101),(15,1876181),(16,70126146885093315647807548),(17,1044953874766020741),(18,1148541614266237033),(19,117112150016204),(20,106111328813108),(21,16980287575),(22,7231862344207974834228),(25,5172569111056360887984384385613868),(26,4161183751),(28,633902377326437833186681987113),(29,574460400068223070638363279400),(30,77078319199895483877146748),(31,1044953874766004359),(32,6107619413),(33,70126220915314025257164935),(34,9408979014755862495296),(35,9334921800491338252448),(36,77077322990133362182234176),(38,309521885748574968614087933996),(39,69827377405997),(41,9195020328),(43,9195003944),(44,9731907624),(45,127008962781399),(46,8117414157132810461236),(47,9408776314285026508852),(49,139103723774005),(50,9297595909047075643424),(51,1148545463832289495),(53,5192928275058179116786415087108137),(54,119860458823823),(55,2743293865886630385207180957545314765622288407),(57,113260906021007),(59,574473395282612384192801513524),(60,38388006873149258003284014),(61,8412287309746323251265),(62,633901773121809521683376537640),(63,936836693155217543),(65,50583239565331),(68,1139536064413335652),(70,9408979023553499947060),(71,3468379745205874638852),(72,15436906601),(73,14429610036),(78,563003285440004155),(79,10000425012),(81,117107988783156),(82,10000310324),(83,76775497453693313842929849),(84,14295408692),(85,8117526774614909304884),(87,9445881518898026217662),(88,3726634151795065528358),(90,118207634522244),(93,9799016488),(94,932341890627543176),(95,563003285439995957),(96,8560329651540451844118),(98,1148538315999994069),(99,14295203927),(100,990909028627644563),(101,309512818251381413798393987076),(102,69822545518633),(103,37222744912041101518461289778358091817),(104,9408803352374055583830),(105,76774980764686125607600270),(107,999919526551486606),(112,5172546827224974470863331009101868),(113,38388006931717495716503634),(117,110016861721362977041907756),(118,12953329760),(119,17114554581),(120,140752992198832),(122,1148541064710979648),(124,1786065),(126,309514329408696468329799688196),(127,454899300049502253),(128,55531041890309),(129,1148544913941979177),(130,222105711403052),(132,95118829191208),(133,119989724911367082595393559),(134,90718635196456),(135,125905154768936),(136,123617277034373528068292625),(137,101166680678452),(138,125905692565556),(139,125905155432500),(140,69827176079407),(141,1026915284114505769),(145,3837337145229770563589),(148,139644487000129),(149,16980386007),(151,2109620688964945342835172097466404),(152,495453140528119849),(153,127005338427432),(154,127004801294376),(155,95668719894569),(156,1040432680737505320),(157,12886417449),(158,1099008066954502340),(159,67076786659347),(161,35738289020960),(163,140203236565158),(171,101716034101288),(172,91820295004200),(173,633902378433346121429419016316),(175,572014334193311791),(176,9408879927316179812416),(177,860234813532446741),(178,8560081975006121230376),(179,8560118003803140194344),(181,8560118009300698333224),(184,139102718173331),(185,220455974060076),(189,563017579560869933),(191,563017027993190445),(192,584377824689692690899568074804),(193,8560329651540653170750),(195,9335151500565344141472),(197,38387969858054023765295126),(198,139103322218702),(199,1139528367697559616),(200,309514329408709981878064889897),(201,123709823836320),(204,138554371768461),(209,31131979916104222539661316),(210,1148544363245912128),(211,4686036000757518966806),(212,16980385985),(214,549493036716580917),(215,65289853135170858824146985),(216,9408875423716418224230),(217,378322711207911430),(218,9445746394417134674080),(220,17114456257),(221,139101174456372),(222,47832111587335),(226,1783457341564592145),(229,12684009508),(230,1153061709319930071),(233,106114751782952),(234,9445777920713299460222),(235,11879702568),(236,120959232516244),(237,9445881506797894500393),(238,106114751766568),(239,1148555358362910822),(241,140199611998260),(242,51682885386247),(243,12953460776),(244,11879456808),(245,9003002017000029585491),(247,139103656788055),(248,311992325771709999113998549033),(251,12550823988),(252,12013690932),(257,387356301359226901),(258,139103322087612),(259,8560118007649551155240),(260,846777896022474804),(261,73751411801016595033145396),(262,9002857885867223187508),(263,9002839868169239298100),(264,7859159749997756579892),(265,69827377741886),(266,53332421566486),(268,69827377356839),(274,106115287646248),(275,12886417461),(276,12415574057),(277,130300517253171),(279,139103657705574),(281,572025879065714767),(285,14295048295),(287,1819524076835168309),(297,1099005318040944749),(298,4575067281746565644332),(299,6308945939),(300,12953559214),(301,69827377619015),(302,1098981124422664244),(303,139100905914420),(304,30831076793430702073430092),(305,69827377635407),(306,17114521793),(307,139101174472756),(308,9408884438062700404912),(309,139101174431904),(311,12685000756),(313,16980090932),(314,16980091054),(317,563003285440004116),(320,572025879065534511),(325,1148557009576845505),(327,38387195238944507204976679),(329,53332153114644),(330,1148544913673797847),(331,4095636594410358423596),(341,130857387614374),(342,1148557009576796375),(343,959372835851370548),(348,70126146709437536547643445),(349,378335357604872198),(353,12483698728),(357,2535603288052326241976796079046700),(359,70126110248360382821957830),(360,2576175533993429202830648507203628),(361,140200684978216),(363,15638241320),(371,118210855846020),(372,1071984270166253608),(373,127008023109777),(375,8322211924),(376,53332153114692),(377,572017632728326185),(379,8117540287063730061449),(380,869295894293446696),(382,981903479311728776),(383,140203236450497),(385,574474001885821943895133003829),(389,15101305038),(390,224306412503116),(391,9408974512256620175567),(395,55529364168745),(396,140754602877100),(398,314474552304933305401481699348),(402,137454054760658),(405,563003285440004149),(407,56631627259945),(411,4686036001857030864941),(412,563001636575420442),(416,37782916828106973918961705),(419,1153061709118496958),(420,4095636603756207259692),(422,118761551675525),(425,123154966519841),(426,1139538264443338957),(427,101709120962600),(430,1908776),(431,990910679573217332),(433,314470320990746151607964385324),(436,1013430876934627488),(438,9335097460120071225520),(443,67103352950395507508256809),(447,70126220825214540153864254),(450,572014334193737775),(452,9445872513896452309044),(454,1153056207734800556),(455,1035953271506542656),(457,15638257704),(459,563000536660877332),(461,68723839246356),(463,140202161963060),(465,314469716601659354334378688532),(468,37782363340203724858834988),(469,4612140932571314167849),(470,65289926931155452428795945),(471,571991791386394668),(472,1098998720098902164),(474,563017030140862524),(475,9261364524272049627284),(478,454892702644117542),(479,2576175536109455283082613892792364),(481,468430990793490473),(483,999917878962077846),(485,127008023158934),(486,118211795263540),(487,4630945797),(488,15101255893),(492,4021840609816753848364),(494,562985690569449504),(495,436884902009708561),(497,1819489987679658030),(499,158473856260901196308523589639),(502,127008962699471),(509,572025878663061551),(510,123709890928846),(511,9445872500154771898583),(513,134155922612429),(514,633902377437118297628939370537),(515,9335151509362309693628),(516,123709353992340),(517,2140020493476518051844),(519,17114603735),(520,14362148949),(527,68723839295520),(528,1824027674583752780),(534,1148541614937571541),(539,9445746396616225120463),(548,140204712845519),(556,140202162692303),(560,139102986444973),(561,563017030140936269),(566,15101239489),(578,549493036447866899),(579,279247368904425476),(581,140203236565127),(589,2576140872881181208787539504513065),(591,77379812681405018283933758),(595,15053106167432971141196),(596,16980549684),(600,68726054076475),(605,77380034168461628520775712),(613,986405429000274068),(614,37782068084198409412861973),(615,127008694264004),(626,314474553005990655443782287404),(627,8322211925),(635,140204712960188),(637,15101247573),(641,15503843494),(645,38388006895683750626705461),(656,139103590424764),(662,490947339595644932),(664,990910679572717702),(677,76473118420327971163889852),(678,15101247700),(682,8523726907),(685,98531513050719486512644174),(692,16443416628),(694,16443547700),(695,9002839868169843277876),(710,68723839246372),(719,9076766473646993301527),(725,14832804046),(726,122610378350624),(728,1148557009174118615),(731,1139538264443338916),(732,12953559092),(734,12396648917279309037584),(738,959367887646474292),(739,1153061708313092311),(746,1139538264174731440),(750,15301681193),(756,563003285440143392),(757,572010484829167686),(758,216055242866692),(759,218254266122244),(761,213858904293420),(762,222652312633348),(766,139100570148916),(767,140204712976436),(769,135255434215631),(770,139103590424628),(771,572013781887393833),(772,468430992672440327),(774,3252501),(775,572010483352412177),(776,17114325164),(777,3350805),(780,3350807),(783,436900846203306001),(785,3318043),(786,19647295310230786880356356),(796,454889953395261476),(798,57181517258799),(801,16980295892),(805,217707194990636),(807,222105241501740),(808,224854020571180),(810,4686036000755103023164),(811,9335151509363719110844),(819,15435898921),(829,3252551),(834,222657145061452),(840,3318097),(856,117111210000518),(866,4026966036),(871,1148541614803321039),(878,55528894308372),(939,12953575596),(949,69827377872990),(950,3557064724),(952,234199826416320516),(954,139102651064525),(955,69827377872958),(957,15101255815),(960,387322213545590788),(966,3837206516649643122693),(967,3320765255823988736044),(980,118761551667347),(982,138544975421525),(983,468430992873914404),(985,69825498669118),(992,118761551667348),(993,69823350849574),(997,9445881522749001547998),(1000,4026966052),(1004,16980336855),(1006,4161183782),(1008,69827377856604),(1009,69823350874150),(1013,140750441873584),(1021,31131979875570177766735876),(1036,3557081110),(1041,1139529467276443669),(1051,8302025731202809495692),(1053,38387490413869084560539692),(1059,9445746394417134690464),(1060,9445746396066469306528),(1068,127008962699430),(1070,140203236270257),(1071,1040455223477338247),(1087,572010485097603104),(1096,8523227183),(1098,936845490254913669),(1099,1148524020469465248),(1101,4648867771589467684908),(1102,4648867771589669011500),(1106,69827176046639),(1108,77379960255384546129690686),(1110,140200686092464),(1111,4575283472122610548780),(1113,2361444477154332344336),(1115,127008492937429),(1119,1148557008100319422),(1120,4685941425713019625513),(1124,68725651152941),(1125,68725651284027),(1127,1004420927289540672),(1128,468430992672219143),(1133,3837386691975785865248),(1138,468429892825489444),(1139,468400752277233669),(1142,8523595835),(1144,141295700901952),(1147,130857387729111),(1155,572024229395554366),(1161,4021840617514677665836),(1168,1148544913472413846),(1176,140203236368577),(1180,126459138875433),(1183,140203236311206),(1184,563003284902903825),(1185,12953534641),(1188,119861197504711),(1192,1108004270019068111),(1193,70126110225840185393381574),(1198,3837386693622905561120),(1201,68726255427661),(1206,9408902454662783434928),(1209,69823350931488),(1213,1153060609606852828),(1221,563000535318634528),(1222,1153061707440644256),(1223,15101255873),(1240,436884902143926289),(1241,69827377741889),(1245,572025878663061569),(1247,118761685901447),(1258,1013431976446263501),(1259,69823350874134),(1261,923334691372802184),(1271,1044958823105200264),(1273,140204712960220),(1274,9335178535360133562461),(1286,563017029805056045),(1295,140203236565207),(1296,140204712976574),(1299,572025879535558743),(1315,16980222145),(1318,59380540940324),(1325,4094124070),(1331,563017029335531597),(1339,68726725025851),(1340,563017029805154349),(1341,1252047979570151442),(1351,572025878663061566),(1355,16980353230),(1359,56629010014249),(1370,69825297104934),(1371,4685941425714160476201),(1374,387337607043923972),(1378,69827377856572),(1383,572010485164728400),(1385,68723436593188),(1386,572024229798355023),(1405,240189082819664412155060797484),(1407,57181517570055),(1411,292768064666509353),(1425,572025877991931983),(1453,2109625631958914394985129966616580),(1459,46732801286149),(1460,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744009 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3de0ed85d30e59 0x1cda070c0e10dd1 0x1160048a9f008a 0x14243e5803d02c1) (w 0x16d44788573008a 0x16c427e8130807b 0x16d401486ef0e26 0x23437740298012)) (q (w 0x15cc01e80290a12 0xa443894029889a 0x15cc0378921007b 0x2b400480030052) (w 0x11414888ce808b 0xfd40678123090e 0xcc00185b50052 0x38407a80e10012))) (q (q (w 0xc62019c0070dce 0x93437784110ba6 0xcc0bc80030546 0x1c01486e6808b) (w 0x16740c485988053 0x18440ef86e680df 0x14ec2bb821d024e 0xc01483f500de)) (q (w 0x1c022803302f2 0x11437380f50012 0x36c4c64033800e 0xcc00185d9054e) (w 0x12403540458822 0x2400386e70872 0xa5401e40498bb2 0xc00484050092)))) (q (q (q (w 0x1c02286e70872 0x22019c0330bb2 0x287c2ee403d8cce 0x299c1ec40458012) (w 0x14ec2a0804996d2 0x47409b821d0336 0x22035c1470916 0x93403540ad8bba)) (q (w 0x4743778a5b07ea 0xf4056814709ee 0x131c00182a30482 0xf600480330dd2) (w 0x1ae00486670065 0x1524266828b0ddd 0x12dc3e8876d0e22 0x1f7408e8141028e))) (q (q (w 0xcc26384bf0006 0x14242b8803d0012 0x8ac10e40ad80d6 0x51c2b6811d027a) (w 0xa440dc80ae819f 0x33c38889310bb6 0x139c17883f5057a 0x15c405680450dce)) (q (w 0xc374803d00d6 0xe0048033098e 0x19c01ec1030e45 0xc000802500d6) (w 0x2401984bf098e 0x22fc2d689f28007 0xa842f485bc804b 0x17cc34886b901d6))))) (q (q (q (q (w 0xce1fa88cb0c9e 0x9dc14f802500c9 0x960048003153e 0x1cdc2e985650399) (w 0x144412f4025804a 0x1962b984f7011a 0xe2012c0250dde 0x58c36e4039889a)) (q (w 0x1c01c87310362 0xcbc39940398012 0x2401c85d30e6e 0x3dc2088025073e) (w 0x1401440258012 0x64444d4005804a 0x2d9c05f80fd033e 0x1bb2012c3f51192))) (q (q (w 0x70c019896303e2 0xc1fa88c9039e 0x12201cc5b50012 0x12629d854103e6) (w 0x87444d889d0139 0x2324093863d0092 0x258c0f8406787ea 0x69431e806700d7)) (q (w 0xc2da80390dce 0x4201cc0070012 0x9e414d804d089a 0x1c3c0e4857304ee) (w 0x7cc1d480488023 0x4c41e1821d068a 0x72431e81270022 0x99431e806b0e1e)))) (q (q (q (w 0x1401c872b0e42 0x2400185b5000e 0x13dc0e58064800b 0x4627387370e4a) (w 0x23240e781c30065 0x440d2803387ea 0x131426381491272 0x87201cc0090006)) (q (w 0x5400d852d16d2 0x56373829305e2 0xfd446480330072 0x52449c86e90022) (w 0x1426284c7028a 0x12ea002c0030012 0xc4c58384ef0542 0x16c42e38277083a))) (q (q (w 0x174c2248a21011a 0x4628485710382 0xc5c36e829b0405 0xc00886ee8037) (w 0x17fa008c009000a 0x1bbc08180890036 0x1274001801101a2 0x460048007000a)) (q (w 0x1b9c13b8a2102b5 0x16d400888f10052 0x3dc00380050a12 0x21c24340118012) (w 0xa8413d801d0136 0x183434885bd053e 0x232c325864f12c6 0x23240e781c30066)))))) (q (q (q (q (q (w 0xbfc371401b87ea 0x16d4012801b0dce 0x1c00280030012 0x342008c6e90022) (w 0x139c022849d007a 0x2400884c7000a 0xcc0228014803b 0x1400e83f51192)) (q (w 0xc0088145098e 0x103c001c6e90012 0xe372800309f6 0x187a002c0fb025d) (w 0x42c10a86850846 0x91413e81050c96 0x73c1ef89b11282 0x2522004c0dd07ba))) (q (q (w 0xd3406282e70f52 0xf4c1e2845907a6 0x163400c839a8023 0x15cc00840158dc6) (w 0x4622680030722 0xbda00cc39312d9 0xbec02183290a62 0xf4c17283cb0602)) (q (w 0xf6c189401d858e 0x276c0368080804b 0xdc4189402981ca 0xa60f489db0052) (w 0x18541d383cf0bd9 0x7b401a8a7b0406 0xe613b80338106 0x9fc58380350c49)))) (q (q (q (w 0x394014403d819a 0x13d432b83548053 0x1160d082968087 0x1262748403080d) (w 0x61a026c4d10a95 0x19623080e70eae 0xada033c7ad0dc9 0x192035c0e7051a)) (q (w 0x1b6230826d071a 0x206123824f0c95 0xb3418882df05f9 0xdb202bc34d00ae) (w 0x177c1ff85d51292 0x1d5c15a408d87aa 0x2763f580e703ba 0xeda056c9bf0019))) (q (q (w 0xf5c00b40af8a8e 0x96200bc5e506fa 0x2763f5809d03a6 0x225c0dc85ab03b1) (w 0x25ec2ab85b6818b 0x33e00f86ea819b 0xfe17d803f05d9 0x1bba068c22f0e6d)) (q (w 0x138c56240db8352 0x9a445640dd849e 0x6cc13f820281c3 0x275c1cd87d1006a) (w 0xef201ac24b04fe 0x3ae2bc88a50432 0x187a02cc0590051 0x3d61f1878f0842))))) (q (q (q (q (w 0x15c0b880ad0625 0x15e3ec877507a6 0x112c222801d0625 0x10741bf401d916e) (w 0x9fc3f18303023a 0x3f6073826a81ef 0x1262b283ed0091 0x129a081c0030e3d)) (q (w 0x5ec506410587ee 0x9c1928312820f 0xf5c2048369015e 0xc4a013c0e9081a) (w 0xfe01f8433058e 0x7c216830f07f9 0xc8c00240af86ba 0x92c26383410756))) (q (q (w 0xeac47280048217 0x2d2002c4c701f6 0x10044a483c70046 0x1dec07489d50326) (w 0xd741be83d50876 0x150c04582ba8047 0x24423886c50c12 0x33c00f801d0dda)) (q (w 0xd740f6832b0dca 0x1ba400886f10af2 0xdac012408b8046 0x138429783bf06ea) (w 0x156c2cc84fd09be 0x194456a867b020a 0x2441c284710102 0x15e41ae801d0dda)))) (q (q (q (w 0x93c37380110de2 0x92c37181e7048e 0x76374801f019e 0xce406f836106c5) (w 0x108422d84570ed6 0x962f986270c9e 0x216403980d70625 0xdc259407387da)) (q (w 0x1cc37681a3025a 0x37c20e85bb00ea 0x17a423186eb0a7a 0x9418a896314ce) (w 0x9dc31386210172 0xcc06585f302e6 0xe5c04c80970232 0x44378857901ce))) (q (q (w 0x92c3718247049e 0x742c880670dca 0x1b9c01186e90116 0x10dc1028312803b) (w 0x177c1ff841304ea 0xd741ea808d03ae 0xd4c4b940238dde 0x4437887d900b2)) (q (w 0x1b9c00e80230dde 0x1d5c27880a6806f 0x27418982b701e2 0x291c13687d901ce) (w 0x79c1ae86e70022 0x1bbc01b86e30bc2 0x71c07a4037803a 0x9fc01982a707e6))))))) (q (q (q (q (q (q (w 0x924121835310fe 0x16436b86e5006e 0x15c00886f10fb2 0x7401186e90dde) (w 0xfac01c40238dce 0x1784073806d056e 0x90401186e303ce 0x1bbc02b86e5006e)) (q (w 0xc4a00ec6e7003a 0x8e2b28a970086 0x2ec4f7885f0d61 0x5a019c3d706ba) (w 0x284013401781da 0x741dc854d0066 0x39c06440338dd2 0x1b9415d83eb0482))) (q (q (w 0x3c2f58acf001a 0xa5c2fa825b04c6 0x794476823f0dc6 0x7b44dd8257009e) (w 0x289c2e084fd05d2 0x15e4019842507f6 0x18c377849d06ba 0x3fc00a400f803a)) (q (w 0x75200ac1ed0dc6 0xa4449883470b16 0x33c00a85db03ce 0x3c3788003073a) (w 0x7424e80630dde 0x92c15d400f86ba 0x7b430480170dc6 0x41778579090a)))) (q (q (q (w 0x153411d80cf08e2 0xfa00ac3b90dd2 0x5437880af061e 0xdf41eb802b003e) (w 0x741dc86e90a9a 0x5600786ed06ba 0x139c003838701c5 0x11c40d6850a802f)) (q (w 0xbbc06785790466 0x1bb421280170dca 0x5600e8015001e 0x21408e80bb02cd) (w 0x163415d80b101e6 0xd7437182270496 0x2bfc1ce82ef019e 0x1bc4001823b003a))) (q (q (w 0x3e00786ed002a 0x7c00781e701c1 0xd7400a86f10006 0x5627382ee801f) (w 0xb3c19888370dc5 0x254120895301ee 0xc5c17284d1099e 0x1bac19786ed0dba)) (q (w 0x1bc41e883d5001e 0x1b8a00bc37d0022 0x16c3768607131e 0x44378800f002e) (w 0x11b437140178dd2 0x5400780cf035e 0x5c2a683d70dce 0x254418940178dd2))))) (q (q (q (q (w 0xf4c1c887c10996 0x258c05c8024803b 0x743728067012e 0x904371857501ce) (w 0x1f4401a86ed012a 0x193c311832f0eda 0x16440758ad301ba 0x3c37580fb002e)) (q (w 0x7637380110de2 0xf4c1c888230ed9 0x2a5a012c00f01f6 0xce2ae804d0c06) (w 0x25c01e80fd0dc5 0x1b9408082290eda 0x3ec00e86ef004a 0x44378800f0dd6))) (q (q (w 0x57c1f3401d8dce 0x2d6c3fd814d029e 0x2b5418e81ff0132 0x2fc26b82b9098a) (w 0x20c0838579076a 0x44378800f07ea 0x7c37280170dce 0xbc3c04025803a)) (q (w 0x47409b881916ce 0x1bb447b88590a1a 0x1b941fa8083004a 0x3c00b801d003e) (w 0x90402440258dce 0x9fc3038b070dda 0xbe00886f1001e 0xbc371826d0a41)))) (q (q (q (w 0x1b9c00e80250dde 0x3043c6808e803b 0x960038425151e 0xa442ed885d0565) (w 0x1bb426880250de2 0x7b40de832f0dba 0x42c12086e30452 0x542638007000a)) (q (w 0x16007801d002e 0x13145918a6704c1 0x1c1c384250af2 0xc37286f10082) (w 0x7400a8005019e 0x2ad2002c017001e 0x10741bb400f851e 0x7613f83ac802f))) (q (q (w 0x332012c225055d 0x1408785df05ae 0xd64dd86e2805f 0xde0fc80a3041d) (w 0xda012c0050049 0x2b42d54037800a 0x141c8835f0126 0x15b44fa81808073)) (q (w 0x16dc2ab8273000a 0x1f8201ec00509d2 0x19c010c02100ee 0xc378803d0dde) (w 0xb5c087801f0dca 0x14010403f800a 0x9fc00b82128043 0x2cc30c8680802f)))))) (q (q (q (q (q (w 0x12940fa88d105b6 0x23043e1822309fe 0x10613f812705e6 0x1bbc2f383f5093d) (w 0x112c069404388a2 0x2dc0348051017a 0x394139800d0046 0x45c00285fd0fb2)) (q (w 0x135c1c08043007a 0x1b94378827f0532 0x1b5c002801f0006 0x4ec00186f10c1e) (w 0xa6401f801f0dce 0x14c2dc820a8047 0x15b437181e702d6 0xb5c01ec357021e))) (q (q (w 0x1c4189403f800a 0x35406c83150186 0x1ecc05b841d1226 0xebc0068213120e) (w 0x6242bc80e70126 0x45408b8757000a 0x1f8412084df0302 0x1b9403386e3076a)) (q (w 0x1bc423b86ef0af2 0x1426b801f0006 0x12430286e28093 0x8e01186e7000a) (w 0x9fc55b818303dd 0x7c00181288093 0xaf4129404d8046 0xf6002803c809f)))) (q (q (q (w 0xe843f0804f0dd9 0xe1c2b6803d098a 0x1c25f801507ea 0x7c37280030de2) (w 0x8e0268023000a 0x17a01ec0050375 0x32026c00501ca 0x1b92027c05100aa)) (q (w 0xdbc03e4051803e 0x1ba42ef802f031a 0x83a017c0050046 0x140894055800a) (w 0x17e002820c80af 0x2a2031c0050411 0x140fc4069800a 0x1c6002809a80db))) (q (q (w 0x15a2039c0050951 0x142b64075800a 0x1f600281f680ef 0x9ca040c00504cd) (w 0x141374083800a 0x22e002856e810b 0xe22046c0050125 0x1412a408f800a)) (q (w 0x25600285b88127 0xf3204bc0050b89 0x140f14099800a 0x27600280aa8137) (w 0xb2050c0050ee1 0x1403c402d800a 0x27e002809e80f3 0x172051c0050149))))) (q (q (q (q (w 0x1412e405d800a 0x29e002810e814b 0x432054c0050449 0x1408440ab800a) (w 0x2be00282d2815b 0xea058c005040d 0x14108403b800a 0x16002801a8167)) (q (w 0x7200dc02f0ddd 0x190c06d86e307aa 0x1bbc011801f0dd2 0xab4378401b8036) (w 0x7c03b86e90c86 0x6e00d86ef0046 0xfc41d4891314ed 0x13fc0bf802107f2))) (q (q (w 0x15e423b87770a02 0x9fc00f80030de2 0xb5c00186f1014e 0xfc028801b003e) (w 0x15040f982ca803b 0x1f0c140825b02fe 0x15e409388c104fe 0x21241894021898a)) (q (w 0x17940768847036a 0x8437183d50dd2 0x7c23b80030de2 0x8c37480510036) (w 0x8c37484fb003a 0x8c374401b80a2 0x9141268348803b 0x7e32a82130eee)))) (q (q (q (w 0x1bb4000805b0dcd 0x6e00e801b00a2 0x5da00ec0a30019 0xc378402180fa) (w 0x2641e980388047 0xe6373802f8dca 0x15e43bb89070089 0xb040438070807f)) (q (w 0xc341d081a70c26 0x241c1d182d11076 0x1664465877712c6 0x1bbc033857914f2) (w 0x1bac13f87b3073a 0xafc45740458036 0x1bb407987af149a 0x47427e82ab02ca))) (q (q (w 0x160452d8555120e 0x50c0e088910126 0x1641a982a7054a 0x9fc3d9835d0176) (w 0x1f6400d86eb011a 0x11601c80450b22 0x88c0a880310141 0x241c1d1811f11ce)) (q (w 0x29e42cc8005003e 0x10413f857907ea 0x17403f800c800b 0xc4c54b837b00c2) (w 0x20c3ec80e505d6 0x1bbc36b86ed011a 0xe43078041000a 0xd4c1534005808a)))))))) (q (q (q (q (q (q (w 0x29e4465803f0702 0x1bbc03380430af2 0x23b201fc39d0b6a 0x5f4049818b0b3e) (w 0xd4c15382a51122 0x20c3ec80330052 0x15d413f808d0176 0x130401f859105ca)) (q (w 0x9fc25f86eb0122 0x177400d8039000a 0x1b8c374801b000a 0x1d5c15840058dce) (w 0x74c014c09501ce 0x2b402f807d02ee 0x2a40348025012a 0x2a417c402580ea))) (q (q (w 0x341ae803a8067 0xa40ba80ad00ae 0x140f380a9011a 0x14c09a80328073) (w 0x7604f801c8067 0x22cc0e2804b0bdd 0x102c31c814f1122 0x120c23c813f0962)) (q (w 0x1bc16883a10582 0x19c2bc89630fc2 0x1bac263839d0dde 0x22a201dc01b0532) (w 0x9dc2bb85a306d6 0x11c035808f0626 0x178452380651286 0xf4073808100e6)))) (q (q (q (w 0x14374803b0fb2 0x16373802f0072 0xbe00d807b0e21 0xee40c7827f001d) (w 0xac007c005084a 0x1e201cc0050dde 0xe14141833709ca 0x10941c782130ed6)) (q (w 0x6c238849d000a 0x1401780391376 0x9fc1c98182805f 0x141dc818f0e3a) (w 0x139c377802f0056 0x8404b402f800a 0x861c981390162 0xbe0028035005d))) (q (q (w 0x34201ac0c70009 0x131c007804909a2 0xbc1dc86ef0112 0x1427380350e16) (w 0x26ec002400f8036 0x46a007c00f0dc6 0x54002402f8116 0x96012800e802b)) (q (w 0xc4a01ac1ab0935 0xd419d8b2303d6 0x118c26583eb07de 0x39c04a806900f2) (w 0x1bac109876b0356 0x140078299084a 0x9400a857900ea 0x2b403140158036))))) (q (q (q (q (w 0x2a404a801d0052 0x2440f38033003b 0x1bac3728007098e 0x3c00280150036) (w 0x6c37540058dd2 0x254c16f830a801f 0xf5407489d50326 0x9a00ac01b06fa)) (q (w 0xf44373402580d2 0x4ac0024027800a 0x2af2019c6e70dde 0x5343e180130062) (w 0x69c0e1811f02a2 0xcc13f8017003e 0x52009c00f098e 0x144d9841d06ba))) (q (q (w 0x5601380330dce 0x1b9c00283d50025 0x263c3734013802a 0x4e00280130dc6) (w 0x1400080250dc9 0xbc02a40018026 0x4437840058036 0xac009c0010dce)) (q (w 0x401180158dde 0x7e00086f0802f 0xfbc08281110f1d 0x116c4c58afa804f) (w 0x257446d8941004e 0xd4c2608471083e 0x114407780590dae 0x1b3c3784027803e)))) (q (q (q (w 0x103420483b10626 0x5c01386e907ae 0x1c081806900ea 0x4009800f0982) (w 0x140c2d5809c800f 0x2140594017927e 0xe5400b81570266 0x9e005806900da)) (q (w 0xb416181990031 0x2ac16680f9014a 0x2c01380bb001a 0x3bc00d806900ea) (w 0x1c37680030056 0x1e00386ec801b 0xe5401b8159002d 0x1d4010800b0176))) (q (q (w 0x4c0068003000e 0x14c0584003803e 0x2a41ae801d0052 0x4001871703ce) (w 0x2bc00186e2800f 0x40814003800e 0x13c0368004800f 0xe04072804d112a)) (q (w 0x131c00486d70136 0x1d4371813b0dce 0x1c0088069001e 0x7c00380150006) (w 0x39c06240038dd2 0x1c001809500d2 0xe740038025003e 0xc00080228007)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744009 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3372⟩,⟨Z404,Z1562,Z2557,Z3651⟩,⟨Z903,(R u100 Z1868 100),Z2824,Z4041⟩,⟨(R u21 Z1081 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z3118 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2385,Z3446⟩,⟨(R u78 Z492 78),Z1620,Z2600,Z3754⟩,⟨Z942,(R u37 Z1912 37),(R u120 Z2889 120),Z4124⟩,⟨(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R u79 Z2418 79),Z3501⟩,⟨(R u79 (R u78 Z647 78) 79),Z1732,(R u60 Z2649 60),Z3820⟩,⟨Z993,(R u37 Z1961 37),(R u57 Z2928 57),Z993⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1536 78),Z2465,Z3609⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u100 Z1797 100),Z2770,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1030,Z2020,(R u121 Z2944 121),Z1030⟩,⟨(R u120 Z1223 120),(R u37 Z2287 37),(R u120 Z3305 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1335,Z2366,Z3385⟩,⟨(R u1 Z414 1),(R u79 Z1582 79),(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z920,(R u37 Z1875 37),(R u120 Z2837 120),Z4049⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R u121 Z3138 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2394,Z3470⟩,⟨(R u78 Z504 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613,Z3765⟩,⟨Z946,(R u101 Z1933 101),(R u120 Z2901 120),Z4133⟩,⟨(R u21 Z1143 21),Z2156,Z3205,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,Z1511,Z2425,Z3519⟩,⟨(R u78 Z720 78),(R u100 Z1750 100),(R (R Z2670 u36 36) u56 56),Z3825⟩,⟨Z1002,(R u37 Z1972 37),(R u121 Z2932 121),Z1002⟩,⟨Z1193,Z2219,Z3259,Z1193⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1540 78),Z2485,Z3613⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1801 100),(R u120 Z2790 120),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1040,(R u100 Z2042 100),(R u121 Z2979 121),Z1040⟩,⟨(R u120 Z1227 120),Z2325,Z3317,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R u78 Z2370 78),Z3418⟩,⟨(R Z429 u137 137),(R u79 Z1589 79),Z2588,Z3694⟩,⟨Z925,(R u101 Z1895 101),(R u120 Z2841 120),Z4071⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3158,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1456 21),Z2409,Z3475⟩,⟨(R u27 Z532 27),Z1653,(R (R Z2619 u59 59) u179 179),Z3774⟩,⟨Z968,(R u101 Z1938 101),(R u120 Z2909 120),Z4141⟩,⟨(R u85 Z1156 85),Z2166,Z3209,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1521 u14 14),Z2435,Z3525⟩,⟨(R u79 Z754 79),Z1758,(R u120 (R u100 Z2679 100) 120),Z3868⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z2936 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1206 u56 56),Z2250,Z3263,(R Z1206 u56 56)⟩⟩,⟨⟨(R u79 Z344 79),Z1544,(R u57 Z2490 57),Z3637⟩,⟨(R u78 Z819 78),(R u100 Z1849 100),(R u120 Z2794 120),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1050 21),(R u120 Z2047 120),(R u121 Z3036 121),(R u21 Z1050 21)⟩,⟨(R u57 Z1245 57),Z2335,Z3322,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u27 Z1355 27),(R u78 Z2374 78),Z3430⟩,⟨Z479,Z1606,Z2592,Z3746⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R Z2858 u117 117),Z4115⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),Z2414,Z3493⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1657,Z2643,Z3810⟩,⟨(R (R Z988 u81 81) u91 91),Z1957,(R u57 Z2924 57),Z4153⟩,⟨(R u85 Z1167 85),Z2170,Z3227,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u78 Z1529 78),(R (R Z2457 u44 44) u176 176),Z3598⟩,⟨(R u79 Z775 79),Z1785,(R u120 Z2686 120),Z3908⟩,⟨Z1018,(R u101 Z1998 101),(R u121 Z2940 121),Z1018⟩,⟨(R u120 Z1217 120),(R (R Z2272 u76 76) u124 124),(R u120 Z3298 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R Z375 u136 136),(R u27 Z1554 27),Z2547,Z3644⟩,⟨Z897,(R u100 Z1862 100),Z2799,Z4025⟩,⟨Z1076,(R u120 Z2051 120),(R u57 Z3106 57),Z1076⟩,⟨(R u121 Z1271 121),Z2346,Z3328,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2361,Z3375⟩,⟨Z405,(R u27 Z1566 27),Z2560,Z3661⟩,⟨(R Z904 u17 17),(R u100 Z1869 100),(R (R Z2827 u53 53) u56 56),Z4042⟩,⟨(R u21 Z1082 21),(R u120 Z2057 120),(R Z3129 u53 53),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2387,Z3447⟩,⟨Z495,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2604,Z3755⟩,⟨Z943,(R u37 Z1913 37),(R u120 Z2896 120),Z4125⟩,⟨(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3192,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1501,Z2420,Z3505⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1734 u33 33) u36 36),Z2651,Z3821⟩,⟨Z995,(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z995⟩,⟨Z1187,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1187⟩⟩,⟨⟨(R u78 Z290 78),Z1537,Z2482,Z3610⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R u100 Z1798 100),Z2771,(R (R Z3925 u12 12) u76 76)⟩,⟨Z1037,Z2026,(R u121 Z2945 121),Z1037⟩,⟨(R u120 Z1224 120),(R u37 Z2290 37),Z3306,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1336,Z2367,Z3412⟩,⟨(R u1 Z415 1),Z1583,(R (R Z2566 u58 58) u178 178),Z3668⟩,⟨Z922,(R u37 Z1879 37),(R u120 Z2838 120),Z4068⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u121 Z3143 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2399,Z3471⟩,⟨Z505,Z1637,(R (R Z2615 u59 59) u179 179),Z3767⟩,⟨(R u27 Z954 27),(R u101 Z1934 101),(R u120 Z2906 120),Z4134⟩,⟨(R u21 Z1144 21),Z2161,Z3206,(R u21 Z1144 21)⟩⟩,⟨⟨Z147,Z1513,(R u79 Z2426 79),Z3521⟩,⟨(R u78 Z721 78),(R u100 Z1752 100),(R u120 Z2674 120),Z3854⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1973 37),(R u121 Z2933 121),(R (R Z1010 u28 28) u148 148)⟩,⟨Z1194,Z2220,Z3260,Z1194⟩⟩,⟨⟨(R u79 Z334 79),Z1541,Z2486,Z3632⟩,⟨(R u79 Z811 79),Z1808,(R u120 Z2791 120),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1041,(R u120 (R u100 Z2043 100) 120),(R u121 Z2980 121),Z1041⟩,⟨Z1235,Z2329,Z3318,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1340,(R u78 Z2371 78),Z3420⟩,⟨Z455,(R u79 Z1595 79),Z2589,Z3696⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2842 120),Z4072⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3166,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1461 21),Z2411,Z3488⟩,⟨(R (R Z534 u12 12) u15 15),Z1654,(R (R Z2620 u59 59) u179 179),Z3793⟩,⟨Z969,(R u101 Z1939 101),(R u120 Z2910 120),Z4146⟩,⟨(R u85 Z1157 85),Z2167,Z3210,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1524 u14 14),Z2439,Z3545⟩,⟨(R u79 Z772 79),(R Z1763 u97 97),(R u120 Z2680 120),Z3871⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),(R u121 Z2937 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1213,(R u100 Z2251 100),(R u120 Z3292 120),Z1213⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1545 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3639⟩,⟨Z883,(R u100 Z1851 100),(R u120 Z2795 120),Z4017⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2048 100),(R u121 Z3037 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2340,Z3323,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z1358 27),(R u78 Z2375 78),Z3441⟩,⟨(R (R Z480 u12 12) u14 14),Z1608,Z2593,Z3749⟩,⟨(R Z932 u81 81),(R u37 Z1908 37),(R u120 Z2886 120),Z4116⟩,⟨Z1129,(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1129⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R u79 Z2415 79),Z3495⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1658,Z2644,Z3813⟩,⟨Z989,Z1958,(R u57 Z2925 57),Z4167⟩,⟨(R u85 Z1170 85),Z2188,Z3231,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1530,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨Z777,(R (R Z1787 u33 33) u36 36),(R u100 Z2689 100),Z3910⟩,⟨Z1020,(R u101 Z2000 101),(R u121 Z2941 121),Z1020⟩,⟨(R u120 Z1218 120),Z2276,(R u120 Z3299 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R Z376 u136 136),Z1557,Z2548,Z3645⟩,⟨Z898,(R u100 Z1865 100),(R Z2804 u117 117),Z4027⟩,⟨(R u21 Z1077 21),(R u120 Z2053 120),(R u57 Z3111 57),(R u21 Z1077 21)⟩,⟨(R u121 Z1280 121),(R Z2353 u14 14),Z3351,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3380⟩,⟨Z406,(R u27 Z1571 27),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R Z906 u17 17),(R u100 Z1870 100),(R (R Z2829 u53 53) u56 56),Z4043⟩,⟨(R u21 Z1083 21),Z2064,(R u121 Z3132 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1431,Z2388,Z3449⟩,⟨(R u78 Z502 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2606,Z3756⟩,⟨(R u27 Z944 27),(R u37 Z1914 37),(R u120 Z2898 120),Z4126⟩,⟨(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3200,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R u79 Z2421 79),Z3506⟩,⟨(R u78 Z651 78),(R (R Z1735 u33 33) u36 36),(R u60 Z2656 60),Z3823⟩,⟨Z996,(R u37 Z1970 37),(R u121 Z2930 121),Z996⟩,⟨Z1188,Z2217,(R (R Z3237 u59 59) u191 191),Z1188⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1538 78),Z2483,Z3611⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1799 100),(R (R Z2776 u53 53) u56 56),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1038,(R (R Z2032 u36 36) u56 56),(R u121 Z2977 121),Z1038⟩,⟨Z1225,(R Z2299 u173 173),(R u120 Z3310 120),Z1225⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1337,(R u78 Z2368 78),Z3415⟩,⟨(R u1 Z417 1),(R u79 Z1587 79),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2839 120),Z4069⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z3144 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z87,(R u21 Z1449 21),(R Z2406 u15 15),Z3472⟩,⟨Z512,Z1638,(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨(R u27 Z956 27),(R u101 Z1936 101),(R u120 Z2907 120),Z4139⟩,⟨(R u21 Z1145 21),Z2164,Z3207,(R u21 Z1145 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1515,(R u79 Z2427 79),Z3522⟩,⟨(R u78 Z722 78),(R u100 Z1753 100),(R u100 Z2676 100),Z3866⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R u121 Z2934 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1196,Z2221,Z3261,Z1196⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1542 78),Z2487,Z3633⟩,⟨(R u79 Z813 79),(R Z1817 u97 97),(R u120 Z2792 120),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),(R u121 Z2981 121),(R u21 Z1044 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2330,Z3319,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1352 27),Z2372,Z3424⟩,⟨Z459,(R u79 Z1599 79),Z2590,Z3742⟩,⟨Z927,Z1905,Z2849,Z4077⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3168,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1462 21),(R u79 Z2412 79),Z3489⟩,⟨(R u79 Z551 79),Z1655,Z2641,Z3794⟩,⟨Z972,(R u101 Z1940 101),(R u120 Z2911 120),Z4147⟩,⟨(R u85 Z1159 85),Z2168,Z3211,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1525 u14 14),Z2444,Z3547⟩,⟨(R u79 Z773 79),Z1765,(R u100 Z2683 100),Z3872⟩,⟨Z1016,(R u101 Z1987 101),(R u121 Z2938 121),Z1016⟩,⟨Z1214,(R u100 Z2254 100),Z3293,Z1214⟩⟩,⟨⟨Z353,(R u78 Z1546 78),(R u121 Z2516 121),Z3641⟩,⟨Z894,(R u100 Z1855 100),Z2796,Z4019⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121),(R u85 Z1062 85)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2341,Z3325,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2382,Z3443⟩,⟨(R (R Z481 u12 12) u14 14),Z1609,Z2594,Z3752⟩,⟨Z936,(R u37 Z1910 37),(R u120 Z2887 120),Z4117⟩,⟨(R u21 Z1130 21),Z2117,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),Z2416,Z3496⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1712,Z2645,Z3816⟩,⟨Z990,(R u37 Z1959 37),(R u57 Z2926 57),Z990⟩,⟨(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1532 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),(R u120 (R u100 Z2692 100) 120),Z3911⟩,⟨Z1026,Z2009,(R u121 Z2942 121),Z1026⟩,⟨Z1219,(R u37 Z2278 37),Z3300,Z1219⟩⟩,⟨⟨(R Z377 u136 136),(R u27 Z1558 27),Z2551,Z3647⟩,⟨Z899,(R u100 Z1866 100),Z2806,Z4033⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z3112 57),(R u21 Z1078 21)⟩,⟨Z1288,Z2356,Z3352,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3384⟩,⟨(R u1 Z408 1),(R Z1577 u15 15),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R Z908 u17 17),(R u37 Z1873 37),(R (R Z2830 u53 53) u56 56),Z4048⟩,⟨(R u21 Z1084 21),(R u57 Z2067 57),(R u121 Z3137 121),(R u21 Z1084 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2390,Z3469⟩,⟨(R u78 Z503 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610,Z3757⟩,⟨(R u27 Z945 27),(R u101 Z1932 101),(R u120 Z2899 120),Z4131⟩,⟨(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3204,(R u21 Z1142 21)⟩⟩,⟨⟨Z139,Z1507,(R u79 Z2424 79),Z3517⟩,⟨(R u78 Z718 78),(R u100 Z1749 100),(R u60 Z2662 60),Z3824⟩,⟨Z1001,(R u37 Z1971 37),(R u121 Z2931 121),Z1001⟩,⟨Z1190,Z2218,Z3258,Z1190⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1539,Z2484,Z3612⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1800 100),(R (R Z2777 u53 53) u56 56),(R (R Z3930 u12 12) u76 76)⟩,⟨Z1039,(R (R Z2034 u36 36) u56 56),(R u121 Z2978 121),Z1039⟩,⟨(R u120 Z1226 120),(R u101 Z2304 101),(R Z3313 u124 124),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨Z35,Z1338,Z2369,Z3417⟩,⟨(R u1 Z420 1),Z1588,Z2586,Z3690⟩,⟨Z924,(R u101 Z1889 101),(R u120 Z2840 120),Z4070⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3150 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z88,(R u21 Z1452 21),(R Z2408 u15 15),Z3473⟩,⟨(R u27 Z528 27),Z1639,(R (R Z2618 u59 59) u179 179),Z3773⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),(R u120 Z2908 120),Z4140⟩,⟨(R Z1154 u151 151),Z2165,Z3208,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1518,(R u79 Z2428 79),Z3524⟩,⟨(R u78 Z723 78),(R u100 Z1754 100),Z2677,Z3867⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R u121 Z2935 121),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1199,Z2222,Z3262,Z1199⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1543 78),Z2488,Z3635⟩,⟨(R u78 Z818 78),(R u100 Z1846 100),(R u120 Z2793 120),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u21 Z1046 21),(R u120 Z2045 120),(R u121 Z2982 121),(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),Z2332,Z3321,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u27 Z1353 27),(R u78 Z2373 78),Z3427⟩,⟨Z469,(R Z1601 u91 91),Z2591,Z3745⟩,⟨Z929,(R u37 Z1906 37),Z2850,Z4078⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3178,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1470 u157 157),Z2413,Z3491⟩,⟨(R u79 Z556 79),Z1656,Z2642,Z3800⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1941 101),(R u57 Z2923 57),Z4152⟩,⟨(R u85 Z1166 85),Z2169,Z3225,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1526 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u79 Z774 79),Z1782,(R u120 (R u100 Z2685 100) 120),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1017,(R u101 Z1997 101),(R u121 Z2939 121),Z1017⟩,⟨(R u120 Z1215 120),(R u100 Z2260 100),Z3294,(R u120 Z1215 120)⟩⟩,⟨⟨Z370,Z1553,Z2541,Z3642⟩,⟨Z896,(R u100 Z1857 100),Z2797,Z4024⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2050 100),Z3105,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1268 121),Z2343,Z3327,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2383,Z3445⟩,⟨(R u78 Z491 78),Z1614,Z2595,Z3753⟩,⟨(R u27 Z941 27),(R u37 Z1911 37),(R u120 Z2888 120),Z4123⟩,⟨(R u21 Z1131 21),Z2135,(R (R Z3183 u58 58) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1496,(R u79 Z2417 79),Z3500⟩,⟨(R u79 (R u78 Z645 78) 79),Z1729,Z2647,Z3817⟩,⟨Z992,(R u37 Z1960 37),(R u57 Z2927 57),Z992⟩,⟨Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1180⟩⟩,⟨⟨(R u78 Z287 78),Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u100 Z1796 100),Z2753,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1029,Z2011,(R u121 Z2943 121),Z1029⟩,⟨(R u120 Z1221 120),(R u37 Z2284 37),(R u120 Z3304 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z401,(R u27 Z1560 27),Z2553,Z3649⟩,⟨Z901,(R u100 Z1867 100),Z2823,Z4035⟩,⟨(R u21 Z1080 21),(R u100 Z2055 100),(R u57 Z3117 57),(R u21 Z1080 21)⟩,⟨Z1305,Z2358,Z3353,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
