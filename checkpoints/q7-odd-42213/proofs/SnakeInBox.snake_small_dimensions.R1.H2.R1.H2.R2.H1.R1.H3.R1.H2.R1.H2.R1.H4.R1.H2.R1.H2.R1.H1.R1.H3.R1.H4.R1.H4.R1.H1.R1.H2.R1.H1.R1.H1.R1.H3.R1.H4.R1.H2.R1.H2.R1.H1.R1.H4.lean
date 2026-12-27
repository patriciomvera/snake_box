import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2727905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449643) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 7315529805) (lf 2023651)) (node (lf 11342651529) (lf 11879686313) (lf 6376054807) (lf 3187075)) (node (lf 1253401) (lf 68723570810925) (lf 140202833862863) (lf 3342667)) (node (lf 123705863905425) (lf 1630403) (lf 1908965) (lf 876579))) (node (node (lf 1409392645) (lf 4094042157) (lf 7449747535) (lf 2023655)) (node (lf 13892968591) (lf 4026966052) (lf 15101272217) (lf 3178773)) (node (lf 1532059) (lf 12685058221) (lf 53332622835744) (lf 3318163)) (node (lf 125905692598437) (lf 1468220762757849094) (lf 16980484325) (lf 13087703092))) (node (node (lf 4764803079) (lf 4228259887) (lf 1712209) (lf 9445872513900345131228)) (node (lf 7674638256168252850312) (lf 1107989974287270054) (lf 1567320846287716428) (lf 3195179)) (node (lf 990895282853200012) (lf 12953575599) (lf 57181383196708) (lf 92368640737296)) (node (lf 10847144907794593103878) (lf 14564253833) (lf 16040911023) (lf 138551351017536))) (node (node (lf 9739988966106397196292) (lf 26941189333009) (lf 14027432081) (lf 9445881521099733975230)) (node (lf 12147925139) (lf 1531963) (lf 16980353229) (lf 3178821)) (node (lf 53330676293649) (lf 35738289143840) (lf 131407143297191) (lf 117657945423896)) (node (lf 468400752277372936) (lf 876623) (lf 17248919761) (lf 139652339056726)))) (node (node (node (node (lf 286727) (lf 139654889193596) (lf 286727) (lf 286727)) (lf 483375) (lf 6241755149) (lf 1859763)) (node (lf 112709673787525) (lf 12953460905) (lf 135804250415303) (lf 3260675)) (node (lf 17593863946260) (lf 106115557187765) (lf 14967070935) (lf 3260753)) (node (lf 29140078370853) (lf 1679557) (lf 1925227) (lf 98967321215016))) (node (node (lf 10000343173) (lf 7315365933) (lf 7449731087) (lf 16980598971)) (node (lf 2951623176328392572936) (lf 101716973625493) (lf 6376104027) (lf 3277079)) (node (lf 14832328853) (lf 9298023808194401697964) (lf 123710025113761) (lf 3309933)) (node (lf 99517413499013) (lf 15503909063) (lf 16980484269) (lf 126455917625396))) (node (node (lf 11208302727) (lf 4228243471) (lf 1513254010252525584) (lf 9335178535360133824700)) (node (lf 172051) (lf 135252682358950) (lf 16980353243) (lf 3326251)) (node (lf 12819062927) (lf 17114325179) (lf 9003074085041039229124) (lf 117657408552976)) (node (lf 15503532199) (lf 15638143185) (lf 140203773452495) (lf 15302418532))) (node (node (lf 9731907719) (lf 35737416605713) (lf 15101206673) (lf 17249067261)) (node (lf 12147957909) (lf 12685107355) (lf 53332690001999) (lf 3293509)) (node (lf 1843361) (lf 106115691421857) (lf 9076870068535266164902) (lf 10201423896)) (node (lf 92919941079177) (lf 1679555) (lf 15638077617) (lf 15772418144)))) (node (node (node (lf 1597573) (lf 1433773) (lf 14832738501) (lf 16980549813)) (node (lf 13758472325) (lf 1482931) (lf 135254427492550) (lf 3350935)) (node (lf 101715631349909) (lf 139100906021045) (lf 17114587351) (lf 3195219)) (node (lf 55528088969221) (lf 15369543813) (lf 1958123) (lf 123156577386536))) (node (node (lf 13221601413) (lf 12684992677) (lf 16040730831) (lf 2072701)) (node (lf 97316511015049) (lf 9002857885867424759956) (lf 16846135515) (lf 3309861)) (node (lf 12684894357) (lf 1432179870104240174) (lf 9445746397716005126304) (lf 3285391)) (node (lf 810742502202318980) (lf 118211393151111) (lf 1957999) (lf 139650057355316))) (node (node (lf 13356032135) (lf 16040468655) (lf 15101206735) (lf 8523726942)) (node (lf 1220629) (lf 12953526441) (lf 16980386013) (lf 3178813)) (node (lf 122058542678170) (lf 2089151) (lf 9003074083391570215076) (lf 15771762704)) (node (lf 15503515783) (lf 972891882010476680) (lf 17248936173) (lf 16913031292))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 14832836757) (lf 17249067201)) (node (lf 12147957909) (lf 9224227824150620029082) (lf 69825364418639) (lf 3227975)) (node (lf 12953329809) (lf 141300197695665) (lf 7047274537) (lf 11274616867)) (node (lf 97318121808009) (lf 1794255) (lf 1153052362329948336) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 1925307) (lf 8707854109071898083468) (lf 17114783975)) (node (lf 9731956871) (lf 1466515) (lf 14564384921) (lf 3293449)) (node (lf 972878684850651272) (lf 139101174472885) (lf 53332690051153) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 68726792429645) (lf 15771959336))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 13893165199) (lf 8389361724)) (node (lf 6493974569610265067656) (lf 12416606375) (lf 1810525) (lf 3260711)) (node (lf 14832607381) (lf 140200686117051) (lf 1053968771944571074) (lf 3187075)) (node (lf 1368103) (lf 15637995717) (lf 13503516619794991923246) (lf 125357211287616))) (node (node (lf 22541666164743) (lf 16040583343) (lf 1712333) (lf 141304358887615)) (node (lf 1243022085866012676) (lf 106115288703129) (lf 16980386013) (lf 3277119)) (node (lf 1318945) (lf 35738356260897) (lf 60480119693382) (lf 92369177608216)) (node (lf 26940786647049) (lf 1044953874766004360) (lf 17248936145) (lf 126458199326806))) (node (node (lf 10268778629) (lf 12953460911) (lf 134154915709076) (lf 141304224555201)) (node (lf 12147925125) (lf 68723570860085) (lf 15101321435) (lf 3195211)) (node (lf 12953329817) (lf 9445602264933595480224) (lf 128108608659625) (lf 14362001443)) (node (lf 8560118009301034123428) (lf 1053962173398220994) (lf 2056437) (lf 15435915366))))) (node (node (node (node (node (lf 155653) (lf 16913358972) (lf 155653) (lf 155653)) (lf 368675) (lf 6241755205) (lf 2023603)) (node (lf 6198790635083801870468) (lf 106114751766673) (lf 52232641372183) (lf 3195139)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 15101321423) (lf 3178833)) (node (lf 303139) (lf 1859779) (lf 15638241449) (lf 1925155))) (node (node (lf 2483200005) (lf 7315267629) (lf 6375989319) (lf 2023639)) (node (lf 927837190414786694) (lf 4026966036) (lf 1777817) (lf 3227925)) (node (lf 1794203) (lf 139100905971885) (lf 53332488618016) (lf 3178861)) (node (lf 99517145063557) (lf 14430101703) (lf 15906676941) (lf 117659824472116))) (node (node (lf 2617434119) (lf 7449485359) (lf 53331750412305) (lf 9445872513900345131196)) (node (lf 7674638256168252833928) (lf 135252682408114) (lf 15101305051) (lf 3244331)) (node (lf 990895282450497676) (lf 140200686117039) (lf 486445941139210276) (lf 98965710602256)) (node (lf 11745435815) (lf 15637995657) (lf 17114718415) (lf 139650862661696))) (node (node (lf 9740061023700435124228) (lf 35737416622097) (lf 1843409) (lf 9445881521099197104318)) (node (lf 1220755) (lf 4228358203) (lf 1826911) (lf 3195205)) (node (lf 1319065) (lf 292768064666468384) (lf 9076870068535266394310) (lf 123155503644696)) (node (lf 468400752277356552) (lf 876635) (lf 15906513073) (lf 125359358771296)))) (node (node (node (lf 286739) (lf 876591) (lf 14027432133) (lf 1126035163149254834)) (node (lf 11611021453) (lf 11879653521) (lf 1108007568621101254) (lf 3293443)) (node (lf 13745371906056) (lf 12953559227) (lf 17114587355) (lf 3293521)) (node (lf 55528357437477) (lf 15369609413) (lf 893035) (lf 105564391079976))) (node (node (lf 11074084997) (lf 11879686309) (lf 4058707078566841466894) (lf 17114816731)) (node (lf 2951695242168969052172) (lf 103915996881045) (lf 761947) (lf 3293463)) (node (lf 12684845197) (lf 1564735) (lf 9445746397716005191888) (lf 3342701)) (node (lf 125906229502117) (lf 14430036103) (lf 15906480301) (lf 12080472116))) (node (node (lf 13355786375) (lf 7449600047) (lf 15101206735) (lf 9445872510601273245884)) (node (lf 188435) (lf 12953526453) (lf 1810651) (lf 3178801)) (node (lf 14966546575) (lf 17114325179) (lf 9003074085041039229092) (lf 123154966773776)) (node (lf 127004935774343) (lf 14564335753) (lf 140203773452463) (lf 15436636262))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 745559) (lf 141304359002337)) (node (lf 1253525) (lf 16845889723) (lf 69825498701911) (lf 3342661)) (node (lf 10805780625) (lf 106115691323553) (lf 1908841) (lf 15771828248)) (node (lf 97318121824393) (lf 1794253) (lf 1153052362330144976) (lf 138553498501216)))) (node (node (node (lf 1597575) (lf 1532077) (lf 15906480325) (lf 2007269)) (node (lf 13758734477) (lf 12550840499) (lf 135254830145734) (lf 3178761)) (node (lf 828750302635262088) (lf 16980091067) (lf 17114587343) (lf 3277139)) (node (lf 55528894341157) (lf 15369609413) (lf 1925347) (lf 125355600674856))) (node (node (lf 11074183301) (lf 11611185293) (lf 14027448463) (lf 68726792364093)) (node (lf 97316510998665) (lf 9002839869819446395028) (lf 14832853147) (lf 3162407)) (node (lf 14832377997) (lf 1432213954964701230) (lf 9445746397715736690848) (lf 3309935)) (node (lf 1026919682631073957) (lf 127008023044231) (lf 69826438291535) (lf 13087801408))) (node (node (lf 891803995215036551) (lf 12819226791) (lf 123709085573265) (lf 8523726910)) (node (lf 29138736029715) (lf 12953526425) (lf 1843421) (lf 3277117)) (node (lf 999903581619568782) (lf 17114325167) (lf 9003074085041038983332) (lf 138548129792016)) (node (lf 1035923583082487942) (lf 1044949476048404616) (lf 16040960209) (lf 17047249022))) (node (node (lf 92918464454789) (lf 97318524493969) (lf 134155184308420) (lf 141304358772929)) (node (lf 12147925125) (lf 1548349) (lf 12913288357382577635406) (lf 3293511)) (node (lf 15100813457) (lf 7121298999747529801888) (lf 7047258153) (lf 12080021539)) (node (lf 101716168319113) (lf 1925327) (lf 1153052362061512880) (lf 15772450916)))) (node (node (node (lf 1409359877) (lf 128655344124076) (lf 1695823) (lf 17114783959)) (node (lf 11745239183) (lf 12550824083) (lf 15101272279) (lf 3326221)) (node (lf 972878685320454280) (lf 12953559213) (lf 53332690051105) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 68726792429613) (lf 138549740404776))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 16040845519) (lf 68726725247036)) (node (lf 7674566190327676371080) (lf 12819308711) (lf 68725987057755) (lf 3309863)) (node (lf 846764701211852940) (lf 12953575599) (lf 1876069) (lf 3219847)) (node (lf 56628003282983) (lf 13356277897) (lf 13503584176538449985582) (lf 126456722931776))) (node (node (lf 13745036271621) (lf 8781505959783715618958) (lf 14027432081) (lf 141304358756543)) (node (lf 10268876947) (lf 101716973658265) (lf 16980353229) (lf 3309887)) (node (lf 35736342700049) (lf 35738356162593) (lf 60480119693350) (lf 98966247473176)) (node (lf 216195324652584968) (lf 745549) (lf 17248919785) (lf 14362173526))) (node (node (lf 11342520453) (lf 11879702673) (lf 134155184144532) (lf 17248821441)) (node (lf 47830433718291) (lf 35738221977645) (lf 123710025162959) (lf 3244363)) (node (lf 15100813465) (lf 9445602264933327044768) (lf 1908967) (lf 15033172003)) (node (lf 8560081976655523119240) (lf 1679437) (lf 2007267) (lf 15772467302))))) (node (node (node (node (node (lf 286725) (lf 17046683755) (lf 286725) (lf 286725)) (lf 483373) (lf 7315497029) (lf 2056419)) (node (lf 1207006484530044932) (lf 12953460909) (lf 51682885550102) (lf 3227907)) (node (lf 18143619768329) (lf 11658900736126696767532) (lf 17114603743) (lf 3211601)) (node (lf 319523) (lf 1613893) (lf 15638241449) (lf 16912449571))) (node (node (lf 4630683653) (lf 4094009381) (lf 7449731143) (lf 17114833147)) (node (lf 1187857) (lf 3557064724) (lf 15101272217) (lf 3277077)) (node (lf 12550627475) (lf 16980091061) (lf 123710025212065) (lf 3195245)) (node (lf 125906229469349) (lf 15503843527) (lf 15906676909) (lf 123157382692916))) (node (node (lf 4764917767) (lf 4228243495) (lf 53331750395921) (lf 9445872513900345000124)) (node (lf 1204243) (lf 135252279705766) (lf 139103322218715) (lf 3260715)) (node (lf 990895282853150860) (lf 17114341567) (lf 130307497681061) (lf 105562780467216)) (node (lf 127005338443943) (lf 14564335813) (lf 17114718383) (lf 14362894422))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 15101206673) (lf 9445881518900173848766)) (node (lf 12147925139) (lf 12819341499) (lf 53332690034775) (lf 3227973)) (node (lf 1319057) (lf 35738289045536) (lf 9076870068535266394278) (lf 125354526933016)) (node (lf 97318121824421) (lf 1486246157188972620) (lf 17248886993) (lf 126458870415456)))) (node (node (node (lf 1161947396767268868) (lf 483363) (lf 14832771277) (lf 16980549861)) (node (lf 13758505101) (lf 12953460881) (lf 122060287959238) (lf 3318163)) (node (lf 17593863946248) (lf 139101174472891) (lf 140202699579599) (lf 3342673)) (node (lf 29139809902597) (lf 1876165) (lf 909419) (lf 13087604776))) (node (node (lf 10000375941) (lf 12685025453) (lf 14027448519) (lf 17114816699)) (node (lf 2951695242168969035784) (lf 6936804533563976614036) (lf 778331) (lf 3178789)) (node (lf 14832328845) (lf 69823350956091) (lf 8302034753247350751392) (lf 3162479)) (node (lf 125905692565637) (lf 15503777927) (lf 139104127590605) (lf 15772057652))) (node (node (lf 11208351879) (lf 11879702695) (lf 1712335) (lf 2089087)) (node (lf 10403094675) (lf 12416622761) (lf 16980353243) (lf 3211569)) (node (lf 104464343318670) (lf 1564847) (lf 8707908163813707907236) (lf 125353990062096)) (node (lf 11745419399) (lf 15638143113) (lf 140203773255855) (lf 1597547))) (node (node (lf 10268778631) (lf 11215841098488869093392) (lf 712723) (lf 141304359002305)) (node (lf 99516071190661) (lf 12550824091) (lf 69825498701903) (lf 3162439)) (node (lf 12953329817) (lf 106115557171377) (lf 7047274597) (lf 138548666662936)) (node (lf 128104984289447) (lf 1925325) (lf 1153052362330144944) (lf 139653010145376)))) (node (node (node (lf 1597587) (lf 1925293) (lf 13758931085) (lf 16443547829)) (node (lf 918828891648401540) (lf 12148170899) (lf 15101272279) (lf 3211529)) (node (lf 972865490711117960) (lf 106115557138605) (lf 9371954918371161194702) (lf 3178845)) (node (lf 55528894275589) (lf 13758931077) (lf 2056427) (lf 126455112319016))) (node (node (lf 13221666949) (lf 15906218149) (lf 14966972615) (lf 8389492828)) (node (lf 114908697043081) (lf 9002857884217955877012) (lf 14967070875) (lf 3211559)) (node (lf 14832607393) (lf 12953575611) (lf 9445746396616225063072) (lf 3342703)) (node (lf 1026915284316102788) (lf 8486466157489704943750) (lf 69826438291503) (lf 117660629778496))) (node (node (lf 1122313) (lf 11745419407) (lf 14027448465) (lf 8523595838)) (node (lf 29138736029701) (lf 12416524441) (lf 139103322218701) (lf 3162431)) (node (lf 122058542678158) (lf 1581121) (lf 1892455) (lf 139647641436176)) (node (lf 1384489) (lf 1044953874094915720) (lf 16040960177) (lf 123159664394326))) (node (node (lf 9731907717) (lf 11879702697) (lf 120960776175764) (lf 17249050849)) (node (lf 1220741) (lf 35738222026805) (lf 123710025195735) (lf 3342663)) (node (lf 15101075617) (lf 9445602264933595545776) (lf 15638257893) (lf 12885426211)) (node (lf 128105521160357) (lf 1794243) (lf 1153051262549885104) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 5436465223) (lf 2089207)) (node (lf 13892722831) (lf 1482805) (lf 14564384921) (lf 3293455)) (node (lf 7969822190145161560200) (lf 139101174472877) (lf 53332622934096) (lf 3162463)) (node (lf 99517413531813) (lf 56630687948871) (lf 13429720636300764741676) (lf 139649252048936))) (node (node (lf 1543577607) (lf 1433647) (lf 14966972559) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 16577454265) (lf 68725987057741) (lf 3326247)) (node (lf 990879889287708812) (lf 1581247) (lf 59380608049220) (lf 83572547584016)) (node (lf 56627600613383) (lf 14564335815) (lf 17114718439) (lf 12885778496))) (node (node (lf 22541666164741) (lf 1450033) (lf 15101206733) (lf 9445881521099734106334)) (node (lf 99516071190675) (lf 106115288604825) (lf 1810637) (lf 3326271)) (node (lf 53328528744465) (lf 35738221944865) (lf 57181517430822) (lf 105563317338136)) (node (lf 468400752277372964) (lf 876621) (lf 15906709713) (lf 15772336214))) (node (node (lf 10268844169) (lf 106114751766697) (lf 1761367) (lf 1157564759124213952)) (node (lf 47830433718279) (lf 68723839311925) (lf 140202833862871) (lf 3260747)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 15638257833) (lf 15301640227)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 2007219) (lf 138553901154406))))) (node (node (node (node (node (lf 155655) (lf 17047576702) (lf 155655) (lf 155655)) (lf 385059) (lf 7315628109) (lf 2056371)) (node (lf 9731940485) (lf 11879686289) (lf 122610110881991) (lf 3252619)) (node (lf 18143619751945) (lf 11658900734477227950124) (lf 140202699612375) (lf 3244369)) (node (lf 1351717) (lf 178125984538628) (lf 1908905) (lf 17046683683))) (node (node (lf 9463472261) (lf 7315234853) (lf 7449862223) (lf 16980599003)) (node (lf 44533509398537) (lf 32988905898004) (lf 1794139) (lf 3326229)) (node (lf 10403094669) (lf 16980091053) (lf 141302345490649) (lf 3244397)) (node (lf 125905424130181) (lf 13893165191) (lf 16980484301) (lf 125356405981236))) (node (node (lf 4765048839) (lf 7449468967) (lf 1513262256791076940) (lf 9445872513899808129212)) (node (lf 1543675923) (lf 135252682408102) (lf 15101305051) (lf 3309867)) (node (lf 14966595739) (lf 1564859) (lf 130307497435301) (lf 13087408144)) (node (lf 11342766215) (lf 14564237449) (lf 16040714415) (lf 15033983072))) (node (node (lf 92918464454791) (lf 26941055115281) (lf 1712273) (lf 9408965512754617893054)) (node (lf 10268876933) (lf 12685107379) (lf 69825498701915) (lf 3260741)) (node (lf 1581217) (lf 35738154827808) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 101716168335525) (lf 1695949) (lf 17248886961) (lf 15033262176)))) (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 15906513101) (lf 2072821)) (node (lf 11610988677) (lf 7084346957107568115856) (lf 135254830153943) (lf 3326211)) (node (lf 17593863929864) (lf 12685107381) (lf 14967038159) (lf 3162451)) (node (lf 55528894308389) (lf 1613957) (lf 1941739) (lf 117659019165736))) (node (node (lf 11074117765) (lf 15906250925) (lf 14966989007) (lf 16846119099)) (node (lf 97316511015053) (lf 9002857885867424759972) (lf 14967087323) (lf 3227941)) (node (lf 14832607387) (lf 69823350956079) (lf 9445746397716005191840) (lf 3211631)) (node (lf 125906229436549) (lf 127008023109831) (lf 139104127590573) (lf 138550545711156))) (node (node (lf 13355835527) (lf 12819243183) (lf 14027448465) (lf 69826438225983)) (node (lf 97866870849683) (lf 12416622745) (lf 15101305037) (lf 3326257)) (node (lf 122056529363086) (lf 17114325167) (lf 9003056068993060733092) (lf 126453501706256)) (node (lf 15503581351) (lf 1044953874766020804) (lf 9372022478413690945710) (lf 1925315))) (node (node (lf 11342520455) (lf 11215908654132681342992) (lf 185823505596434) (lf 17249067233)) (node (lf 10268876933) (lf 16845856923) (lf 69825364451415) (lf 3211591)) (node (lf 15100813465) (lf 141300197728441) (lf 57731273498665) (lf 139648178307096)) (node (lf 101716705222821) (lf 1695939) (lf 1071986469257216176) (lf 126459138850916)))) (node (node (node (lf 106662426886276) (lf 1925295) (lf 15906611405) (lf 2007221)) (node (lf 1216014783430647814) (lf 1532083) (lf 1777879) (lf 3227913)) (node (lf 972878685320454292) (lf 12953559221) (lf 1843297) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 1941613) (lf 11275165736))) (node (node (lf 13221798021) (lf 15906349229) (lf 16040714439) (lf 8389492796)) (node (lf 97317584773257) (lf 9002857885867424645268) (lf 1126021967399051418) (lf 3227943)) (node (lf 12684796045) (lf 12953575611) (lf 15504023779) (lf 3252619)) (node (lf 1026919682631049348) (lf 14564253893) (lf 61029808201775) (lf 123158187999296))) (node (node (lf 13745036271623) (lf 16040452263) (lf 15101206733) (lf 69826371108926)) (node (lf 1243006692703223812) (lf 106115288703145) (lf 15101305037) (lf 3211583)) (node (lf 122058542629006) (lf 35738356260913) (lf 61029808136231) (lf 10200834072)) (node (lf 26940786663433) (lf 1044953874766020744) (lf 17248936169) (lf 125358687682646))) (node (node (lf 92919001325701) (lf 106114751783057) (lf 134155184308372) (lf 17249050817)) (node (lf 1482901) (lf 68723839311931) (lf 140202833862875) (lf 3162443)) (node (lf 10805780625) (lf 9445602264933595545760) (lf 15638257893) (lf 1597475)) (node (lf 128105521225897) (lf 1925339) (lf 2023669) (lf 139653278580836)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 6376005711) (lf 16577781975)) (node (lf 13892706439) (lf 33538661720085) (lf 1843417) (lf 3326223)) (node (lf 1269907) (lf 16980123837) (lf 53332622934048) (lf 3211615)) (node (lf 95119098552453) (lf 56630687883271) (lf 13429788191944845393964) (lf 105565196386356))) (node (node (lf 2617319431) (lf 3288719399) (lf 8781650092566125265038) (lf 139105067180221)) (node (lf 7674638256168252850316) (lf 104465954128038) (lf 1567305453124927564) (lf 3162411)) (node (lf 990895282853200020) (lf 17114341567) (lf 59380608049188) (lf 9663963152)) (node (lf 10846892702916925472774) (lf 15638077639) (lf 16040911055) (lf 15772155968))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 123709085556881) (lf 9445881521099734106302)) (node (lf 10268876947) (lf 864792845361676440) (lf 2072797) (lf 3350935)) (node (lf 53330676293657) (lf 35738289143856) (lf 495453140528185382) (lf 13087473688)) (node (lf 468396903785332744) (lf 745551) (lf 15906709681) (lf 138552827412566))) (node (node (lf 11342585993) (lf 97318390276241) (lf 6376054855) (lf 3162371)) (node (lf 1252047976952643590) (lf 68723839311917) (lf 15101321431) (lf 3293515)) (node (lf 15101075617) (lf 1614019) (lf 15638257833) (lf 15435874339)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 2056439) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafe15f8603058d 0xab615685fd056d 0xade07981a90642 0x4ea163c2910585) (w 0x86a405c2310466 0x25219cc3390686 0x17e4323480d882a 0xb6415846478c96)) (q (w 0x1434245464b862e 0x17ec2a9480f8c36 0x18242b2454d8a9a 0x13e41fc45538c06) (w 0x189432048118a06 0x186c24748138c1e 0x47c070813a902b 0x20661d1848c902f))) (q (q (w 0x3e440dc38f08f1 0x1ae639886b8903b 0xcde19b83410435 0x207e312866d0c89) (w 0x1912410c73b0df1 0xd4c10d48238c4a 0x209e1a882be904b 0x20a630e83510585)) (q (w 0x20ae1c685a10a91 0x20b616982d50f15 0x20b43ac82d10eb9 0x20be41487c2905b) (w 0x1482418c3a90921 0xe24239483389d6 0x20de3128642906b 0x208a41cc3ab0919)))) (q (q (q (w 0x15b43f148238cd6 0x20f60b181129077 0x9f410d483f81d2 0x210e1c484749083) (w 0x44a422c28906f9 0x118c29a484782f2 0x212e2d086469093 0x1bfa346c68d0d55)) (q (w 0x83c1f286c70e42 0x16442e2821a8d57 0x39414a82b0909b 0x10a62148650909f) (w 0xb0a428c60f0c89 0x1a4436448538656 0x187416146c9841e 0x215e0e382be90ab))) (q (q (w 0xa641614859867a 0xc94308864490b7 0x217e314821a90bb 0x452430c5111029) (w 0x183c23b486382c6 0xb543c4486589be 0x102c1eb4867859e 0x138c290440b87aa)) (q (w 0x21ae115821a90d3 0x1384436c5a70c8d 0x21c61d5849090df 0x21ce14c811f019d) (w 0xa6400b487581c6 0x21e6310856890ef 0xafa43dc3250561 0xa4443d487d8386))))) (q (q (q (q (w 0x86a43dc60f01ee 0xcf416143498692 0xa2433b837c90ff 0x220e27f848c9103) (w 0x14ca363c6c7041d 0x7fa442c16f0a0a 0x173a443c57f0396 0x21dc1624889886e)) (q (w 0x21de0e48621075a 0xdea445c5fd0c81 0xa042fa488d8512 0x188c162488f8b52) (w 0x161c14481fe9123 0x225626e88429127 0xf6244bc07d0229 0x47244cc44100aa))) (q (q (w 0x12d428a489b81ce 0x5540a68435113b 0x22861c6854e913f 0x1cba451c62f0c15) (w 0x16e4452c3e51042 0x772454c32f114f 0x189432e48ab830e 0x1b0c39b8684915b)) (q (w 0xc8c10d48af801a 0x22ce25c847a9163 0x18da458c3111161 0x1cdc37d48b58b2e) (w 0x48c26684b6916f 0xc4c193821a9173 0x1a3e348868e8627 0x86a14ac295019d)))) (q (q (q (w 0xacc15883470462 0x182a348c291058e 0x63c0ee48bb852e 0x22fe14b821a917b) (w 0x182a460c0f30289 0x61c15248c38c4e 0x231e19a8376918b 0x17b421685ab07f1)) (q (w 0x17aa464c3810be6 0x86a465c5f3045e 0xbf41b348cd8c5a 0xdec18d8336919f) (w 0x110429148d186fa 0x23562cb863491a7 0x1a1634386850019 0x18e2343c12102a1))) (q (q (w 0x17c08648d785e6 0x236e364873491b3 0xb0a46ec4050c69 0xaba46fc1cf117e) (w 0xbac30548e18522 0x73c10d88df052e 0x23960e2821a91c7 0x83a473c32b0ca5)) (q (w 0x1b0c10748af915e 0x23a60ac810e8d87 0x86a37dc6fb07c9 0xc3c10d43098612) (w 0x23b63df88eb8642 0x142c477c123096d 0x8c415848f18c56 0x23d62d7854a91e7)))))) (q (q (q (q (q (w 0x19fe340867f0019 0x197a340c33d06e5 0x165446648f7867e 0x23e62858666919b) (w 0xdca47dc4e30a3d 0x48c1fc48fd82e2 0x2406312865e91ff 0x92c2dc832d11b5)) (q (w 0x1ab246dc6510caa 0xe642a746ad8e72 0x241618b82b09207 0x43a483c3510ccd) (w 0x47c09f490981aa 0x243604580be9217 0x1e72487c287017d 0x182a488c78f09d6))) (q (q (w 0xd2c33349138532 0x245e0e4878a922b 0x11da48cc1590a41 0x48c09f491b89be) (w 0x247e066814e923b 0xbb617782ed0c15 0x13cc1f288210e3d 0xba6174832885df)) (q (w 0x28a38fc62d1229 0x9ac1b3482184aa 0xc2618a8308922b 0x23fa18ac05f0e95) (w 0x20440aa81510872 0x103c2f648ff8702 0x26c060440f8be6 0x248e04581449243)))) (q (q (q (w 0x83c0cd86ad0d7d 0x1ab631184908337 0xc2e185831b0435 0x1c14371c73b0dc5) (w 0x16cc2da86aa924b 0x24a629b8564924f 0x231a495c0490235 0xa1413c821b0616)) (q (w 0x115c29a48c791a2 0x2042496c4d511a3 0xcda408c7a10f5a 0xdde1bb837d050a) (w 0x14ca1bec4ff0a65 0x226a497c45109f6 0x6e4162489b80f2 0x24ce04d825a9263))) (q (q (w 0xb0249ac12105e1 0x123a49bc61d067e 0xe142a04939892a 0x24f6090813e9277) (w 0x200a49fc5a10c85 0x93c43549418c86 0x250e025856690d7 0xaca4a2c0f108f1)) (q (w 0x25124a3c5fb0c12 0x1a3c00649458c2e 0x15d430f85668d1f 0x74416249498a6e) (w 0x253604d81549297 0xd224a7c0990181 0x6bc1594349869e 0x94c16249518c2a))))) (q (q (q (q (w 0xb1a4a9c291058e 0x23cc15949558c42 0x205627e881491e7 0x1a424abc32b057d) (w 0x1874163469192a6 0x27421f4959867e 0x2576466865e92b7 0x257e231857b07ad)) (q (w 0x2586024804d0171 0x86a4b1c4d108ed 0x197a4b2c31d061a 0xcf415f49678c0e) (w 0x257e1d6895e92d3 0x199433085c51199 0xf9445b86e492d7 0x25b61488828916f))) (q (q (w 0x16f438f882512d5 0x18142a848258c32 0xd2c330496f8c82 0x19924b8c8cd0436) (w 0x6d2331c6630bfe 0x2032332c02f0466 0x13441040318062 0x173e2c885ce901b)) (q (w 0x14e21dac3810769 0x164444445398706 0x222616589589043 0x192a4acc2cf12d9) (w 0x162c2cf464b81d2 0x16762c5859c8b3f 0x7020dfc185037d 0x60c0cb41c1830a)))) (q (q (q (w 0x16ee2c685ba832f 0x6622dcc58d0b71 0x1bc44341998306 0x228630988a0910f) (w 0x240a47ac60d11e9 0x18344b7496d8c26 0x237e31088de92df 0x23fa464c2151191)) (q (w 0xe0443b48ff82d2 0x10a6278842890ef 0x238a493c58d124d 0x1a2c00648e38c42) (w 0x1a0e341800c8d17 0x83a006c6890019 0x1b0410746898d7e 0x83e362820e8d7f))) (q (q (w 0xf92360c6f707c9 0x1bf41f246c58df2 0x1be637f83e48def 0x11ba1f2c70107c9) (w 0x1c4423746fd8e26 0x11be387846e8dff 0x1aca36ac7390da9 0x1ce437646b38e72)) (q (w 0x1c0639c871c8ddb 0x1a22387c7390e59 0x1ce436046898e72 0x11be39c846e8d83) (w 0x1a0a388c73b0e49 0x1cec35f46838e76 0x1b1639d86c48d7f 0x1a5a37fc73b0dfd))))))) (q (q (q (q (q (q (w 0x1cdc35146978e6e 0x1abe39b86ae8d47 0x1b9235bc7370d6d 0x1cdc37846e58e6e) (w 0x1b9e39886e68de3 0x32384c7310e11 0x1cc4107400d8e62 0x1bde39886f6841f)) (q (w 0x1a7234cc7210d31 0x1c84374469d8e42 0x1bce39086f28dd3 0x1c62385c7210e15) (w 0x1c8434547138e42 0x1be639086f88d17 0x1a7a36ec6df0db9 0x1b7c35e469f8dbe))) (q (q (w 0x1a9e36f86a68d7b 0x1b3a34dc6df0d35 0x1f3c00b46cf8dbe 0xfbe1f780168dbf) (w 0x5a1bfc37f002d 0x1f3400b47198eee 0xe061c080168e3b 0x5a1c1c383002d)) (q (w 0xfd400b43e987d2 0x1c863c6801687eb 0x5a392c7c9002d 0x1f4400b472d8f66) (w 0x1cde3e980168e63 0x5a39cc7c5002d 0x1d7c00b473b8f96 0x1dde3e380168ebf)))) (q (q (q (w 0x5a3c6c7a1002d 0x541fc40178e8e 0x4600883f8802b 0x2162009c01307f1) (w 0x237c15f43f985a2 0x1e860c782a48e8f 0xa823d9c18f0a85 0x183c4b147c5831e)) (q (w 0x1f26036895e8f8f 0xacc479802b0369 0x72431085668f97 0x1f3e11b86448f9b) (w 0x221c0fe822b036d 0x21523e8c1cb0afe 0x3bc39047d38692 0x161c1eb485581be))) (q (q (w 0x1014355485988c6 0x14fc2a0858b0446 0x237e0d182b2910f 0x25ce28084510a55) (w 0x25d62de857d0aa5 0x15924bbc3850a79 0x25ee2de89798392 0xdea4bec05f03c5)) (q (w 0x2584162497f8676 0xbcc1b349618c46 0x260e01982ae9303 0x5124c2c6e1070d) (w 0x8bc42f49878cca 0x22ba117c6470c8a 0x198242fc1bb037a 0x8d40da48af8c4a))))) (q (q (q (q (w 0x181c15782b10066 0xc1a4c4c6470c8a 0x86a4c5c6890da2 0x30a141c28304ee) (w 0x61c33281e300aa 0xcac1b9498d83aa 0x2646045821a931f 0x3fa4c9c4e70ca9)) (q (w 0x24d2006c00d0d52 0x60c0ee49958526 0x142445c4997830a 0x47c14a48b98c4e) (w 0x21fa4cdc0e11333 0x21fe31182910596 0x7724cec1590d01 0x186c457499f9262))) (q (q (w 0x268e0be87549343 0x199a4d2c2cb11c1 0x61c15a49a78a22 0x19124d4c29101a2) (w 0x125c23b49ab8c52 0x137c4d7c0f7135b 0x180c24749b18c22 0x263411581b49367)) (q (w 0x147c27189b3056a 0x11dc23c84b9071e 0xe1a4d9c49703aa 0x26d629e853f0322) (w 0xb2c4708187133d 0x1b0438a84c0933f 0x188c148899e936f 0x26e6114898a933f)))) (q (q (q (w 0x203a4ddc4df0c91 0x136c41a480f8746 0x4c00a872c937b 0x4c39b49bf8022) (w 0x30a4e0c8070022 0x253a4e1c08700ea 0xd141bc494f80d2 0x271e1658372938b)) (q (w 0x1d4008844f0185 0x22c05c49c9810e 0xb2c16149cb8132 0x273e43f87b8939b) (w 0x271a4cec2cb1339 0x14fc3be49d1867a 0x125c24749d38306 0x162c31b880093ab))) (q (q (w 0x276619e837a93af 0x11da181c6d10605 0x185c4d749db81a2 0x2776287848c935f) (w 0x194a40ec6171039 0x195a4efc2410486 0x20da4f0c2410486 0x253c39849e38cda)) (q (w 0x1d4c4cd84671386 0x279e2d4833693cb 0x16c42f849e98b1e 0x34408749eb8ca6) (w 0x27be14882b493db 0x27960ac815d13c9 0x19c44f8c1671389 0x27d6311849293e7)))))) (q (q (q (q (q (w 0x9bc2cf87110d99 0x167a4fbc2230802 0x10044fcc6c10e46 0x27e24fdc58b0446) (w 0x26c44f249f98b16 0x279611189f89363 0x1b2a4e2c6711389 0x150a4fec26f0d12)) (q (w 0x9744d849ff804a 0x112436087029363 0x280e111859e9403 0x941c3868f0dd5) (w 0xa4416582b0940b 0x19fc35080d8940f 0x1c4450189b49413 0x282e22487050dc6))) (q (q (w 0x2752499c34d1265 0x283e2718a0d8c46 0x22ba508c6691159 0x186c4ea4a1386a2) (w 0x285e507851e942b 0x1b3c1f249b19362 0x8842c5859904de 0x139c276863513be)) (q (w 0xc5c4e346cf8c72 0x26439649c7867a 0x266c0aa84671386 0x271c3a287c306a2) (w 0x28660ae815f02b2 0x18d250dc19103bd 0x1b3c50c4a1d8b16 0x138c12e815f02ba)))) (q (q (q (w 0x107c50e8a008d9f 0x18d42cc84e70a46 0x3fc00080d8943f 0x1b0437b86a10d52) (w 0x17c087810d018e 0x107c50e829d143e 0x18d42cc84e70a46 0x287e110863c8d53)) (q (w 0x1c2c2244a218b36 0xbdc31c4a238d8e 0x289e2cc8634944b 0x289c20f8a1d1445) (w 0x1122511ca250a46 0x187c4ea4925924a 0x287425682ee9453 0x148c20f86a9144e))) (q (q (w 0x1dd2177c9b10d9e 0x278417189fd10fe 0x1f0a256c6390caa 0x56450c89c70a22) (w 0x57c0ae84ad02be 0x287451082ef0a3e 0x1572177c25d1362 0x8fc2ad4045808a)) (q (w 0x109c2ac44ad8486 0x1bac1c346cf8846 0x10e02180449363 0x1160c880250a81) (w 0x17ca4e3c3fd070d 0x6444ff49e18b7a 0x184418c88e093ff 0x1b341374a198596))))) (q (q (q (q (w 0xf7c1ed84489443 0x28ae1a7890087b7 0x150a516c33f06e9 0x11ba517c403080e) (w 0xb22237c4ab0192 0xc944f74a318c46 0x28d619586549467 0x28de15a86070c89)) (q (w 0x1caa51cc40713c9 0x280e2c58a030d92 0x26d251dc58d0ca1 0xcb450186c90dd6) (w 0x3444f782f306c2 0x61c0c181d9021e 0x14841ff826504be 0x264a51eca3b02be))) (q (q (w 0x14fc5018a39065a 0x28fe21086509473 0x26d251cc3ff1472 0x19524dac6fb0dca) (w 0x19dc3e14a41865a 0x19c44044a438cd2 0x28da522ca430f82 0x119c2f74a378c22)) (q (w 0x29261d48562948f 0xf4a525c5bd0af6 0x12e44d74a4d88ce 0x13b451f8520949f) (w 0x29462c5853e947f 0x294e2cd82210c6d 0x273252ac32d06c1 0x31c50449cd8522)))) (q (q (q (w 0x296601b837e94af 0x1c92177ca4f05dd 0x207423b83ab01ca 0x77a52dc4970922) (w 0x57c50b4a5d8046 0x540098724942f 0x88c50f4a5f8022 0x293c50b89ce943f)) (q (w 0x16f433342ef85de 0x185c07b89ee939f 0x285e12281dd030e 0x62c530c2290a7d) (w 0xb8c4cb898a94c7 0xd9c531836506ce 0x64402e81e294c7 0x299e24b883094cb))) (q (q (w 0x1894534c6690c89 0x2732536c61114d7 0x16f42b44a6f8c46 0x26a40f14a718c36) (w 0xcd44c849a9821e 0x26461b980c30676 0x11ea539c2790435 0x261c4f74a7581ee)) (q (w 0x26fe3df89be930f 0x267a53bc8d71351 0x285c35f499f8632 0xd9451282f305fe) (w 0x285e50e899706ce 0x59407b82f31365 0x285c3a286170c72 0x1124382844105de)))))))) (q (q (q (q (q (q (q (w 0x148c28f841f144e 0x29da4d9c05f149e 0xbbc4d98a178c2e 0xff449249b3949e) (w 0x9144dc4925938e 0x265c0ee8a510a86 0xcbc4c549b985c6 0xf6c22484f307ba)) (q (w 0x1b4436987010e12 0x265c4dc818b060e 0x17c49282e3083e 0xd9c1b282f31352) (w 0x147c20f8a65053a 0x26fa183c6170a46 0x136c26484971032 0x147c27183070f82))) (q (q (w 0x26cc52789af05de 0x1b4e2c5853c89e7 0x20da279c87f09e5 0x1c0630883230b52) (w 0x2632384c611133d 0x5544f7834710d6 0x143c04e845505e6 0x13743e089bf0c72)) (q (w 0x185c26f80f70996 0x57c3a281590f7e 0x26bc52782ef02ba 0x115405f44f389e6) (w 0x16c44734837813a 0x13ce43f84f291cf 0x186c43fc61714b5 0x17f40dc82c8924b)))) (q (q (q (w 0x263619589a903c2 0x4c4cfc0150701 0x137440e880f0916 0x186c3f984970996) (w 0x249425c851f09c6 0x203e27987b902be 0x6e40ee82250335 0xa444c682c900ba)) (q (w 0x203c3fb832f0c46 0xbcc1b2832b05c6 0xa743dc815f06ce 0x13cc3be87f105de) (w 0x203e20086348337 0x59c4b5828506f1 0x1672492c671068a 0x10044c6c6f90e52))) (q (q (w 0x18e431a84e70452 0x26bc25c85230a3e 0x22243fb87f1147e 0x26ce39a85b89353) (w 0x1c264d487090fe9 0x119c4e1894f0e49 0x1d344cd828d1353 0x1c240ac815d1373)) (q (w 0x66e17784f30336 0x15c43f7861f10fd 0x26a2177c19b0ae6 0x23ec24944f382ca) (w 0xea417784b90c3e 0x66c2b985710fde 0xde44f385f485df 0x5744dc87b88e13))))) (q (q (q (q (w 0x15cc177815902be 0x25dc23d419b8336 0x15ec2de85ef0b2e 0x119c12e80f70c2e) (w 0xbbe3da826b0e92 0x281443fc1910a81 0x43c02180c714ae 0x109445b48fb821a)) (q (w 0x15042ae855b070e 0x23ec02e81d903ae 0x1de414e82ef0fb2 0x15920ebc5730fb6) (w 0x14fa177c57b0b7a 0xbcc31989ef030e 0x12ec07b81d706ce 0x185c2b987b5097a))) (q (q (w 0xd84195890083af 0x19a445882f30b8a 0x1f740eb87df14da 0x171445841d78f6a) (w 0x22de5368669115a 0x9ac12f82651445 0x22ac4f748fb8a3e 0x17c51180f7048a)) (q (w 0xd9450b82f305fe 0x1f7c47dc8fb06ce 0x75c28f84e3116e 0x1ed43bc87dd0c3a) (w 0x29520ebc6170ae6 0x99436348b785ee 0xcbc355497784be 0x25dc1b3836505fe)))) (q (q (q (w 0x12ec51f86f9116e 0x28f451c49a9897a 0x99412f85730a42 0x15cc4f289b49373) (w 0x271e07b8a32936b 0x279e30b8a2f030e 0x26e425484ed1369 0xcbc53149b59352)) (q (w 0x1f7c4f389b506ca 0x1f6c3bc829d1352 0x26a630b85730f6a 0x147a4dac32f06c9) (w 0x1aa60cd87d70d52 0x26e62e081cf0ac9 0x27ec50583fd0a79 0x139c354830704d6))) (q (q (w 0x26a428f8523083e 0x15cc3da81d70fc2 0x23ea0ebc19b0fae 0x15cc3da851f0ef2) (w 0xd2445743078c2e 0x1c0430e86690fba 0x138c18387df0cd2 0x1f5c0eb84b90a3e)) (q (w 0x137c3ef43078336 0xc1c3f086a911f7 0x75e0cd81d70972 0x5400880130e71) (w 0x3dc50343078fba 0x75c354c617062e 0xa3418b899c83af 0x57c3da815d0e92)))))) (q (q (q (q (q (w 0xcca0cdc19b03ae 0x181433341d78db2 0x21c63118870933b 0x19a438083490cc1) (w 0x290435549a98c4a 0x27ee314864893cf 0x282e338833912d5 0xa1413c833912b9)) (q (w 0x5c41bc495d8ce2 0x5c43844a17851a 0x1c2633b828d08ce 0x25742bd85bd081d) (w 0x86a511c6710b7a 0x18a42b3856304ae 0x191c32285a90c0a 0x28e61d483d69467))) (q (q (w 0x59405d4a3d8af6 0x190a52ac09d08aa 0x17042b44a5b8c52 0x29b60098a5894c7) (w 0x29de32e86050ac5 0x29e627684e70df5 0x29ee2df83a50ad1 0x270640380151381)) (q (w 0x148a53ec4b90a3d 0xa145394a7f888a 0x165432e880694e7 0xeac4cf4a818b22) (w 0x9ec05f499f8746 0x2a1607283809507 0x122a543c2ff06cd 0xf5a544c3a30a1e)))) (q (q (q (w 0x14e2545c06908ce 0x39423c45398b26 0x260e4c182b0951b 0xeac1dc8a8d0701) (w 0x16c42ad481d903a 0x169c26d8812951b 0x9ec04d80be951f 0x17141a9865e9523)) (q (w 0x3dc47582b09527 0x2a5e2568364952b 0xe82367c6cf0a41 0x1540fd4a99808e) (w 0x108420e85589537 0x1cb2367c6cf153b 0x3040618099010e 0x19c039872c953f))) (q (q (w 0x15f42de85ee80e7 0x2a8e13483669543 0x29c2552c1c30581 0x29c62c383a90392) (w 0x158a553c227032d 0x292a554c5bd0af6 0x15f44bd4a4b8c36 0x2aae17e863692f7)) (q (w 0xac2556c38d0369 0x112c2994aaf81d2 0x10d41da4ab18a06 0x2ad603687209567) (w 0x190255bc61d1201 0x134423a4ab98cea 0x2af62d086409577 0xc344b28a7312fd))))) (q (q (q (q (w 0x18844a5437786ee 0x18642de895c9297 0x18ee2cc863a92bb 0x17d24a1c0491285) (w 0x17544f14abf8b46 0x24042e2896506ea 0x278e0e682be8bab 0x14412b856103a5)) (q (w 0x2b0633689008ac3 0x2ab21bbc67706ed 0x251c2a74aad871e 0x2b0e47981b4928f) (w 0xac2562c08b0185 0x6ac2a54ac78c2e 0x14dc2a54ac98b4a 0x2b3655684749597))) (q (q (w 0x207a567c1b9057d 0x10aa40fc31f09be 0xe3423944298852 0x2b32568c49f0857) (w 0x125423b4acd893e 0x2b5656682b295a7 0x191a56bc24d03a5 0x287c1b34ad989a2)) (q (w 0x118c2994a1f85fe 0x2b7629b860a95b7 0x2b7e239803508ed 0x11d2570c5c50cc5) (w 0x1912571c0f5071e 0x11a42984ae5863e 0x18644e74ae78cea 0x2ba61d28562939f)))) (q (q (q (w 0x1972575c6190b92 0x452576c6190b7a 0x12644304aef8946 0x292630f8a4890c3) (w 0x2bc62e185010cc5 0x552442c66f1109 0x128c08b44338866 0x184c1c6847895e7)) (q (w 0x2bde18f864695eb 0x11ea418c61f1061 0x14143314af98a8e 0x170c289866295f7) (w 0x26ee30789ba95fb 0x45257fc38d0a99 0x9e0738145004e 0x225a580c15f0a3d))) (q (q (w 0x104423c4b0382d6 0xa0c1bc4b0588ee 0x2c1e13583648507 0x1232584c1730a65) (w 0x5a42974b0b8762 0x2c3e1c68548961b 0xa8a588c28b0be5 0x128c4a24b1381a2)) (q (w 0x26f630789bc962b 0x3ac48d4b17892e 0x143c41c491b8c1e 0x2af63068abc9633) (w 0x17d258dc5971375 0x17c0874b1d8512 0x2c864f68476963f 0x14b252dc5a114b5))))))) (q (q (q (q (q (q (w 0x183449f4b238a06 0x207e307881e927f 0x2c9621784310cc5 0x2c9e30f83a90ad1) (w 0x2c22594c1690a59 0xbf41504b098a0a 0x2cb604087ca9657 0x2cbe230808d0185)) (q (w 0x17ca598c3251095 0x10c42f64b33889a 0x226429144318bea 0x137c2394899821e) (w 0x16041c683ce966b 0x158a59bc3a3089a 0x126423b4b39875a 0x11641ec4b3b81e2))) (q (q (w 0x2cfe14c82c4967b 0x7f25a0c46307b1 0x37c57a4b438392 0x2d1e036811a968b) (w 0xb220bdc17b022d 0x19d44254b4986a2 0x168433486409697 0x16ea5a6c60d0c4a)) (q (w 0x18744834b4f848e 0x2d4e19f82be96a3 0x2d56268860f08e5 0xaca5abc1c90589) (w 0x123a5acc0f10c2e 0x18541594b5b8c46 0xf1c0894b5d8522 0x20408d4b5f822e)))) (q (q (q (w 0x2cb6596811896c3 0x7025b1c4a502f5 0x8cc0d84b658d6e 0x25d64ba82c896cf) (w 0xac25a4c61d1691 0x6945ae4b69859a 0xbf41b04b5d859a 0x2db603a83d096d7)) (q (w 0x23ac4cac34b1329 0xa1c13d821b119a 0x2106138884096df 0x2dc60e2827503fd) (w 0xed25b9c6210581 0xf3c1ec84370096 0x2dde30c856296eb 0x22ea533c61f14cd))) (q (q (w 0x18642b448bb8c42 0xdc0d845698b7a 0x157412381be96f3 0x14dc3e64b7b8ab2) (w 0x256e227895a96fb 0x27ee10d831313f5 0x4400980150ebd 0x115c0094b7f8ed6)) (q (w 0xd2455b44578896 0x8dc172821a956f 0x10aa5c0c6450c82 0xc0431c442b8c26) (w 0x204251811c9707 0x2e1603e8112823b 0x20d22bcc57916f9 0x60c5954835899e))))) (q (q (q (q (w 0x2d743be4b7d8ee6 0x2e1e2b8856d0ee2 0x2a925c4c0f30e31 0x11ac1d04aa58676) (w 0x156c2ae85b30d82 0x1b842bd86ed0efe 0x274c2a08599070e 0x140c285810efa)) (q (w 0x15ac3c081830012 0x185c07c88de9717 0x1b8438785ba971b 0x15742ad8387073a) (w 0x274c3bf85410b32 0x6142c0857b0efa 0x15ac1038183000a 0x125c40e86ac8e1f))) (q (q (w 0x2e2c38787790c2e 0x20762c387708e1f 0x21ea5c7c3170ee9 0x1c4434a487b859a) (w 0x150420280610b3e 0x9ac2c0877d13a6 0x140c2899703be 0x1c3c10181830012)) (q (w 0x2e462b585870ee2 0xa445c8864b0ee9 0x1d5c38787850c22 0x2adc546877e9723) (w 0x614334857b0e02 0x1c3c3c2856b0f06 0x1c2c36784488e03 0x167c2bd87290efe)))) (q (q (q (w 0x17c101815f0a42 0x15ac0c1818503be 0xddc4fb89189727 0x1dd43c282070f06) (w 0x10145c987750596 0x150429f84eb00be 0x1df40cd899703be 0x2e4438087870b02)) (q (w 0x60c0c285870ee2 0x17c2380c70f0ad6 0x15ec2cb877f151a 0x6142c0877d0a7e) (w 0x118c33a856b0306 0x1e142b5899704ba 0x2074380877b0e1e 0x1c3e19e87748e03))) (q (q (w 0x71c40ec0e11711 0x24661668291058a 0xabc4fbc78311d5 0xb3414889190bee) (w 0xafc12781f89713 0xb343808b890386 0x2e461a682be9713 0x33438c4b938386)) (q (w 0xd1c15f82f1038e 0xaac0ce8b930436 0x24642ff8b890066 0xbc616682910f06) (w 0x185c1588b9313ed 0xbc617882cd0522 0x241614885f71209 0x9ac2d889330e7d)))))) (q (q (q (q (q (w 0x1dd44cb855b04ba 0xbc43b88185120a 0x2416310877f170e 0x17bc1e985470cc9) (w 0xe6c39f8467017a 0x77c2ae826b00aa 0x1dc40c18185132e 0x2e1c1788701171e)) (q (w 0xac412b8255049a 0x1dfc14885f70566 0x2f64a989050c42 0x24a212bc4630bdd) (w 0x73440e4905839e 0x14fa05ec0bd1722 0x24142f7877d0b2e 0x9ac39f85c108ce))) (q (q (w 0x18840c1899704ba 0x1df42e08904903b 0x1dfc310881d0ae6 0x14fc1c6877c903b) (w 0x119c2f783d30b2e 0x1541cd85b10e7e 0x15742ad825d04d6 0x60c0c2899703be)) (q (w 0x1dc43808b871233 0xb2c3ba80f705e2 0xb2c3ba881d017a 0xbc43b88701017a) (w 0xe2c4618014817b 0x16842a5854914b2 0x19442718492903b 0x292c2b187870b62)))) (q (q (q (w 0x1df429b86210752 0x230e2b8877f0ae6 0x23562a484b911a9 0x13ac3bd838d15a2) (w 0x16c42de87870ca2 0x18bc00a49298a6e 0x6ac2d187190436 0xe344508549035e)) (q (w 0x74430a80bd0f06 0x14dc2b183a50aca 0x188438085730efa 0xbc43b885710efe) (w 0x14dc31089290c16 0x230c3bc85710efe 0x1dc42b9877d0c2a 0x230e148870105e2))) (q (q (w 0x1854461882b0f09 0x15cc3be85370e02 0xbc43b885710efe 0x1cfc135870e9187) (w 0xb1c074811302ee 0x6140ef8055132e 0xbc43b888c30306 0xa44325470f859e)) (q (w 0x1df2325c70f0bee 0x129429f867d0b42 0x17cc2f783d70b2e 0x1dd4135873f08ce) (w 0x156c1cd85b10c96 0x1874310877f0aba 0x265c12e87010e1e 0x60c0c281df00aa))))) (q (q (q (q (w 0x192e17887711186 0x6142ad85b1148d 0xe342a0877c8e1f 0x60c24f83d9070a) (w 0x291e275865093ef 0x16f43c385b10ef6 0x17c39f84670bde 0x9740c1818503be)) (q (w 0x1dd448c877f132e 0x1dc432588c30eae 0x119c4fb870105e2 0x17c39f80550e02) (w 0x6140ef864b0eae 0xbc43b888c30306 0x2e2623289f6970f 0x97432a832b11f9))) (q (q (w 0x1d5c02f873f132e 0x60c0c281df0c96 0xb2c17887711186 0x1e1c05e87830612) (w 0x29f432448fd9112 0x1dec27588fc971f 0x23f644487871712 0x1cfc02a8701170e)) (q (w 0x77c325875700be 0x1dc44618183030a 0x1c0447e4b8785e2 0x1d5c02f873f00aa) (w 0x60c0c281df0c96 0x23f617887711186 0x16e4224870b0e65 0x147c1ff8651147e)))) (q (q (q (w 0x2e26275815f0a42 0x27dc30588cd0cf9 0x14dc3c289290be6 0x274c30a85a50b42) (w 0x24643bf84670c42 0x2e1c2cb88fd0eea 0x97405e87010522 0x17c39f8055132e)) (q (w 0x6140ef864b0eae 0xbc43b888c30306 0x246629b8a4a91fb 0xcd610d83351399) (w 0x16843c28a4f0c69 0x1de4461859713a6 0x207433e492991fa 0x16fc4a4849b03a2))) (q (q (w 0xea429b8a3d1496 0x156c3bf481d8c46 0x17d42f785b1103a 0x9743c1818508ce) (w 0x26940d58334903b 0x1e0c30a881d0612 0x230c05e87010522 0x126c1ec40bd8c46)) (q (w 0x15043bd838508ca 0x24a405e877d0336 0x17c39f88fd0ef2 0x77c02a864b0eae) (w 0x1c040c18185132e 0x2f646182f10ee2 0x4400980150e31 0xcd624b8af485e3))))))))) (q (q (q (q (q (q (q (q (w 0x192e2de86191201 0x18da37ec6f70df9 0x186433047018b3a 0x20762b8855a8e33) (w 0xe1a0e2c1c514c5 0x142a0853f0b32 0xb7408e48c38306 0x1b9c46185730ee2)) (q (w 0x5e415280d70d4a 0x2c00282fd0eea 0x40405e87730306 0x2bd43be82a101d6) (w 0x2f43b981830946 0xcfc446400581d6 0x47605e8b7c8017 0x1dc41ba825d132d))) (q (q (w 0x1e1c19f85870ce2 0x4743ba856b1716 0x2f43b982a105e6 0x119c4c846a58306) (w 0x15402f873f02fa 0x6144cb81df04ba 0x1572373c1830f06 0x14dc28e877f08fe)) (q (w 0x165c2ce85490802 0x127c25c877b0c6a 0x184c1c68af508f6 0x1b8c38888c30efa) (w 0xa940688203030a 0x1b8e05e87730306 0x1cfc446c15d0a3d 0x1dfc2ae870f08fe)))) (q (q (q (w 0x18d42cb85490a6e 0x11ec24f84b90ef6 0x614309838d15ea 0x137426582f08e1f) (w 0x40c24242f18f06 0x147428f841d11fb 0x11d424f877b09d2 0x1b84360841b05e2)) (q (w 0x16644618633070a 0x1c3c3be89d30a82 0x1e0437387710512 0x34408e877508d6) (w 0x60c15282a105e6 0x1d5c35280bd0ee6 0xf0444946e7800a 0x1dfc3b881c90f9a))) (q (q (w 0x184c3be856d0ae6 0x1c3e23d84750bf6 0xf1c3e685fb08ed 0x1dc40e488930776) (w 0x1df42b685730efe 0x29ea1ddc70f071a 0x15cc3bf87710392 0x291c3c3470f8ada)) (q (w 0x17d42f786710b62 0x1dfc2b887710512 0x184c1c685490a6e 0x18d42cb870f0efa) (w 0x134c178877b089a 0x1dd437383bb0972 0x60c15280d1023a 0xbc635280bd0ee6))))) (q (q (q (q (w 0x1c3e309838d08f5 0x1df41dd838d11a9 0x1dfc35286e70ada 0xbc42fb86010c42) (w 0x1dcc0c182a501a2 0xbc608e8775017a 0xe34387853711a9 0x15cc3bf877d0c26)) (q (w 0x28821ddc56b0ae2 0x265c10382030dc6 0x3441dd81df00be 0x61405e8773054a) (w 0xbc416887710306 0x143ab811d0eea 0x2e2c4e287868d4b 0x17c39f817d0d4a))) (q (q (w 0xeec4cb81df04ba 0xa843b880d105e6 0x61417882d1054a 0x1dd405e87730306) (w 0x160028757023a 0x212208ec5c31665 0x60c15242f1894a 0x19121ddc0bd0ee6)) (q (w 0xa82352c2f309be 0x183c35246e385e6 0x1b9e2e289648d4b 0x452139c2731241) (w 0x12844b1473f8102 0x128c48d47718c1e 0x1d5c00287851093 0x24061ac86548eaf)))) (q (q (q (w 0x2c0248dc3ff0981 0x127c4b1492989d6 0x143c289498c1e 0x26463bd83bb01a2) (w 0xc24cbc7571252 0x8e419e847b0506 0x51409f86470242 0x1e0c1dd80d1063e)) (q (w 0x1e1426886790c1e 0x14d2141c175000a 0x19523c1c463093e 0xc1436886d50662) (w 0x1dec27582a1060b 0x60c4cb87750506 0x1410682070406 0xc12141c0bd0ee6))) (q (q (w 0x1410682070406 0x28fc360420389d6 0x148448d83ff0e2a 0x11ac150820302be) (w 0x143c0818309d6 0xa0c3ab80bd0ee6 0x81e31089048407 0x24d2101c2031321)) (q (w 0x137c534420d852e 0x1e1c31282a105e6 0x1e1430781830406 0x1605e8773000a) (w 0x157205ec15f06cd 0x127441841838ada 0xa0e30789ac8407 0xc16307849512c5)))))) (q (q (q (q (q (w 0x1b4600284970ef1 0x10941d086ed0dc1 0x15b42ad855d1186 0x260028009030a) (w 0x1df40048a670efd 0x143bc86d115ea 0x21943c283bb01a2 0x1636883bb01a2)) (q (w 0x10aa004c6690c95 0x128c5a24185892e 0x192e30b8b3a8777 0x25ca368c4a50f91) (w 0x185c53a46d58cde 0x1d5e2b6855a8ddb 0x25ea3b9c56d0085 0x184c56847758c32))) (q (q (w 0x1dee3068a5a8ef3 0x2cda3bec57d16e1 0x15f40e2477f892e 0x1e062b6853e838b) (w 0x26a23c2c00f0fa1 0x186451147878c3a 0x1f4630b8a948f93 0x2c1a461c6111311)) (q (w 0x59454f490582b6 0x175633685d492c7 0x1e124b9c8f315a9 0xfb43e4478580de) (w 0x25ee1ff8a268f93 0x1fba4b9c61712e5 0x28623f7c5710ae6 0x63c2a04989833a)))) (q (q (q (w 0x191c57c8a369323 0x265e07b832509be 0x171c4d2c01514d9 0x7d40f783c50be6) (w 0x86c01b8413036a 0x8d423b847b0562 0x165430386290c4e 0xc9442e8a370c8e)) (q (w 0xde30784df01ee 0xa920fac56d1321 0x1640ef43c5832a 0x19ac456485d837a) (w 0x16a414385f49353 0x274e30e8a12935b 0x1c66312866d0e31 0x182a4fbc7f314bd))) (q (q (w 0x127c2954a138c3a 0x2aba511c4631443 0x31c5024a2785b6 0x28de002810f021a) (w 0x127c269817f0a69 0x7f251ec67b08c6 0x1e72525c06b038e 0x3e45424a4f8ae6)) (q (w 0x297e1db847694b7 0x2d6252dca5b08f6 0x298e07886171586 0x4c0088015002d) (w 0x13643244a698ea2 0xcf416882be94db 0x2a161488b6894eb 0x2db254ac15b1545))))) (q (q (q (q (w 0x13bc3284a9f871e 0x13bc27886aa9547 0x19ac4e94ac3800a 0x2b562fd847a95a3) (w 0xffe29083ff0a3d 0x249a46dc00511b5 0x1442f4927800a 0x221e002888690bf)) (q (w 0x1a0a33fc0050cfd 0x143474683800a 0x1a1600286848d1f 0x1b1a345c0050d15) (w 0x1436446c7800a 0x1b0e00286c28d93 0x1afa344c0050d11 0x1410746bf800a))) (q (q (w 0x36002800c841f 0x1aaa4f3c00513cd 0x144bb46ab800a 0x27f600289fc92ef) (w 0x28224c5c0051315 0x1452b4a09800a 0x28160028a0494af 0x1c82002c0051405)) (q (w 0x71c0ff4a0381c6 0x1bdc38b4af980d6 0x1a2c36346f79236 0x280413486aa8e2f) (w 0x1f5c0c7878e84d3 0x14fc202859e9603 0x17ba2cfc18f1322 0x1a4a599c2350456)))) (q (q (q (w 0x2cde03186938cfe 0x2cee36186b7037d 0x5400880130eed 0x11642f54b458fd2) (w 0x1a3c1f24b698b4e 0x13842668b7e96db 0x50c0a3814496e3 0x51e3738ac08287)) (q (w 0x512373c6071115 0x254a11cc239046e 0x1c5425f488b859e 0x6b42a64b7d8d82) (w 0x75e10781d6970f 0x2382107c1930541 0x127444b4b8b859a 0x13a427286fa912f))) (q (q (w 0x2e5e12185b8972b 0xafc3e981c3117d 0x22fe1a486668fa7 0x11d25abc62116ad) (w 0xe3c0778b998946 0x2e361668b8c9737 0x3e630b80f908f5 0x2e762b982890f31)) (q (w 0x163c3098577161d 0x13ac32a4b0f8b26 0x2e861468750973f 0x45a5d1c0e30dbd) (w 0x2c3c3f94ba581d6 0x15343f94b9d973a 0xedc0ee8187031e 0x16442b285630372))))))) (q (q (q (q (q (q (w 0x2ce25d3c5930b1e 0x1daa59cc5930b22 0x180c4c14ba981d2 0x63c4fb4bab8bee) (w 0xfb42fe82a50a96 0x164c2c783f707e6 0x2e8602f8ba0975b 0x163c1c686130a91)) (q (w 0x2ec62c08baf8b26 0xb025d9c5810a91 0x2ec43f94bb58372 0x2bee2c88afa9763) (w 0x1e625dbc0d31409 0x163c56c4ba19742 0x2eee18b82ae9773 0x2eaa5decbab0369))) (q (q (w 0x6d45dd4bbf862e 0xa444e685f7177e 0x2ec429d833d042a 0x97456781dc9777) (w 0x2ec40c7856f067a 0x2b3e5dd87ad0f32 0x78c1698ba116fd 0xfcc1f6825d031e)) (q (w 0x2b3c3cc856f07ee 0xb2c3d64ba19762 0x182a567cacf1742 0xa442c985950c46) (w 0xa245674ba18c2e 0x2ec630c865e959f 0x1eb45ce88bd13ed 0x7243cc89cd161e)))) (q (q (q (w 0x97431085650372 0xcf41fb83f307da 0x2b3c3fd85910b26 0x2b3c2bd87fa973b) (w 0x66c3d64acf973a 0x2eee31082c8973b 0x25e25dfc9bb1005 0x18844bcc5910b26)) (q (w 0x152c5bc85489783 0x164c2c7821516f3 0x2f1607381129787 0x2b0242dc85b0dbd) (w 0x3b436f4ac18c32 0x2c4c5814bc781ba 0xa3c3d682df05fa 0x2b3c3df8217042a))) (q (q (w 0x165430b860a9793 0xae45e48bcb8b26 0x11a42f586751006 0x854567828f0b1e) (w 0x16442c98565042e 0x2f361488bca9793 0xb0c15185fd13b5 0xd7c31c832b0972)) (q (w 0x2f245e687ad05fa 0x1efc33a880304ba 0x16442c784690bd6 0x85c10a8acf051e) (w 0x18842b149db8c42 0x276a5e4c5910b26 0x2e243b549db893e 0x13ac32a832f0946))))) (q (q (q (q (w 0x138c4834b898fba 0x1eb2483c5910b2a 0x15cc5d38bcd979a 0x1e6412e8b0f0fe6) (w 0x187c5c48806974f 0x2942aa8ba70c32 0x1efc10b8215051e 0x2e264ed87e9159e)) (q (w 0xe025d3c16502a9 0x2f2201ac035019a 0xaec0a84bcf8752 0xf64581811b006a) (w 0x2e3a15dc07d02d6 0x163c2ca82c30bfa 0x57c12e898102be 0xb7a4c0cacf0f7e))) (q (q (w 0xcac4c082b91796 0xaec3b5815f06ca 0x119c27587bf04ba 0x85c5678215051e) (w 0x145423385eb0cfa 0x159459c8bcf0fba 0xfcc2c888070c42 0x1fa42c9858f07ee)) (q (w 0x85c10a828f13b6 0xae65e48b89159e 0x15cc0ee818f1799 0x15940dc8b0f0fe6) (w 0xaee2c885930c32 0x45407380db0701 0xaec15c417782ee 0x298a15cc79904ba)))) (q (q (q (w 0xae215dc291059e 0x29b440142b98af6 0x2b7a4c0c7ad05fa 0x2f024edc4d10c1e) (w 0x83a15cc2b90af6 0x298e59d820f85f6 0x584587c28b0ea1 0x2b3c3df87e91673)) (q (w 0x200c17e87ac9713 0x56c3b58a6d144e 0x180c2fb858f0b2a 0x1efc12e836505e6) (w 0x2e7c3f44a27959e 0xd7c31187dd144e 0x2b3c3df825d161e 0x2e3e16a82be944f))) (q (q (w 0x1dac5cfc15b161d 0xcac56787bf171e 0x2b3c3df825d06ce 0x1fa425c89289783) (w 0xbf44018a6d0c92 0x29b6179858f0b2a 0x29b43d682cd057d 0xcac5c7876b1782)) (q (w 0x1efc31187dd144e 0x1efa513c5f7159e 0x11ea5cfcacf173e 0x2e7c1b3493b9276) (w 0xbcc17e8bbe973f 0x201a5dfc58f0b2a 0x462513ca270c3a 0x19d43234bc1893a)))))) (q (q (q (q (q (w 0xcac1644bc989b2 0x2b3c5df87be979b 0x57c5c7876a979f 0x24e25e9c32b17a3) (w 0x2f4c3f4893989fe 0x9745e7835f06ce 0x2f4e56787bf144e 0xcac53685fd0591)) (q (w 0x9745c7876b173e 0x29b61958acf0f7e 0x29b440385050ccd 0x29b62c885950656) (w 0xbcc17e8bc91005 0x9742c78a6d06be 0xd92536cacf0f7e 0x2b3c3df825d1672))) (q (q (w 0xd9a59cca6d0fd2 0x2ce41958bcf17a2 0x2f4c3ee8a6d0fd2 0x289c56787bf04ba) (w 0xb3414882c494db 0x65e01181969673 0x29b43d68a271671 0x29861128a60944f)) (q (w 0x29b62b68baf0fe5 0xb60a0802d027d 0x1fa449cc6231271 0xed41c783d29673) (w 0xae41f9800f00ea 0x26444cd87ac973f 0x15c41c28baf0fe6 0x53a5e4c2b90ff6)))) (q (q (q (w 0xf3c0588527023e 0xed436f8bc907a6 0x2e7c15c817307e6 0x2e7e095814c8a4f) (w 0x185c07b832b13de 0x264427187ad0caa 0x2ab426987f30a5a 0x127c5a08385175e)) (q (w 0x149c03480990176 0x11a42f58b3902e6 0xa3c2c785910fd2 0x1e642b88217042a) (w 0x2b3c15c87fb144e 0x60c236885e8a4f 0x26402949918b12 0x1b0a5a0c0691673))) (q (q (w 0x217c342855b0b6a 0xe7c36f80c51793 0x6444c8839b1682 0xe3c3f985410316) (w 0x8541478589175e 0x15c42758a41042e 0x289c15c87fb0f32 0xe1456787bf0a4e)) (q (w 0x183c48f88b29323 0x1d43b586df1252 0x2d0403e80b1016e 0x119c2f5867d07a6) (w 0x163c10b8215051e 0xfcc32685150b22 0x149c513851707ee 0x1f744c88acf0f7e))))) (q (q (q (q (w 0x22ce1958ba6816f 0x2dc1da80990caa 0xfcc3ee851509d6 0x85c10a828f07ee) (w 0x2b3c15c8a270c9a 0x2eb205bc5270a2e 0x2f0c0d9889701a2 0x17f414887ad05be)) (q (w 0x1e6410a8a31057e 0x1ab41d586de8367 0x225c24e80db01ce 0xcac1b2815f0ed6) (w 0x1efc12e81650366 0x854513828f0a4e 0x2de05b8217159e 0x1eb45e1818f0fe5))) (q (q (w 0xafc16482cf0bfa 0x19bc2f541b38f32 0x149e2c7859108d2 0x2802030c69300c1) (w 0x147c1ff84bb153a 0x1fec2c4815f0a42 0x1a4e56787bf0572 0xafc1678b2b0f59)) (q (w 0x138c349876b0366 0x200c30e83510cce 0x15c423385eb0cd2 0x1efc2c785910b2a) (w 0x2943cc82b90ff6 0x2dc40385270fd2 0x8545678a27051e 0x57c1b240b7842e)))) (q (q (q (w 0x18741a8865e8367 0x179c293c5910b2a 0x2d1c36f4991816e 0x2bea06ec0dd01da) (w 0x180c1574a2786a2 0x57c3b542af8bee 0xd9424d849d0fd2 0x2bee56787bf04ba)) (q (w 0x21c424883c302ed 0xdf43f4815f0ed6 0x179c147862315f6 0x2dc10b82150bd2) (w 0x1efc12e836502b2 0xbf44a04177959e 0xdf62c7859505e6 0xf0e15180d1112d))) (q (q (w 0xa443d682df06fa 0x255c0b282c90bfa 0xa3c2f381770656 0x1efc05b8217042a) (w 0x2e220bbc623159e 0x16542fe82911302 0xbcc56787bf0b1e 0x255c1b2835f058a)) (q (w 0x2dc12e817703ee 0x5de3118acf0f7e 0x9741af82f3155d 0x6d244bcacf0f7e) (w 0x2c3c47089830b02 0xd941af815b05e6 0xcac2fb88970ed6 0x97410a82bf058a)))))))) (q (q (q (q (q (q (q (w 0x6d656787bf016e 0x225e0b984d30f05 0x2b3c10a85e7051e 0x1b7a4a0c0b7042e) (w 0x26405782f31182 0x5541b384b9023e 0x14540af892902a2 0xaf44a081650fd2)) (q (w 0xb3c147876b1796 0x85c10a81b503ee 0x2dc12e83f707e6 0x26444038acf0f7e) (w 0xafa057c1770fba 0x56c3a8828b05be 0xdf41af83670656 0x1efc3d6825d0bee))) (q (q (w 0x2dc2f3876b159e 0xaf60fb82de836b 0x200c0af8bb90fd1 0xd941af82f305fa) (w 0x6d415e82c10656 0x2bc3d6825d0ed6 0x2dc2f38acf0f7e 0xcac5df835e836b)) (q (w 0x1efc05787ad04ba 0x2bba15ec2c9159e 0x14540aa80b101d6 0x26440bb83f707e6) (w 0x18e4401417782b2 0x128429a84b909a2 0x5641af832b02ee 0x2b3c3df825d06ce)))) (q (q (q (w 0xcac15f81f7051e 0xaf42fb837d06be 0x8542f385e9036a 0x2bc3d6825d042e) (w 0x2be56787bf016e 0xa840c785810fe5 0xa443d6837d02ef 0x1efc05b87990bce)) (q (w 0x161c05785fd159e 0x7ac0e940af816e 0x14435640b78092 0x7942a541b583a6) (w 0x2bc2c9858f03da 0x125c0da41eb8c26 0xd9c319898a83ef 0x13ac0af89291482))) (q (q (w 0x2b3c3df825d0b12 0xaf444b87e8857b 0x1eb42da82bb0ed6 0x7d42ad818b0a7a) (w 0xe141c685e70fe6 0x119c05b83d107ae 0x1440078215051e 0x85c0fb87dd03a6)) (q (w 0x97405781b903ba 0x1fec3cc8571159e 0x22cc1b242bb8572 0x1fa428a876b02be) (w 0x193415d849f0946 0xa3c12e83f707e6 0x13456787bf042a 0x85c05781f703a6))))) (q (q (q (q (w 0x1a4c40142bb8572 0x241c1a8865f0cd2 0xaf630e85910b2a 0x2a2a1bec66f144d) (w 0x197c3b585e70946 0xdf43f48351057a 0x165415d88070c3a 0x1fec3cc85710b22)) (q (w 0x854567828f014a 0xae405781d300a2 0xe6c42c428f842e 0x2dc0dc849f0306) (w 0xae43fd80af042e 0xaee14781eb0fe6 0xaf62dd86c90e69 0xd941718a610496))) (q (q (w 0x16243a8816106ce 0x60c2ad842504ba 0x2b3c3df82bb0fd2 0x7ac3f981ed14da) (w 0x6e415c87fb051e 0x185c5c542bb815e 0xd9c1798bbf0f5a 0x974251876b02be)) (q (w 0xa3c56787bf03ca 0xa2c15d43f7815e 0xbdc1b142bb851e 0x101c327892713f2) (w 0x148c29082270952 0xe1422085410a7a 0xfdc0b083d507ae 0x16cc10b80b704ba)))) (q (q (q (w 0xa2c3a881830736 0x29b456787bf0ab6 0x1fcc05781b903da 0xae43fd82bb03d6) (w 0x127c42c42bb851e 0x60c1cd82bb0fd2 0x6e414781eb0fe6 0x1fec10b80af016e)) (q (w 0x7942a640af8572 0xdf440340b783da 0x7ae0af8ba883cb 0xa9a0f6c4bb124d) (w 0x13ac28e428f830e 0x165430e88f68573 0x161c2f642bb8b22 0xaee33882ba86fb))) (q (q (w 0x138c275848d0fb9 0x119c3a8815d0a42 0x11042f683bf0792 0x2bc2c785910be2) (w 0xaec40387e9077f 0xcc0d843c98f7e 0x17c423183c887ef 0x1dac057858f0b22)) (q (w 0x1bec25d851c8793 0x1f722f3c58914f2 0x138c27585e9941a 0x119c3a8815d0a42) (w 0x164405785ef0882 0x1fa415d88070b1e 0x14f2349c7bf0cf6 0x1b7a42cc541154e)))))) (q (q (q (q (q (w 0x194244bc0c50132 0xe1a459c4ed0b66 0x63c37282a501aa 0x112425d888c9183) (w 0x1c1c2f38a790df6 0x7d43c085991182 0x201c4598589031e 0xaba2f3c7bf0576)) (q (w 0xcac16589cd177a 0xc5c0cd84eb0caa 0x1e643fd85e70f5a 0x16042c3857b0fe6) (w 0x19dc3f488030d26 0xaec40383c90cf6 0xabe3b582150f7e 0xaee0dc8a1b1411))) (q (q (w 0x78a1e4c6890e45 0x2daa0c5c18b04ca 0x26bc33387ad0656 0x179e2c885950c36) (w 0x1a4e3b9848316f5 0x150429e80d3154d 0x6c02b83870d1e 0x1f74349810d0212)) (q (w 0x1ac435d86e50bce 0x1b3c37c83e50df6 0x138c5368baf0fe6 0x148425c84bb097a) (w 0x1a4e0af85890a46 0x1a4c3fd861912f1 0x119c3f4867d0ea2 0x161c2f7844108c6)))) (q (q (q (w 0x2bc2c7859103aa 0xcca349c63106aa 0x7841b282f70376 0x15c4135805f06ce) (w 0x281443f868e911b 0x43408780c70ee6 0x225c347487f8ae2 0x15402e80590182)) (q (w 0x21fc3f94897815e 0x17bc4e188970b02 0x22343a8846702ca 0x13a437c83e50db6) (w 0x12f427185e70fba 0x148c29084b90976 0x2bc2c785890b22 0x7d22f3c64d02be))) (q (q (w 0x57c0868773146e 0xa4415d8b4890ff 0x1dcc063887f0f5a 0x15c40af810d021e) (w 0xbf45ce42bb8fe6 0x12ec28f863909ca 0x1b3c15d805f1402 0x17bc2c087f312f6)) (q (w 0x16442b885e70882 0x57c057858f0b12 0x110448385208577 0x1fec30c857b0bde) (w 0x145c0af867d0576 0xd54057858f0b22 0xaee34987990c62 0x1a2c42f897703c1))))) (q (q (q (q (w 0x1dcc06380450b12 0x116086810f0316 0xbf40c5c95706c1 0x6d45d087ad05be) (w 0x6d624d8355042e 0x127c54f88750dbd 0x5cc0608099076a 0x15402f8751036a)) (q (w 0x2bc1f988b7008a 0x6d63b587fb0f32 0x18dc2cc84ab16f9 0x19441ac85b30c72) (w 0x134c29684e30caa 0x1fa40ac8589093e 0x6f41cf818287e7 0x1fa41f981b4837b))) (q (q (w 0x16042bd87f30ff6 0x19bc2f788070ad6 0x1a4c15d87e908c6 0x1dac057858f0b22) (w 0x11a43a841b5855e 0xaee0af815b0fd2 0x1fa42f383bf100d 0x17b42bd84630ff6)) (q (w 0x163c2c885f10882 0x161c3cc43f3815e 0x16440da85ed07e6 0x1dac15780af0b1e) (w 0x5944e18896836b 0x17c3a884490e1a 0x290429083ff008a 0x16043f986cf09d6)))) (q (q (q (w 0x2bc2f7857b0ff6 0x1160af858f0b22 0xb7c0fb8bbf0315 0x1143ee819b0f5a) (w 0x16442f785810af6 0xd54057858f042e 0x57c33488070f32 0x200c33a87e9055e)) (q (w 0x26da022c76b036a 0x9ac02f80ad0812 0x14843a884a909da 0x11422084670a46) (w 0x19a440387990b12 0x19d43f482af02be 0x1163b581b51006 0x110452488330fb9))) (q (q (w 0x15ac2b885ef0ff6 0x164c2c78591008a 0x19a44038799015e 0x19d43f482af02be) (w 0x1163b581b51006 0x114056c4630be1 0x62e057858f0b22 0x19042fb83bf1501)) (q (w 0x148c29084b909c6 0x110415d818b0fd2 0x16442ca80450be2 0x1dac15780af0b1e) (w 0x26da022c1b51006 0x62e27684a90b12 0x101c5d7853d0fe5 0x148c290818b0806))))))) (q (q (q (q (q (q (w 0x16442c385ef0882 0x15020c5c0af0b1e 0x62c40341f78046 0x19d43f4815f0cd2) (w 0x29b43fd418b9006 0x16442b585931492 0x110429084eb0fba 0x57c0c5856b0bde)) (q (w 0x19a433a88070fd2 0x200c057858f0b22 0xabc0da804506fa 0x1dac057858f0b22) (w 0x3ec07e868e808b 0x6d617c86368317 0x201a10bc2cd058d 0x57c5b542af8a4e))) (q (q (w 0xdf624f852c8577 0x13ac403861d120d 0xfce1958360877f 0x1b1a204c2f30545) (w 0x45a293c32f065a 0xb3c2528b47178e 0x179e022816f008a 0xcac18bc31706e5)) (q (w 0x164433d80ac8d27 0x112386c0af0b1e 0x36c022476b894a 0x6340c4885e81b7) (w 0x16262c481e303c2 0x163c2c886750159 0x1fa2056c803015e 0x2b43f448338ed6)))) (q (q (q (w 0x21fe04a8144815b 0x16240dc8bbb0ff5 0xd7c195832d03c2 0x9ac58187508b13) (w 0x36c08a80550b12 0xbf436f80c50532 0x1142f387ad02de 0x19443f40c58f32)) (q (w 0x85415180d1022a 0x31425c804507da 0x5bc17e863900cb 0xb543b585e70f5a) (w 0x12e43b58027008a 0x1eb40b782fd0c72 0x192013c0450bce 0x5bc31c88331136))) (q (q (w 0x1eb417e8045004e 0x85410c86310652 0x1fa43df80ad0bce 0x45c0358ba280cb) (w 0x194419811b1136 0x1efc022816f004e 0x86405686310652 0x9e3f485e7042a)) (q (w 0x19633c84d915ed 0x226c08b892b1745 0x9a056c045057e 0x17c2013c7e90e1a) (w 0x134c23a40c58cde 0x1fa401381e481b7 0x163c2c88256804f 0x9c2b587e9015e))))) (q (q (q (q (w 0x1141e6883e804f 0x79406e8b2c83cb 0x11414882cf0b02 0x14840b0875081bb) (w 0x796013844108ce 0x7942f7816301b9 0x13ac057858f0b22 0x19f43088045004e)) (q (w 0xd5401388070a2e 0x8560f285f081bb 0x2bc2c7859101ba 0x376013880709d6) (w 0xb6405786930ca9 0x3743df816d008a 0x9c40384eb008a 0x8660f285ee81bb))) (q (q (w 0x1212bc3590541 0x95c5df836704ca 0x1e042028a41065e 0x16043f981f5031e) (w 0x7942f7857b0ff6 0x163c2c880af09d6 0x9c2758655004e 0x3743d688070c62)) (q (w 0x19f410a40dd8f32 0x2bc2c7859101ba 0x9c40384eb0a2e 0x161c10c40dd86aa) (w 0x856057858f0b22 0x201c06e802709d6 0xb4c25180ac81bb 0x1140b6833d008a)))) (q (q (q (w 0x2f0a056c0dd0f7e 0x5dc2f740dd8c1a 0x2bc2c7859103ca 0x200c17e8027077e) (w 0x193415787990cd2 0x2b402289590f5a 0x9c1df82150f7e 0x193415786710f7e)) (q (w 0x12f453f40ad815a 0x79627283e482ef 0x856122824b0ab5 0x124038899b0dbd) (w 0x5840f581130ea2 0xd84013804502b2 0xb3c16382c50656 0x1f7431180450522))) (q (q (w 0x1dc5e04071815a 0x71c15186df01a2 0xb5416182bf0532 0x866077811883d7) (w 0x16442f680dd0cf9 0x9c28b80af0b1e 0x1eb40c787f30b02 0xa843df879900e2)) (q (w 0x269c3df80710f5a 0x1f7431185910b2a 0x1140f5832b015a 0x1eb405687dd0c46) (w 0x3763df832b00e2 0x2b43ee83c30089 0xd840b0875102b2 0x1c43d680dd004e)))))) (q (q (q (q (w 0xee424840718f7e 0x1fcc2a8854b093a 0x163c1508187031e 0x2b43ee80450b26) (w 0x29bc16187ad0bfa 0x1f74022862305a6 0x3763cc8071015a 0xb640578159062d)) (q (w 0x12e432541eb808a 0x9c02281eb0a3e 0x7ae19580dc804f 0x2b43ee832b004d) (w 0x344423402780e2 0x71c42d80770546 0x1f741958623057e 0x1140f582dd015a))) (q (q (w 0x9e01387ad00e2 0x37419f8655100d 0x216a013c02700e2 0xb7415f81c701ce) (w 0x37619e8623008a 0x71c42d8077108d 0x11416e8623057e 0x2b43ee80dd067a)) (q (w 0x1eb2013c071004e 0x1c605687dd1742 0x1efc0388bbf004d 0x3760b3868080e3) (w 0xbcc02280af05a6 0x2d6a013c071004e 0x2b42f44045893a 0x2c1a013c02709c6)))) (q (q (w 0x3f4085407182c2 0x141456840ad80b2 0x13412a81d2815f 0x2d241a8810b82aa) (w 0x19420f5c50502d2 0x2641da4257884a 0xabe1e980c10872 0xc5e1a8866f0cc5)) (q (w 0x221dcc5bd0a0a 0x166c31b43bf86a2 0x73c2e088788787 0x78c11f81c0879b) (w 0xd1438c43ed83be 0x84b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,37480722140567033904218156),(4,140204712976574),(5,9445881489759491399840),(6,387322213545590788),(8,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(19,235),(22,990895282853200005),(24,108313439240333),(26,896324638145159302),(27,140754468765877),(33,57181517045767),(34,14899929241),(48,885524789128048197636),(50,139104060448961),(56,436884902143926289),(57,7084310912915574169664),(86,391835709247488007),(87,17114833121),(91,8707894634869595381927),(94,436884902009765913),(98,9408911464060658778288),(109,123709555245204),(110,106115490054320),(124,120959433875589),(133,8486502177488550289568),(142,1153061707910340784),(161,1004423675800354956),(163,77078356160948071067795645),(187,563003284902903825),(189,1013428675763445908),(193,56631627399206),(194,15369732311),(197,1842020078028251140),(203,10773132750418941878293),(204,10773348923201055662084),(205,8412530502476195242009),(217,436884902143983641),(218,68726724976693),(222,463926292795170823),(223,1324083581899038726),(224,1324114368627269638),(226,1108012515215138985),(235,4649056922773817245740),(242,123314344747337198741340236),(245,1148544363917623464),(246,2576175538225075449395465706487852),(250,463926291520200745),(251,468429891147309061),(257,15503909017),(259,1071984270167023791),(262,137451705696443),(263,55529699713069),(266,57181517373487),(267,135252682383529),(268,972878684850552965),(279,633901773675270397285614624942),(284,1067474069577007252),(299,69825297244231),(308,2150158271677774314968939657306158),(313,7674633757517434462344),(321,139102986625172),(327,90713736257556),(330,99516138291347),(342,846777897163456660),(343,4706088545150464891001834642219144),(347,101167217877125),(348,572010485164728400),(349,4612122903329531928601),(350,38085258972469627871150124),(351,12752191654),(355,135252682408117),(372,9298023808193998979227),(374,1108019663919866011),(375,1148553160413692070),(376,1153045214430232729),(385,14314961665113761153068),(386,139103322169492),(387,981902380337037398),(388,1053948428361834670),(389,128655814009006),(393,139103925936302),(394,8264789916147530276873),(395,140203706294494),(410,15369691284),(411,128655814025388),(412,1148546560793501868),(420,140203437580460),(443,1139539361538703520),(446,1013431976714698912),(447,108311694327940),(448,109411205955716),(449,124804368744580),(474,1035945575865442438),(476,17114652897),(477,15369183379),(479,17114833127),(481,68726255222829),(482,55528894136325),(484,1643872141999194156),(486,127558852591791),(493,184724061036560),(498,1837526928123871308),(500,112709740839044),(502,88859885123832280323784710),(503,113809252466820),(505,105007723020320),(506,120406322233476),(507,810742502202318997),(508,12953395335),(511,53332622811168),(516,12684009492),(517,1044953874564694152),(519,1153052362061488304),(530,1148557008704356545),(532,38387453479846891496267846),(533,15369732312),(536,1153051262549876912),(537,999914030134444192),(555,1053966022494265479),(567,213861253431317),(598,57181517258799),(633,1026917481862799460),(659,14905541226988472623148),(668,15436906723),(678,1062977070777794724),(681,1071984270166614182),(688,131404995559591),(692,1148545463832068262),(700,127008962560169),(718,1639370194458083372),(719,110016824845891425007927337),(732,1648378493358686254),(733,1648386740299874350),(743,1144045712428351662),(746,631425893670531656723845333176),(797,563005484933161020),(803,1153060608667254972),(817,1153061708313116862),(818,125355601207437),(831,213856219611140),(833,216055242866692),(834,218254266122244),(835,122058542899360),(836,1751958533056086060),(837,222652312633348),(838,3318039),(839,224851335888900),(840,9076897091229387759764),(843,3252489),(844,3318025),(845,3350797),(846,3318031),(847,3350799),(849,3252501),(850,140754468945981),(851,3350805),(852,1581237),(853,32039854985043497118449708),(854,14497276102),(855,3252517),(857,3186983),(859,3252519),(860,3285287),(862,3350823),(863,1769972931565568044),(864,1751958535203831884),(865,1783483730447679532),(866,1769972933713313868),(867,1819512527466643500),(868,1842030525603495980),(871,468430992605569056),(872,127008693756039),(873,58830852235332),(874,1148541614803321039),(878,3350847),(881,12684009508),(882,3252549),(883,1153060608667254963),(884,3318085),(886,14765555893),(888,3252551),(889,3318087),(891,37480611536681379645997132),(892,1824016129241759820),(893,1783483732595425356),(894,3911115114877123395602),(895,216060075360274),(896,13429792690594657042476),(900,9335106471166140186769),(901,3318097),(903,15369732244),(904,3219821),(905,3318109),(907,32038674249289996760563716),(910,80273342496875),(911,1148553160883421371),(912,756685010740740136),(914,1026900988382969956),(918,864771401797632064),(920,1134987379439861884),(923,1143994578694602878),(924,963850593599782998),(925,1035908187637710950),(927,972870438983245972),(931,1053969319149895852),(939,60480052568102),(943,684627416702812184),(952,139103321661588),(953,56631627014151),(954,140203236540585),(955,1008886589873487968),(956,15369773276),(957,1153060608197230779),(958,1040432680737775752),(959,15369691343),(960,59380540940324),(961,140752589652128),(962,8523422683936004055175),(963,1148557008905683125),(966,810728206269186100),(976,55528894308372),(985,3984965149812410720297),(994,55529364168745),(995,139103322177684),(996,140203236368577),(997,604183654732200676539210301577),(998,1044962122311188649),(999,77380587633871627382128813),(1000,1053943480022614190),(1001,9408893424370630099113),(1015,126459138875433),(1029,779213455983067284),(1030,113260906021007),(1031,68725651415117),(1032,1013432525396541492),(1033,1153061709319864540),(1034,140202833805527),(1035,846776246486589580),(1036,122060287959247),(1037,134154915315845),(1038,60480052076582),(1039,17114833089),(1040,1144045712428294318),(1041,9408979022453115945148),(1042,9445881512302634320044),(1043,17114267814),(1044,17114267826),(1045,1139544861714456802),(1046,101709120864280),(1047,864792295471300672),(1048,15503917271),(1050,134155519852749),(1051,932341890627543180),(1052,122060287959175),(1053,1026943867390058592),(1054,101165338624136),(1056,1053948428160475305),(1057,120960776249492),(1058,9445602263833815359648),(1060,2072729),(1061,1153060608197492924),(1062,140203773083820),(1063,1098981675520925843),(1064,1153060609606779068),(1065,135252279705663),(1066,756688860038086696),(1067,104465954054279),(1068,88255422209536210590040068),(1070,3837386660635610390535),(1071,262474420308376188456381071364),(1072,17114521753),(1073,118757524668552),(1074,16980312212),(1075,101715093651496),(1076,122602056712224),(1077,1053947328648847525),(1078,1153060607593390268),(1079,140754468577468),(1080,14497276039),(1081,1212563),(1082,147),(1083,1040440927678963844),(1084,1071984270166769830),(1085,16980025513),(1086,104465954103465),(1088,9334921799391558049952),(1089,123709555400902),(1090,1148541614534819993),(1091,257522056869069612493459275812),(1092,17114341557),(1093,135252078354585),(1095,9445872504002324045993),(1096,118209849475238),(1097,869295894495019144),(1098,14497194132),(1100,574469467454236214166309511188),(1101,972878685320454277),(1102,9371954918370892693659),(1103,76775054650753708889211022),(1104,127558718603428),(1105,9076897086833690108082),(1106,1652879343401680972),(1107,33551602663466231273193518),(1108,2576140874392781259207890914779199),(1109,743151116342337574),(1110,9445881522749001547998),(1111,9445881522749001416894),(1112,1139539361270243502),(1113,69825901371471),(1114,15905824828),(1115,572025876515348512),(1116,16980336855),(1117,1126034062765211835),(1118,3837377660034230853670),(1119,77078245480485830585467052),(1121,633901773084911518939671339176),(1122,11073396756),(1123,1153050160420815008),(1124,77380034150470326601253037),(1125,1153052362061512877),(1126,140204578291884),(1127,562985691106377760),(1128,9445746396616225038496),(1129,114905475416096),(1130,73753035317191155203473533),(1131,12684599388),(1132,184665178586136593),(1133,38387305941926946995183660),(1134,68725651382341),(1135,73751264213560905203613829),(1136,1098981675520925860),(1137,73753109113174646813196455),(1138,8634116660276118233255),(1139,16040583295),(1140,88512363921416),(1141,128655545508014),(1142,864795044452089920),(1143,137453853442267),(1144,17114562779),(1145,9002839869819446468756),(1146,9335097462319832473764),(1148,9408965512754617868478),(1149,121510397182038),(1150,3468379737510098706453),(1151,1053966021554659518),(1152,572008834085134369),(1153,9003056068993060470917),(1154,292768063391211537),(1156,238708374114467845),(1157,990895282853150867),(1158,7674638263316085088398),(1159,7674624745369370738828),(1160,9371909852130196578344),(1161,1126035163149254803),(1162,292766963879641105),(1163,1040437078246555688),(1164,140203236565207),(1165,1567320846287716433),(1166,990912327162527892),(1167,999887088206897294),(1168,7674638264415596716168),(1169,8117414164280642797713),(1170,1148553159809441980),(1171,38387490413869084560539692),(1172,4685909894469454929945),(1174,9445872500154570481824),(1175,9445746394417134690464),(1176,135252279705639),(1177,1071953480082833553),(1178,1126004373065261234),(1179,1148524020201046182),(1180,1843415),(1181,9003001981259123302436),(1182,990895284665188500),(1183,1153060609606852796),(1185,9076843046387410083975),(1186,118760410620057),(1187,604184865318294815096062640276),(1188,16980385940),(1189,127005942497415),(1190,999903582626250897),(1191,936845490254913671),(1192,8449437547608159715461),(1193,135252279730351),(1194,127006345199797),(1195,12349390911),(1196,17114243225),(1197,1071978770998018193),(1198,1148546563343655089),(1199,1040455223477338247),(1200,532369834048249402894339637383),(1201,62871226962398830050476096),(1202,1139539361538744494),(1203,9445881518900173586611),(1204,12953518246),(1205,9445881518899099844780),(1206,1044961022799282309),(1207,77380587570812985120686244),(1208,77380661402828025145704620),(1209,68010194749477172465172628),(1210,9408947490106549543078),(1211,14905446628855839596585),(1213,68726255394893),(1214,3837138962656105013265),(1215,9445602261634255282336),(1217,9002857885867424759941),(1218,213310356627460),(1219,604183656060397776692957151380),(1220,1139516820744937641),(1221,37480611392548597437677612),(1222,32947139744651717431099436),(1223,7121289990348714803263),(1225,69825498669118),(1226,1148555356550946997),(1227,1153060609204199605),(1228,12147916947),(1229,1482899),(1230,9408947493957323702462),(1231,8634058129426028748932),(1232,9445881522747390746814),(1233,1144020419029745680),(1234,8634058124478226407589),(1236,9408979023553500029150),(1237,9445872510600199241915),(1238,9445872504002324045969),(1239,14765711541),(1240,224305472905220),(1241,1837529677708247086),(1242,571992890025566240),(1243,4575269962973801201740),(1244,1108013067185963183),(1245,139105000063164),(1246,16980312269),(1247,981897982156210240),(1248,1144034165945630846),(1249,936845490254913669),(1250,1148524020469465248),(1251,139104596959396),(1252,70730204146703035830247557),(1253,6494033124651959386247),(1255,1148555359436914878),(1256,869298094323663008),(1257,140754603188446),(1258,16510599383),(1259,16912310332),(1260,1153027619828400288),(1261,139103322177669),(1262,118761685901510),(1263,8523227183),(1264,9445881511203122577584),(1265,104465954103431),(1266,4575283472122610548785),(1267,2576128491365168170659189591752748),(1268,139104127295679),(1269,9445795929612371353662),(1270,81915763957768),(1271,1098981675319459988),(1272,1153061705292939440),(1273,140200686092464),(1274,14899929286),(1275,1026940575633997924),(1277,76473561164711435246616748),(1278,32038895664264827462058000),(1279,3984965149810598518789),(1280,3911115112128344326160),(1281,756686660008181800),(1282,342311506240749574),(1283,1098984424568430740),(1284,234198726703366148),(1285,9408947491757964665004),(1287,1761375),(1288,1148557009711120606),(1289,1148555360309362866),(1290,17114579159),(1291,1153027620231151761),(1292,139101174407332),(1294,8389484636),(1295,563000535318634528),(1296,1153045214564942032),(1297,140752589668572),(1298,68725651284027),(1300,15503966423),(1301,9445881522749001547951),(1302,9445881489759759958192),(1303,468429892825489444),(1304,118210252128422),(1305,42540427923887284243063860831551275196),(1306,12818833502),(1307,2804215865172004241414),(1308,8560329700476840444040),(1309,8523702366),(1310,1843393),(1311,69825498570784),(1312,69825297129531),(1313,141304223744064),(1314,141295700901952),(1315,69826371133527),(1317,8560118005452407775367),(1318,1044943978355630216),(1319,1144006672785416293),(1320,58830852235300),(1321,68726255132717),(1322,113809185407112),(1323,234199826416320516),(1324,108312969494662),(1325,1098999268713603206),(1326,3837107435808439205893),(1327,1098999268713734292),(1328,57181383139373),(1329,2150185501522197341520284359122950),(1330,3837377657284981891077),(1331,1892567),(1332,981897982155816976),(1333,1148557009576755388),(1336,140203236450473),(1337,128655813984433),(1338,12953395366),(1339,633902378211985201893505482950),(1341,1108013067185807526),(1342,121502545199136),(1345,7674633752568625479820),(1346,1098981675319500948),(1347,562985690770808864),(1348,135254427492559),(1350,131398619684902),(1351,140754603188429),(1352,936844940499099788),(1353,1153061709118619823),(1354,292766964148019217),(1355,3837386673831494934560),(1356,1468220762757849127),(1357,8560081976655523119113),(1358,57181517520975),(1360,9408902454111483855017),(1361,69826371084375),(1362,9076667380160198467753),(1364,1148553160413692102),(1365,68726725025845),(1366,108313439436965),(1368,1153045214162182304),(1369,1035950524204638342),(1370,6198795139782940852264),(1371,9445881522748464644268),(1372,9335178535360133865692),(1373,1139534415279980692),(1374,1153060609606852828),(1375,9445777926760882086064),(1376,9408979019154983493822),(1377,314468810017979606455237853228),(1378,7674638263316085088392),(1379,846777897163571348),(1380,9003056068993060610221),(1381,9003074085041173471396),(1382,8302025719656595366036),(1385,1099002018902237332),(1386,124809335308436),(1387,1035925232349929606),(1388,1153060608667295932),(1389,1153045214564909216),(1390,9224480056519031562418),(1391,134155184308357),(1392,1153061707239112879),(1393,14765719685),(1394,9445872513900345000129),(1395,9335065933273747423377),(1396,9076870068535266394319),(1397,1148545463832297679),(1398,1153061709118496990),(1399,87971199090824),(1400,1153061707440578750),(1401,101165808427156),(1402,15369699476),(1404,8560118009301034016903),(1406,140754602811582),(1407,129757943210148),(1408,8412679160296561352741),(1409,118757524668561),(1410,134154915782804),(1412,9445881507353825247377),(1413,999917878962151559),(1414,1153045214564942040),(1416,9445804950007913455761),(1417,9999712309),(1418,13154820249),(1419,16980304077),(1420,118761685901447),(1421,139104999669869),(1422,9445795942808658911401),(1423,184665178586120209),(1424,9003002018637686185992),(1425,8302025743848535875744),(1426,1153061706366836926),(1427,1071984270166909094),(1428,1013431976714764496),(1429,68723839246372),(1430,604183655912805809705442287764),(1431,923334691372802184),(1432,1153060608197492917),(1433,1071984268623061157),(1434,139104597246148),(1435,1475820599486753849348),(1436,891803995416363143),(1437,32038674249289998237229062),(1438,1044953874564677768),(1439,135252279607443),(1440,108862792409223),(1441,8560329682881567031432),(1442,1008926177124515936),(1443,972878685320454279),(1444,17114218662),(1445,1139536614907412668),(1446,140204712960220),(1447,1648386740299874343),(1448,140204511707358),(1449,140200686059686),(1450,139103322177732),(1451,127005942497449),(1452,828761849185206425),(1453,14899937495),(1454,125906229469332),(1455,887310292400414868),(1456,972878685924491417),(1457,123707407409300),(1458,1787985130246430726),(1459,810740302977540228),(1460,1153060608801571021),(1462,32039854985043494433767428),(1463,1148546559988080785),(1464,1139532215585275928),(1465,1040435979876712614),(1466,72241878047170970334658756),(1467,9408911461862038323398),(1468,604186074354943536044875022504),(1469,10847153946332009660422),(1470,3911142140323983638604),(1471,981897982155882520),(1472,633901773896676369865131942062),(1473,68725651185709),(1474,828750302635262097),(1475,8707908163811694452869),(1478,99517749076101),(1479,104464947396761),(1480,12349464742),(1481,12349464745),(1482,14610298741271156154444),(1483,1648378493358686257),(1484,120959433646228),(1485,14765203589),(1487,855787843787800717),(1490,118759605141657),(1493,1112492474403037317),(1496,9445881521099197178046),(1497,1099008066820260036),(1498,1107989974287269927),(1499,2804215876716876439558),(1501,127006345150630),(1506,828750302635163781),(1508,21103644626026186710647542845961977860),(1510,135251876954175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727905,get4 s2727905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16263e182911691 0x1ec22c7c9d30f85 0x2bc3d845919052 0x25aa2c9c7af0f4a) (w 0x274a2cac9250636 0x64c15345e78cda 0x1b7419845e985f6 0x1a060e88bba8c97)) (q (w 0x28aa349c2ff0785 0xf3a36ec6190b96 0x1c362bd86df88c6 0x17d238cc06d0e61) (w 0x2d4a3a8c5a10b02 0x2d94361476b85a6 0xb4c19f82c28f33 0x1efe0e885668f5b))) (q (q (w 0x1f762ff8a350585 0x1fa601383370585 0x78a3f9c01b14b9 0x15a23fdc01b0046) (w 0x98436145698af6 0x162c31a88009007 0x62417d82a6900f 0x20fe17186549067)) (q (w 0x211e3f180af0fed 0xb223d6c61d0f59 0xb4c08b485b8c3a 0x22360138ab690ff) (w 0x200a1a4c0270691 0x16042a6426784ce 0x1840ef48038b42 0x1a143618267047e)))) (q (q (q (w 0x225e17c82a080c3 0x18642f806103b9 0x1eba04bc249012d 0x9263d887a7169a) (w 0x25ba42fc66913a5 0x168442582f3051e 0x2306271885e851f 0x1eda47bc4e313a5)) (q (w 0x1c9a483c6750cee 0xbc5b349258d0a 0x1e1e3c38804805f 0x24ae33486750fd9) (w 0x1e1a4a0c6750f49 0x15d42a44787804e 0x25be2d781b092d7 0xce24b5c53712d5))) (q (q (w 0x9c10d4339804e 0xcde01383368437 0x238a3a3c0270e8d 0x9c34848e3804e) (w 0xc4e01383128d23 0xc22475c02711d5 0x9c1854309804e 0x23fe01388fe8617)) (q (w 0x21aa412c0271049 0x9c4b2486b804e 0x22c601388b092cb 0x424b8c02712e1) (w 0x9c1174011804e 0x4e0138012845f 0x1c2200ac0270029 0x9c5194709804e))))) (q (q (q (q (w 0x260601389c892f3 0x1f424c8c0271415 0x9c2ea47d1804e 0x269e0138a728bab) (w 0xdda4aec02712b9 0x9c4634377804e 0x267e013899e918f 0x21024e4c0271701)) (q (w 0x9c5b74841804e 0x115e0138456939b 0x26924fcc02713f5 0x9c45f49a5804e) (w 0x239601388e4917f 0x1f4a0a3c027028d 0x10943d44027804e 0x1e32212c79f0f62))) (q (q (w 0x91432947d38022 0x1a2418149fb848e 0x282e2e089328607 0x1982506c1cf04f6) (w 0x543984a1b8692 0x2e338800a944f 0x6942c18615128d 0x27cc2e2830a928f)) (q (w 0xd1433882890cc6 0x5400987d29457 0x28ce2d2854a8fa7 0x1532524c5830342) (w 0x29762c181a10b4a 0x29b600880150e41 0xc344b2884112fd 0xd4c570430d908a)))) (q (q (q (w 0x21160218b7a9083 0x289a4bfc0870071 0x1cfa513c0110026 0xbec363473f894a) (w 0x7244ba4a6f85ea 0x191c2668b4492eb 0x170c18985a910de 0x21be1a786690692)) (q (w 0x1c82539c2fb0d55 0x45422b8a7980f2 0x43222bc4a50a5a 0xb44005405780ae) (w 0x9d4140821a8017 0x29fe2c381fb094b 0x22c540c1210435 0x2a2e1898145027e))) (q (q (w 0xd1e1a683470435 0x2a7e168817f0619 0xcfc1ba827d004d 0x142c28989be804f) (w 0x2abe2e285f0954f 0xd8a55bc2310c8d 0x3cc3af4363895a 0x144c5a24acf81c2)) (q (w 0x161c2f94ad18a16 0xa645ab4af788c6 0x16f414085ec95f7 0x4c5364b078afa) (w 0x2c3e1488b5694db 0x1f325a9c93d0435 0x2d962bf8b570c12 0xd9a54fc679153d)))))) (q (q (q (q (q (w 0xd1c5c7421f843e 0x2dae11382a096cf 0x2dbe3298b9706bd 0x2e0633a84510a61) (w 0x2e261a386870435 0xcc25c5c9df06bd 0x2d925c7c6bf0dae 0x269c1bc487790ee)) (q (w 0x7242ad87f896cb 0xc0a5cbc58d0372 0x2e861258b9d8452 0x23d25d1c33710f9) (w 0x17042b241a18342 0x86c4668994974f 0x2ea62818b80932b 0x152a033c0671395))) (q (q (w 0x86a4e5c5a10b06 0x23ac1564bad8b5e 0x67410d4baf81d2 0xab615882ad0526) (w 0x54a033c27f00cd 0x5743aa427f823e 0x2ef618f879e9773 0x2c322e6c5cd0ccd)) (q (w 0x18644d44bbf89b2 0xe2c2a649a98b92 0x14dc4e54bc18b46 0x131426a87d29397) (w 0x2e2e1978b8a9787 0x2f1e2fb86010a9d 0x263a5e5c03f0ab9 0xf242ce498f85e6)))) (q (q (q (w 0xd2e1a586868793 0x17d2343c34d0591 0x48c09e4bcf88b2 0xe7c1ce8b6c97a3) (w 0x2f5604e80c097a7 0xa8c15282fb0331 0x2f66345852697af 0x62a5a1c57f1685)) (q (w 0x2e9c10d4bdb80b6 0xd1c1648609052e 0xcdc1ba4ba78c42 0x2f7616882890b52) (w 0xaba5efc2d1004d 0xc4c4bc4be180fe 0x180c0674979838a 0x2f96189864497c7))) (q (q (w 0x2dc42d4851312e1 0x2a4c18986450c86 0x9740f149718c4a 0x2fa60c7853e97cf) (w 0x189432f843b115d 0x23660ae88d8915f 0xa9a58fc15d163d 0x16fc43c4beb85e6)) (q (w 0x2fbe0e78ba697db 0x2f12139c07f04e5 0x25bc2a74bc580f2 0x153a4b7c60d0a92) (w 0x26921c8c391035e 0x189c4d3838b0862 0x1f8a218c54b0a92 0x10c24d2c7910ae6))))) (q (q (q (q (w 0x183449f877b0c0a 0x293c3fb44318b42 0x2b062e58ac0949f 0x1d925f8c5cb0ac9) (w 0x15cc3c44bf38ae6 0x6944e54bf58f4e 0xcdc3a349cb8c2a 0xc7419c8ac097ef)) (q (w 0x16042184ac192ca 0x26264c483368863 0x2d923a8c4630ea1 0x1dec4d34b65866e) (w 0x2fb61d28bec8ef7 0x118c5fcc88f174d 0x2c1e2d48b0697f7 0x186410d88e517e1))) (q (q (w 0x2c3e1668b0e91cb 0x2fc62de85bf1381 0x191c5fec5a90435 0x191430286291372) (w 0x248613d892097ff 0x86a574c5bf15d1 0x11343e94c01841a 0xc9c2e2888c9807)) (q (w 0x15bc29f4c058626 0x189c2668648980f 0x19441968926899b 0x15d45654c098caa) (w 0x112c281852a9597 0x30361a387469817 0x43a607c4430a41 0x304e02f8c1182b6)))) (q (q (q (w 0x2eb260ac68b14dd 0x2b444e94bad8c52 0x16bc1a38c00982f 0x142c5364c018c92) (w 0x19043028b789833 0x307602c810c9837 0x2f0c297892d1021 0x2eb43234bc39562)) (q (w 0x1a1a5d6c3130c8a 0x2adc47a4687839e 0x8c42a848f58b5e 0x2eb626c8bac956f) (w 0xa822e5c5cb040d 0x18843434c1f8312 0x2e361488b8c8d0f 0x2f024edc49513b5))) (q (q (w 0x15ec5f64bc18b02 0x292e16a8a4a97db 0x2be24cbc615132d 0x18541c84af985aa) (w 0x1d4633a87508723 0x2ba24dcc6211371 0x88c0024ae98af6 0x22fe30e88be800b)) (q (w 0x2652610c61f0925 0xb44186499591d6 0x30163348c04861b 0x2eb2057c0af182d) (w 0x185c52d4bad8c1a 0x2f7633b8bdc94b7 0x1f722b7c56f0b3d 0xd142ca459f8c0e))))))) (q (q (q (q (q (q (w 0x1f763368bde8b2b 0x30024b8c66912e1 0x28ec46d4bdf8c1a 0x115e39f845691b7) (w 0xda39fc57d12f1 0x5940334037932e 0x1656338859480cf 0x230a4bcc31317bd)) (q (w 0x14aa461c32509b2 0x2ff24cbc4f9098a 0x2f7e32286470c52 0x171c2f94bfd8626) (w 0x68410d4c01889a 0x6864bc86050c52 0x17aa60bc3a707a5 0x181c1644b7596ea))) (q (q (w 0x2540a04c238bfe 0xd1c4a68b88984b 0x309e0918150929b 0x432614c04907a5) (w 0x262a615c05f02b6 0xd8412f8265107e 0x17324c5c15f0366 0x9ca2e6c51306a6)) (q (w 0x70c0ff427388ce 0x2a1418888b1094a 0x22c415643118c22 0x1e4c2b68794855b) (w 0x15c43f24c2d8fde 0x2fcc3ac4c2f8f22 0x1e742b887fe97e7 0x30ce4cb89f69863)))) (q (q (q (w 0xb0a225c44b1645 0x2de261ac6010c12 0x2de629b8acb0462 0xd2261bc3ad0701) (w 0x2c1e3348009160e 0x30e63fb856d0ffd 0x30ee3d3856d0f51 0x195a41dc83b0fc9)) (q (w 0x21da61ec2c90656 0x234c2fa487785aa 0xab2469c36704ba 0x15b43b342ad8c22) (w 0x2043be4c3f8eca 0x26ac10d477d855a 0xe0a458c6111162 0x26ae00980150022))) (q (q (w 0x310630285fb0c89 0x2396304829711c9 0x22a2002c2f50009 0x22a632a8651147e) (w 0x1d2c26f8a0d17f9 0x310e2938364941b 0x1be2622c0fb0211 0x149c1b04c478956)) (q (w 0x312e01f81c09893 0x2aea626c6270c81 0x228424f896f0066 0x25be29b8577071a) (w 0x15d42d08b791695 0x132426d8a6c9577 0x2de607188649697 0x2d060e883ad1681))))) (q (q (q (q (w 0x1092457c33f115d 0x2442212c4e309d6 0x163a627c4e30bce 0x27622c7c4e309d6) (w 0x17042f9417d82fa 0x1c26384828d12ca 0x9de1bc8277045d 0x2fc42bd88cb1819)) (q (w 0x148c22084c909b6 0x310a4ecc4b91252 0x7641534bf192ee 0x15ec5ff41d986ce) (w 0x13ac2cf4c438c42 0x7641798c4298a3 0x276608789d90c1e 0x1d0c23389ad1819))) (q (q (w 0x26b64ec857b163e 0x24a428f88f70f39 0x18943e7881291ef 0x8dc32047cf8c1e) (w 0x1f3c3ce8c510c8a 0x183c60688f70972 0x23de1aa82df135a 0x1c222c7c58f0a3d)) (q (w 0x179c3aa87098af6 0x148c27184eb0882 0x163e2c78b1f0a3e 0x303429b857711e9) (w 0xb7c47ac7a10f72 0x119c38449ad8f3e 0x276619e80090eaa 0x314e30784091885)))) (q (q (q (w 0x110462987090e85 0x2c7c4ec84eb0a42 0x23dc2c784b9135a 0xc745f789648b1f) (w 0x147c25c857b1886 0x163c3c5860f189e 0x2e422c7c8f708fa 0x137c47a4709839e)) (q (w 0x23d60af879f05be 0xde247bc31f04ed 0x276618f8bfd04f2 0x23d426f860f067a) (w 0x137c47b48f582b2 0x1e2c3a0860f067a 0x5740af815911ea 0x16a44dd458f8b1e))) (q (q (w 0xb0c193860711eb 0x23de16f86210e8e 0x1a2c5f7c2f512ed 0x164440283610366) (w 0xcac3038c51105e 0x16a4324482f86a2 0x20bc627cc0d0626 0x43c02e80ad11ee)) (q (w 0x84426f860f01f6 0x314e08482df181a 0x30341088607189d 0x315e6288c4e98ab) (w 0x183c62a88290f3a 0x314c26f8c0d0422 0x314e2c7867705be 0x8441a88c570f85)))))) (q (q (q (q (q (w 0x137c16f8c0d11ee 0x314c33b815f0c1e 0x19dc3c5458f8b1e 0x2b2c0c7876498a7) (w 0x19241798231054e 0x10844f34c558b52 0xd944c9865704be 0x12e462a87470656)) (q (w 0x314428f852107fe 0x183c3b4876f09d6 0x1f3a3a3c75d1066 0x2bb41a484e314fa) (w 0x1d1c33486250012 0x2d043af47478eb2 0xc9c43a814501ea 0x303439e808b09be))) (q (q (w 0x1d743a3815902c2 0x310a3a3c75b05be 0x10243078a7d89be 0x163c3a3875b0cee) (w 0x1d1e12f89b48b1f 0x181c16285a911c5 0x3104322864711c7 0x26b40ec82f30c42)) (q (w 0x43c16f860f09be 0x31462d48ad8935b 0x8dc1b086e710a5 0x30342688c5105e6) (w 0xb7c4d6878b0f22 0xbd45f846e78c42 0x1f9c41981d90d16 0x1744958675120e)))) (q (q (q (w 0x1b9c08780fd01f6 0x76433a879083b3 0x2f0a0ecc58f0dce 0x17c3a181731282) (w 0x1e243d2849f021e 0x766084858f03b2 0x1912373c60f1419 0x188456c8c4111c6)) (q (w 0x1b9c20484d10c1e 0x2aec3dc46e782b6 0x1b9c3db84d10f42 0x250a373c2df0c1e) (w 0x2e405f86050bca 0x52462782870eee 0x8440a2814101ea 0x23dc43a808b064e))) (q (q (w 0xb7c3a58c0d09be 0x56c33a860f0c42 0x163c373890702b2 0x2d043c6414983b2) (w 0xc9c045814501ea 0x1344606874310ea 0x5243cf87a502b6 0x7640ac82df0b1e)) (q (w 0x21c07a81448293 0x3d45a087208bcb 0x21d4193808b028a 0x56c3a084d1181a) (w 0x163c0a4878b0f22 0x5260ec815905be 0x140c0ecc09d02a9 0x21d42f287768dcf))))) (q (q (q (q (w 0x14dc2bb88a09067 0x55421780c090a7 0x73c61148e3813a 0x8be1bc8645045e) (w 0x102419e84df0cee 0x163c3d281490c1e 0x5c418a810e91ef 0x5243c888f702b2)) (q (w 0xc7c11743158b1e 0x19e4268860f067a 0x5260a4831502ea 0x310a117c96f0ec9) (w 0x8ba18ac4d10c1e 0x163c3b182a7031e 0x8be0a487590eb6 0x8bc17986750629))) (q (q (w 0x5260a4858f0ec6 0x2fea117c24f0435 0x2b7c61b43158392 0x163e30482990f9a) (w 0xcdc321823503f1 0x2d5c15f860706d6 0xc3618681c905a2 0xa8c51f832f14e5)) (q (w 0x29041ff846b0caa 0x97454d436b89d6 0x283247bc367021e 0x61c47b815f02b6) (w 0x2fe24a1c1c9054e 0x57c27585210882 0x7244a187a50f62 0xa8c3cf4943960e)))) (q (q (q (w 0x250e53e82f31286 0x1f324b7c50b0fa5 0x67c3028737075a 0xa042d481fb0c92) (w 0x26b60e48ba710ea 0xdae2758a3b06d5 0x43c02a84df1359 0x15921b5c15f06d6)) (q (w 0x19243028c2311ce 0x239e3108ba70b52 0xdac49581c909be 0xa2c505436b8cd2) (w 0x57c0ad874b0626 0xbcc153818711ee 0x22a21b5c1c906d6 0x57c27583ff08d6))) (q (q (w 0xdac3d587a50f62 0x25b21b5c5550cd2 0x250a454c537034e 0xb221b5c14906d6) (w 0xcac2d885538aa6 0x188427586550ca2 0x1edc0e48a4311ef 0x183c0a4894306d6)) (q (w 0xe0c1c087cc86d7 0x52433a83148f9b 0xc560a4857f06d6 0x2d5c20485fd0619) (w 0x1f72186c67705a2 0x23dc3d8436b9582 0x2a7c0e4830d0f4a 0x52418a857f06d6)))))))) (q (q (q (q (q (q (q (w 0xc5600f8540861b 0x13440ac86750f05 0x163c5e6836086d7 0x15f45ff82f3093e) (w 0x183c0e486210cea 0x1d740a4836b09a2 0x15fc47b436b861a 0x2c1c3b744098392)) (q (w 0x5241b587630812 0x5240e48a75061a 0xc36071878c8293 0xa9a1b5c0e31215) (w 0x2f5210fc2fb043e 0x137c5f2458f80fe 0x297c56a47dd8c1e 0x1cfc5fe89b91217))) (q (q (w 0x137c310860f0afa 0x28d43038bba8e7f 0x13440b487829287 0x524068873e935b) (w 0x4c00a837e9417 0x2ff21c9c3990726 0x1c245fe4399839e 0x183c50582df09be)) (q (w 0x282e0e488f68e13 0x2e9a506c15f06c1 0x7242be88e7064e 0x20ca473c4df0c1e) (w 0x5946068b41064e 0x3052419c4df0e96 0xd9c086832f01fa 0x17c135815b06ca)))) (q (q (q (w 0x239c16f87911066 0x35448386750fce 0x20ce384814901a6 0x73c26f860f18ad) (w 0x102416f857b11ee 0x5a45c048339066 0x183c18f8a7c91cf 0xcdc13b4a359066)) (q (w 0xc7c0a282390062 0x20cc33b8a348063 0x9de07e8c1c8473 0xcac15f81cf18ad) (w 0x102416f87891316 0x1c244a084eb09be 0x183c3d586310f3e 0xc423d47098472))) (q (q (w 0x137c33c817f00ca 0x250a018c60f01a2 0xc7c26f86450732 0x19dc01887a5084a) (w 0x8e4307870906aa 0x23ba032c1490aaa 0x25da0bfc4df0c4e 0x8e61b38361065a)) (q (w 0x1fb431286dd0fb9 0x1096032892b135a 0x133236ec38908f5 0x21e44e083130ba2) (w 0xedc1c48bed038a 0x72439f886508f6 0xefc310860f0afa 0xedc1e641c589be))))) (q (q (q (q (w 0x594432847b1516 0x137c30788d90eaa 0xb0a1dbc3bf0af6 0x8446278607105e) (w 0x57c1db80fd181a 0x34c06a87c305be 0x1e7426f86210c1e 0x5240688425038a)) (q (w 0x27620e2c065077e 0x71433b833d02ce 0x1f4a0e2c60f09be 0x2724285851309b6) (w 0x19a40048aed1526 0x1ec430786190c4a 0x112a0e2c1c500ca 0x3444a443b782d2))) (q (q (w 0xf360e287630292 0x19fc212c6a101ad 0xd061a089d8899b 0x29ba33fc1651515) (w 0xcbc1b38443188e 0x9ac28f83ff0a42 0x19fc39e816100e2 0x137c1cc86770eba)) (q (w 0x1d64275860f0ed2 0x15ec47b81cf0812 0x7143ad814901a2 0x5260e2876f079a) (w 0x25c21e6c46d0999 0x52430c81c50c1e 0x133616a8afa838b 0x1a8606f80ef0eed)))) (q (q (q (w 0xbc2384c0990175 0xbc60b7867509a2 0x105423d473f838a 0x20be36489b2882b) (w 0x191c31485a916c9 0x27a42fa46298c8a 0x1874457483386ea 0x183c264847290cb)) (q (w 0x2a9c42087dc915f 0x1f7640f8625151e 0x210616e80811125 0x183c26f81670c51) (w 0x24c649887568c53 0x552314c31f0c51 0x26c471814d113a 0xa2416b8374913b))) (q (q (w 0x250601b87b091c7 0x51a4a1c7330b75 0x17c20a3c31d0672 0xce621785a9045a) (w 0x2b924a4c23f13f9 0x1eca4b8c60f09be 0x262e2cb847b070a 0x3443e282f30c8e)) (q (w 0x2b624d9c60f0f42 0x3443e282f31316 0x262e268860f0f42 0x34414749c98ae6) (w 0x11ea147c60f08f6 0x2ba1fbc55107ee 0xce445640af951e 0xce62e1861d111a)))))) (q (q (q (q (q (w 0x22b63ce84f702fd 0x262c3fb84f71445 0x2bb2456c4d1115a 0x293c61689d989ee) (w 0x29b231fc63f115a 0x1b52456c9f71392 0x1e7236ac4d1093e 0x27263fb8a4f1316)) (q (w 0x169c31f88ad0daa 0x134440989c88c7f 0x25945ef463f8c7e 0x161c22688328dab) (w 0xd1457e48138512 0x20422683d69067 0x15ac41d84a3074a 0x132426d8b449393))) (q (q (w 0x1b540ba834093d3 0x1f1a1a0c60f09a2 0x134430788230262 0x27f64cb89c08dab) (w 0x118c4cb89bd137d 0x140c4734a35893e 0x127c60548e789a2 0x297e25189bc9487)) (q (w 0x2592521c4d11485 0xe4c5aa4a738386 0x28b61688a2c94fb 0x10fa4d4c5011351) (w 0xdc3d2409f813e 0x1a9631286a49527 0x1ee254dc6290f15 0xdc3d34aa78c52)))) (q (q (q (w 0x1f7431487c29577 0x2b0617987c48fbb 0x24ee3d080d11275 0x15cc307851f0972) (w 0x128c23b4ae5831e 0x15cc307893a95f7 0x1e7a49dc4df031e 0x2a6c49d8629006e)) (q (w 0x2bf460c4a9b954e 0x1e74547835113a6 0x25bc4e9493b9276 0x183c32280370672) (w 0x250426f8a8f0c4a 0x11ac37b43399276 0x250631886cf1277 0xffc28f85211476))) (q (q (w 0xe6447b496f89d6 0x25bc3ca43998af6 0xe663078399185a 0x1d644b7c0eb15f5) (w 0x137c307839902be 0x274e1ae87c48733 0xfc3d087fb0799 0x57c4e988bd03c6)) (q (w 0xe642b9818f15ca 0x28fc49d439989d6 0x148428f83ff1277 0x13ac51d863113a7) (w 0xdc4b7875a954f 0x2a9c0af84df0c1e 0xce654d83390732 0x183c26f8c050c89))))) (q (q (q (q (w 0x137c57d43998c4a 0x183c0af876501d6 0xd9c135874c954f 0x191412682f309e6) (w 0x25bc16f859f057e 0x2ff44c9832b10ea 0xffc25c8a3f0dee 0x18c414e851f0a42)) (q (w 0x1e4c3f883550c1e 0x1fdc55d84eb154e 0xce654d83390732 0x2a4a07cc38f01f1) (w 0x1f8c4d287911366 0xa3a19cc4df0672 0x160460d428f871a 0x16843078319063a))) (q (q (w 0xc943cf431d9096 0x137c425828f063a 0x9742f8431d8672 0xe6629083670882) (w 0x13ce5a68b310f61 0xe640af88490eb5 0xbcc2d086510b62 0xa3c27984eb1096)) (q (w 0xce418e84df006e 0xe6613d821a863b 0xc74549828f0671 0x312c0ee428f89be) (w 0xc945de431d83c6 0x13ce2518af48673 0x212e07882cf0d21 0x25be28b8c53051d)))) (q (q (q (w 0x24a41ff893b0a41 0x1d64549c15f1367 0x19a43ce89111092 0x145c147847d0c62) (w 0x1c824b7c96f0f2e 0x2a6e0b289c3129e 0x1e0255dca2f136d 0x1eec179859f1636)) (q (w 0x11ac4db4ae585be 0x2c6e27589d295fb 0x19dc3188a450f7a 0x261a598c517051e) (w 0x183c19c879f01ee 0x194572433989be 0xce414e818f0f8a 0x21243ae8b3102b2))) (q (q (w 0x19dc52287b909d6 0x25bc28b828f0c62 0xce602e818a80cb 0x1562572c05d1211) (w 0x5845004b55873a 0x18c44db851f0a3a 0x28ec4024b6580ca 0x101c201853c9777)) (q (w 0x148c46c8448977b 0xf944db87030316 0x2eec5b247038d82 0x2d9628b828f0cd2) (w 0x15bc51b801f1249 0xbec0a487ff03ea 0x2496318829d0f8a 0x1d545e1c26b12f9))))))) (q (q (q (q (q (q (w 0x61c332814502ca 0x1ec419280f713de 0x2d92492c60f124a 0x3ec4924b6588d6) (w 0x10743b7848501fa 0x147c2908a3f0972 0x21244b7857300ca 0x2d9428b828f0cd2)) (q (w 0x3dc1928986924b 0x2d524c3c4df0c1e 0x261c0a487670b66 0x24940ac815f0ede) (w 0x25bc2b9806516ca 0x145c14786691092 0x10041fe87b28293 0x2ef44c3851d0eb6))) (q (q (w 0x5241ff815902be 0x21244b7857300ca 0x43c4f289fe8293 0x15cc381805d14ca) (w 0x63c4e387b08e07 0x150a3d9c60f030e 0x2aec291840107fa 0x20140af87030f66)) (q (w 0x13ac27484e50ede 0xa3c31886690292 0x25bc2b980650a2e 0x2bf428f41499092) (w 0x57c51f84eb0c62 0x19a43fb88490eca 0x1943f88517051e 0x2a9c1ff47038292)))) (q (q (q (w 0x19a43fb84eb0e06 0x5240328517051e 0x145c33b828e80cb 0x194412585b88293) (w 0x1ece07584748e07 0x113c53649258946 0x137c3d9444f88b6 0x1ece032838d0946)) (q (w 0x25e432481371521 0x119c2a4860515aa 0xe3430785a10b02 0x5743a284df12df) (w 0x1943d981490eba 0x1e720a4cb3102b2 0x18c43cb86691276 0xfb24f2c517051e))) (q (q (w 0x62c0c386cf00ba 0x12141c6880301fa 0x28fc20e86b30ede 0x246c4db87150e36) (w 0x2eec1ff85210c62 0x279428f866908d6 0x1ecc0328517051e 0x1076290851f07fe)) (q (w 0x3dc17982a70491 0x181456a89bb01a2 0x16044018549030e 0x18c42d084df071a) (w 0x1074275853b0c1e 0x9ec44e424980ca 0x1c561c68b98883b 0x58439e815912dd))))) (q (q (q (q (w 0x1943d9815f09be 0x6c20a4c1490492 0x26ec07a80f7064e 0x200c2a4860515aa) (w 0x183c2d084df071a 0x1960a4856b00ca 0x52640280090ff1 0x2d82124c0f10621)) (q (w 0x1ece16a83118946 0xf6248dc6771639 0xe3425180810b0a 0x279626f8b4c92df) (w 0xc424ffc0190f19 0xbcc469431182b2 0x2d34334893f0972 0x26fa469c5a10c4a))) (q (q (w 0x19a43ee44db89b6 0xb5458981188fbb 0x1ece0b187b2927f 0x19343ee4aa780ca) (w 0x354069868e8fbb 0x2bf633b86289577 0x18a2589caa70eba 0x291631887c3148a)) (q (w 0x183c58ecc0514d5 0x2d5628f84b91663 0x18c45aa89d30edd 0x15624e9caa70ed2) (w 0x23043b74b5588fe 0x274e55389d309d6 0xa8c15080230799 0x2d8626f8b30879b)))) (q (q (q (w 0xe7c1e6c3590799 0xf325b2c4850caa 0x1dbc5b286550086 0x7143ad876716c2) (w 0x10e5538b1313a6 0x10c2758b310edd 0x2a9c03284df10f6 0xffc49d8a448087)) (q (w 0x18c45dd85210a3e 0xb9c30543cd8fba 0xcac32f85c50436 0x1f3c1798539141a) (w 0x183c3348a6b169a 0x18940218aa7038a 0xf3428f84b90c3a 0x1f3e0df87568a73))) (q (q (w 0xc5648481950629 0x25023eec0990e6d 0x2eec28f852107fe 0xcbc2dc493b8a72) (w 0x1ccc37b89931546 0x14e43ff8a3f188e 0x147c1ff893b0ff2 0x71431883cd0a42)) (q (w 0x179c3de43cd954e 0x16e646083cc8a73 0x11fc5aa8b4f0ab9 0x96a37bc6c50e5e) (w 0x9d41a685c70142 0x14f43fb81a10386 0x101c0bf89c10b0e 0x19429184b90806)))))) (q (q (q (q (q (w 0xfec1e684eb09c6 0xabe1c682ae84b7 0xa2c03f81650fee 0xff43aa853d0b0e) (w 0x96c22084450802 0x11f42dc88050dee 0x13ac55381c500ca 0x96e1e684e509d2)) (q (w 0x13ac12d885f0ffd 0x2a9c0e283cd09c6 0x262433b88e284b7 0x21ec12d43cd8632) (w 0xd1c42b425b80ca 0xb4418f888087fb 0x564139431f82b2 0x19c2f089f8888b))) (q (q (w 0x38c396807312c6 0x11145458bfd01ea 0xc7c3a284df0516 0x57c0ac80650c1e) (w 0x10e021825b02ba 0x26dc2f985b11545 0x148428f83ff0882 0x1ce2758a3f1776)) (q (w 0x200a12dcad50a91 0x3c43be431f871a 0x15b43dc42db85b6 0x297c00944458f76) (w 0x22bc1ea842d076a 0xe34251808112de 0x204c2e785ec8b73 0x207c0e1896517ba)))) (q (q (q (w 0x20444982890cee 0xb54021856b088a 0x19423e85b900ca 0x1ca2dcc0430ad6) (w 0x207c1bb8c3902b2 0x111416882890cee 0x10c2b580650c62 0xb04539843080e7)) (q (w 0xdde1688677066e 0x28fc28f83ff136d 0x9cc4bc443189d6 0x5640ae874509be) (w 0x27943e1846b0862 0x18241bb87bd0eba 0x29742a486010c0a 0x16e403985a1071a))) (q (q (w 0x15ac032860f0c62 0x22bc26d40738086 0x1e143968a591736 0xb6c5f688411686) (w 0xb5426684a30102 0x282c3e142db8392 0x15ac16d81c5079a 0x1940398b070086)) (q (w 0x272c43b81c485b7 0x1cc16d83779152 0x1ce021856b00ca 0xb6e33486a5127d) (w 0x2be45258281036d 0x4641ec80df06fe 0x148425c84411736 0xb6c61c84eb0a3e))))) (q (q (q (q (w 0x204251856b1876 0x19402182d50622 0x19416a80810492 0x2c6a08cc0430ad6) (w 0x2d8461c84eb1476 0x46461f815f0c62 0xb22039c0730086 0x18243008c3503ce)) (q (w 0x19240688bea8233 0x137c302860f15aa 0x15241a3811883cf 0x183c1c68a5d1006) (w 0x1cc2d080430ad6 0x67c5b3407380ca 0x1e1404087cd1686 0x15ac0e282d5099a))) (q (q (w 0x19403981c90086 0x1cc1bb806510f6 0x10e021856b00ca 0x1e7a032c18703cd) (w 0xda039c7b91316 0x16d432941e78cea 0x1c8c3448249865e 0x1f1417a82fb0ade)) (q (w 0xb6e02187e70c62 0x160440180650a91 0xb6c3f185a1071a 0x24ac3c8860f0f4a) (w 0x196021828f120e 0x2d6458a88f31559 0xa4430782cf01e2 0xe342c0825a851f)))) (q (q (q (w 0x28da12dc60f0b42 0x15040ac8c07080a 0x27bc3f18987030e 0x183c19280f704b6) (w 0xb6e02187630f22 0x3dc0b2825b130d 0x1e4416d805f0e96 0xc7a12dc0430ec6)) (q (w 0x6f442e87e3030e 0x1e443b1825b0086 0x19414784df0086 0x19602187e5185e) (w 0x29aa039c67500e5 0x1d3212dc79d0c7e 0xa3e33a87431316 0x1e2a16dcab707ed))) (q (q (w 0x5d403942fb82ea 0x19d43c18c2d05f6 0x2dd2039c06509a2 0xc462d0838d0b02) (w 0x118c188803700e5 0x11f40328675093e 0x1344307825a80e7 0x22b212dc7890cea)) (q (w 0x302c4cb8ab90b4e 0x96c0b782df0b3e 0x118c24f860f0f12 0x19d451184e30f06) (w 0xb0a12dc35509a2 0x1dc42ff86070222 0xd94179832b0c8a 0x604147826b06ce))))))))) (q (q (q (q (q (q (q (q (w 0x56433a84d10c1e 0x164c4c588468223 0xa3a0c0c6750c62 0xbcc1b3826b02e6) (w 0xb7c0c0859f0c8a 0x10c307825b0222 0x288c271878302b2 0x4461aa84d10cea)) (q (w 0x2dfa0c0c49f1379 0xdc088425b932e 0x118c1888c2d00e6 0x11f40328675093e) (w 0x19630789c6806f 0x10c48388e71469 0x4460ba878280e7 0x10c48386290f6d))) (q (q (w 0x10c4838341051f 0xc44039828e8623 0x10c424876280e7 0x96a178c2f10623) (w 0x60424f84631816 0xc44178867509a2 0x24ac05787ec84b7 0x3d423d40af8086)) (q (w 0x1dcc53142f1871e 0x3112188c557090a 0x56c18a868b01a6 0x1ddc0e38b390e96) (w 0x83c293431f90ea 0x15741cf839b063e 0xcb419786510622 0x11ea18fc1d50fce)))) (q (q (q (w 0x193c5aa4341878e 0x1d2c0688c1086ef 0xc7c02a807f0682 0xab21a0c2f106ee) (w 0x215c3bb887d01ca 0x2c82156c2cd171a 0x15403f874b02b6 0xddc1788341063e)) (q (w 0xcac15687a509be 0x42156c0430c1e 0x27a18fc44d08b2 0xfec5a283a7089a) (w 0x2dec2d886b50d8a 0x13bc0bf847f0ab2 0xec32a84e309e2 0x183c17888750eee))) (q (q (w 0xab402187e703aa 0x10c3f180af09be 0x1e0c36a89fc813f 0x134424f818108c6) (w 0x96c04f867511ce 0x2f62057c03700e6 0x15741cf846d041e 0xcb451d86510622)) (q (w 0x138c0ac8315065e 0x422107ca230f06 0xbd4443829f0902 0xab61b28361095a) (w 0x14c422e817f14d1 0x5640ad8ae71702 0x138c27884ef055a 0x83c33a84d10caa))))) (q (q (q (q (w 0x22c20bfc4d10cea 0x223c40882cd10fa 0x161c0c084631446 0x83e195867509a2) (w 0xd942d8825d15ed 0x1e0c27181590cae 0x7540bf820f1446 0xdc04f867509a2)) (q (w 0x2be039825b015e 0x6042318c0b1865 0x5fe33a84d1093e 0x96c01b809f015e) (w 0x15b40bf407380e6 0x1ce02180731076 0x27e07e839f0909 0x1532057c3fd0e6d))) (q (q (w 0x4662c285490232 0x5fe0d0834d0b42 0x183c26f838d0b0a 0x26b201bc03700e6) (w 0xdc02187e50cea 0x1ce3508476806f 0x60621a843902a5 0x5940c38bc30e95)) (q (w 0x1d8c0e2898700ca 0x10c01b87911092 0x21240e24065851e 0x196032887b006e) (w 0x2d142ec85d31899 0x72c20583d710f2 0x2044f48073075a 0x15ac30789c90946)))) (q (q (q (w 0x2c3c0e24073934a 0x10c03289a500e6 0x1cfc01b4043806e 0x79c02140658086) (w 0x183c415404380ca 0x10c01b85370aee 0x1fe453887da806f 0x86a021c797100a)) (q (w 0x18b44dc85631192 0x25745d886050c56 0x19619f86710b7a 0x1ce40384b90309) (w 0x2aac25c89af0f55 0x162c0a48801100e 0x5261a887bd0fb6 0x20120d0c8051112))) (q (q (w 0x63c52841498292 0x52403285750fe2 0x1f6c40287f90c46 0x1fe448c87f08293) (w 0x1920f3c7db100a 0x1f6c40286230afa 0x2c1c400420f8ff2 0x1e5c10787bd1556)) (q (w 0x1fe4402858b0292 0x79c2b980428293 0x5240d087aa8087 0x1e410c40438086) (w 0x68624d88148293 0x20143de833f0ba9 0x83e2b588d283cf 0x196c2d783130c85)))))) (q (q (q (q (q (w 0xafc2498349069e 0x15642ad839b0372 0x18340f3815f041e 0x188c2c680730c4a) (w 0x2e5c41341e7900a 0x162c3c0818f0f2e 0xa44498420f8ada 0x79c3f8820f0f56)) (q (w 0x6843f386230b1a 0x6863ed88050086 0x63c3de82d10f2d 0xe1437687ab1556) (w 0x162c2b687810da6 0x79c03987f083cf 0x68440088070972 0x1bfa039c0430fb6))) (q (q (w 0xf8c46c8b1f018e 0x179c3c382de83cf 0x79c224852109c6 0x1af438381bf03aa) (w 0xe8437786f50de2 0xf842ac855b008e 0x1cc2c683dd0416 0x1da40d08043100a)) (q (w 0xb4446987bc83cf 0x15c42b687970fe2 0x201403981e70ad6 0x10e3b481a10086) (w 0x10c0af85110a71 0x1f6c402876900e6 0x205424d87e68087 0x20143ed80430fce)))) (q (q (q (w 0x10e3ed880510c2 0x1ce3d58aab0f79 0x20720d0c1611229 0x283c5dd41e78b1a) (w 0x83e3ed80430c9a 0x86627c84c30a59 0x96e28184330a59 0x123a147c4c51619)) (q (w 0xdc3da42ad8bee 0xc46168887c85e3 0xb221a0c03d021d 0x189c4b8405180a2) (w 0x1dec1ba434f8cf2 0xc6433c81ab066e 0xb2c46182cb1432 0x267c35643198cf2))) (q (q (w 0xd3c24a89db162e 0x1f5c01887a086ef 0xc641bb87a30f1e 0x13ec2474031806e) (w 0xdde311849514fa 0xb6a1e3c6791485 0x16b43208ad90c0a 0xddc1e38393060e)) (q (w 0xc64018860d09a2 0x2a7c01b834f0cf2 0xb6e24d892e8063 0x122a147c4f5051d) (w 0x132c47843198bee 0x43400d8108869f 0xbfc17b8ac28037 0x287c51286c286ef))))) (q (q (q (q (w 0x119c14380c2878f 0xf3603e87428187 0x18f21ebc301183d 0xf8617983dd8b2e) (w 0xffc1f1c4bb07c9 0xccc51f84eb1252 0x57c36486bf0dae 0xfc020855c8667)) (q (w 0x280201fc773021a 0x3dc569404184c6 0xa6406743f78c2e 0x102e25c86ec87fb) (w 0x269a218c915002d 0xbf41514433852e 0x292c03b87cc8873 0x133416a81c903fa))) (q (q (w 0x120601b87a280ef 0x2d62245c40716f9 0x108c3554493859e 0x131626788d0892b) (w 0x1562266c4dd1249 0x14ba26dc55b1532 0x134c1fb44f58986 0x13ee23584be87ef)) (q (w 0xcf416445318e26 0x155e1488a128a73 0x11ea06dc4a101b5 0x3c4563456f8c2e) (w 0x164e06986828aeb 0x2a5a1b1c21506c5 0x1a4384459f842a 0x114c22f89c08b5b)))) (q (q (q (w 0x48c1c98b2308a7 0x11d40a2813f0cca 0x56c3aa84d301ee 0x21d439b445f82b2) (w 0x1fa414b821a8b5f 0x21c407187368b73 0x3dc3d845d5892e 0xcd401985d48bb3)) (q (w 0x13742658010866b 0x20c461c85408bab 0x125c1c287f7030e 0x299c61c4385866a) (w 0x17fe3078b348bcf 0x1764314c0d10549 0x91c15e45d9830e 0x1ffc15ec55d0ab2))) (q (q (w 0x106c402839b075e 0x18fc28783188c7f 0xbe426e84cb1382 0x14fc3d8859b0c72) (w 0x11d423c84b90c2e 0xe142f381870bb2 0x202218cc3350fee 0x125c1c283190bfe)) (q (w 0x8a411183668633 0x213c0e38736866b 0xb4414480dc870b 0x8c45d1830a8bcf) (w 0x1ec22f3c2d10bce 0x2ee22ffc1870dc6 0x138c217851f0176 0x48410d80a102aa))))))) (q (q (q (q (q (q (w 0x134c26e87ed1382 0x4ec0a284b30972 0xcdc0d8802b0066 0x79428f40bb805e) (w 0x5dc484818b03cb 0x1d5402f88d902ba 0x1fb44e0841b106e 0x12cc25c84d309ba)) (q (w 0x59c402880b028a 0x18fe11580371012 0x1fb419e867b06f1 0x1452320c79d163e) (w 0x2fc25a842f08a6 0xcf404c8155029a 0x38c39b86410eaa 0x8ac31f80d10066))) (q (q (w 0xbc2ff81670176 0x1f843d885e70f3a 0x17c44e87548177 0xc245568479093e) (w 0x1544e882310556 0x6e40ee81df04ba 0xcf44aa82bf1862 0x2ec1658617030e)) (q (w 0x6ac5fb42ab8f3a 0x114e1658c31149e 0x43c28ac05f1345 0x14540ef45e782b2) (w 0x281c1b482bf0372 0xaac22985e701a2 0xb2c30b81870f3a 0xc241c242ab8176)))) (q (q (q (w 0x68c19b887d057e 0x185c16582ab033a 0x117a05dc3190176 0x134c24f8acd0462) (w 0xb3407280ae8463 0x3f402b826c815f 0x1b1c35f868b0d9a 0x3961b383610482)) (q (w 0x1fb43d8849f08bd 0x6cc1b282f305fa 0xe344b542ab86be 0xb2e0ea86131862) (w 0x1e7416585470add 0x91419987ec8613 0xc240ee82ab159a 0xbdc17f88050356))) (q (q (w 0xbcc07b8a850f3a 0x61c59587b10c2e 0x1a22184c0371012 0xe1c15586e1048a) (w 0x299451781dd0a86 0x12e418487f7149e 0xbdc17f88050c6a 0xbcc07b8a850f3a)) (q (w 0x61c59587b10c2e 0x2ec3e180371012 0x1f42184c3190fc2 0x18da1b4c2cd1726) (w 0x1f8401b88090612 0x215c2d743098632 0x2a14179835f0656 0xb340ce81a3015e))))) (q (q (q (q (w 0x8c43f640af8c2e 0x594061423182be 0x78c02a805f0eaa 0x1e740d58233149e) (w 0x134c5664233830e 0x1e741658a4e870b 0x1fb417b83328597 0x8c41c2833506ce)) (q (w 0xb2c0ee8245100a 0x61c3ce82ab0b2e 0x8cc01b8809015e 0xc2407b87e1015e) (w 0x20240c38b2b0f62 0x1f8405d87c3006e 0x107c22440af8632 0x302118c5230a3e))) (q (q (w 0x59443a89c30fba 0xaae14883688467 0x270c39b80690465 0x59412e887508ce) (w 0x2bc3ce826b0eaa 0x1ec415580bb0f86 0xdc40481871656 0xc643f080bb0f86)) (q (w 0x2ee0368736815f 0x9ac0f18a4f0776 0x1d5404080550f3a 0x1f60c3802b00fa) (w 0x1f407584a310c5 0x51203ec0af0ede 0x29d2119c13d05d2 0x3ac0bc811303d2)))) (q (q (q (w 0x1f0c057876f05ba 0x47c05d41e980fa 0x2ee14e81b11016 0x2ec3d882d915e5) (w 0x2bc3b787c315de 0x44a05dc1e900fa 0x1dbc05d802b05a6 0x176403e87c3015e)) (q (w 0x1f0c057876f02da 0x3ac06d407d80fa 0x22741268b38815f 0xdf205dc099113e) (w 0x19bc4f040db89a6 0xaae2d58bce83d3 0x42165c06d0f19 0x45216cc99f0746))) (q (q (w 0xb6424840e781ce 0xb7658b89d50a12 0xba6228845d0fa5 0x2afa184c43306e9) (w 0x168c4b5431988b2 0xdf60ae810e86d3 0x17ba1c2c4dd08e5 0x282c3d843bb84ba)) (q (w 0x18744c844498eea 0x10342658c0288a3 0x2a4010810e881b 0x16944b5402180b6) (w 0x114e45c84808153 0x117632485d10c89 0xb22229c4530fa5 0x143c3e9445f84b2)))))) (q (q (q (q (q (w 0x59c3cf45158a12 0x16be24d88828a8f 0x2842232c4651611 0x2d6c24045d98c36) (w 0x119c2c38b108bcf 0x179e24b85e68bff 0x114e2298b170901 0x120428785e70901)) (q (w 0x14342ec445388a6 0x1c0c32a450d8b86 0x179e0b2894c8bb3 0xb8c31a8ba10ca1) (w 0x14ba31fc6550c72 0x173a206c533081a 0x14be2f785f50ce2 0x2cfa320c15f0c7d))) (q (q (w 0x20fc38046438c46 0x12d416c4645840a 0xe2424889d5019e 0x11dc2fe85f708ea) (w 0xe241c244b5892e 0x124424685f70a2a 0xb621c2c4970756 0x11435684af09ba)) (q (w 0x1e43c680df096a 0x218a022c499070a 0x126402284b581d6 0xc3607a830c808b) (w 0x1f4a324c4dd0a29 0x4940674657899e 0x19244218514824b 0x123c2598be28a2b)))) (q (q (q (w 0xe3c3c6848d05b2 0x11da324c515070a 0x192628a8649055a 0x145432482ad08f1) (w 0x196e10a86528c93 0x192458285150559 0x1456320851e855b 0x20fc35582ff0661)) (q (w 0x1b6c32a86510496 0x19ec26246418df2 0xab41c2830c898b 0xe1626588ee855b) (w 0xd62398035096d 0xdca324c4cb17a1 0x2a4418546658616 0xc3404681430cef))) (q (q (w 0x125c156467982e2 0x1a2642688be855b 0x199a32bc4c30cad 0x1c5a243c4870912) (w 0x164a244c4ad007e 0x8b411744ad81aa 0x17dc177422f85ca 0x116c2d642e58bf6)) (q (w 0xb24406814c85df 0xe1a2c9c2970242 0x2114242401f803e 0x112c27c8a268b5b) (w 0xe5404484188d4b 0x18841d687be8113 0x185429b8ac88da7 0x73c22f82068dab))))) (q (q (q (q (w 0x2ba400a42078c42 0xaa42a7854b0826 0x18bc175829512aa 0x14dc310860b05da) (w 0xad214ac6150522 0x6ac2a5823701c2 0xa4429b81cf0436 0x28ca175c2950c2a)) (q (w 0x81c162821b0552 0xbac14a86150522 0xad2175c6210a6e 0x18540d5854b046e) (w 0xbb4103821a85db 0xa4429b829505d6 0xa565238776840f 0x6bc2a7896d06fd))) (q (q (w 0x15942b181d10702 0x188410386150a6e 0xf3c24f829485d7 0xe0439c85490ba6) (w 0xe441c6885300fa 0xbac2d885bd0da6 0xa5610386150a6e 0xbae31083b30f7d)) (q (w 0xdfc1cb85bf0021 0x1cc4205863485db 0x15240d785970b42 0x86c45182ed0a9e) (w 0x159c2b181cf0daa 0x81c30a82910c42 0xea429b829505d6 0x3cc01c41af852a)))) (q (q (q (w 0x6be2bb81ae840f 0x152214ac25f03ad 0x1062176c6130726 0xa4416f4393805e) (w 0x4621cbc2c9057e 0x229a08cc38d0c26 0x194c12184270952 0x18c44eb835f0caa)) (q (w 0xbf431c8aab080e 0x130c2678a6c8767 0x45443a8a788827 0x117e42a84a302c6) (w 0x15a43c888f70f39 0x1e3c1d6857b0da2 0x152e3ac845f14ce 0xafc0ff829710d5))) (q (q (w 0x1dc16a808116ae 0x185c42540778afe 0x18562518ba48c17 0x12d20a4c4a30291) (w 0x2a2368c4a300da 0x5a054c613071a 0x21d408a8b0300f2 0x1e3236ac4a301d6)) (q (w 0xbf425a887500f2 0xdfc38646db8946 0x58403c83810eee 0x3ac43a86d5022a) (w 0x55a371c1590946 0x17ec4dc80a307e6 0xc7c25784b308f2 0x2c0c1c7857b07b2)))))))) (q (q (q (q (q (q (q (w 0x28e5cd84a301de 0xf52077c3891679 0xe3c03c80a3074a 0x21d4251857b0862) (w 0x182c36886db0dc6 0x5ac36a40a38c42 0x28e36880a3014a 0x117a03bc1c900ed)) (q (w 0x28c03b854b03a2 0xb8c5ce40778202 0x29613b86848147 0x18dc5b784071149) (w 0x109c31c84a90c72 0x15620abc6530caa 0x23320b5c183169e 0x60e0f48aed049e))) (q (q (w 0x2a920f4c61315b9 0x88c31b43f385a2 0x1942218c2ff06be 0x219222fc6550496) (w 0x19c441944af8cda 0x152e2828ad08967 0xc32368c617109d 0xa6c092430d81ee)) (q (w 0xa6e19d8310824b 0x20d20b9c1730dcd 0x160418c4311893e 0x19630e80648633) (w 0x20ba051c58b0145 0x34c152433b8b1a 0x9a410580408dab 0x82e50e83c68083)))) (q (q (q (w 0x190201fc56d007d 0x15b424442699476 0x12260718842878f 0x19063fe856d0fe9) (w 0xe4e2d183931781 0xda2039c58b00e5 0x13e451043698716 0x18ac4ec46e3898e)) (q (w 0x4745bf46e78cde 0xa2c2c746ed8ede 0x1bc617f8a948b1f 0x1cd41f284ef0bb1) (w 0x1bde1c086ac8deb 0x106237fc4a90c71 0x240a049c0930b56 0x23417745ab8aee))) (q (q (w 0x1c06071847685df 0x1f62234c4691505 0x2efc27f8703806e 0x126c38147178cea) (w 0x108c12b47178e2e 0x108420f865084af 0xa5c524821a8847 0xc4c4dd473f8c12)) (q (w 0x1dce01b879a8ee3 0x1dee122824b0abd 0x39a27ac4f909e9 0x134c57140e780f2) (w 0xa4416688de8efb 0x48c26384b68f07 0x1e162e88666898f 0x30a3c3c15d0ea5))))) (q (q (q (q (w 0x69c10047bf8116 0x1e603c87188f9b 0x1c66315850b0cc1 0x1f762b08c2903a5) (w 0x1c3a3f4c67113c1 0x18bc0f447f18996 0x2ba410d8a27052e 0x2a429b86211372)) (q (w 0x1e20f4c61306d2 0x1e607881151332 0x1e2078c31f07a1 0x224203cc4a302c6) (w 0x15b429e462f8522 0x121e2b084868ff3 0xce60848339021d 0x362132c265150d))) (q (q (w 0x57c084801b08da 0x30ec2ac45618d4e 0x17f4333873f0b62 0x1e340e38b491846) (w 0x6430e887506a2 0x8f42b0818b0906 0x287c3c487ab0d92 0x57c28f84e3144a)) (q (w 0x5942c745618aaa 0xfec0bb87d30e86 0x273c30284488b1f 0x15840d987a90656) (w 0xd3c2c783e50082 0x138c20f84e50882 0x1eac512851f0a46 0x1e8c3c4858702be)))) (q (q (q (w 0x18744ba441f855a 0x1cfc0e38b488893 0x1e9c00c86130f1a 0x1ea404f87570d1e) (w 0x91412588750892 0x1aac0d9823d0656 0x10623687ab0082 0x2a8407e87cf0f51)) (q (w 0x29c2cb898d021a 0x12942dd83670c6e 0x104170820905ee 0x57c28c8a010de2) (w 0x1ccc32687890d7a 0x1eac25e84bb0df2 0xa5c03386888083 0x845a48c230e86))) (q (q (w 0x25c00c878d038e 0xd4434f80fd0316 0x19c3d9875a80cf 0x13a41f2851b09c6) (w 0x21d425e87ab0976 0xab43d184530f5e 0x18dc3ab898c80cf 0xd5c13185bb037e)) (q (w 0x18c37880850156 0x6c06c8007012e 0x1934033810d0212 0x1adc35186970a36) (w 0xf9434d869f172a 0x12ec27486f90e66 0x1ecc3ad87ab097a 0x1e242718a2b0f3e)))))) (q (q (q (q (q (w 0x114c3d782ad0f46 0x59415787a6800f 0x1d0c3ab807f08ce 0x1aac1318243047e) (w 0xd8412e82ff05ee 0x161c3d5800706ca 0x13a428d84bd0976 0xab43d18a2b0f3e)) (q (w 0x114c3d7878909c6 0x18144e740078aaa 0x1c1a887a90eea 0xf92003c78909c6) (w 0x12f425d87ab0082 0xab43d184530f5e 0x168c08c40418882 0x106c54e87d31876))) (q (q (w 0x112429087a90082 0xd3c3d983510eb6 0x20425a40418f12 0x1b6c0d040678f12) (w 0x128c25a806d079a 0x1852042c4530f5e 0x36616980ab82da 0x19a08cc4631109)) (q (w 0x1e9406c879f010a 0x2042033c4a30232 0x5d424f840d098a 0x298431b40858cf6) (w 0x12ec31f40d98b36 0x13ac22f411989d6 0x826493865a82eb 0x1be4399816b1319)))) (q (q (q (w 0xba4465818282d7 0x19bc2de86e70cc6 0x98e3378a228307 0x2612157c4d30ef1) (w 0x1bac00f42e18d82 0x9dc5028a370672 0x164c0e6821a85d3 0xe620e6c3470592)) (q (w 0xcd431b4399850e 0xccc25d8269079b 0x28fc32a851f07fe 0x13ac0af88b702ea) (w 0x1ccc27585d88667 0x15543d58a3f0df2 0x7143d784bd0976 0x1ebc3d585150202))) (q (q (w 0x10362758101038a 0x28e31a80a30c71 0x4140e081db0f11 0x121401d83f90d72) (w 0x1e3411082250db2 0x1794181833104ae 0x1eac17982e304d2 0x21d432a81590f3e)) (q (w 0x88c0e081da8443 0x1b6435f86b9044e 0x2b2a0e0c3310dae 0x7840c38bf50c26) (w 0xfb20edc78903b6 0x1acc2ce81910ae6 0x1b3436587110d06 0x6e42bd88f683c3))))) (q (q (q (q (w 0x8140f0826f03b6 0x121407e81050382 0x18dc2cb846d04ae 0x12e425d84bd0442) (w 0x1d0c0ba86550146 0x10342aa84eb02ba 0x7143d787ab0666 0x229c20487890202)) (q (w 0x195405184bb097a 0x13ac1998a4702ea 0x7143d785550f56 0x442082c7b10202) (w 0xa644ff41118cf6 0x149c0e882c30d16 0x4443cf839705be 0x1de43d38bf501b2))) (q (q (w 0xcac08086210f56 0x15f40e485528383 0x16c424280fd0382 0x195432882570656) (w 0x7143d7862108da 0x106c32b84f10202 0x76e08887a48383 0x236a0f0c08b121d)) (q (w 0x14b43d384e30d26 0x118c24f8169055e 0x1ebc2aa81db0f3e 0x1e940e08101038a) (w 0x1ec408287a509a6 0x7062fe873e820b 0x4140edc2ad0f45 0x37c0e8878c820b)))) (q (q (q (w 0xcf40bd889b057e 0x1e7a0bdc2d30942 0x5bc0bd822180ee 0x114c3d781050eb6) (w 0x5243c6416f8f4a 0xb0c15f829903a2 0x13ac31086550656 0x1ec4022816f0f46)) (q (w 0x884082875b05a6 0x1d6c02284810f5e 0xa645a44045820a 0x2d22082c1c9008a) (w 0x7242bf86d30c12 0x1ec53f4149808a 0x4140a4878d033e 0x216a082c1c90426))) (q (q (w 0xd240e4857f11ca 0x1642082c045020a 0x16f43268b770c12 0x1142bd835505be) (w 0x60c3d24149820a 0x9dc242815f09c6 0x30c119416f81fa 0x1f4c043807509ba)) (q (w 0x21d41a781650f1a 0x28241868c130e86 0x4143c4848106aa 0xa645da40c3808a) (w 0x1740c8878d03be 0x11b40b780c30032 0x5241cd83a5075a 0x18843ad82df0af6))))))) (q (q (q (q (q (w 0x1e242b98355008a 0x1eba061c1050f46 0x1de061848100ee 0x1e7c032c57b00c9) (w 0x22ea03bc04500ee 0x2a4309821b119a 0x1142bb85cb0a6e 0xd4415680770f4e)) (q (w 0x5a406d4045808a 0x30e32a84e300ef 0xbbc2fe80930399 0x1e3440883110712) (w 0x5a457180db04b6 0x30c19584d310ea 0xb2a061c49f08c6 0x58c25184b501ce))) (q (q (w 0x5263ad810590ea 0x1ebc3d187ab0666 0x36a0b7c2ad0902 0x5a423183111022) (w 0x5bc3d280c30bee 0x5be24f877c8187 0x175c3ab82ed0f4d 0x19842d885d10b86)) (q (w 0x30d40dc860716a2 0x75416f83970b22 0x40430e834f083e 0x1143d484530f5e) (w 0x1e943d8835106aa 0x181c5468b5082f7 0xb7c1cb85910372 0x1ea4080861d03aa)))) (q (q (q (w 0x1140a4835106aa 0x1c0c1c0c30f62 0x1ec40a4817b0a32 0x1a0bdc7a50186) (w 0x5ec2b8841f0a32 0x30c3d880450f52 0x114c3d787a50292 0x1042b88182800f)) (q (w 0x1ea40af80070a3e 0x1ec402287a50292 0x250c2ad40078186 0x2a740dc86f90b3e) (w 0x1040ea8571072e 0xd4430e83550f56 0x147c25d83ff0f62 0x1ea422987af0a42))) (q (q (w 0x40400384e3008a 0x30c3d2814902be 0x8fc121855e800f 0x98a020c77b06ca) (w 0x1c06187b109a6 0x1c06187b10a0a 0x12f4407851c800f 0x52630384868187)) (q (w 0x253a0bdc0070a8d 0x1e9a0c1c28d08ce 0x34401185410e1e 0x1d0c0ae8b1f05d2) (w 0xfe43c485710306 0x1143d480190f1a 0x12f425c80070f3e 0x1ebc082875b10ea))))) (q (q (q (w 0xbbc33c41cd88a6 0x2c7c22c87430427 0x2c1a787890fa6 0x22cc3d8861d0b2a) (w 0x1a3c50483e50836 0x1eac04f846d039a 0x1c3cf80450f52 0x12ec25e84b902f6)) (q (w 0x114c3d781050eb6 0x11630e85948017 0x2c27184eb0f62 0x2712005c0070f3e) (w 0x18744c8828511ae 0x1e7c27184eb0f62 0x114c3d7817b000e 0x1143cf41058016))) (q (q (w 0x4641344045800e 0x1eac21180c30c72 0x147422987af000e 0x1d0c26e82128233) (w 0x1f4c033875b02ba 0x19c425980450e32 0x110408c87b10c3a 0x2c082851f0a3a)) (q (w 0x5ec003879f067a 0x704161400b83b6 0x1ec3e640458536 0x1c042879e80cf) (w 0x3c00b0f4a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,307042075775556673538286297134),(3,1474612),(4,140204712976574),(6,387322213545590788),(8,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,17593863946245),(15,178125984538633),(16,2951623180726640427013),(19,9445881489759759958185),(22,990895282853200005),(23,98967322140813),(24,16980385985),(26,5071206582755589413972393998852230),(27,2072663),(31,463926289104052231),(32,3837386676580475330592),(33,8456593494),(34,9076829514695391510697),(40,1107994922492248199),(43,144128933447737351),(48,144297005627654915935194551739055584886788),(50,17114652865),(51,8560320675682782093445),(56,436884902143926289),(57,105565196886123),(59,15101313232),(60,138550613057660),(62,17047003262),(68,8707854109071897665669),(73,990906280989720749),(75,1216014784571498502),(79,463922444504342535),(81,4612100384781706362926),(82,119989097514885949637672964),(84,15504023725),(85,12953518233),(86,391835709247488007),(87,15101100185),(91,8707894634869595381927),(93,5152286701149666038394332562653319),(94,436884902009765913),(97,68725987065933),(98,9408911464060658778288),(108,68726456885293),(109,123709957996704),(110,106115490054320),(114,144294180247437264041709363694597931417604),(115,118757994471557),(119,127557846016136),(120,8043753302521682133125),(124,14765432965),(133,8486502177488550289568),(136,15101296833),(142,1153061707910340784),(146,12550570131),(161,1004423675800354956),(163,1148557009710751933),(164,631415012194254306317853589671),(171,38388006936220543641698364),(181,20937551978733947230556416123647606828),(183,1843333),(185,123708951216273),(186,69825498636335),(187,563003284902903825),(190,1153027619828400273),(191,76473561146694287958245545),(192,932354537024651418),(193,106113610686599),(194,15369732311),(197,1842020078028251140),(203,10773132750418941878293),(204,10773348923201055662084),(205,8412530502476195242009),(208,436884902009708561),(215,15504023733),(217,436884902143983641),(218,68726724976693),(222,463926292795170823),(223,1324083581899038726),(226,1139537711398584407),(235,4649056922773817245740),(236,999912929481719953),(240,936843840987472014),(242,1010191112170172821290177101856),(243,58830784634918),(244,1135034664950210684),(245,1148544363917623464),(246,2576175538225075449395465706487852),(250,463926291520200745),(251,468429891147309061),(257,15503909017),(259,7231938918596048126085),(260,314468205850231215118885445676),(261,14610384306913283522592),(262,137451705696443),(263,876630),(266,57181517373487),(267,135252682383529),(268,1013430327178821792),(269,12483674284),(271,292763115857379348),(279,12819341489),(280,12396648917279309037584),(284,122106193731489567527477280),(292,69825901109295),(299,8523472967),(301,8302025743848468627616),(306,562985690569449504),(307,14610298719827592028177),(308,38388006882170751916015677),(313,96218610139281),(315,391835709717291015),(319,999903581619511438),(321,139102986625172),(327,9445872500154771898583),(330,311992928832496105195600969769),(341,1153049061714428077),(347,101167217877125),(348,572010485164728400),(349,4612122903329531928601),(350,311992930271522297926566494252),(351,12752191654),(355,135252682408117),(364,119861197504711),(365,1153045214095073440),(366,139104731463895),(368,3911115110478942609412),(370,140204176105638),(373,1044962122311327879),(375,112710680453255),(376,139102583783488),(381,1013402285940146216),(386,139103322169492),(387,981902380337037398),(388,9445602264933595545779),(389,12953559214),(390,10000318516),(393,16980091054),(394,3837377660033156980741),(395,140203706294494),(396,140752857964720),(398,88859885123836129285840932),(399,14631444613),(410,59927746158624),(411,12953575596),(412,15089828488004130512916),(413,4095636594410358423596),(416,144128933514870791),(419,1564844),(420,17114325164),(421,140202632241312),(423,2089179),(433,3837386673831360716832),(436,134155922612429),(437,120958896832659),(443,2576175536713622981926657024565294),(446,436862909092601864),(447,108311694327940),(448,109411205955716),(449,124804368744580),(450,16779034843),(456,1044961022799421573),(457,69219120677191388044361896),(459,9076662879858434818200),(460,12483698833),(473,4686036000755103023157),(474,1035945575865442438),(475,123709823844559),(476,17114652897),(477,1071986469257216049),(479,17114833127),(481,68726255222829),(482,55528894136325),(483,17614360282420730606039432969257631748),(484,32947139744644019507281964),(486,562985691576115232),(491,68723033874473),(493,184724061036560),(494,130300517253180),(496,130304812490844),(497,123315045764145496264917068),(498,1837526928123871308),(500,112709740839044),(503,113809252466820),(505,1107991623152033961),(506,120406322233476),(507,15101255861),(510,10335977619),(511,53332622811168),(517,13154820189),(519,1153052362061488304),(521,1013431426019033128),(522,1098999269115986061),(526,628941247698933842577433174152),(529,8523489359),(530,1747409850968719364),(532,38387453479846891496267846),(533,15369732312),(536,68723839320109),(537,12953477297),(540,68723839246356),(546,1035953271506542656),(549,1013430876934627488),(551,981899629007347752),(552,140202632290476),(555,4564091872698032134110991675965480),(558,9335178535360335151292),(559,8523595823),(562,1153061707440652433),(564,8301823051074750234764),(567,213861253431317),(580,120960776249491),(581,4021867642411983519822),(585,99517749035161),(586,262472003637472711597468532780),(594,12483698857),(598,1769943792292634630),(599,140204712779969),(601,17114456257),(610,1013428677173059744),(611,137454054785243),(614,13758922905),(621,12027772589199155970126),(633,15369183380),(634,1153045214363582624),(637,1567305453124902988),(646,140204712845519),(650,314474552821496191459587948569),(659,14905541226988472623148),(663,584377824726676274136057512110),(664,1824010631885021260),(668,135252883685542),(677,140202699489376),(678,1062977070777794724),(683,1148555360309362869),(692,140203236311206),(695,120959433875604),(698,846777897163571353),(700,127008962560169),(708,864790645398552640),(714,140204243140801),(718,1639370194458083372),(719,468430990457823264),(725,9003051565393433100421),(726,88859885128365020432351272),(727,15101255878),(732,1107991623554678956),(733,1648386740299874350),(742,1148555360443424943),(743,1144045712428351662),(746,14832746629),(748,1648387289451839566),(754,990895282853126277),(755,14899576977),(756,454899300049461268),(767,140753461649553),(773,16510263449),(788,9999654948),(791,118209849499814),(797,563005484933161020),(800,1135033565236396137),(801,118209849376915),(802,110016935620930912435929147),(803,1153060608667254972),(804,120407261872268),(805,1842007436194955310),(813,572017632795746351),(818,7121298997547969659040),(827,7674714833305843409036),(831,1139531663681945745),(832,127006345150599),(834,218254266122244),(835,15503605935),(837,222652312633348),(838,3318039),(839,224851335888900),(840,1108019661101244564),(841,68726255263789),(844,3318025),(846,3318031),(848,1008890439170834528),(849,3252501),(850,623989790105423748993664680060),(852,1581237),(853,32039854985043497118449708),(854,14497276102),(855,3252517),(859,3252519),(863,1769972931565568044),(864,1751958535203831884),(865,1783483730447679532),(866,1769972933713313868),(867,1819512527466643500),(868,1842030525603495980),(871,468430992605569056),(872,103366442524819),(873,127558852821127),(874,29139474259987),(878,134155184218260),(879,1044958823105216708),(881,140752589643984),(882,3252549),(883,140203236532443),(884,3318085),(886,633895425855351596469057470488),(888,562985690569318417),(889,3318087),(890,123315119551124539479539788),(891,972895726811005060),(892,1824016129241759820),(893,1783483732595425356),(894,3911115114877123395602),(895,68725852823612),(896,134155184308371),(897,139103657705574),(900,7674566190327542120583),(901,3318097),(902,1040455223477846212),(903,15369732244),(905,3318109),(906,125908846583956),(907,139103657795686),(908,1153061708849963198),(910,80273342496875),(911,1148553160883421371),(912,756685010740740136),(914,1026900988382969956),(918,864771401797632064),(920,1134987379439861884),(923,1143994578694602878),(924,963850593599782998),(925,1035908187637710950),(931,571992889958408224),(936,139103590686896),(939,60480052568102),(943,684627416702812184),(949,140200685912217),(952,139105000063150),(953,92367298945064),(955,1008886589873487968),(956,15369773276),(959,15369691343),(960,59380540940324),(961,1098977826223325317),(962,77682892875752679025655998),(963,9297807599672186118169),(972,32040297616812779986280454),(976,55528894308372),(982,140200686010521),(991,95118494408840),(994,55529364168745),(995,139103322177684),(996,140203236368577),(997,604183654732200676539210301577),(1000,101167217918126),(1006,591805464962388550286618984615),(1012,9408884439712974512304),(1015,126459138875433),(1016,15369724052),(1017,468396903785209861),(1020,59380540940356),(1021,468400752277233669),(1025,139103590449316),(1029,779213455983067284),(1035,846776246486589580),(1036,122060287959247),(1037,134154915315845),(1040,1144045712428294318),(1041,9408979022453115945148),(1042,1153061707843354796),(1044,17114267826),(1046,101709120864280),(1051,932341890627543180),(1052,122060287959175),(1053,1035953273654026336),(1054,101165338624136),(1055,69825297096763),(1057,120960776249492),(1060,2072729),(1064,1153060609606779068),(1065,15504023716),(1067,104465954054279),(1068,88255422209536210590040068),(1070,3837386660635610390535),(1072,17114521753),(1075,101715093651496),(1076,122602056712224),(1078,1153060607593390268),(1079,9408979019704269529184),(1080,14497276039),(1081,1212563),(1082,147),(1084,1071984270166769830),(1087,972883633122779284),(1091,257522056869069612493459275812),(1093,135252078354585),(1094,1153061709319880876),(1097,869295894495019144),(1098,14497194132),(1099,68723436593188),(1100,574469467454236214166309511188),(1102,5152286701149666042906179533938824),(1103,76775054650753708889211022),(1104,127558718603428),(1107,33551602663466231273193518),(1109,743151116342337574),(1113,69825901371471),(1114,15905824828),(1115,572025876515348512),(1116,16980336855),(1118,3837377660034230853670),(1119,1148555359906676908),(1122,11073396756),(1123,140750441873568),(1124,77380034150470326601253037),(1126,140204578291884),(1127,562985691106377760),(1130,73753035317191155203473533),(1132,436871705521209361),(1134,68725651382341),(1136,1098981675520925860),(1140,88512363921416),(1141,12685058222),(1142,864795044452089920),(1145,9002839869819446468756),(1146,139104999669933),(1147,8560329672983143260247),(1148,9408965512754617868478),(1149,121510397182038),(1150,3468379737510098706453),(1151,123708749963454),(1152,572008834085134369),(1154,292768063391211537),(1156,238708374114467845),(1157,1099003118413734036),(1158,7674638263316085088398),(1160,9371909852130196578344),(1161,1126035163149254803),(1163,1040437078246555688),(1165,9335115478366401601705),(1166,990912327162527892),(1167,999887088206897294),(1168,936844940499099784),(1169,8117414164280642797713),(1170,14765555865),(1171,38387490413869084560539692),(1172,4685909894469454929945),(1173,141304223744096),(1174,9445872500154570481824),(1177,1071953480082833553),(1178,1126004373065261234),(1179,1148524020201046182),(1180,1843415),(1182,990895284665188500),(1186,118760410620057),(1187,8449491592453157101716),(1188,32038895664264827327799312),(1189,127005942497415),(1191,936845490254913671),(1192,8449437547608159715461),(1193,135252279730351),(1195,12349390911),(1196,17114243225),(1197,1071978770998018193),(1198,140203236270257),(1199,1040455223477338247),(1200,532369834048249402894339637383),(1203,9445881518900173586611),(1204,12953518246),(1205,1099008066954502340),(1209,68010194749477172465172628),(1211,14905446628855839596585),(1213,68726255394893),(1214,3837138962656105013265),(1215,7231862348606625349765),(1216,8043699247229109936261),(1217,9002857885867424759941),(1222,32947139744651717431099436),(1223,7121271971551084273725),(1225,69825498669118),(1226,140199880671404),(1229,1482899),(1230,9408947493957323702462),(1232,9445881522747390746814),(1235,12953534641),(1236,1148557008704381135),(1237,124809201172684),(1239,14765711541),(1240,224305472905220),(1241,2576173060833618229673646769831961),(1242,571992890025566240),(1246,16980312269),(1247,981897982156210240),(1248,1144034165945630846),(1249,936845490254913669),(1250,1148524020469465248),(1254,140199880695953),(1255,1148555359436914878),(1258,16510599383),(1259,16912310332),(1262,118761685901510),(1263,8523227183),(1265,104465954103431),(1266,17114833125),(1267,2576128491365168170659189591752748),(1269,9445795929612371353662),(1270,81915763957768),(1271,1098981675319459988),(1272,1153061705292939440),(1273,140200686092464),(1274,14899929286),(1275,1026940575633997924),(1277,8523210791),(1280,3911115112128344326160),(1281,756686660008181800),(1282,342311506240749574),(1284,234198726703366148),(1285,8560329674632410701911),(1286,436884902144081945),(1287,1761375),(1290,17114579159),(1291,1153027620231151761),(1293,9445881521099733975212),(1294,8389484636),(1295,563000535318634528),(1298,68725651284027),(1299,1135026966690889852),(1300,15503966423),(1302,9445881489759759892649),(1303,468429892825489444),(1304,118210252128422),(1307,2804215865172004241414),(1308,8560329700476840444040),(1310,1843393),(1311,69825498570784),(1312,69825297129531),(1315,69826371133527),(1318,1044943978355630216),(1321,68726255132717),(1322,113809185407112),(1323,234199826416320516),(1324,108312969494662),(1325,120959635202182),(1326,125907236135081),(1330,3837377657284981891077),(1331,1892567),(1332,981897982155816976),(1333,1148557009576755388),(1334,981897982156013608),(1335,14905446628856040955950),(1339,633902378211985201893505482950),(1341,1108013067185807526),(1344,11678351515),(1346,1098981675319500948),(1348,135254427492559),(1351,140754603188429),(1352,936844940499099788),(1353,314474250590041287801958834201),(1354,292766964148019217),(1357,7674638260566366494760),(1358,57181517520975),(1364,1148553160413692102),(1365,68726725025845),(1367,9445881513400602067119),(1368,1153045214162182304),(1369,1035950524204638342),(1370,6198795139782940852264),(1373,1842001386330562566),(1374,1153060609606852828),(1376,103910627254313),(1377,314468810017979606455237853228),(1378,7674638263316085088392),(1383,815235105438089240),(1386,124809335308436),(1387,1035925232349929606),(1389,1153045214564909216),(1391,134155184308357),(1392,1153061707239112879),(1393,14765719685),(1394,238713322386694149),(1397,1148545463832297679),(1398,1153061709118496990),(1400,1153061707440578750),(1402,15369699476),(1405,134155183792276),(1406,2072769),(1407,129757943210148),(1408,8412679160296561352741),(1410,134154915782804),(1413,999917878962151559),(1415,15503630505),(1419,16980304077),(1420,118761685901447),(1422,140204713083100),(1423,436871705521192977),(1426,1153061706366836926),(1427,1071984270166909094),(1428,1013431976714764496),(1429,68723839246372),(1430,604183655912805809705442287764),(1431,923334691372802184),(1433,1071984268623061157),(1434,139104597246148),(1435,1475820599486753849348),(1437,32038674249289998237229062),(1440,15503335559),(1442,1008926177124515936),(1443,972878685320454279),(1444,17114218662),(1445,1139532215585407016),(1449,8117414164831204016276),(1453,14899937495),(1454,125906229469332),(1455,887310292400414868),(1457,123707407409300),(1460,1153060608801571021),(1461,59927410679853),(1462,32039854985043494433767428),(1464,1139532215585275928),(1465,1040435979876712614),(1468,16980312211),(1469,10847153946332009660422),(1470,3911142140323983638604),(1471,981897982155882520),(1473,68725651185709),(1474,828750302635262097),(1475,8707908163811694452869),(1476,122057469034656),(1477,69823350931503),(1478,12148088965),(1479,3910998008641085620268),(1480,12349464742),(1482,14610298741271156154444),(1485,14765203589),(1487,855787843787800717),(1491,127558852378790),(1492,1139534415548506272),(1493,1112492474403037317),(1494,1153060608197533870),(1495,828761848916770969),(1497,1099008066820260036),(1499,2804215876716876439558),(1504,15369609380),(1506,101165808427141),(1507,1112516666678870180),(1508,21103644626026186710647542845961977860),(1509,468430990793056263),(1513,262474421489161483201370275844),(1515,88255274473445787185610756),(1517,15089828479207433445385),(1520,4706088545150464891001835246321809),(1521,135800022007955),(1523,797194311400980488),(1524,486445941139087401),(1526,15503843494),(1527,122105418783588687511167017),(1529,1026913084218613784),(1536,1153049061848645807),(1539,486445391383175204),(1540,38387195225431508561436716),(1542,15503655084),(1543,436900846203306001),(1545,292756517445337105),(1547,8560226112736332939399),(1548,9408843893572164190248),(1552,127008492937414),(1554,544755279439118145865489973380),(1555,122060489080992),(1557,292756517445353489),(1558,126459139391593),(1559,1035951070872674400),(1566,9076599816266760175710),(1567,1035953268822188056),(1572,122106193731489567527501856),(1573,1324114368627269641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da005c4e90a39 0x8bc2f840858a0a 0xb0a082c5a70c8e 0x466169837b0866) (w 0xc1c29485250209 0x1b9c2de89a915da 0x2372082c6250012 0x1404183417b8806)) (q (w 0x1fcc50441c189ee 0x9601282e0839b 0x33a0edc5bd062d 0x26410d872505ce) (w 0x27da109c14d0136 0x84a110c34f0a26 0x5940458087026e 0x140c4fb412b8256))) (q (q (w 0x14244fb413789f2 0xd1c09542138a1e 0x2d421f412b8116 0x94c12c8053016b) (w 0x48c00981550762 0x5941b5813f0e4a 0x84c04d812b010e 0x4b40a74225811a)) (q (w 0x59410982250467 0x2d2109c09b011a 0x10b4060404b8096 0x964127804b00a6) (w 0x48c009815504a6 0x8cc1b5813f0e4a 0x4ac043808d02ca 0x93c05d404b8136)))) (q (q (q (w 0x132c48e405382ca 0x2cc0248932816b 0x2cc02980c08167 0x4dc11082130136) (w 0x2d44fb842f0876 0x12c04681650256 0x12c43a87248097 0xd1c0a6404b810e)) (q (w 0x22c025821b0242 0x4ac05a89f7013a 0x532025c08d02ca 0x1c9404c812702ca) (w 0xd1c043804b01c6 0x4e41fe404b8116 0x38c09e4053823e 0x47c025816500a6))) (q (q (w 0x14c071813a80a7 0x12e0258165023e 0x206a029c2910925 0x13e426340b381ea) (w 0x47c5f189d48177 0xbe431c412781c6 0x186c283848e8257 0x4e62678842826f)) (q (w 0x25fa109c3a7079d 0x7459b422180ea 0x8ce24b82dc844b 0x8fe1f28b95181d) (w 0x90e0a8843d0299 0xafa127c3090585 0x127c09c42598092 0x98e30580068273))))) (q (q (q (q (w 0xc0431b8227054d 0x269c185893c844f 0x1a137c16704f2 0x1914198429b8d52) (w 0x1e603c876c855b 0xabe32a898f0c71 0x1f52165c4b90e1d 0x10145db42dd806e)) (q (w 0x7d442e8c07163e 0x1f5c58087610e92 0x188c11942e78f1e 0xba601b87d68467) (w 0x1e042a08405003d 0xc0e2028a0485db 0x8e20f6c4bd03d9 0x309a11cc74714de))) (q (q (w 0xbfc36443098a16 0x66e0cd80068623 0x21e218bc8eb0289 0x1a42199c5bf075e) (w 0xd4c0a943af81ee 0x22c4ca41538136 0xdfa09dc1530276 0x11cc56f84b7019a)) (q (w 0xd4e25e863a819b 0xec61808b6b0c6d 0x1d142ff82730b9d 0x11da139c15902ba) (w 0x189c264860f006a 0xfb65a58850806b 0x13d42628ab114d9 0x12221fcc35505f6)))) (q (q (q (w 0x1a1fec4dd092e 0x47c12144038816 0x39c0368a6d0e42 0x3ac2518115112a) (w 0x102e45a85f08813 0x285c179830b0b8a 0xfb2206c28d0ce2 0x12bc312866d028e)) (q (w 0x1b3c5b641478c3a 0x30b404f815d062a 0x1e5423687410f26 0xe24416840d0726) (w 0x29b446384590f92 0x1e5c2598167069e 0x12f425d833f06aa 0x1e6c33886a9000e))) (q (q (w 0x16520a3c4b9028e 0x51e30e814709c6 0x1ab41fe813705b1 0x125c4388ae30e42) (w 0x4de25c81470f1e 0x1a0a3c5131831 0xa6455a43159306 0x5e43d68113178a)) (q (w 0xd543ac882d01d6 0xff64d389f287db 0x19da0ecc51303b1 0x11043a08a17011a) (w 0x29b428f851d02ba 0x19c42ca84b309c6 0x4dc1f6834f02ce 0x4de3ce861d067e)))))) (q (q (q (q (q (w 0x14cc29a85010825 0x10362fc847a87db 0xfb6231849f07d9 0xfb2209c5a50a5d) (w 0x4dc3c8867305f6 0xfe209bc3550f3a 0x1e6a17dc67b093e 0x49410d43ed95fa)) (q (w 0x28a46164125923e 0x171c092441f8efe 0x2744ad8a9b121a 0x1e440ae8741051a) (w 0x4961d1844d05f6 0x15b436b87230559 0x12ec45386c50d82 0x5d4523851f07fe))) (q (q (w 0x9fc54d42ad8caa 0x5743a0828d013a 0x195419582ad02b2 0x107c3c789110ee6) (w 0x19341aa87970eb2 0x106c09b82fb0f22 0x5b4204427f889a 0x9fc1f886550656)) (q (w 0x1e4409b864d1222 0x127440c441f85f6 0x143c13fc27f083e 0xa3408f8a9a883f) (w 0x5640ae87410486 0x1dcc32a82ad0656 0x113420d83550f2e 0x107c3c7827f09c6)))) (q (q (q (w 0x90e17d8791026e 0x1954156c32b0811 0x1d640b681370813 0xfc413f84e30486) (w 0x9fe1d189dc8487 0x5b413f89110811 0xbec3c8864d0946 0x225a13fc3f1026e)) (q (w 0x1a3c14d8645032a 0x1b5c391809f0662 0x1b1436083e5114e 0x195423683550f2e) (w 0x5d452384eb0186 0x102623581370ee6 0x1aac1048a290f29 0x148c28f840109ce))) (q (q (w 0x1e5c17c8167024a 0x106c204878f0a1e 0x90c31c86350452 0x1e4413f8759026e) (w 0x4961f6829b05f6 0x49c57188390e41 0x10243c7850f092e 0x1e4420d827f0eb2)) (q (w 0x49609284b905f6 0x1aaa093c57b164d 0x24440ba80c3107e 0x8a432687970f1e) (w 0x82609b86350c72 0x2d430b8b0514d9 0xbe4003830d02ce 0x1e5461684db124e))))) (q (q (q (q (w 0x9a42718a291072 0x2634362853b0dde 0xbcc09281370f2e 0x90e24b847d0452) (w 0x29b43c984cb0309 0x82412183fb0b32 0x1e4431a8639024a 0x13343ac418585f6)) (q (w 0x1afc38283db02ba 0x147441f824b0712 0x264c53686510a3e 0x4943cb84a709ce) (w 0x1e4431a86390452 0x1472104c13705f6 0x8240c2842309da 0x61609b82fb0f22))) (q (q (w 0x5743a0828d1535 0x11641c489250eb2 0x1d02104c2fb0f22 0x1d64390815d0306) (w 0x29b405a80eb01ea 0xbec3c8836b0412 0x1d62114c167024a 0x119c3a0815d0156)) (q (w 0x165c2f685ef06de 0xbcc185863704f2 0x1e542d8857b0452 0x13b44598a3f0ca2) (w 0x1e440c284b9026e 0x33c39040ab85f6 0x29b42fe806d0246 0x3ac1c48afb022a)))) (q (q (q (w 0x8a62518b9b124a 0x38c38085fd019d 0x192418d8094819f 0x2561f58167016a) (w 0x16c0c588710f1d 0x254068810f0212 0x1c840c1874102ba 0x2ac1f28123019e)) (q (w 0x1d643cb84bd0976 0xbec3c881670452 0x25609281850972 0xf4402783ab113d) (w 0x34419b810f00aa 0x225404982090e42 0x29b422c83890912 0x1d6409b864d012a))) (q (q (w 0x12e417d81670452 0x1e3a027c125030a 0x2b8c02740958812 0x8a43ac8095092e) (w 0x61425c81670156 0x13e09282fb0f22 0x189c28488390199 0x125c58b828314da)) (q (w 0x1dcc5a5860f0f1e 0x13e092804f0f36 0x31204ac3cd0a4d 0x109c290879108c6) (w 0x5ac2ac84210b62 0x2ae2cb864d0f2e 0x2ac05ac46d17a5 0x166412e8541032a))))))) (q (q (q (q (q (q (w 0x30b43fc83670b36 0xbf43c987970f2a 0x3161fb80068157 0xbf4066c0f7000d) (w 0x113c54d40cf8f16 0x496342805b0e82 0x1d0404681650e11 0x2e542908441014e)) (q (w 0xfec3cb825d024a 0x15407d803b07d6 0x3a60748006814f 0x147a092c50f14d9) (w 0x3dc18b416b8976 0x22404c872081ef 0xca41168237121a 0x19fc08f81210616))) (q (q (w 0x226046813d028a 0x4840a0822f0299 0x1c8404c80bf0732 0x2a4404480f501c6) (w 0xdc4004089811a 0x61619a8aaa8243 0x1a0cac321000d 0x67400341a98352)) (q (w 0x8261598006833b 0x1a116c2b7000d 0xac4003422f858e 0x9fe15a80068487) (w 0x1a158c817000d 0x38400340f381e6 0x3b6076800681c3 0x1a154c2a9000d)))) (q (q (q (w 0x185c00342b38c22 0xade16b8006856b 0x1a0d1c1a3000d 0xb3c00342c7859a) (w 0xa461488006859b 0x1a149c293000d 0x69400342cf861e 0x6ae0d58006834b)) (q (w 0x6c216bc29d05bd 0xa740db41b1853a 0xb7e1928006836f 0x1a17dc323000d) (w 0x1a44003430d91c2 0xc5e4768006861f 0x1a18dc8eb000d 0x2514003432192b2))) (q (q (w 0xc9647980068647 0x1a194c953000d 0x266c003433592a2 0xdbe3e5800686d7) (w 0x1a1e6c9ef000d 0x26bc00343db8fa2 0xfb64b9800687d7 0x1a1fbcb2d000d)) (q (w 0x2734003440196ba 0x107e52d80068813 0x1a210ca85000d 0x2eac003442d971a) (w 0x10ce4458006885f 0x1a10bc217000d 0x2b3c003443b8b12 0x11265878006887b))))) (q (q (q (q (w 0x1a227c947000d 0x2ebc0034453932a 0xe461c8800688e7 0x1a0e2c29d0389) (w 0x155c00344818aea 0x12263688006890f 0x1a017c29d005d 0xa7403944938ade)) (q (w 0xe4e14e839280e7 0x1a103c207000d 0x18bc00341af835e 0x12be3c180068943) (w 0x1a029c053000d 0xebc003407980f2 0x3e607c8006875f 0x1a09dc13b000d))) (q (q (w 0xa74044400781ee 0x11bc06484248113 0x3de29b85aa8193 0xa76185836d155d) (w 0xdb6179836d0815 0x114a205c97b0d55 0x28e2212c31b1246 0xb3c13f446f8936)) (q (w 0xbdc18842938526 0x4ec0a9831a859f 0x54e31c80788277 0x18e431b86ff0915) (w 0x19542188ac28623 0x18ac283865c896b 0x12ec4c644b78c36 0x18e431b88b3097a)))) (q (q (q (w 0x1fac49c87de898b 0xc449c82f0898f 0xbc411987d485e3 0x28f43f542f1898e) (w 0xbc401b84c78f82 0x130c4df42f1865e 0x180c10444cd899e 0x168c5d944db8bee)) (q (w 0x19c4516438b8716 0xbcc06e44ed8512 0x13d611a81b081bb 0x167227bc2fd11f5) (w 0x18e45558501880e 0x28fc355451985fa 0x14a602c81e28a4b 0x14b62c281a50a99))) (q (q (w 0x14d6338827906e9 0x14de2c0831f07b1 0x225c0da818f0a01 0x187408c4205840a) (w 0x466338816d068a 0x1ed20b6c2d3049d 0xc2c1bc41198232 0x93e338834502ce)) (q (w 0x1184592850b060d 0x18b418589348a03 0xcfc12789a7052e 0x34416582e6849f) (w 0x1d240ae8b1f0a3e 0xb9e3b0878f0ae2 0x5f417988b50539 0xcfc3388a170a02)))))) (q (q (q (q (q (w 0x5f4173829a82fb 0x2b8427182790faa 0xcfc3388a3d049e 0x5f403287d882fb) (w 0x8442e2888d0fbe 0x1ed408c8671049e 0x17144b383f28233 0x187408c84ed0616)) (q (w 0x4663da8671067e 0x1ed20bec0eb09e5 0x1b41c0424f89ee 0xb7213cc3d9079e) (w 0xa457a429d89a2 0xf9c1b483b48053 0x4c226821285cf 0x5c0ae88988427))) (q (q (w 0x1d7c3bb83cf08ce 0x2bd406880e30702 0x84c26984b902fa 0x160421584dd0996) (w 0xa429b4213871a 0xe3421584cb0426 0xd3c15c87548053 0x84e0ae874914d2)) (q (w 0x2dfc1a782b90edd 0x1fc2109c2130ec2 0x84c29143cf819a 0x124a109c49702fa) (w 0xa8a1ecc38d019a 0x1d5406888b304d2 0x129c25e834f0e1e 0x5743a78a690ea6)))) (q (q (q (w 0xf9e25c83d90a36 0x22cc11382690989 0x1c3c068834f0ede 0x2dfc3b384bd0976) (w 0xf641f3876d0ed2 0x12e40be853b0a36 0x119c22c844d0426 0x1dba134c0290882)) (q (w 0x2dfc29084eb069e 0x13ac3aa43e78ec2 0xd3c4888b1f0e92 0x12e438780d10a42) (w 0x119c109826907ce 0x125c2208459089a 0x1522134c17d0052 0xc7c4d588a109ea))) (q (q (w 0x16041c6861304d2 0x84c201844d08b2 0x119c2208029071a 0x1c3a109c44d08b2) (w 0x17c264815d13da 0x1d843c783070e92 0x125c0be8213006e 0x113422c84670052)) (q (w 0xcc0d880cc8427 0x7a431a84b90e1e 0x25ac05485970b42 0xe34309821310a6) (w 0xef42bc41e98b02 0x1c3a109c1e90052 0x61c31a84b90c52 0x9a62cb81e9034a))))) (q (q (q (q (w 0x3443a7822703d9 0x12e42908ad502ba 0xc7e15c84eb148e 0x1d240ae88690709) (w 0xc7e3028897063e 0x7b456a80d1044d 0x1d9c15c8a470996 0x26ac44b831f0ec2)) (q (w 0x5f430982690a92 0x119c22084970b02 0x84c1c6844d08b2 0x7a40d281870052) (w 0xc7e1a789be84d3 0x34416543bd85a2 0xbf421c82cb8c72 0x113422c83bd07cf))) (q (q (w 0x9a403e81e9034a 0xb2e16582a6877b 0xbcc18f8671004d 0x113422c83e70596) (w 0x1f40f481a5030e 0x197a013c3bd04d2 0x12e431a42698692 0xe121dec3d9063f)) (q (w 0x9cc416438589c6 0xe1421c852105a2 0xef4265870f01a2 0x174c2f0820104d2) (w 0x18144d585970bc6 0x9c5e388a10a9a 0x113422c84410b02 0x7a452e81d50796)))) (q (q (q (w 0x9e0148213071a 0x1d22109c7870ed9 0x84c01b876102ba 0xe34309817e84d3) (w 0xd3c404417f8b02 0x5fc3ef8a2709d6 0x110429185210972 0x9a40f4844d08b2)) (q (w 0xa424b8467004e 0x71c3bb402782fa 0x1edc144889300ce 0x1fc2033c5810872) (w 0xb443db417f81a2 0xf2c0bf843900ce 0x9c16e87eb168a 0x127c24b8459089a))) (q (q (w 0xb1c10041e98052 0x7a40d2852d0bc6 0xa41e58581071a 0x9c1e78b4483d3) (w 0xa424f8459089a 0xa8c17c8b8e84e7 0x138c32a822708be 0xd3c09181510fda)) (q (w 0x10e40ac87b7067a 0x17c139817f021e 0x5f43b187e70f22 0x1fac233874b168a) (w 0x1134013849705ba 0x9ce014849f08b2 0xe1626580e30e1d 0x9c5a2827303d2)))))))) (q (q (q (q (q (q (q (w 0xa424f8459089a 0x1bc1688066804f 0xe1438780f50eee 0x5fc21c87b70996) (w 0x127c24b82dd0fd6 0x19f2033c3cf0052 0x129410d8c010b9a 0x3342278293056e)) (q (w 0x127c24b82dd0c26 0xe345e38a5d0052 0x16040d288a10c0a 0x9ce0378c1683d3) (w 0x7a45a2429387de 0xa424f81a51782 0x38c1f741a580ce 0x1604013827301ea))) (q (q (w 0x19c42f941e9871a 0x1c3a15bc7b70512 0x165c0f483cf863e 0xe345e0854d168a) (w 0x125c16e87eb0b02 0x7a6014849f00ce 0x16042e183e7056d 0x125c16e87eb004e)) (q (w 0xade014849f034a 0x194c10d832b1269 0x18242d885c707b3 0x165c2a485ef0c0a) (w 0x38c38784b90c6a 0xf9c17987b70512 0x1fac30987ed0596 0x69452e849705ba)))) (q (q (q (w 0xfbc0c38029093e 0xe342c0802704e6 0xade15b81e9034e 0xc6614486710631) (w 0x14ba165c2fd0595 0xb2c3db828907e6 0xda42d186010c12 0x61c15b8b450716)) (q (w 0x184c03381a503d2 0xb743f580270b02 0x19e014849f092e 0xce0d88033079d) (w 0x1fac03385970b4a 0xa424f849705ba 0x7a61b882c0834b 0x15742f785eb0372))) (q (q (w 0xcdc1e9839b086e 0x18243008b870056 0x184c2c0838d0a92 0x6ec5c78652856f) (w 0x16c42e1855b0fda 0xadc0d8821d1666 0x25ac3f28c2f112e 0x16041c68613034a)) (q (w 0x1edc3c887e7004e 0x1fac03381870596 0xa424f849705ba 0xe3426e8392834b) (w 0x104a15bc067004e 0x3d40d88211050a 0x9c2c084cb0e1e 0x1fac03382cb0f6e))))) (q (q (q (q (w 0xadc5a2849705ba 0x694014849f030e 0x2a42cb8032834b 0xe3430981a512d6) (w 0x19c24b82dd0fd6 0x3092019c029093e 0x1ddc0b381230306 0x132c1c2870f01ea)) (q (w 0xb2c15387b705e6 0xe342a685a51782 0xb743f580330b02 0xa424f817f092e) (w 0x1c642e888f8834b 0x11b45e442a78692 0x63415387ed036a 0x5fc05681a50312))) (q (q (w 0x18146178bc70fce 0x15342d285971142 0x1f943ea8581071a 0x19c3c8803310a6) (w 0xb743f5817d0ec6 0x2b6014849f092e 0x5fe1e980490591 0x3d40718777074e)) (q (w 0x12e43db870f066e 0x2f1c01386351556 0x16942cb88a10c12 0x1fac2c0838d0a9a) (w 0x2b45a2849705ba 0xcc5e08029093e 0x1c7c050821a8067 0x2862e18513087e)))) (q (q (q (w 0x1814315838b1689 0x61c5f385ee815b 0x199c2a58bc10b46 0x171422941898b02) (w 0xf0405080ad0312 0x127c3c8861300aa 0x2352056c3490052 0x170c333841f0c0a)) (q (w 0xf4c02883b51566 0xa441a48c2f015a 0x16041c68613035e 0x125c16e87eb004e) (w 0xcc014849f00ce 0x16940d5854c815b 0x62430e80ac8313 0x2b61c685810066))) (q (q (w 0x15240c6c5970779 0x16041c686130c02 0x125c16e87eb0066 0x1faa0d2c029093e) (w 0x127c24b82dd031a 0xe5a0c6c0330052 0x17ac2fa82510fba 0xa6c33e8347031a)) (q (w 0xb740be8027035e 0xcc0c48067092e 0x127c056838d0b02 0x286a019c1a50052) (w 0x1e740a383490f0a 0x144c300899c80cf 0x61c1ee854c815b 0x16041c682cb05fa)))))) (q (q (q (q (q (w 0x1d8401b876d0972 0x6360be8029092e 0x132c33883190dd9 0xa242c0817d0c9a) (w 0x147c0ac82ae834b 0xa240d2876f09d6 0x1db40c6875d105a 0x125c0be8761006e)) (q (w 0x75425c80330052 0x18e416880dc831b 0x2f8410940dd8512 0x13ac505851f02b2) (w 0x37614480dd0fbe 0xcdc1688bc70089 0x16040be80dd00fa 0xcc0138029092e))) (q (q (w 0x27c2022c38d14ba 0x19c4144863d05e6 0x3742658a2681bb 0xc642fa811d0b2e) (w 0x9c2c080450ce2 0x246a022c2890972 0x9c2c080450b42 0x9d441083d2808b)) (q (w 0x19f42fa85eb03e2 0x2dc0f782c081bb 0x170c26e89aa816f 0xd2426580b70bde) (w 0x1534300860901ba 0x1604309854912d6 0xe3452e8027093e 0x2de014804509be)))) (q (q (q (w 0x289c13988750e61 0x37625c84b10c6a 0x132c51382cb137d 0x151430989130526) (w 0x168c0d3818701ba 0x137c02280b70b2e 0x3761c68581004e 0x4763ef89290f81)) (q (w 0x37430e807d0c6a 0x63401484b9092e 0x165c022803309be 0x4cc0c04045816e) (w 0x1ec01c83d3025a 0xe613988750706 0xd1c01c84cb1355 0x168c02288a108e2))) (q (q (w 0x16041c68a5d016e 0x22fa01cc0270052 0x132c4d585c30a26 0x21d44c08382808b) (w 0x84c14681830996 0x24a428f87c102b2 0x202205bc4b909d6 0xc7c3ef80b7008a)) (q (w 0x1db2022c605092e 0x165c2d280450c6a 0x2f0440188a10a9a 0x12e40198581071a) (w 0x7a2022c02902fa 0x182456b867d066e 0x15242f785eb0c02 0x2954134851e816f))))) (q (q (q (q (w 0x165c31a87df09d6 0x184c1d28437016e 0xac1e9800f005e 0x9c2c0838d0362) (w 0x12e40be8039092e 0x127c019804500fa 0x1140d885d50052 0x181c161402f8072)) (q (w 0x10d4228866705ae 0x18742658011086e 0xf4c173802f0692 0x184c0d8800f0056) (w 0x9c24b8581071a 0xe4022802902fa 0x196416b82c2801f 0x14e433e402f8ce2))) (q (q (w 0x17d43008609005e 0x8ac59987dd0a92 0x3c10880a90b4a 0x127c2c0838d0c26) (w 0x114014817d004e 0xf62007c4df0072 0x17ac30282510b62 0x165c17985490bea)) (q (w 0xbe25c86350c72 0x12e4017811d0ed9 0x15341f083cc805f 0x12e4017807d1012) (w 0xeea017c67d0312 0x6e42ad81dd0b62 0x18042b88347072e 0x1c0c2a481870f1e)))) (q (q (q (w 0xbc2d08803006e 0x6bc14d84010522 0x127c24b817d0c26 0xa42388033004e) (w 0xe342c0800f0312 0x2840288730805f 0x12c431a8a2710ea 0x12e430984870722)) (q (w 0x16040c483490522 0x2794007861d071a 0x168c2cb8027005e 0x138c09a813a8073) (w 0x1db43a9815f0a3e 0xbcc097863d0342 0x18142a28067079a 0x62430e864d0072))) (q (q (w 0xbc4f284710802 0xa401984b9001e 0x184c1c6817d0b02 0x9fa022c5a30b2e) (w 0x18f401c82f30a8a 0xa442cb80450f82 0xbc4f284710536 0x184c01484b9001e)) (q (w 0x132c2e689aa8053 0x1524302845309ba 0x16040c486130052 0xbc007861d071a) (w 0xa6028817e801f 0xbe3af837d002d 0x3442c088c51141 0x1160c386288073))))))) (q (q (q (q (q (q (w 0x38c1c183470051 0x169407a86090c02 0xe3401c80450a9a 0x3c38780270b02) (w 0x334007870e804f 0x5dc5ca4027804e 0x9dc55d40298a42 0x97454d40398672)) (q (w 0x1163cd878b119e 0x95402681db03a5 0x18741a8839702aa 0x5a4282864d026e) (w 0x3ac22b40518202 0xd3c0b480510eb2 0x14628284d310ea 0xb5c18d81a90799))) (q (q (w 0x17e430380f51052 0x7444e788cd0e42 0xd441cb8875039e 0x19e32681370c3a) (w 0x28941a984bb0d89 0x1cbc39a86bf059e 0x167c36786930b76 0x1e5c03387950eae)) (q (w 0x1d640af878f0ee6 0x6e43c580510f22 0x4dc30e8351072e 0xb5c06640a18c9a) (w 0x17e430386dd1052 0x29c39040a989ba 0x3d40878109119e 0x1dcc0af80d1019a)))) (q (q (q (w 0x110c01282a2814f 0x11438787410156 0x13741fd879705fa 0x11043b9851f0976) (w 0x21d4053815f0a42 0x4dc3c58147006e 0x14443c784e30c9a 0x121a012c0510f22)) (q (w 0xe2456a8025056a 0x21d405380a909ba 0x1d640a385110f1e 0x4dc3c580510f22) (w 0xb5c60640258c9a 0x50c20c831b046e 0x7443908091072a 0x11040538025039e))) (q (q (w 0x1e3c43a84dd0a42 0xe5c2718511028e 0x1d640af861d06a2 0x4dc3c580510f22) (w 0x15b405040258c9a 0x2df2022c0670f2a 0x1e5c6048223017a 0x16cc31c8637080e)) (q (w 0x118c03b40518ca2 0x138c275879100cf 0x56c01040778caa 0xbbc1fd8741088e) (w 0x86412d872114da 0x640b484d310ea 0x863c88463093e 0x25c01081ed1251))))) (q (q (q (q (w 0x149c34e870b0d16 0x11b401387930d26 0xe7c1ce87730f2e 0x8603b832d0656) (w 0x19a048c46301b5 0x291c3c8865109c6 0x15740138c2c80cf 0x11ac02882ff1676)) (q (w 0x19c3278021013e 0x15543cb832f065a 0xd82010c0770ee6 0xdb41bc4051812a) (w 0x19ec1fc406786f6 0x2563378af080ef 0x33204bc4d3076d 0x4e406880cf0546))) (q (q (w 0x1e3c3b9809714da 0x24203bc0771272 0x1de0b4807709f2 0x1da04bc5050a55) (w 0x192c37a4077893e 0x8451f88a68143 0x5d4523879702be 0x863b984eb0186)) (q (w 0x84027c04f0f15 0x8603b879108d6 0x9c3c980250089 0x843ce810108fa) (w 0x100c0b18b5e8043 0x3a424082f30c72 0x1d6443382910ee6 0xab41b040258042)))) (q (q (q (w 0x58c03b879102c2 0xbf41a780210eb2 0x9432681370f16 0x118404440458ee6) (w 0xe64486408989ba 0x11540ec834b0692 0x2245368147013a 0x58c01280450e82)) (q (w 0x1161a780210eb2 0x279c34987150f25 0x30c01087590f2e 0xbf431c84bb0972) (w 0x1dc3c88175004a 0x106c11440898ee6 0xbf431c84b90112 0x1143ce8911009e))) (q (q (w 0x1e443b9847d02c6 0x1d64075802500ee 0x21843c740218042 0x5241cb40258042) (w 0x144441489f5091e 0xb5c15d832b0c36 0x4dc3c580250eb2 0x1e3c03b87910f3a)) (q (w 0x22dc29240258042 0xd9c25e84bb0446 0x18e4555815f1716 0x139c0b5404585fa) (w 0x94022804e8113 0x29e3cb80770f22 0x322054c5090249 0x225c31c82a30046)))))) (q (q (q (q (q (w 0x2ae053802105f2 0x194449382030f29 0x18dc2cd8b5b09c6 0x1e4c25d84bd0156) (w 0x3ac25c84770c26 0x126403b8791004a 0x843c780a70eb2 0x13e17e804e804b)) (q (w 0x13c31c4025804a 0xb341d74025804a 0xfaa027c2b50c46 0x1de010878f09ba) (w 0x1dc05482d913e9 0x1de01280210f1e 0x1e3c03b84cb07d5 0x1e6a012c0250042))) (q (q (w 0x280a03bc02509be 0xa0c56f80a91072 0x183c24b89bd00ee 0x843c780250f36) (w 0x960238b3a8043 0x11e04380f30289 0x1de33a82df0c8d 0x2702043c4d510d9)) (q (w 0x126c14782db125a 0xa4416683f6814f 0x1a3c4d840a981d2 0x2b9434582388157) (w 0x32600f81e2816f 0x28bc2a184b506ae 0xb3c37582f70c66 0x12d41ab831c819f)))) (q (q (q (w 0x1adc06786350b32 0x108436181870042 0xa4417982f704fe 0x1d7a067c693056a) (w 0x12e4195868101f2 0x334067863902ae 0x1554148876910ea 0x33e3ae81af0eca)) (q (w 0x127c09c821916fd 0xd940ac809081b7 0x117c4ef876309c6 0x1d74067832f02ea) (w 0x3762248bf2819f 0x12d2067c1af019e 0x3e617b825f06ae 0x7c0dd82cf0dd5))) (q (q (w 0x5ec07c81e303ba 0x10840c380210a82 0x1da417980cd04fe 0x36a00fc2b50522) (w 0x127c23180cd0896 0x2b0c32881ed0ec6 0xd9c1af8159065a 0x12e43ae8b8b0ed2)) (q (w 0x270c4a7875e81b7 0x3e6233887502ca 0xf6c3af834d10ad 0x84163842d10ea) (w 0x97407c873d04d6 0x54c31b859901b6 0x1d9461f80d9003e 0x1db4148875d004e))))) (q (q (q (q (w 0x13c4214401f8ece 0x7a06dc4230b66 0xdc3b7876d019e 0x33e0138c3e803f) (w 0x37606781af01b9 0x7c3b08a0f0ca9 0x1d74195863905fa 0x33a07cc64d067a)) (q (w 0x3143b140cf8aaa 0xbdc00f81ed0ec2 0x316326875d05fa 0x18dc203851b16f9) (w 0x3e425480c506c2 0x195432984310b66 0xcf43ae832b0ed2 0xf344558020818b))) (q (q (w 0x3344ef82470892 0xbdc17f82b50676 0x55c21383b305e6 0x1d743b486550ca6) (w 0xecc06e40f98ece 0x1d7419580c501f2 0x1c6c25f40c5867a 0x3141a8876e81bb)) (q (w 0x3e642e80b6818b 0xe07f800300c5 0x189c5d4838b060d 0x183426c8abd0c0a) (w 0x26d207fc1690cea 0xf9402882cf13be 0x5840bb80890df2 0x46608c87e080a3)))) (q (q (q (w 0x114a08ec2010041 0x4964908409158a 0x82035c06b0041 0x2c945a2412d83fa) (w 0x18ac4ae840f0fd2 0x16f430c83450cbe 0x2d12097c57b0ce2 0xb62099c50f0a12)) (q (w 0xd61d58b17006a 0xc6a09ac4270675 0xb1c14882c10386 0x93423080be826f) (w 0x23426e80070136 0xc240ec8b7f000f 0xd4430e82910592 0x5640b083210e7a))) (q (q (w 0x85c08582c8817f 0x564148850506a2 0xc8405f87630c3a 0x42e14881ea817f) (w 0xa4408582c71051 0x7640038b448217 0x1d2c1a88b490612 0x56c0ac82910216)) (q (w 0xee4003c0bf02be 0x109426e8b7e817f 0x10f40b0873d03b2 0x42e0ac83090ec6) (w 0x11c0d484110441 0x2d14158877701e6 0x57c3a581d90116 0x114c18d810b02b6))))))))) (q (q (q (q (q (q (q (q (w 0xd4434086870612 0x1c0ac8291017e 0x3a45b140078642 0x17dc19240bf859a) (w 0x9640248347058a 0x10cc23940498522 0x3b4089802b09b6 0x1dda076c2cd02b2)) (q (w 0x3a4089804910e6 0x3b405f8159059a 0x42e1668b84817f 0x42c0248873002d) (w 0x2fc0b080e90226 0x12607682cd02b2 0x136c1a689e314b1 0x3341ed887508f6))) (q (q (w 0x2fe2fb829109a6 0xfb200fc01f0ec1 0xf6c121834d026e 0xa4426982b5019a) (w 0x57c3a540bf817e 0x5843b140ed8e7a 0xa1c4b0410b82b6 0x4de148875f0227)) (q (w 0x4dc0af81130eed 0x8bc1a3822d0116 0x564148862306d6 0x12405f810b01da) (w 0xa4419483da8227 0xafc126889c826f 0x12bc1a3831b06de 0x3cc19a822d085e)))) (q (q (q (w 0x227209dc5f70522 0x9ec1a6877704b2 0x4ec14883db10ea 0xd5400f815f026e) (w 0x12408580ed0226 0x2fe0ac8007017e 0x44e2cc817b0ff1 0x16d42d983770621)) (q (w 0x1a1209bc6530caa 0xcb43618a6508da 0x44c09b832f06b6 0x4de2b881bd0d26) (w 0x51426b88ff13e9 0x1d7c18d8b89011e 0x5540268255087a 0xa44518836b09fe))) (q (q (w 0x8ec0588206811f 0x5140d484170822 0x22c21e875f16fe 0x13404e8123032a) (w 0xdac0aa81510bce 0x18e2026c2911462 0x138c1f584b91202 0x23c08580ed009a)) (q (w 0x7c3b78159018a 0x1361aa80070092 0x2dfc02382ef0ebd 0xb7c1b5850f16e2) (w 0xa1c11d40b19172 0xb7c33f82a90b52 0x2c2a09dc08b0422 0x1d7c48680b90796))))) (q (q (q (q (w 0x4a41e681a90456 0x4ec5b8809d029e 0x3b405885e70116 0x7c1b581590216) (w 0x13403c82df0566 0x2fc0248355000e 0x13642d480768163 0x1e4058808f068e)) (q (w 0x5641aa801f009a 0x16ba00fc049000e 0x38409f404d8702 0x33409f4077823e) (w 0x2c60b98012811f 0x234058837f0925 0x23c09180cd028a 0x51203bc077008e))) (q (q (w 0x1dc1a3808b019a 0x26c5cf846880ef 0x2360ca831b068e 0x56404684d300ed) (w 0x236281809080ef 0x52c53484150279 0xad4269809109f2 0xd3418d408f819a)) (q (w 0x29a2058c13f029a 0x56405881230272 0x7c0ad80cd09a6 0x56403b808d011e) (w 0x1f5203bc01f02b6 0xf7c19d813707d6 0x18dc25c8407097e 0xcbc1ac87130c72)))) (q (q (q (w 0x1a4c32886550a4e 0x29043f382c70042 0x1dc05f80070fda 0xb72046c01f02be) (w 0x1dc04687eb0466 0x1f8a046c01f02be 0x1dc04680338066 0x19fa046c01f02be)) (q (w 0x20dc1548b4509c2 0x16a404582870476 0xb7445c85e70422 0x48c5a2408f85be) (w 0x27ac154880b08c2 0x18d41ac85970476 0x22c41b81950c72 0x782058c159050e))) (q (q (w 0x48c04c801308c2 0x12e402381410eee 0x22c14388370162 0x19f41b585e7032a) (w 0x138c04787eb06aa 0x1240ad80ed011a 0x1dc00387ed02b2 0x1e00f815f017e)) (q (w 0x5aa00fc675010d 0x2244f340478dfe 0x282c0104049947e 0x21e01b873080ef) (w 0x21c39c84971669 0x21e398837f0c1e 0x702044c5870041 0x13fc099408b89fa)))))) (q (q (q (q (q (w 0x23e08580ec811b 0xbba04cc1710305 0xd0c29a40b182ca 0x2fe2c583c88173) (w 0x412076c58d114d 0xe7406d41058cd6 0x42e13e802081b7 0x8208fc2810041)) (q (w 0x6740104123833e 0x4ce13880208253 0x8209bc2890041 0x15f4010413b8b06) (w 0x4fe1688020827b 0x820a0c28b0041 0x1fc010414384ea 0x206040802080ff))) (q (q (w 0x82037c06f0041 0xb5401041458346 0x5261638020828f 0x820a5c1c30041) (w 0x724010414d8396 0x1ee03d8020829f 0x820a8c1f30041 0x7e40104153838e)) (q (w 0x55e0ff802082ab 0x74a010c1fb0041 0x7540d8416183aa 0x20e0ea808282d7) (w 0x1b7a0b9c1d505ad 0x8d40b5417f8936 0x55a0c0c54f0a92 0x53c2b34183826e)))) (q (q (q (w 0x127404083d48313 0x6564f68478831b 0xdfc0ca85f70921 0x1fc52641958702) (w 0x1540ca419d8112 0x5c0ae849707aa 0x2d140c6875f033a 0xe041bf808902fe)) (q (w 0x5fe1f783f507d2 0xf520c6c5b50cb5 0x153a040c0810112 0x2aa20cac13b0c26) (w 0x167c205419d8c32 0x1c940ce873b0ada 0x1394066847b001e 0x287c28f852309d2))) (q (q (w 0xe0c38e815f144a 0x21c20182b50702 0x2caa007c77706fe 0x5b20cec087030e) (w 0x1cb430e833f0ce2 0x2043e282f305fa 0x5f425187250646 0x5b61c0808706fe)) (q (w 0x67e30e89670581 0x3220d1c37f1249 0x1ba4195837304ba 0x63435586c71326) (w 0x1c74089818f03ea 0x32604385711166 0x3240d2c0270e49 0xbe439682d302f2))))) (q (q (q (q (w 0x18e45c182f305fa 0x5b439b81a30972 0x128c04040c9810e 0x1bda040c37f0702) (w 0x6920d1c7390932 0xdfc05741a78ae6 0x2bc0648776815f 0x110415c40818102)) (q (w 0x15ec0b682790e6e 0xdfc25189250972 0x2bc3bb80810e76 0x128c23c40818346) (w 0xdfc04082b501d2 0x2be31081888103 0xe0c2de83810ac5 0x1c1c11840c98e6e))) (q (q (w 0xe1c51b86e500be 0x28a439d81f510ba 0x1664319851f09c6 0x1c943e28be9031e) (w 0x1d7c0d38ae5004e 0x5b60bf80870102 0x78c0ef8a531291 0x62408387a08313)) (q (w 0x1c740d3818f112e 0x1d7c0b6815d010e 0xc2a0d1c1a50102 0xcf415f83730296) (w 0xa340d181a9827e 0x5b40ac815d002e 0x68e040875f0e5a 0x5b2064c13d0191)))) (q (q (q (w 0x2043af81a302be 0x5b449c877682db 0x11d4068843882db 0xdfc51e872d09a6) (w 0x4fc1bd41a3810e 0x177c2a841ab826e 0x4dc142818102d6 0x56c3788c4882d7)) (q (w 0x68e24f81a282b7 0x4dc00b805f005d 0x18e41798379142e 0x2043af833d02ce) (w 0x69c4be402f810e 0x285c12e8137002e 0x59c179829f06f2 0xbc040875f067a))) (q (q (w 0x154200bc1a30eee 0x5c31c402f8c26 0x63c0d54017810e 0x694338833d02ce) (w 0x59c33881aa834b 0x9742948a048357 0xbcc31989f30a86 0x34c0d581a70542)) (q (w 0x6940138725054a 0x19c400b84bd067a 0x1ddc04380810ebe 0xec435f40178346) (w 0x19540ba83310dae 0x89c5c741a589d6 0x1cdc44b81a48363 0x68c3bb872d002e))))))) (q (q (q (q (q (q (w 0x1c74043816d0e72 0x17bc1e5811c834b 0xa8c06884750112 0x18e431b84b90b2e) (w 0x4dc09f837305e6 0xcac52385b106fe 0x1cdc27581670caa 0x21c0b68739002e)) (q (w 0x4760c381a30eee 0x5ac2ee85db00cd 0x1c943098181005e 0x6940c3811d031e) (w 0x19542d8832b02ce 0x5c39b84eb148e 0x1ddc043838306fe 0x1cb40b687390346))) (q (q (w 0xbe13b80b6802f 0x1a144bb82050415 0x1cac15180d30d16 0xbf401c827715ca) (w 0x9b425e823e8073 0x1a1434786cd0416 0xa8c06a80d3095a 0x9040af82fd008e)) (q (w 0x186406440678576 0x19c01f873b0193 0x90401c81950e4a 0x1cdc0ce82bb030a) (w 0x5c0af8045119e 0xe0c1bf80870e3a 0x2043af81a30eee 0x66a00bc16d0e72)))) (q (q (q (w 0x5c23e817f004e 0x2043af804d0eee 0x167c342820a809b 0x32439b411d807e) (w 0x5ae1c080ae8193 0x15ac0d3856d0e76 0xe0c0b5416d8706 0xb8442c416b827a)) (q (w 0xa6c003872c82ff 0x65c00e810f0303 0x656040875f002e 0x15041768181146d) (w 0x1b840bf8001032a 0x1c7437c86c10d62 0x36c08980d9002e 0x21c0b6816b0e76))) (q (q (w 0x2043af804d0e72 0x6026873908d6 0xe04007849f0dbd 0x439b829b0e5a) (w 0x2043af837f0112 0x60268739002e 0x2043af8017001d 0x3e396804d0e72)) (q (w 0xe041e884650105 0x3c24f84630cde 0x5c1bf87370536 0x3e39280010102) (w 0x36c089846b0df1 0xe0438640818d8e 0x1762041c37f093e 0x20c3bb84eb147e))))) (q (q (q (q (w 0x1b2439a80810e76 0x1c3a388b70d26 0x5c38e829b0e5a 0x21c000804d0e72) (w 0x60138725001e 0x1fd2007c04b0e99 0x7415240178eae 0x544321804c803b)) (q (w 0x4fc0c1402b8056 0x13643a80008097 0xcda040c46308dd 0x4fc0968b730246) (w 0x47c0a1821a8107 0x44e3348a8e810f 0x5460a7813f126d 0x1db206fc0df10fd))) (q (q (w 0x714381416b806e 0x38c000416d88fa 0x133c5bf417f81ea 0x299405541818986) (w 0x175457140ab8ae6 0x65617e87c48307 0x5361d6814d10f1 0x6dc10d82970105)) (q (w 0x55c096810b0266 0x582041c13d029e 0xa6432182c304a6 0x65e01b87ea82c3) (w 0x45c08d806b0d41 0x65415a80a880d7 0x1fac251817d0fc6 0x1aa054c47d05ba)))) (q (q (q (w 0x1ae0a384a302c6 0x37c00040a98152 0x1840bc8019168e 0x63c06c846d112e) (w 0x128c0be87e3037a 0xb743f581010fce 0xb4c14d806b08fa 0x1f8a00cc0a90f6e)) (q (w 0x5f441d406182fa 0xeca00cc0190aaa 0x1f940a7814712ae 0x188414882c48153) (w 0x643f2814f028e 0x53c0a3896881bf 0x37c05487b70fca 0x11f416e87eb0032))) (q (q (w 0xecc19e87b68153 0xb14195829101bf 0x11f416e87eb057e 0x98a080c7e50c42) (w 0x45e00c87e50c42 0x77c35080551079 0x1f9408081b903a2 0x15cc08b818f0032)) (q (w 0x6b407b411b8152 0x1f8c2fe82990eee 0x4040e88c0d0236 0x37a07bc0190fca) (w 0x188407b82c30656 0xb743f580190fca 0x35a00cc11708fa 0x65403040d788da)))))) (q (q (q (q (q (w 0x45c00c82d30f6e 0x11f416e87eb0152 0x2a62b988bc8033 0x1fb206fc75700c1) (w 0xa8a07bc019025e 0x19c432f410185f2 0x181c0dc80df0b62 0x187419f87ad0ed6)) (q (w 0x3dc3f280190fda 0x640ca87b68033 0x18423e82dd0fd6 0x6bc3f2401980d6) (w 0x1862b985710fc6 0x125200cc019022d 0x194c2ac8651042a 0x64c29f406b924e))) (q (q (w 0x13ac04f40df8b36 0x45e013883a81ef 0xdd405c82850b71 0x21bc4d040b9867e) (w 0x46e16e8507096e 0x143408d81131689 0x2e2089c7eb05ba 0x48c01040b9827e)) (q (w 0x2242de814c8237 0x4be01387f48247 0x51e2e2814b033d 0x20a6c0270c81) (w 0x4600a80130022 0x4e282849f15b5 0x128200ac1290619 0x52094c14902a6)))) (q (q (q (w 0x56159814905f6 0x1c9a0bcc0190fa9 0x44a0bec1990d5e 0x1ff2089c7eb0cd2) (w 0x5f428c41938e2e 0x27604e801082fb 0x2e605c81470615 0x3540eb817d112d)) (q (w 0x2f41b082410872 0x51e17e815f030a 0x2dea0bec6e30021 0x43a0ccc03f0742) (w 0x2e20cec10917b6 0x19c430e833f027e 0x5e60bc87628173 0x326037807b0191))) (q (q (w 0x23220cfc61914ed 0x1c7c412819f010e 0x4f42de86190a0a 0xd82043c66f0dce) (w 0x14ca0cfc36517de 0x19ac49684630116 0x78c1228c4a8347 0xe20d2c18f117a)) (q (w 0xe60af80bd04be 0x28520d3c0690001 0x27406041ad8a22 0x4204ec165165e) (w 0x2cbc04e81af88aa 0x4cc2dc41418282 0x58439b41b78216 0x1f1405f41c18c46))))) (q (q (q (q (w 0x4040d840bf87ae 0x5060b281408363 0x6a20e1c5090021 0x188c0db81a982ce) (w 0x132c00841b7827e 0x1ec08d41c789ba 0xbe418086c28237 0xfc41d180f08393)) (q (w 0x3c60c1807b071e 0x21c454481830001 0x60e24b862310ea 0x1aaa0e5cb1907dd) (w 0x217434541cf880a 0x195422f8b8e83a7 0x17e423b41d589de 0x4fc064808283b7))) (q (q (w 0x20e32681510532 0x1992042c4630109 0x57402b40c982ce 0x18e4245863680af) (w 0x7860a78ba682a3 0x1320f4c05b0d15 0x2a54293404d82de 0x242c2b241eb86c2)) (q (w 0x16f40a7856905ca 0x86a0f6c0890c3a 0x71c13741ef8216 0x10720f8c9c50966) (w 0x54c4b441f3869a 0x4aa0fcc8750002 0x1bc00041fb8976 0x12f405a406f80f6)))) (q (q (q (w 0x14fc14f863c80f7 0x270c0d380c0816b 0xa5c1cc40c182ca 0x7f60138764834f) (w 0x1ed20ffc7030ff9 0x942ad40318062 0xc43ef40258ab2 0x80606883048063)) (q (w 0xdcc14b813303dd 0x4ce09f833d0582 0x2e3c32a81350ca5 0x101c2988728826b) (w 0xafa0f7c1b5040a 0x6b43ec41d183a2 0x18244a542038ffe 0x12c0aa802b05d6))) (q (q (w 0x53c09e8137027e 0x20240d687de8057 0x11f403b81fe8097 0x64e0c987e482ab) (w 0x1eea102c3010785 0x4d2103c7d9036e 0x322105c2270202 0x84e19e813f047a)) (q (w 0x8562c68a470fcd 0x4f40a7821d174d 0x11429887e50a4e 0x101c1aa80730766) (w 0x85e55582fd0c72 0x8663ea81ad0fd9 0x1bf210dc0850ffd 0x6ca10ec12b0976)))))))) (q (q (q (q (q (q (w 0xa8a0d9c9df065e 0x44c3f6422185ea 0x80602582010227 0x279c355851b116d) (w 0x2a2111c8b30976 0x422114c9df13f6 0xc43ea422b8682 0x43c11580028063)) (q (w 0x6b43eb40038212 0x2bf43dd422d8fee 0x2bf43da422f8ffa 0x8d61178a670463) (w 0x8d43ef802b0f81 0x1fc0a0402b845e 0x5060c181fe80ff 0x17ec19384df08b9))) (q (q (w 0x2bc0f081270c0a 0x8be1d4813d029e 0x308408f82ab0385 0x19f40a781e10666) (w 0x4f428b83a9045e 0x430286d28387 0x47c2d4811b0ee2 0x2e9c0a7813d0422)) (q (w 0x1f7c0a7813d10ea 0x19341aa81410386 0x16c42718c3c8237 0x2bc0938c210c12) (w 0xea430f813d029e 0x2da42e08312815f 0x29ec0be8675003e 0x53c31084630cea)))) (q (q (q (w 0x4f405787df0faa 0x7e015811b0326 0x29aa057c22f0405 0xcac50682f3049e) (w 0x2bc3f080090c1e 0x23a2004c20306aa 0x80404080a700aa 0x12c4958113035a)) (q (w 0x1f8408280128103 0x24089892b0102 0x7c101804b027a 0x72c00840098056) (w 0x2c5c24b80f116f2 0x1bc4af40139172 0xae1df87e0803f 0x127c43a801f0099))) (q (q (w 0x4f40aa8197003f 0x2b2040c47d03fe 0x7b2053caeb0b92 0x2fb409181c702fe) (w 0x2140cb40ad829e 0x2040568808815f 0x2423e816d03fe 0x20622d81ae8013)) (q (w 0x43c01e80cb016d 0x1ee201ec15f0212 0x299c3fe40b795fa 0x71411840cb8466) (w 0x23d2078c0cb03fe 0xe3c606840d064e 0xec26f88750002 0x2b9406880d30d16))))) (q (q (q (q (w 0x7fc0af803d0472 0x2d043a4403d8fb6 0x183c38080011826 0x4160b784d9093e) (w 0x414089c0d10f8d 0x5cc01e87d5093e 0x71400480f106aa 0xaa01ec0cb03fe)) (q (w 0x32c0ff803d038a 0x9c3d087f48057 0xffc38d84c0807b 0x41c55d846b0a3e) (w 0x63c2b981df00b2 0x9c47b87f50372 0x24275803d0af6 0xac06587df03fe))) (q (q (w 0xf451e8196807b 0xac3e080cb0fbe 0x57c236802e807b 0x1d4c1958904805f) (w 0x65c0268b4103a2 0xf41aa8173005e 0x1f7c40081ff0012 0x7fa01ec0cb0056)) (q (w 0xf440480cb00ca 0xa8202cc02b0f82 0x1aec0cf81a506ae 0x63c2b986d50d16) (w 0x9dc57280270fea 0x1f7c400800902be 0x2bc02c80cb0056 0xac3ef803d1012)))) (q (q (q (w 0x9c3eb40098196 0xdc00982308057 0x101450287a0807b 0x7d442e86d5180e) (w 0x15c401380b7031e 0x83a01ec009007a 0x1b3c0cc40598242 0x1adc001805b17ae)) (q (w 0x1a6434686f30d5e 0x87c08786c70d86 0x7aa001c15f0442 0x1a54086806314de) (w 0xfc256800d0d16 0x35406980270fae 0xdc0af81b30006 0xc2b6802a8007))) (q (q (w 0x4c004803d006e 0x4843ed400380b2 0x1f8426f8b1c801b 0xc02dc0370c1e) (w 0x1b5407c40038026 0x9c17440638ae2 0x1640af8063031e 0xc01e80090466)) (q (w 0x2cc43881c080b3 0x15540d6860f092e 0xc0b9805900b6 0xe004803d06aa) (w 0x125c04680350919 0xdc0184035962e 0xbc43294031806a 0x16cc1d040358b6a)))))) (q (q (q (q (q (w 0x1b1c379802516f6 0x8842f486bf0d6a 0xec3bc87d70226 0x127c5bc816f0002) (w 0xc416e800d09b2 0x8ac07d81e8801b 0x32012c109021e 0x8cc0188249006e)) (q (w 0x2eb2006c0090006 0x24e408b403d8286 0x2400680030aaa 0x19d401e875080b3) (w 0x15b402c82dd05d2 0x360048003001a 0x21c405981610001 0x155424b860f0c46))) (q (q (w 0xb7401b80fe807b 0x2aa01ec03d05d2 0x301c20287c5000a 0x63c0fa885d0daa) (w 0x15c401a8031007a 0xc41aa800d02e6 0x1fb2002c0090006 0x4e2006c1ad1272)) (q (w 0x118c295808b0262 0x1f84411866b0346 0xdc307829d093e 0xc002800d05ba) (w 0x1bc0a581568007 0x4fc19e88750192 0x22400187c1000b 0x3600187c1026e)))) (q (q (q (w 0x1f7c27588011526 0x2018c0030306 0x26423380359386 0x59c58f8753051a) (w 0xbe400802f0f82 0x63c0fa8303180d 0x21d401780270fea 0x1f7c07b846d0062)) (q (w 0xbe00480030306 0x1a92018c13f03f1 0x1bc044809101de 0x127c269816910ea) (w 0xd74055403d8fd6 0x1f1423683fb00c6 0x1fd4352818f03ea 0x5a401d80270122))) (q (q (w 0xf426384d3009a 0x2449c849f0fbe 0xc01787eb1002 0x167c01286c6805f) (w 0x88410f807f0ea6 0xd3c0af8555029a 0x9640488010096 0x1cbc0df85bb002d)) (q (w 0x167c36784ad0d6a 0x9401387f5007e 0x15540a6800d02be 0x360048003005e) (w 0x3400bc0850fd5 0x36001802f1012 0x5c414680990069 0xd3c43a8081004b))))) (q (w 0xd63e08b1f0ea6 0x9c0f88ac10fe9 0x1f0401a80d102ce 0xc017800d1012) (w 0x6b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,1139494276930379801),(2,127556302274600),(3,4362502177),(4,684615319926775833),(5,436899747228942415),(6,684615316638335001),(7,125354191388688),(8,14631420108),(9,16980303912),(10,139099831173160),(11,140204644991072),(12,123155570753623),(13,17593863946245),(14,29138400387077),(15,15503990824),(16,8560081975006121230376),(18,114362162495633),(19,229),(20,980486293957030775506220613649),(21,14362116182),(22,990895282853200005),(23,684616970670612505),(24,12953092136),(25,15033204832),(26,5608368698092106981401),(27,2072663),(28,2535563673064448455502232658714649),(31,463926289104052231),(32,3837386676580475330592),(33,8456593494),(34,38388006936217794862555161),(35,563003285842657312),(36,21104029996758604189107398690753314848),(37,138546921832534),(39,14429659188),(40,38388006936217795735068689),(41,11007107124),(43,436862909226819591),(48,1008864047334326313),(51,170158797699022534635051110760259625623558),(53,314468810350093065073837162540),(55,9799016488),(56,436884902143926289),(57,105561505751093),(59,8560329651540653170728),(60,138546787024920),(61,2535563674878206245922935134543876),(62,17047003262),(63,14630920232),(65,9408879934463071920168),(66,2089185),(67,140203236532264),(68,1908776),(71,1008889889078911009),(73,990906280989720749),(74,140202833731774),(75,9445881507354093748432),(78,981899079788404872),(79,463922444504342535),(80,21103644621069591588241454013528621102),(81,4612100384781706362926),(82,119989097514885949637672964),(83,1148545463832142014),(84,454892702644117542),(86,17114652712),(88,13758505095),(90,37782916828106975730901013),(92,17114341416),(93,16779059419),(94,436884902009765913),(95,309517955854104914440680226857),(96,936845489315389582),(97,68725987065933),(98,105013562023960),(102,1220660),(103,83569930985496),(107,1243041327520849924),(108,68726456885293),(109,69825901289551),(110,1837521430767157324),(111,563007134804385837),(112,10000425012),(114,144294180247437264041709363694597931417604),(115,118757994471557),(116,10268876852),(118,4095636601008770613294),(121,10000310324),(123,4685936918815997894663),(128,68723436593172),(133,106114751766568),(136,15101296833),(139,126458870440032),(140,117656200593472),(142,20771297059784267152073342979095543812),(146,9408776314285026508852),(148,118206560108584),(149,68725651234869),(150,8560118003803140194344),(151,16912449636),(153,9076667382358416293928),(154,38387305941910452978434092),(155,12953460776),(156,15101173908),(157,15638241320),(158,15638257704),(159,12953526312),(162,90718635196456),(163,2555893127110155823973395023069209),(164,12415565864),(165,11745419304),(166,138553901154409),(167,15503515688),(168,4612163452770487746620),(169,11208286248),(173,1000293939749523462320833110033),(181,83571205922840),(185,864792843481686057),(186,69825498636335),(187,563003284902903825),(188,123159664394264),(189,8389238853),(192,1013431426018902040),(193,215),(194,562985691106353184),(196,20771337627079353500935763046810386440),(197,1842020078028251140),(198,69825968529455),(202,563005483121025065),(203,123153624596567),(205,8412152194057900466201),(206,15089828483055858384913),(208,436884902009708561),(211,12013936785),(212,12953452584),(213,140200686108712),(214,2089175),(216,37782842860965802459643924),(218,68726724976693),(219,14429986856),(222,463926292795170823),(227,1810638),(228,14610384314609596538926),(230,31433989956032501188280326),(231,269902968419197939576836833324),(233,1002762867692681949588609974276),(234,38387305892383501863829548),(235,4649056922773817245740),(236,1148531717184946321),(237,138003475005588),(242,1010191112170172821290177101856),(243,58830784634918),(247,37782474056701912004599849),(249,76775054650740512736288904),(250,463926291520200745),(251,468429891147309061),(253,563003285842649141),(254,10201366552),(257,126452293746774),(258,68726255165485),(259,1035883995160117288),(260,9002839868169239298100),(261,314474552821518692962433089556),(262,137451705696443),(263,876630),(265,106114683625512),(266,123153826013271),(267,4543574225770648052151112389951513),(268,123153758814294),(269,126458937720934),(270,2535563673064411620569676891201554),(272,35738087759892),(273,21104029996760417688593852319027019820),(274,1475906168979655303174),(275,68723033874452),(276,572012681570410537),(278,125352782102614),(299,8523472967),(306,562985690569449504),(307,14610298719827592028177),(315,391835709717291015),(319,9002857882567748780084),(328,1466420),(330,311992928832496105195600969769),(333,1581108),(346,2007092),(349,4612122903329531928601),(350,311992930271522297926566494252),(351,12752191654),(372,139103523487844),(391,1108019661100974132),(393,16980091054),(394,9002857885867223064628),(395,864795043981426740),(397,12685000756),(400,17114013748),(412,15089828488004130512916),(419,1564844),(423,2089179),(433,3837386673831360716832),(482,55528894136325),(483,17614360282420730606039432969257631748),(493,101167016558644),(497,123315045764145496264917068),(498,1837526928123871308),(510,140200686092474),(540,68723839246356),(541,864782396376481844),(546,1035953271506542656),(549,1013430876934627488),(553,140199410892852),(559,8523595823),(580,103366442246196),(614,1013431426019229760),(637,1567305453124902988),(650,314474552821496191459587948569),(664,1824010631885021260),(726,88859885128365020432351272),(754,990895282853126277),(834,218254266122244),(835,15503605935),(837,222652312633348),(839,224851335888900),(841,68726255263789),(849,3252501),(863,1769972931565568044),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(871,468430992605569056),(874,29139474259987),(893,1783483732595425356),(931,571992889958408224),(972,32040297616812779986280454),(976,55528894308372),(991,95118494408840),(994,55529364168745),(1015,126459138875433),(1021,468400752277233669),(1060,2072729),(1082,147),(1091,257522056869069612493459275812),(1099,68723436593188),(1109,743151116342337574),(1113,69825901371471),(1115,572025876515348512),(1132,436871705521209361),(1150,3468379737510098706453),(1156,238708374114467845),(1163,1040437078246555688),(1168,936844940499099784),(1180,1843415),(1199,1040455223477338247),(1213,68726255394893),(1225,69825498669118),(1241,2576173060833618229673646769831961),(1259,16912310332),(1280,3911115112128344326160),(1284,234198726703366148),(1294,8389484636),(1298,68725651284027),(1307,2804215865172004241414),(1310,1843393),(1311,69825498570784),(1315,69826371133527),(1323,234199826416320516),(1330,3837377657284981891077),(1331,1892567),(1335,14905446628856040955950),(1344,11678351515),(1358,57181517520975),(1365,68726725025845),(1373,1842001386330562566),(1394,238713322386694149),(1405,134155183792276),(1407,129757943210148),(1423,436871705521192977),(1428,1013431976714764496),(1435,1475820599486753849348),(1444,17114218662),(1449,8117414164831204016276),(1473,68725651185709),(1477,69823350931503),(1479,3910998008641085620268),(1480,12349464742),(1509,468430990793056263),(1513,262474421489161483201370275844),(1524,486445941139087401),(1526,15503843494),(1539,486445391383175204),(1545,292756517445337105),(1557,292756517445353489),(1567,1035953268822188056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x442f280b10001 0xbcc0b281d9038e 0xd3c58f82a30ea6 0x1f14097403b90ea) (w 0x77201ec80114de 0x6ec12f80bd053e 0xec069868b007a 0xd40af827715ca)) (q (w 0x1554404814d06a2 0xbc0258009001a 0xbc40480170006 0x4dc00240038006) (w 0x299c004c7b5000b 0x28fa006c207027a 0x5e275825711fa 0x5c07681fb0141))) (q (q (w 0x291c32a80c30362 0x3410a84eb02ea 0x112006c0030a2e 0x34017c35500e6) (w 0x9c041400d8006 0x299c05687e0806b 0x1ffa01dc00d0406 0x4b201ec7bb0172)) (q (w 0x2b43e1807d027e 0x4f40a7887500de 0x1d3a01ec00d007a 0x19c03f80fd00ae) (w 0xd5403987ff069e 0x57c0c282fd017a 0x21d403780208097 0x42010c13d029e)))) (q (q (q (w 0x12a026c0a7069e 0x75c44b81870042 0x2f40c2824104ba 0xbf40af82bb00e6) (w 0x3401d803d06aa 0x119c012400d8006 0x1ee4007874d0043 0x9609d8afe801f)) (q (w 0x2604481830011 0x8b42b686cf0439 0x12f40c38597004a 0x4ac44b81b501a6) (w 0x90401781d70202 0xaec03980bd030a 0x241aa82fd02be 0x18e2004c00d0006))) (q (q (w 0x1a141f281c90976 0x30c0d880d51576 0x13ac022846d0caa 0x3dc459821502ea) (w 0x12f41f140258a2e 0x146c03d84848077 0x2a74290403d88d6 0x740c5404589d2)) (q (w 0x114084810f0076 0x2cdc0bb83e48097 0x147c272801d0316 0x43c022804b003b) (w 0x12e08480fb01fa 0x67402cc027001d 0x894152405b8076 0x18e27485210886))))) (q (q (q (q (w 0x12c2b6805b0039 0x42407e80fb00c6 0xf1402c401d821e 0x1afa025c03b0d1e) (w 0x16b435a85590b6e 0x27c236804b073a 0x740ae81010a36 0x11ac500404b844e)) (q (w 0xaf423f851d12f6 0x16e1138101004a 0x16c005ca9d0015 0x740ae804b00b2) (w 0x12c2b680588097 0x15a00ec01d02ba 0x12e06a8abb0316 0x5dc025803b03c9))) (q (q (w 0x62c5e5810c8097 0x12ec01d8bd31576 0x11406980d5097a 0x28044bd805880af) (w 0x15c28f852309ca 0x16e00e80450096 0x15b400e804b00b1 0x110c02c406380b6)) (q (w 0x15b403184e90a42 0x16645e9405b80b6 0x35402c82bd016a 0x15b4005812b01a6) (w 0x11ac01e8b8300b2 0x35402d815d0206 0x240018025003a 0x42c540400b801a)))) (q (q (q (w 0xc41b9814b005a 0xbcc30e81670266 0x201419e813f0972 0x2c0398a1d13ae) (w 0x3400480250c62 0x15b40a3400b8006 0xd54039815f00ae 0x9040eb81010256)) (q (w 0xaec03980bd030a 0x2c1aa82fd02be 0xc0068009004a 0x2e51e87b48013) (w 0x2ec008400d8faa 0x127c09c844b03b6 0x1eda008c16909a6 0x240068939036e))) (q (q (w 0x1edc01a87ec801b 0x2143e1401d8fca 0x1edc09b8212805b 0x127c2668b288063) (w 0x28f43dd891717da 0x117c271803108c6 0x21c3e140318416 0xc400e8a3d0f76)) (q (w 0x1edc09e8004803b 0x7406880110fca 0x6a200ec0090006 0x1aa018c7b7026e) (w 0x15540138a3d088a 0x5ec2cc853c806b 0x28f401a84450f72 0x4040ea8031004e)))))) (q (q (q (q (q (w 0xc201ac555044e 0xc601a80d10022 0xd63db80b90fd9 0xd4016ca3d0059) (w 0xc006801d0062 0x28f43f3400d8012 0x36004800d0f7a 0x13ea00ec0d10021)) (q (w 0x88411386c90e36 0x2e2c1aa8073003a 0xbf431c8637080e 0x257c10d4031842e) (w 0x3d4071806f0002 0x1fb201ac49f0022 0xc401a87e5015a 0xc60018009001a))) (q (q (w 0x129c0ad807f0e95 0x10e400e81510a62 0x18e431b80db080e 0xd61aa807305fa) (w 0xf617e801d0545 0x2aec255840701b9 0x39408e803f036a 0x34c1a7807f011e)) (q (w 0xd5403982fd01aa 0x45c01387e301be 0xd401e85550fda 0xc00680090062) (w 0xc00682fd0546 0xd60c187d48063 0x10e40188009003a 0xaa004c003001a)))) (q (q (q (w 0x240058939032a 0xd2005c9390006 0x843a4400d805e 0x1f543da8b1f10ea) (w 0x4d200ec00d0306 0x81444b86c703a6 0x1f5c0c785730452 0x340138183041e)) (q (w 0x3600e80d301aa 0x7d46038993039d 0x225c09a8b8f1166 0x760c78229040a) (w 0x2c001800d0011 0x7542cc806a801b 0x8145f48897026a 0x63c2b981950452))) (q (q (w 0x9c51e87b88057 0x442015c02b007a 0xac0398a1d0972 0x7bc20380be8057) (w 0xbf431c8aab1716 0x24015800c805f 0x94105402b8006 0x10e43d0803302ea)) (q (w 0x6f43424031842a 0x81444b81350d86 0x9c3f1818f0452 0x34c06a8215005e) (w 0x30c23580ec805f 0x291c2758025002e 0xac018802f02ea 0x360048003001a))))) (q (q (q (q (w 0xaec05e81850529 0x63c44b82fd02be 0x5c0c18118802f 0x8640218027045a) (w 0x3400480030016 0x5e0ca802c8017 0x5c01380850fed 0x5e0018009001a)) (q (w 0x9c17e80390fc5 0x2c0048003032a 0xf1c3cc4025802e 0x78c0ef827704c2) (w 0x1d5402f815d1212 0x1f1418088750042 0x1b542b987ed0f86 0x272010c18f112e))) (q (q (w 0x6243a2805508ce 0x99c48480a48057 0x974015805f02ba 0x63c44b86d50ae6) (w 0x1d140d3802a805b 0x78c0dc805f0582 0xd3c1a8802d0152 0x18742b987b702e6)) (q (w 0x63c44b800d0042 0x2c00b80250006 0x18b4106402b8012 0xac19e802d87fa) (w 0xc01087c505e6 0x5c005800d0012 0x110c0144021804a 0x34c02582770d0a)))) (q (q (q (w 0x17c58f815d1212 0x9c01087e3001e 0x2c0048003004a 0xbcc0164009802e) (w 0x1cc4eb8805068a 0x3400186310012 0x12f40c682228007 0x1d9c61f863901be)) (q (w 0x1da40fe802714ce 0x24e43b181ad0ede 0x6dc3ae40098006 0x2600180090017) (w 0x1d8400482fd0015 0x4c3b640098006 0x2600187610012 0x1dc001801f0ec5))) (q (q (w 0x1dba005c0090112 0x2e001800b015a 0x5ac51e803d0eb9 0xc3b18003001b) (w 0x88c31c400f8012 0x4e001876905fa 0x30c00980050eb9 0x33c0b580d902ea)) (q (w 0x2c3b3808903fa 0x3c00484eb0006 0x1a8c01180d6800b 0xa8c0eb86fb112e) (w 0xd84023836302ee 0x1fc39e808f008a 0x37c28b8769069e 0x2c3b380cf03fa))))))) (q (q (q (q (q (q (w 0x1dbc0b5875d05fa 0x240078003000a 0x1dbc0b580c50356 0x160048003000a) (w 0x2600189390ec5 0x1d8c004800d0ec1 0x60c3b040098006 0x72006c0030017)) (q (w 0x1400481950ed2 0x26001800d02d6 0x314004802d0edd 0x1f140ca875d05e6) (w 0xc006816b000a 0x2001c00303fa 0x21d4073811500da 0x160b180eb0946))) (q (q (w 0x260e680038006 0x22006c003009d 0x174087400f8372 0xc0b281248027) (w 0x1a403a8000802f 0x7e0018208803b 0x332010c00304fd 0xc07040238006)) (q (w 0xa600180f2804b 0xa42015c0030569 0xc187402d8006 0xc60018316805f) (w 0xc82019c0030635 0xc50440398006 0xfe0018a56807b 0xf6a021c0030335)))) (q (q (q (w 0xc18a40478006 0x13e001843a8097 0x122202ac00308a5 0xc28a40578006) (w 0x16e00180a280b3 0x1e2029c00300a5 0xc14d40638006 0x19e00180e880cb)) (q (w 0x1a034c0030289 0xc0a440078006 0x56001801480d7 0x182036c0030251) (w 0x6410c40038006 0x12c00040198ec6 0x7a025c02b00ae 0x7e015802900d2))) (q (q (w 0x52c0a983130095 0xb400a8347057e 0x5940f9401580d6 0x21d4023874900de) (w 0x543ef8a3f00a2 0x143b0804300d6 0x83c016864d0306 0xba002c027000e)) (q (w 0x1b400f8001004a 0x188c015802d00d6 0x1600280348003 0x3400080430eb9) (w 0x9c00287b70f6a 0x21240b5400180ca 0x2e42002c00100c6 0xb4023806b0296))))) (q (q (q (q (w 0x20044d9400d80d6 0x5601b815f09d6 0x1400a80370f81 0x99402440058002) (w 0x5627580c302ea 0x7e0008215000e 0x1d74033802b15f5 0x1954125805b0972)) (q (w 0x3400f84eb0ca2 0x5200fc0050002 0x560af8001042a 0x2c7c3478a3703ed) (w 0x28fc50083e500be 0x13ac23682770a42 0x1efc0188b52804b 0x1d14233801d1242))) (q (q (w 0x1ee4012815902ba 0x8c43a80270f7a 0x16425c84bb097a 0x543dc87bd0ae6) (w 0x400684eb003e 0x160328027000a 0x5601382e90fe9 0x7e00281970001)) (q (w 0x644532846b110d 0xc06d846d0d16 0x1b1c23e817904ee 0x1f9c3f186930e8e) (w 0x143db8007116e 0x4a012c0270002 0x1e64236868b0012 0x1d1c13b86c7004a)))) (q (q (q (w 0x1c45b800d0006 0x11f40bc87e30d26 0x143db801f0fce 0x603280270002) (w 0x4002c0230021 0x1dbc03e80528003 0xe400540118002 0x4e01c80108017)) (q (w 0x75c01082451155 0x1c40d082e305e6 0x7e000800d04d6 0x5e233801d002d) (w 0x8c43a801f0e7a 0x15cc3ae800704ca 0x1d943b4816b00ca 0xac00c800b0026))) (q (q (w 0x9c0068011005a 0x60404b400b8002 0x1d840b580c5012a 0x24e424f84630cde) (w 0x2e00580110026 0x26c13d84670181 0x8400f80330eaa 0x57c13288750046)) (q (w 0xdc03288090f86 0x201401585730086 0x34000802d0fee 0x403e800b004e) (w 0x4400287ec8023 0x1fec01f40058002 0x3458f88d904d6 0x4e615800c8023)))))) (q (q (q (q (w 0x21d400880170ea5 0x9dc0d680150ae6 0x34021803702be 0x1043634015804e) (w 0x147c512868b0906 0xce4087803b00ba 0x15c40f380450012 0x3ec0af826504ee)) (q (w 0x26013800d0086 0x71c1c484590125 0x1a1c053804d00aa 0x661a8802d0af6) (w 0x1fbc00880170e9d 0x2d240dc80090032 0x57c13b802d10ea 0x2c00280150086))) (q (q (w 0xf2004c027001a 0x24084801b08da 0x2c021815f04ee 0x13a004c00d004e) (w 0x236406380fd001e 0x21d400b8745163e 0x1ee42b98001001a 0x10c03280050012)) (q (w 0x26013800d0016 0x9ac0098a65007d 0x21d400b874b1826 0x1f8c0018277000a) (w 0x86403287b7000e 0x4006800b0012 0x28085004e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h60 h64 h75 h78 h79 h81 h91 h100 h106 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2727905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨(R u100 Z187 100),(R u120 Z1221 120),(R u41 Z2183 41),Z3318⟩,⟨Z565,Z1518,Z2416,Z3670⟩,⟨Z821,(R u101 (R u65 Z1698 65) 101),(R u120 (R u100 Z2685 100) 120),Z4005⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1078 21),(R u37 Z1961 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u79 Z346 79),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u106 Z2262 106),Z3412⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z922,(R (R Z1787 u33 33) u36 36),(R u120 Z2790 120),Z4037⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),Z2011,Z3205⟩,⟨Z404,(R u91 Z1389 91),(R (R Z2354 u14 14) u42 42),Z3519⟩,⟨(R u78 Z721 78),(R u79 Z1587 79),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3900⟩,⟨(R Z962 u27 27),(R u100 Z1853 100),(R u120 Z2839 120),Z4077⟩⟩,⟨⟨(R Z163 u36 36),Z1188,(R u120 Z2053 120),Z3260⟩,⟨(R u78 Z491 78),Z1447,(R u78 Z2375 78),Z3632⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2639,Z3930⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1880 37),(R u120 Z2899 120),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4167,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1050 21),(R u37 Z1914 37),(R u121 Z2943 121)⟩,⟨Z286,(R u120 Z1226 120),Z2204,Z3323⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1527,(R u79 Z2421 79),Z3692⟩,⟨Z894,(R u106 (R u100 Z1749 100) 106),Z2700,Z4017⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),(R u37 Z1974 37),(R u121 Z3138 121)⟩,⟨(R Z375 u136 136),Z1328,(R u37 Z2278 37),Z3427⟩,⟨(R u78 Z704 78),Z1548,Z2470,Z3816⟩,⟨Z926,(R u100 Z1799 100),(R u120 Z2794 120),Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1143 21),(R (R Z2034 u36 36) u56 56),Z3209⟩,⟨(R u41 (R u1 Z415 1) 41),(R u91 (R Z1393 u75 75) 91),(R u106 Z2361 106),Z3525⟩,⟨(R u79 Z764 79),(R u91 Z1592 91),Z2588,Z3908⟩,⟨(R u91 Z971 91),(R u100 Z1861 100),Z2849,Z4088⟩⟩,⟨⟨(R u100 Z174 100),Z1196,(R u120 Z2057 120),(R u120 Z3292 120)⟩,⟨(R u78 Z497 78),(R u85 Z1481 85),Z2387,Z3639⟩,⟨(R u79 (R u78 Z807 78) 79),Z1635,Z2645,Z3934⟩,⟨Z1018,(R u101 Z1890 101),(R u120 Z2904 120),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R u101 Z1936 101),(R u121 Z2979 121)⟩,⟨(R u78 Z291 78),(R u121 (R u91 Z1265 91) 121),(R (R Z2220 u75 75) u105 105),Z3328⟩,⟨Z603,Z1533,(R u79 Z2427 79),Z3699⟩,⟨Z899,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1107 85),(R u101 Z1987 101),Z3158⟩,⟨Z385,Z1337,(R u101 Z2310 101),Z3495⟩,⟨(R u78 Z709 78),(R (R Z1574 u15 15) u27 27),Z2485,Z3823⟩,⟨(R Z930 u81 81),Z1809,Z2806,Z4049⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R u120 Z2045 120),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z459,(R u91 Z1425 91),(R u106 Z2367 106),Z3598⟩,⟨(R u79 (R Z773 u75 75) 79),(R u91 (R u79 Z1598 79) 91),Z2592,Z3913⟩,⟨(R u91 Z982 91),(R u100 Z1866 100),(R u120 Z2887 120),Z4100⟩⟩,⟨⟨Z178,Z1213,(R u106 Z2156 106),(R u120 Z3299 120)⟩,⟨(R u106 Z501 106),Z1496,Z2399,Z3645⟩,⟨(R u79 Z811 79),Z1650,(R u60 Z2656 60),Z3981⟩,⟨Z1027,(R u101 Z1895 101),(R u120 Z2909 120),Z4142⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1073 85),Z1957,(R u121 Z3036 121)⟩,⟨(R u79 Z331 79),(R u121 (R u91 Z1277 91) 121),(R u106 Z2253 106),Z3357⟩,⟨(R Z615 u75 75),Z1539,Z2437,Z3747⟩,⟨Z906,(R u106 Z1758 106),Z2770,Z4029⟩⟩,⟨⟨Z87,(R u85 Z1112 85),(R u101 Z1997 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z400,(R u91 Z1369 91),Z2329,Z3503⟩,⟨(R u78 Z716 78),Z1583,(R Z2537 u81 81),Z3866⟩,⟨Z936,(R u100 Z1847 100),(R Z2829 u56 56),Z4071⟩⟩,⟨⟨Z149,(R u85 Z1170 85),(R u120 (R u100 Z2049 100) 120),Z3246⟩,⟨(R (R Z484 u14 14) u42 42),Z1432,(R u78 Z2371 78),Z3610⟩,⟨Z777,Z1609,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3922⟩,⟨Z1001,(R u100 Z1870 100),(R u120 Z2893 120),Z4126⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1217 120),(R u106 (R Z2167 u105 105) 106),Z3306⟩,⟨(R u106 Z505 106),Z1507,(R u79 Z2412 79),Z3663⟩,⟨(R u78 Z815 78),Z1656,Z2677,Z3997⟩,⟨Z1037,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4159,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1045 21),(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨Z188,Z1222,Z2188,Z3319⟩,⟨Z566,(R Z1521 u14 14),(R u79 Z2417 79),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z4006⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1080 21),(R u37 Z1969 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z349 u69 69),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u106 (R u100 Z2264 100) 106),Z3415⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨Z923,(R u100 Z1796 100),(R u120 Z2791 120),Z4040⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),Z2020,Z3206⟩,⟨Z405,(R u91 (R Z1390 u75 75) 91),(R u106 Z2356 106),Z3521⟩,⟨(R u78 Z722 78),Z1588,(R (R Z2567 u58 58) u178 178),Z3901⟩,⟨(R u91 Z967 91),(R u100 Z1854 100),(R u120 Z2840 120),Z4078⟩⟩,⟨⟨(R Z164 u36 36),Z1190,(R u120 (R u100 Z2054 100) 120),Z3261⟩,⟨(R u106 (R u78 Z492 78) 106),(R u21 Z1449 21),Z2382,Z3633⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1630 u64 64) u160 160),Z2641,Z3931⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2901 120),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1052 21),(R u101 Z1932 101),(R u121 (R Z2945 u105 105) 121)⟩,⟨(R u78 Z287 78),(R u120 Z1227 120),(R Z2217 u105 105),Z3325⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1529 78),(R u79 Z2424 79),Z3694⟩,⟨Z896,(R u100 Z1750 100),(R u37 (R u21 Z2710 21) 37),Z4019⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R Z1983 u167 167),(R u121 Z3143 121)⟩,⟨(R Z377 u136 136),Z1331,(R u41 (R u37 Z2281 37) 41),Z3428⟩,⟨(R u78 Z705 78),Z1553,Z2482,Z3817⟩,⟨Z927,(R u100 Z1800 100),(R u120 Z2795 120),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),(R u100 Z2042 100),Z3210⟩,⟨(R u41 (R u1 Z421 1) 41),(R u91 Z1421 91),(R u106 (R u78 Z2362 78) 106),Z3545⟩,⟨(R u79 Z765 79),(R u79 Z1595 79),Z2589,Z3909⟩,⟨Z972,(R u100 Z1862 100),Z2850,Z4090⟩⟩,⟨⟨Z175,Z1199,(R u57 (R u41 Z2076 41) 57),Z3293⟩,⟨(R u106 (R u78 Z498 78) 106),(R u85 Z1488 85),Z2388,Z3641⟩,⟨(R u79 Z808 79),Z1640,Z2647,Z3935⟩,⟨Z1021,(R u101 Z1891 101),(R u120 Z2906 120),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),(R u101 Z1937 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u78 Z293 78),(R u121 Z1268 121),(R (R Z2222 u75 75) u105 105),Z3351⟩,⟨(R Z612 u75 75),(R u78 Z1536 78),(R u79 Z2428 79),Z3703⟩,⟨Z901,(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101),Z4026⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1108 85),(R u101 Z1988 101),Z3178⟩,⟨Z391,Z1338,(R u101 Z2311 101),Z3498⟩,⟨(R u78 Z712 78),(R (R Z1579 u15 15) u27 27),Z2486,Z3824⟩,⟨(R Z931 u81 81),Z1811,Z2823,Z4066⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1166 85),Z2046,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z462,(R u91 Z1426 91),(R u106 (R u78 Z2368 78) 106),Z3602⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),Z2593,Z3916⟩,⟨(R Z985 u81 81),(R u100 Z1867 100),(R u120 Z2888 120),Z4102⟩⟩,⟨⟨Z179,Z1214,(R u106 (R Z2164 u105 105) 106),Z3300⟩,⟨(R u78 Z502 78),Z1500,(R Z2408 u15 15),Z3649⟩,⟨(R u79 Z812 79),Z1653,(R u60 Z2662 60),Z3983⟩,⟨Z1029,(R u101 Z1896 101),(R u120 Z2910 120),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,(R u121 Z3037 121)⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R u100 Z2254 100),Z3380⟩,⟨(R Z616 u75 75),(R u78 Z1540 78),Z2439,Z3749⟩,⟨Z908,Z1765,Z2771,Z4032⟩⟩,⟨⟨Z88,Z1128,(R u101 Z1998 101),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z401,(R u91 Z1372 91),Z2332,Z3505⟩,⟨(R u78 Z718 78),(R u91 Z1584 91),Z2541,Z3868⟩,⟨Z943,(R u100 Z1848 100),(R Z2830 u56 56),Z4072⟩⟩,⟨⟨Z152,Z1180,(R u100 Z2050 100),Z3247⟩,⟨(R u78 Z486 78),Z1434,(R u106 Z2372 106),Z3611⟩,⟨Z794,Z1614,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3923⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1875 37),(R u120 Z2896 120),Z4127⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1218 120),(R u106 (R Z2168 u105 105) 106),(R u120 Z3310 120)⟩,⟨Z516,Z1511,Z2413,Z3665⟩,⟨(R u78 Z816 78),Z1657,(R u120 (R u100 Z2679 100) 120),Z3999⟩,⟨Z1038,Z1905,(R u121 Z2932 121),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4160,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨(R (R Z272 u5 5) u14 14),(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z570,(R Z1524 u14 14),(R u79 Z2418 79),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u100 Z2689 100),Z4013⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1081 21),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨Z353,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u100 Z2267 100),Z3417⟩,⟨(R u79 Z656 79),(R u78 Z1545 78),Z2465,Z3811⟩,⟨Z924,(R u100 Z1797 100),(R u120 Z2792 120),Z4041⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),Z2026,Z3207⟩,⟨Z406,(R u91 (R Z1391 u75 75) 91),Z2358,Z3522⟩,⟨(R u78 Z723 78),(R u79 Z1589 79),Z2574,Z3903⟩,⟨Z969,(R u100 Z1855 100),(R u120 Z2841 120),Z4084⟩⟩,⟨⟨Z172,Z1193,(R u100 Z2055 100),Z3262⟩,⟨(R u106 Z495 106),(R u85 Z1475 85),Z2383,Z3635⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2642,Z3932⟩,⟨Z1016,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2902 120),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1053 21),(R u101 Z1933 101),(R u121 Z2977 121)⟩,⟨(R u78 Z288 78),(R u120 Z1228 120),(R (R Z2218 u75 75) u105 105),Z3326⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1530,Z2425,Z3696⟩,⟨Z897,(R u106 (R u100 Z1752 100) 106),(R u37 (R u21 Z2716 21) 37),Z4021⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨(R Z379 u136 136),Z1335,(R u41 (R u37 Z2287 37) 41),Z3488⟩,⟨(R u78 Z706 78),Z1557,Z2483,Z3818⟩,⟨Z928,(R u100 Z1801 100),Z2796,Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),Z3211⟩,⟨(R u65 Z437 65),(R u91 Z1422 91),(R u78 Z2365 78),Z3546⟩,⟨(R u79 (R Z771 u75 75) 79),(R u91 (R u79 Z1596 79) 91),Z2590,Z3910⟩,⟨(R u91 Z979 91),(R u100 Z1864 100),Z2852,Z4093⟩⟩,⟨⟨(R u100 Z176 100),(R Z1205 u56 56),(R u57 (R u41 Z2080 41) 57),Z3294⟩,⟨Z499,(R u85 Z1490 85),Z2390,Z3642⟩,⟨(R u79 Z809 79),Z1643,(R u60 Z2649 60),Z3938⟩,⟨Z1022,(R u101 Z1892 101),(R u120 Z2907 120),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1064 85),(R u101 Z1938 101),(R u121 Z2981 121)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R u106 Z2250 106),Z3352⟩,⟨(R Z613 u75 75),Z1537,Z2429,Z3742⟩,⟨Z903,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z4027⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),(R u101 Z1995 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z392,Z1339,(R u101 Z2317 101),Z3500⟩,⟨(R u78 Z713 78),(R u91 Z1580 91),Z2487,Z3825⟩,⟨(R Z932 u81 81),Z1817,Z2824,Z4069⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u120 Z2047 120),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z473,(R u91 Z1428 91),Z2369,Z3606⟩,⟨(R u79 (R Z775 u75 75) 79),Z1606,Z2594,Z3917⟩,⟨Z989,(R u100 Z1868 100),(R u120 Z2889 120),Z4124⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1215 120),(R u106 (R Z2165 u105 105) 106),(R u120 Z3304 120)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1501,Z2409,Z3651⟩,⟨(R u79 Z813 79),Z1654,(R u120 Z2674 120),Z3987⟩,⟨Z1030,(R u101 Z1898 101),(R u120 Z2911 120),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u37 Z1959 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u79 Z335 79),Z1288,(R u100 Z2258 100),Z3388⟩,⟨Z617,Z1541,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3750⟩,⟨Z920,Z1782,(R Z2776 u56 56),Z4033⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R u101 Z1999 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u91 Z1374 91),Z2343,Z3506⟩,⟨(R u78 Z719 78),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3895⟩,⟨Z946,(R u100 Z1849 100),(R u120 Z2837 120),Z4073⟩⟩,⟨⟨Z155,Z1182,(R u120 Z2051 120),Z3258⟩,⟨Z488,Z1437,(R u106 (R u78 Z2373 78) 106),Z3612⟩,⟨Z795,Z1620,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3925⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1876 37),(R u120 Z2897 120),Z4128⟩⟩,⟨⟨(R u100 Z185 100),Z1219,Z2170,(R Z3313 u124 124)⟩,⟨Z521,Z1513,Z2414,Z3666⟩,⟨(R u78 Z817 78),Z1658,(R u120 Z2680 120),Z4001⟩,⟨Z1039,(R u37 Z1906 37),(R u121 Z2934 121),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨(R u78 Z284 78),(R u120 Z1224 120),Z2201,Z3322⟩,⟨Z576,(R Z1525 u14 14),Z2420,Z3691⟩,⟨Z883,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 (R u100 Z2692 100) 120),Z4015⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3420⟩,⟨(R u78 Z702 78),(R u78 Z1546 78),Z2467,Z3813⟩,⟨Z925,(R u100 Z1798 100),(R u120 Z2793 120),Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),(R (R Z2032 u36 36) u56 56),Z3208⟩,⟨(R u1 Z408 1),(R u91 (R Z1392 u75 75) 91),(R u78 Z2359 78),Z3524⟩,⟨(R u79 Z754 79),(R u91 (R u79 Z1591 79) 91),Z2586,Z3905⟩,⟨(R u91 Z970 91),(R u100 Z1859 100),(R u120 Z2842 120),Z4086⟩⟩,⟨⟨Z173,Z1194,(R u120 (R u100 Z2056 100) 120),Z3263⟩,⟨(R u78 Z496 78),(R u85 Z1478 85),Z2385,Z3637⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2644,Z3933⟩,⟨Z1017,(R u101 Z1889 101),(R u120 Z2903 120),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u78 Z290 78),Z1229,(R (R Z2219 u75 75) u105 105),Z3327⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1532 78),(R u79 Z2426 79),Z3697⟩,⟨Z898,(R u106 (R u100 Z1753 100) 106),(R u101 (R u85 Z2736 85) 101),Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨Z382,Z1336,(R u101 Z2304 101),Z3491⟩,⟨(R u78 Z707 78),Z1562,Z2484,Z3820⟩,⟨Z929,Z1808,Z2797,Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1157 85),(R u100 Z2044 100),Z3231⟩,⟨(R (R Z455 u75 75) u105 105),(R u91 Z1423 91),(R u106 Z2366 106),Z3551⟩,⟨(R u79 (R Z772 u75 75) 79),(R u91 Z1597 91),Z2591,Z3911⟩,⟨(R u91 Z980 91),(R u100 Z1865 100),Z2858,Z4094⟩⟩,⟨⟨(R u100 Z177 100),(R Z1206 u56 56),(R (R u41 (R Z2086 u33 33) 41) u42 42),(R u120 Z3298 120)⟩,⟨(R u106 Z500 106),(R u85 Z1493 85),Z2394,Z3644⟩,⟨(R u79 Z810 79),Z1645,Z2651,Z3939⟩,⟨Z1026,(R u101 Z1894 101),(R u120 Z2908 120),Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1068 85),(R u101 Z1939 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 (R u91 Z1274 91) 121),(R u106 (R u100 Z2251 100) 106),Z3353⟩,⟨(R Z614 u75 75),(R u78 Z1538 78),Z2435,Z3746⟩,⟨Z904,Z1757,Z2753,Z4028⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R u101 Z1996 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z396,Z1340,(R Z2325 u105 105),Z3501⟩,⟨(R u78 Z714 78),(R u79 Z1582 79),(R u121 Z2516 121),Z3854⟩,⟨(R Z934 u81 81),(R u100 Z1846 100),Z2825,Z4070⟩⟩,⟨⟨Z146,(R u85 Z1168 85),(R u100 Z2048 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u14 14) u42 42),Z1431,(R u78 Z2370 78),Z3608⟩,⟨(R u79 (R Z776 u75 75) 79),Z1608,Z2613,Z3920⟩,⟨Z995,(R u100 Z1869 100),(R u120 Z2890 120),Z4125⟩⟩,⟨⟨Z181,Z1216,(R u106 (R Z2166 u105 105) 106),(R u120 Z3305 120)⟩,⟨(R u106 (R u78 Z504 78) 106),Z1504,Z2411,Z3661⟩,⟨(R u78 Z814 78),Z1655,(R u100 Z2676 100),Z3990⟩,⟨Z1033,(R u101 Z1901 101),(R u121 Z2930 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z3039 121)⟩,⟨(R u79 Z344 79),Z1305,(R u106 (R u100 Z2260 100) 106),Z3390⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1542 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z921,Z1785,(R Z2777 u56 56),Z4035⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),Z2009,Z3193⟩,⟨Z403,(R u91 (R Z1388 u75 75) 91),(R (R Z2351 u14 14) u42 42),Z3517⟩,⟨(R u78 Z720 78),(R u91 Z1586 91),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3898⟩,⟨(R Z957 u27 27),(R u100 Z1850 100),(R u120 Z2838 120),Z4074⟩⟩,⟨⟨Z158,Z1187,Z2052,Z3259⟩,⟨(R u106 Z489 106),(R Z1446 u124 124),(R u106 (R u78 Z2374 78) 106),Z3613⟩,⟨Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3927⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2898 120),Z4131⟩⟩,⟨⟨(R u100 Z186 100),Z1220,(R u41 Z2181 41),Z3317⟩,⟨(R (R Z538 u15 15) u27 27),Z1515,(R u79 Z2415 79),Z3668⟩,⟨(R u78 Z819 78),(R u101 (R u65 Z1692 65) 101),(R u100 Z2683 100),Z4003⟩,⟨Z1040,(R u37 Z1907 37),(R u121 Z2935 121),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
