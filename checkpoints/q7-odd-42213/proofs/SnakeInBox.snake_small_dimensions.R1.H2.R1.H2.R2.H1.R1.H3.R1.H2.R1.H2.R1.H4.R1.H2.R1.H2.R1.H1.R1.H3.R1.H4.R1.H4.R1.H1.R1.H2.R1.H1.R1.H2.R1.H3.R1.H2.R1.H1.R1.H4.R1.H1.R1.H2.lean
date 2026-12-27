import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772221512) (lf 57349) (lf 57349)) (lf 7449485359) (lf 15906480325) (lf 1007699)) (node (lf 11342585993) (lf 103366241058964) (lf 423386199232135190) (lf 1153060609606910172)) (node (lf 4093861909) (lf 1144019871287689390) (lf 140752388227232) (lf 3342661)) (node (lf 10847144907794593103878) (lf 98530627489893313900199942) (lf 7047028777) (lf 1925155))) (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 26941189333009) (lf 16040730831) (lf 1126035161941164210)) (node (lf 44533509398537) (lf 16845873339) (lf 4501428942933745877018) (lf 140203773386943)) (node (lf 6375858199) (lf 869299194305052832) (lf 128108474179749) (lf 3309923)) (node (lf 468400752277372936) (lf 1646665) (lf 1925347) (lf 11275165736))) (node (node (lf 13221798021) (lf 97318524493969) (lf 941365585509941392) (lf 8523800663)) (node (lf 14161240211) (lf 68723839311917) (lf 14832804045) (lf 3252619)) (node (lf 811043) (lf 46734412161093) (lf 135805726957799) (lf 98965710602256)) (node (lf 876591) (lf 936859236700815496) (lf 1135037413930401964) (lf 12885450816))) (node (node (lf 1122313) (lf 1532083) (lf 51132995510293) (lf 17114833147)) (node (lf 117110136283269) (lf 1564735) (lf 14967038159) (lf 3227943)) (node (lf 99517413531813) (lf 125908377247941) (lf 57731273498665) (lf 12080930868)) (node (lf 7315267629) (lf 1794243) (lf 7449976881) (lf 14362894422)))) (node (node (node (node (lf 548871) (lf 125358553464916) (lf 548871) (lf 548871)) (lf 7449600047) (lf 1695823) (lf 679987)) (node (lf 5167521805) (lf 16510238886) (lf 122609976631495) (lf 1153060608667254972)) (node (lf 6241624097) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 11342766215) (lf 127007486189767) (lf 128108474212521) (lf 16912769148))) (node (node (node (lf 4630618117) (lf 139653278580836) (lf 4630618117) (lf 4630618117)) (lf 3288719377) (lf 1712209) (lf 958517)) (node (lf 114910844559497) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (lf 270353) (lf 1153027620231053472) (lf 1044961022799544484) (lf 3342701)) (node (lf 128104447402149) (lf 44535120437257) (lf 7315693645) (lf 105565196386356))) (node (node (lf 2617319431) (lf 106114751766673) (lf 5704933395) (lf 2089207)) (node (lf 5704425491) (lf 8389107765) (lf 1135028616763703500) (lf 3350935)) (node (lf 1859747) (lf 55530236715013) (lf 128108608413863) (lf 109960827043856)) (node (lf 1417379) (lf 647245) (lf 7449927727) (lf 117660629778496))) (node (node (lf 9740061023700435124228) (lf 33538661834789) (lf 522468140014665748) (lf 17114816699)) (node (lf 10805747849) (lf 69823350956079) (lf 140202699579599) (lf 3244331)) (node (lf 125906229469349) (lf 7822338331541218279556) (lf 7047274569) (lf 1335363)) (node (lf 7315365933) (lf 5436448837) (lf 60480388137008) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 6375989319) (lf 2023635)) (node (lf 3154239495) (lf 4094124083) (lf 135254360342726) (lf 572024230805094462)) (node (lf 414364153214615564) (lf 35738289045536) (lf 59930162520101) (lf 3260747)) (node (lf 127005338427527) (lf 127007083520135) (lf 128108407095464) (lf 105564391079976))) (node (node (node (lf 2508919334607006007301) (lf 139653412798566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35737416605713) (lf 5436416017) (lf 7852564565)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 8389369947) (lf 141304359002305)) (node (lf 12953329809) (lf 581699) (lf 61029808365639) (lf 3187075)) (node (lf 128104984289417) (lf 468418346611146760) (lf 7315497005) (lf 116560312827956))) (node (node (lf 4764917767) (lf 864788446912544912) (lf 14698586323) (lf 2056315)) (node (lf 5704687637) (lf 139100906021045) (lf 8523604059) (lf 3326217)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 8781695141208057757862) (lf 126453501706256)) (node (lf 1532079) (lf 12175328519692063703106) (lf 69826438291503) (lf 15772155968))) (node (node (lf 110510650499207) (lf 522450545680990228) (lf 120960574963908) (lf 563017031416119388)) (node (lf 1212552) (lf 11732696719620923932718) (lf 17248805025) (lf 3277107)) (node (lf 125906229436549) (lf 1630279) (lf 7047258185) (lf 14227767331)) (node (lf 15906250925) (lf 6241755205) (lf 1007733) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 7449731087) (lf 2056371)) (node (lf 113261375774854) (lf 3959840795) (lf 6376104027) (lf 4686022498755334094910)) (node (lf 6375612439) (lf 141300197744817) (lf 4280131071041755430948) (lf 3211601)) (node (lf 26940786663461) (lf 127008023044231) (lf 876643) (lf 116559507521576))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 4362477609) (lf 14027432137) (lf 1040503)) (node (lf 3025491222364862709779) (lf 35738221977645) (lf 8389369933) (lf 3162371)) (node (lf 1335331) (lf 1630403) (lf 4353927054535982596134) (lf 3342715)) (node (lf 1044931881915957384) (lf 114912455614601) (lf 139104127590605) (lf 12080472116))) (node (node (lf 11208351879) (lf 11289668610479358230546) (lf 14698569875) (lf 8523833435)) (node (lf 117110136283283) (lf 139100905971885) (lf 8523604047) (lf 3309861)) (node (lf 55528894275589) (lf 112713432342661) (lf 1908841) (lf 139647641436176)) (node (lf 1053944579064430754) (lf 1925325) (lf 131407143362735) (lf 13423370312))) (node (node (lf 9731907717) (lf 103366241173668) (lf 120960574849172) (lf 4612235521360850026556)) (node (lf 483355) (lf 17114341567) (lf 140752388325584) (lf 3178821)) (node (lf 1368103) (lf 47833655336967) (lf 57731139051561) (lf 15301640227)) (node (lf 15906349229) (lf 14027432133) (lf 1007735) (lf 117661166649416))))) (node (node (node (node (node (lf 155653) (lf 138551887888456) (lf 155653) (lf 155653)) (lf 4228243495) (lf 13758931085) (lf 1007667)) (node (lf 13490069641) (lf 12752142502) (lf 531476438915366934) (lf 1153060609606910140)) (node (lf 6241345557) (lf 1581121) (lf 140752254009504) (lf 3211591)) (node (lf 11745435815) (lf 98531217785703672605851654) (lf 128108608659657) (lf 1335403))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 3288719401) (lf 14966972615) (lf 1024117)) (node (lf 2951695242168969052172) (lf 12819325083) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 279240770828025870) (lf 1153027620231151792) (lf 130307497435301) (lf 3342691)) (node (lf 468400752277356552) (lf 44535120453701) (lf 2056427) (lf 15771959336))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 1728595) (lf 7986798679)) (node (lf 945853788618653843) (lf 8389140541) (lf 16980353237) (lf 3260675)) (node (lf 1351843) (lf 55530505183301) (lf 131407277777095) (lf 105562780467216)) (node (lf 876603) (lf 1044945627757707400) (lf 1957999) (lf 13087801408))) (node (node (lf 40134925950983) (lf 1466515) (lf 522468140014780484) (lf 16980599003)) (node (lf 954862087049461892) (lf 4362592315) (lf 17114587351) (lf 3309863)) (node (lf 95119098552453) (lf 117111747289221) (lf 860263) (lf 12885426211)) (node (lf 4094009381) (lf 1925339) (lf 7449747505) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468943) (lf 5436465223) (lf 4501537042519412064306)) (node (lf 112711552868493) (lf 16510337190) (lf 1108007568553951430) (lf 2089087)) (node (lf 6241296397) (lf 35738289143856) (lf 15504023779) (lf 3162443)) (node (lf 15503532199) (lf 113812943986823) (lf 128108541542600) (lf 17046683683))) (node (node (node (lf 2483200005) (lf 15435915366) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 5436465225) (lf 8389566565)) (node (lf 6493974569610265067656) (lf 1548349) (lf 1810525) (lf 9445881518900173848766)) (node (lf 532513) (lf 1153027620096835744) (lf 1062975421309026468) (lf 3285391)) (node (lf 97318121824393) (lf 468418346611163204) (lf 7315693613) (lf 12080144436))) (node (node (lf 4764803079) (lf 106114751733905) (lf 6107619411) (lf 16577781975)) (node (lf 46732801122323) (lf 8389107757) (lf 1826911) (lf 3178761)) (node (lf 1351717) (lf 55531042086981) (lf 131407143297191) (lf 116557896908816)) (node (lf 1532077) (lf 745549) (lf 8523735119) (lf 125357211287616))) (node (node (lf 9740205138888510980100) (lf 33538661720085) (lf 121510330785989) (lf 16846119099)) (node (lf 10738630792) (lf 8523358271) (lf 1144036915530088654) (lf 3309867)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 7047274537) (lf 1597603)) (node (lf 11879686309) (lf 6241787981) (lf 495455339618631728) (lf 1925187)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 7449731143) (lf 2023603)) (node (lf 96216999387271) (lf 8254890043) (lf 135254830145734) (lf 572024230804963390)) (node (lf 2214813719) (lf 35738154827808) (lf 55531981545509) (lf 3293515)) (node (lf 15503515783) (lf 127008023109831) (lf 1925227) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 16912449643) (lf 10000343173) (lf 10000343173)) (lf 4362477613) (lf 12396576851988690042896) (lf 7852564533)) (node (lf 1204243) (lf 4094124085) (lf 68725718556749) (lf 17249067201)) (node (lf 1319057) (lf 680003) (lf 56631493189671) (lf 3219847)) (node (lf 792726454291169416) (lf 114912455614661) (lf 68726792429645) (lf 117659824472116))) (node (node (lf 4765048839) (lf 1466419) (lf 14295916691) (lf 8523849851)) (node (lf 46732801122309) (lf 106115557138605) (lf 69825364418639) (lf 3178789)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 9076843046387410583718) (lf 9664552976)) (node (lf 1925295) (lf 1695949) (lf 110621361574202983892762670) (lf 138551351017536))) (node (node (lf 11342520455) (lf 522446697188851732) (lf 120960574963860) (lf 563017031416119356)) (node (lf 1310856) (lf 12953575611) (lf 17248788689) (lf 3309875)) (node (lf 6641602578041397330052) (lf 47834058006599) (lf 7047258153) (lf 14228414548)) (node (lf 12684992677) (lf 7315497029) (lf 958563) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 15772336214) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 4058707078566841466894) (lf 1859795)) (node (lf 1187857) (lf 4501284810151336230938) (lf 8255152219) (lf 141304358985951)) (node (lf 6375858209) (lf 106115557105825) (lf 4280113054993776934948) (lf 3211615)) (node (lf 26940786663433) (lf 7896134315035445444742) (lf 1007723) (lf 117659019165736))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 3288670225) (lf 114912724066449) (lf 974951)) (node (lf 10403094675) (lf 4362575925) (lf 14832853205) (lf 3187075)) (node (lf 303139) (lf 1728707) (lf 4353900032388126785574) (lf 9663963152)) (node (lf 1044931881915941000) (lf 128106595147913) (lf 139104127590573) (lf 15772057652))) (node (node (lf 13355835527) (lf 1482931) (lf 8043744303020015894674) (lf 8523833403)) (node (lf 12147925125) (lf 864795044787683500) (lf 12913288357382577635406) (lf 3326245)) (node (lf 88253503491431971867082756) (lf 125908377215173) (lf 7047274597) (lf 11274616867)) (node (lf 1417261) (lf 1695939) (lf 1076488969238724782) (lf 14227767363))) (node (node (lf 110510650499205) (lf 103366241173652) (lf 1761367) (lf 563013732344234044)) (node (lf 745499) (lf 140200686117039) (lf 122060556337312) (lf 3195205)) (node (lf 56628003282983) (lf 56629748359175) (lf 860233) (lf 15302156388)) (node (lf 15906218125) (lf 14832771277) (lf 974931) (lf 125357748158536))))) (node (node (node (node (node (lf 548869) (lf 139651399532616) (lf 548869) (lf 548869)) (lf 3154436111) (lf 15906611405) (lf 811091)) (node (lf 13490266249) (lf 135252682358950) (lf 531472590289027094) (lf 1153060609606779068)) (node (lf 4093911061) (lf 35738356260897) (lf 1859683) (lf 3227975)) (node (lf 96218610196615) (lf 98531217821735768159698950) (lf 128108608659625) (lf 1925283))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 16040714439) (lf 958565)) (node (lf 2951695242168969052168) (lf 12550824091) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 423372451980984334) (lf 1153027620231151776) (lf 1062977070778040516) (lf 3195245)) (node (lf 97318121824421) (lf 40136939708425) (lf 1941613) (lf 138549740404776))) (node (node (lf 1105927) (lf 106114751766697) (lf 5839167571) (lf 17114783975)) (node (lf 1220629) (lf 4094074925) (lf 16980353229) (lf 3293443)) (node (lf 1368227) (lf 55531042054213) (lf 131407277777063) (lf 9664225296)) (node (lf 10994736881380318609442) (lf 1044949476249747592) (lf 8523735143) (lf 109964048269376))) (node (node (lf 40134925950981) (lf 12550824083) (lf 522468140014780436) (lf 16980598971)) (node (lf 5838659603) (lf 69823350956091) (lf 17114587343) (lf 3326247)) (node (lf 125905692598437) (lf 125907840311429) (lf 7047274569) (lf 12886237248)) (node (lf 3020201997) (lf 1053962173398220994) (lf 7315529777) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 6376005711) (lf 2056439)) (node (lf 112161729912964) (lf 135252682358950) (lf 122060220809414) (lf 69826438225983)) (node (lf 6241624085) (lf 35738289143840) (lf 1876069) (lf 3195211)) (node (lf 127004935774343) (lf 127008023060679) (lf 128108541542568) (lf 17046986878))) (node (node (node (lf 4630683653) (lf 15772467302) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 5436448841) (lf 8389566549)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 4362346513) (lf 1597507) (lf 1062977070777794724) (lf 3342703)) (node (lf 128104984289447) (lf 468414498119122952) (lf 8389501005) (lf 13087703092))) (node (node (lf 4764852231) (lf 864788446912544936) (lf 5839151123) (lf 2023655)) (node (lf 3556941829) (lf 106115557187765) (lf 69825364451415) (lf 3211529)) (node (lf 29140078370853) (lf 55531042021381) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 1925293) (lf 745551) (lf 8523735087) (lf 126456722931776))) (node (node (lf 9740205152082650513412) (lf 270245118056103956) (lf 117112149942421) (lf 2072701)) (node (lf 10738630792) (lf 8523341883) (lf 14967087265) (lf 3326251)) (node (lf 125906229502117) (lf 8412670170696942895236) (lf 57731273269289) (lf 13422362659)) (node (lf 12685025453) (lf 7315529805) (lf 60480119504944) (lf 1925315)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 5302181903) (lf 2056419)) (node (lf 113809185431687) (lf 4228341811) (lf 1108007568553951430) (lf 572024230268092478)) (node (lf 6375612443) (lf 106115691421873) (lf 59930162274341) (lf 3342667)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 893035) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 16913358972) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 14027448521) (lf 7852433461)) (node (lf 1543675923) (lf 68723570860085) (lf 6241820749) (lf 17249050817)) (node (lf 1581217) (lf 811075) (lf 61029808136231) (lf 3277179)) (node (lf 1044931881915957412) (lf 128106595147973) (lf 68726792429613) (lf 125356405981236))) (node (node (lf 11208302727) (lf 3959857203) (lf 14698602707) (lf 8389615707)) (node (lf 12147925139) (lf 139101174472885) (lf 6376054863) (lf 3195173)) (node (lf 55528088969221) (lf 117111747322053) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 1532067) (lf 1679555) (lf 140203773452495) (lf 139650862661696))) (node (node (lf 13490004103) (lf 522450545680875540) (lf 117112082825364) (lf 563017031415988284)) (node (lf 10738630792) (lf 140200686117051) (lf 14832771233) (lf 3244351)) (node (lf 8412490009117514285188) (lf 56630151028807) (lf 7047258185) (lf 14362001443)) (node (lf 11611185293) (lf 5167947789) (lf 958547) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14027448519) (lf 1859763)) (node (lf 26939175854089) (lf 12819341499) (lf 6376087635) (lf 141304358887647)) (node (lf 1812127759) (lf 141300197728433) (lf 4280131071041755185188) (lf 3318163)) (node (lf 468400752277372964) (lf 8486430125394151096454) (lf 1941739) (lf 125355600674856))) (node (node (lf 11074183301) (lf 4362477585) (lf 14027432081) (lf 974935)) (node (lf 12013707411) (lf 68723839311925) (lf 16980353243) (lf 3195139)) (node (lf 319523) (lf 1859779) (lf 4353927054535982366758) (lf 10939924496)) (node (lf 385069) (lf 128106595131529) (lf 130307497500845) (lf 138550545711156))) (node (node (lf 13356032135) (lf 12550840499) (lf 1744981) (lf 8255135803)) (node (lf 14295408773) (lf 1135012671898730668) (lf 14967070935) (lf 3162407)) (node (lf 88255274378863047984037892) (lf 117111478853765) (lf 7047274597) (lf 11275624488)) (node (lf 3288703013) (lf 1794255) (lf 1144045712696787118) (lf 14228676692))) (node (node (lf 11342520453) (lf 99517749035156) (lf 52232641372183) (lf 141304224522429)) (node (lf 12483518610) (lf 17114325179) (lf 140752388325536) (lf 3227973)) (node (lf 56627600613383) (lf 56630687948871) (lf 860201) (lf 15435874339)) (node (lf 3288719399) (lf 15906513101) (lf 974899) (lf 126457259802696))))) (node (node (node (node (node (lf 155655) (lf 117661971955796) (lf 155655) (lf 155655)) (lf 7449468967) (lf 8707854109071898083468) (lf 811059)) (node (lf 7379454313395251101828) (lf 16510337202) (lf 531476438915268630) (lf 1139548160517701820)) (node (lf 6241394709) (lf 35738221944865) (lf 6913040483) (lf 3293511)) (node (lf 127005338443943) (lf 118211393167559) (lf 128108608430249) (lf 16912449571))) (node (node (node (lf 2483134469) (lf 138553766936676) (lf 2483134469) (lf 2483134469)) (lf 4362477615) (lf 16040845519) (lf 958549)) (node (lf 2951695242168969035784) (lf 16845856923) (lf 14698569883) (lf 9445881521099733975230)) (node (lf 1318945) (lf 9445602264933595480224) (lf 1062977070778040484) (lf 3309933)) (node (lf 92919941079177) (lf 44535120453641) (lf 8389501029) (lf 139649252048936))) (node (node (lf 1543577607) (lf 97318390276241) (lf 6107603027) (lf 17114783959)) (node (lf 3556941843) (lf 68723570810925) (lf 139103053717709) (lf 3326211)) (node (lf 1466531) (lf 46734143692805) (lf 135805324288167) (lf 13087408144)) (node (lf 1433773) (lf 1044949476249731208) (lf 7449927759) (lf 116561118134336))) (node (node (lf 40134926016521) (lf 1482805) (lf 522464291522641940) (lf 17114816731)) (node (lf 5838659591) (lf 4362592303) (lf 140202699612375) (lf 3195179)) (node (lf 99517145063557) (lf 125908377182341) (lf 7047274537) (lf 1597475)) (node (lf 7315234853) (lf 1679437) (lf 60480388137040) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 15772319828) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 7449747535) (lf 2023651)) (node (lf 3154255887) (lf 4228358203) (lf 135254830145746) (lf 572024230805094494)) (node (lf 270233571573268492) (lf 292768064666468384) (lf 59930162520133) (lf 3244363)) (node (lf 15503581351) (lf 118210990497927) (lf 128108541313192) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 3288703017) (lf 5436448785) (lf 8389566517)) (node (lf 7674638256168252850316) (lf 4362575931) (lf 6241869909) (lf 17249067261)) (node (lf 4362346513) (lf 565315) (lf 1892455) (lf 3252619)) (node (lf 128104984289445) (lf 468418346611163144) (lf 8389500973) (lf 109963242962996))) (node (node (lf 2617434119) (lf 797232803100295312) (lf 14430150867) (lf 2023639)) (node (lf 5704425477) (lf 139101174472891) (lf 6376087639) (lf 3293449)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 9076870068535266394278) (lf 125353990062096)) (node (lf 1433763) (lf 876635) (lf 69826438291535) (lf 12885778496))) (node (node (lf 9731907719) (lf 522450545680990244) (lf 121510330671253) (lf 68727732019261)) (node (lf 1310868) (lf 8523341871) (lf 14966988961) (lf 3227955)) (node (lf 125905692565637) (lf 8412670172895966150788) (lf 860261) (lf 13423108168)) (node (lf 11879686285) (lf 5436448781) (lf 59380607877168) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 7449862223) (lf 2056403)) (node (lf 113261375783055) (lf 8254906427) (lf 1794139) (lf 572022031244836926)) (node (lf 4228128791) (lf 106115691323553) (lf 4280131071041755430980) (lf 3178833)) (node (lf 1384489) (lf 127007486173319) (lf 909419) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 17046683755) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 14027448465) (lf 2023543)) (node (lf 3422740499) (lf 8389107771) (lf 8389369941) (lf 141304291885248)) (node (lf 12953329809) (lf 1614019) (lf 4353927054535982596166) (lf 3309947)) (node (lf 1044928033423917192) (lf 110514274869385) (lf 110016824868412175078228012) (lf 126455917625396))) (node (node (lf 13355786375) (lf 3557187603) (lf 14430134419) (lf 8389615675)) (node (lf 14295408787) (lf 139101174472877) (lf 8523604055) (lf 3227941)) (node (lf 55528894341157) (lf 125907840344261) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 1925307) (lf 1794253) (lf 140203773452463) (lf 13422362691))) (node (node (lf 110512261111943) (lf 103915996881045) (lf 990909030104334484) (lf 563017030879117372)) (node (lf 221203) (lf 12953575599) (lf 17248788641) (lf 3350935)) (node (lf 8412526040113556504708) (lf 56630687899719) (lf 7047258153) (lf 14362632278)) (node (lf 15906218149) (lf 7315628109) (lf 958515) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 139652339056726) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622121) (lf 14966989007) (lf 1728691)) (node (lf 44532435656713) (lf 12685107355) (lf 8255168603) (lf 141304358756543)) (node (lf 4228079639) (lf 141300197630113) (lf 130307766132933) (lf 3162467)) (node (lf 468396903785332744) (lf 8486466157489704943750) (lf 1958123) (lf 126455112319016))) (node (node (lf 13221666949) (lf 106114751783081) (lf 14027399313) (lf 8523800679)) (node (lf 14161191059) (lf 4362575917) (lf 139103053766869) (lf 3227907)) (node (lf 417827) (lf 1613893) (lf 4353927053985891008550) (lf 92368640737296)) (node (lf 483373) (lf 1044949476249747652) (lf 1067481769849749676) (lf 139650057355316))) (node (node (lf 891803995215036551) (lf 12148170899) (lf 51132995624981) (lf 114248139091603012690067514)) (node (lf 14295670933) (lf 1135011022429913260) (lf 17114587355) (lf 3211559)) (node (lf 88255274414894044026257412) (lf 125907571875973) (lf 57731273498697) (lf 12080021539)) (node (lf 4094042157) (lf 1925327) (lf 7449976913) (lf 14362001475))) (node (node (lf 13490004101) (lf 846776247694688404) (lf 531476438915366982) (lf 139104127525053)) (node (lf 14631256219) (lf 17114325167) (lf 1153043565163184288) (lf 3293509)) (node (lf 10846892702916925472774) (lf 56630687883271) (lf 7047028777) (lf 15436374118)) (node (lf 4228259887) (lf 14832738501) (lf 1007715) (lf 13422649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa32fc59b0cbd 0x184c145483d86ee 0x96c14342838506 0x20fe32986928517) (w 0x118a420c4450905 0x762421c6710c02 0x1a4a17ac2f505f6 0x140a422c5fb0c02)) (q (w 0x17ec24048478d66 0x13a42454481890e 0xddc24044878c8e 0x184c30e854e9093) (w 0x21362e286909097 0x1a8a427c6490d45 0x3f2428c6110c2e 0x182424140bb8176))) (q (q (w 0x185c23948538bfa 0x198434048558d02 0x2166222846490af 0x19d242dc647091d) (w 0x1844249485d8ca6 0x13841c3848d891a 0x217e28385368927 0x218633086b10d09)) (q (w 0x11fa431c0df08e5 0x19843424865888a 0x21a635984fc90cf 0x1abc33082d90d09) (w 0x21b62b185ec90d7 0x1f2a437c6050a35 0x21c63c887c50b12 0xe34325818b0aa5)))) (q (q (q (w 0x21d61c6849090e7 0x1a3a43bc6530d1d 0x21ee23f88798c02 0x11c2234c62708d1) (w 0x1984341487d86aa 0x22061c7848c90ff 0x2202432c63d10c9 0x1abc433488389c6)) (q (w 0x221631c869090cf 0x9ea443c16103b1 0x9140ec48898c26 0x22361aa84789117) (w 0x9b2447c2e10621 0x1eba136c2750bee 0x204a13ac7f701be 0x1a4a2fbc7bf01be))) (q (q (w 0x194434948918c72 0x1bac38e87129127 0x9ea44ac1c507a2 0x21ea44bc0d904be) (w 0x7a20cc4150832 0xb84143487b871e 0x226e16a86849133 0x1bb60e286c90dd9)) (q (w 0xa1a44ec44f08e5 0x624141489f8c92 0x228e22284669143 0xb540b082f50645) (w 0x229e1318286914b 0x762454c6070a35 0xfe41e248ab8cca 0x7ac0ec48ad8786))))) (q (q (q (q (w 0x22c60c18282915f 0x1ea217ec2fd03b1 0xce443d48b3826a 0x22d609a87c690f7) (w 0x146a45bc1350f91 0x13c434248b98a0e 0x50c0a281b69177 0x22fe2d28688917b)) (q (w 0x2202451c6271145 0x187c14448c189ba 0x198c25448c38c22 0x231e3248288918b) (w 0x712464c60908cd 0x130c43346eb8dd6 0x23362e286969197 0x6dc17f81eb04a1))) (q (q (w 0x14da467c2830372 0x234e28388d18b8a 0xa2246ac8450905 0x5140a388d78c9e) (w 0x236e164867491b3 0xc4a46ec5a70cf5 0x18407a48df824e 0x238e11e831291c3)) (q (w 0x9c2472c35b0a51 0x52c0ce48e78c12 0x23ae175831091d3 0x1afa476c6610d45) (w 0x2c37488ef8e5e 0x14a40fb85c091e3 0xb640ec48f38a4a 0x23bc38742d185a2)))) (q (q (q (w 0x9f2477c3d10016 0xd9c4794887910e 0x23de397870e91eb 0x149247cc5ff0a31) (w 0x199431048fb8b72 0xaac13d48fd84ca 0x1b1e36486c691ff 0x145a364c25f0185)) (q (w 0x240e23189018c0a 0x19ac482c2610c41 0xb84449466b88aa 0x241e0a9819c9127) (w 0x9840ec49098ae6 0x243632986709217 0x146a487c0d108c9 0x1f12488c1530af2))) (q (q (w 0xc42489c7cb068a 0x19a40ec49158472 0x245e2d786728cd3 0x118a48cc21d0625) (w 0x1afc005491b868a 0x182423246bf8d82 0xd143da46c184e6 0xfcc338491d8f5e)) (q (w 0x63c4858286923f 0x96c13c4921828a 0x61e0c381d89247 0xc84492c2e10d21) (w 0x23c647881c4924f 0x9c2494c16d1245 0x1ba40e2492b8c06 0x24b62ff85168dd3)))))) (q (q (q (q (q (w 0x762387c70f07a1 0xa84443492f859a 0x19d2150c5a30c32 0x24c623188878c02) (w 0x24ce1a285710755 0x242247ec45711f9 0x7cc13d49358472 0x24e62dd8526926f)) (q (w 0x1a4a49dc33f08cd 0x1ae4005493d8c06 0xbe435246b98d76 0x19a62d186688d77) (w 0x1a9249fc33f08c5 0xd9c29449418cc2 0x18ac2d386709287 0x251e265848e928b))) (q (q (w 0x9c44a4c6030ce9 0x253612982869297 0x18824a7c36708f1 0x254e229895184c6) (w 0x11924aac18b0f21 0x244c2314957818a 0x256e227848e92b3 0xa9615382a50c41)) (q (w 0xa9e2d782c70ce5 0xc3a4aec08501e9 0x8dc189495f847a 0x24be169892e92c3) (w 0x23724b1c1f305b9 0x100429349658c56 0xcfc23c49678a52 0x25ae093830c92d3)))) (q (q (q (w 0x25b626b82eb0d25 0x9cc4b7c6070a31 0x34425b885892e3 0x85404c49738c5e) (w 0x121430285368133 0xc94121892e842b 0x92417a49758652 0x9e24bbc3250656)) (q (w 0x7c4341861903d6 0x25ee2e2868e92f3 0x22524bec4b708c9 0xc024bfc0f901f6) (w 0x7624c0c1c70396 0x7b412749838bae 0x261619483250422 0x122a4c3c5c50bd9))) (q (q (w 0x12424c4c45509ba 0xa024c5c64f08ae 0x1a9a4c6c32b03d6 0x263e32782f909c6) (w 0x264616a8835125d 0x1d024c9c33f0a55 0x18c423349958862 0x26663e58913132f)) (q (w 0x1bea4cdc5070a71 0x12dc33a46fb8e66 0x9e24cec62d0ca6 0x267e0e5825d02ea) (w 0xa024d0c05d0511 0x132427c49a38296 0x269e21285dc934b 0x173e2e785d11129))))) (q (q (q (q (w 0x6524d4c50b0a9d 0x230c14389ab8426 0x15407949ad8c3e 0xa1c4d089aa935f) (w 0x266a4d5c4910512 0x171429c49b18b8a 0x26d609b84fe9367 0x140a4dbc5ff0a6d)) (q (w 0x26ee26289b98872 0x19ca4d5c8d91355 0xdc42ab49bd8b4e 0xb8441f49bf8b86) (w 0x12442a482889383 0x3cc01980ee9387 0x271e2558478938b 0x9f413d829d12c5))) (q (q (w 0x272621883b092c7 0x83419449cb80ce 0x273e0c78284939b 0x141c4e8c3770a75) (w 0x27562e1853693a7 0x7624ebc62310b9 0x18e441f49d985e6 0xa124eec4d713b7)) (q (w 0x15324efc64905f2 0x1acc4c749e18b86 0x11143118464931f 0x189c40849e3896e) (w 0x18e446649e58c46 0x279e1bb8484919b 0x154a457c20f115d 0x97445749e980ae)))) (q (q (q (w 0x27ae195827b0502 0x21024f6c62712f9 0x37c23a48418c7a 0x27c62e2887693df) (w 0x154a4f9c61d04f1 0x187413e49f58c8a 0x27e6325855693ef 0x27ba4fdc2110651)) (q (w 0xff428149fd889e 0x1b1e363800a93ff 0x14aa500c4e30919 0x19c1d84a0383e2) (w 0x281e21885ee940b 0x273617b89cd0509 0xa22504c2e113b9 0x19044b64a0b8326))) (q (q (w 0x283e14e8300941b 0xb7217ec2ff05f9 0x5c413e4a1183a2 0x285610b82849427) (w 0x192433082ff0d4a 0xa2c1098288942f 0x10c44c34a1984b6 0x286e326828a930f)) (q (w 0x28761458a19141d 0xf1250fc4ab10b1 0xb844ed4a218722 0x24de49b827c9447) (w 0xc3a42dc4e310b5 0xb841414a2585d6 0x1a5c514c179144f 0x28b62e285e89457))))))) (q (q (q (q (q (q (w 0x1f324d1c2ab1345 0x8341414a2f86ee 0x28ce17e828a9463 0x25b251ac5070a75) (w 0x9ea4b6c6410ca6 0x28ca51bc25b143a 0x190c4e94a338c92 0xbe4324828a93a7)) (q (w 0x96c50b82d09473 0x28f633486a49477 0x1d2a51fc23b0ead 0x171429e4a418476) (w 0x291626184729487 0x762523c4cb09f9 0x2782524c2d7059e 0x3444be49e186e2))) (q (q (w 0x74416f497d8c6a 0x8444a04a4b838e 0x18643524a4d9492 0xbdc5188328949f) (w 0x294628f86809463 0x1bf24b0c2c312c1 0x23de1a883d111ee 0x1a0a529c5a70b5a)) (q (w 0x9ec4f586190b3a 0x1aaa4f5c2d5064a 0x209a354c6a90c1a 0x262355c803068a) (w 0xce41cf405980b2 0xe7e2cf85da8133 0xe6a1cec3390739 0xcec22d439b8672)))) (q (q (q (w 0xdbe19b836e88b7 0xdaa1b4c33706d1 0xcdc1b6436b866e 0x6560a2819486db) (w 0x16fa2edc59f0bb9 0x16742e045bf8b3a 0x5d60a181748b83 0x5da0b9c14302e5)) (q (w 0x50c45741778286 0x22be2cf89a68bbb 0x5fa2dbc5950b6d 0x4f40c0417f827a) (w 0x96609f82588303 0xd421a9c32f06a5 0xcc41c04351865e 0xe1619883848703))) (q (q (w 0x56a1c1c3310705 0xcbc1a7415b8276 0x174e2cb85d2869f 0x572284c5990a11) (w 0x4ec0af415d8276 0x269e2af89d282bf 0x21324e9c6431079 0x18cc488484d8c7e)) (q (w 0x25e616c89789223 0x267a490c64d1241 0x18444d6499f83aa 0x10662698418935b) (w 0x29324e1c64b1385 0x1654529431d863a 0x173e2cb85ce949b 0x261a452c1431149))))) (q (q (q (q (w 0x190c4f349878aca 0x1b16362800a93cf 0x2a35ec6bd0015 0x1b9c0e2400b8d86) (w 0x1b0e3778258838b 0x962373c6f104b1 0x1c2c1e842598de6 0x1bc638683d08ddf)) (q (w 0xf42379c71107a1 0x1c541e8470b8e26 0x1c36391850887a3 0x1422388c7210a11) (w 0x1cd432f45098e3e 0x1c5639c865e8e27 0x1b7232fc7370cbd 0x1cc437746dd8e62))) (q (q (w 0x142639885088ddf 0x1c9236ac7330da9 0x1ccc35e471f8e66 0x71639981c48d7b) (w 0x1b5a378c7330de1 0x1cbc37046d78e5e 0x1bf639786fc8dc3 0x1b0a382c72f0e09)) (q (w 0x1cac00546c38e5e 0x1bce39586f28017 0x1bfa367c71d0d9d 0x1c7438346ff8e3a) (w 0x1b1638e86c48e0f 0x1b6a385c71d0e15 0x1bdc37246db8dee 0x1b4637b86d08dcb)))) (q (q (q (w 0x7a37bc7ed003d 0xcec00f43db87b6 0xcde19b801e8677 0x7a38ec767003d) (w 0xce400f432d865a 0xcf619e801e8673 0x7a1eac3d5003d 0x1e5400f43e187c2)) (q (w 0x1c8e3f2801e8e43 0x7a392c7d9003d 0x1f0c00f472b8fba 0x1cc63f8801e8e5f) (w 0x7a399c7f5003d 0x1fa400f47358fc2 0x1ce63d6801e8e6f 0xf9200fc747003d))) (q (q (w 0x1dac1f2401d803a 0x4e00983e48e8f 0x1d1a00cc01907c9 0x1e1437b43e58f0a) (w 0x1c7609c871c8def 0xcf2196c7690659 0x504386433d8292 0x1c460a087108e1b)) (q (w 0x1c82284c1410a11 0x1dec39147218eba 0x1c963b787248e47 0x1cba395c7730e55) (w 0x1e24398472f8eca 0x1cce3c687328e63 0x1cda39ac7770e69 0x1d8439c47378efe)))))) (q (q (q (q (q (w 0x7e39e801e8e73 0x106239ec9210505 0x15fc4e544198c82 0xc7618a831c8e8f) (w 0x26aa3b3c32f1499 0x181c139476b8c9e 0x1e560a989708f0b 0x19ec3d6c5a50a55)) (q (w 0x11d4255861b0f87 0x54c28e47d988f2 0x54c454826e8fbb 0x114c1ae833a8fc3) (w 0x1f96261847308f2 0x54412b825511e1 0x5d23f4c26d04e2 0x1fb613e8937006a))) (q (q (w 0xc4a3f0c6330fc1 0x18bc4de47f18576 0x248631589bc8feb 0x62c4b8c64d0aa5) (w 0x137c27280189357 0x1714515899a937b 0x28ae0fc86849397 0x100430b8a4d8b7e)) (q (w 0x130c42a847308f2 0x294e107825090ab 0x11d252ac2fd113d 0xbac1864a57867e) (w 0x296e068846694b3 0x297606b80dd0e41 0x297e11e85a7140d 0x1eda530c2bb14b1)))) (q (q (q (w 0x1afa531c7af06ee 0x120c240844d06f2 0x1354267870a94cb 0x29a62e287b694cf) (w 0x29ae41483451009 0x9f2536c23d0621 0x29c612d8a6f82ce 0x20a2539c56f0f69)) (q (w 0x15d44144a758ade 0x15ec3fd4a77900a 0x15bc4134a798ade 0x29f62b7880894f7) (w 0x29fe46181890675 0xcda526ca4d0d01 0x2a0623c886308a6 0x2a0e31286290f69))) (q (q (w 0x2a1623884011499 0x2a1e26188570cc2 0x9ba503c57b140d 0xca2544c1530c66) (w 0xbee524831d05f6 0xc94121824913b1 0xbdc194431d8656 0xc74524824313b3)) (q (w 0xc7619f84768487 0x2a2217dc2fb0649 0x1a423fac7f50c06 0x185432885570b86) (w 0x2a3615583129517 0x974547c03d04f1 0x25e410781d9133e 0x267e4f5832b064a))))) (q (q (q (q (w 0x19c2548c6f9069d 0x2a4e31585190bfe 0x23be224844711dd 0xa0454ac14b0a35) (w 0x11a423180c50c0a 0x23241384a978c62 0x1a140f888aa9533 0x5f447848ab8d12)) (q (w 0x19843534a9b82f6 0x267e16a899e953b 0x9ec01e81f702e9 0x1a24342861904f2) (w 0x2a8630b8490953f 0x2a8e2e184cb0d45 0x17a2552c2390625 0x672553c5950b2e))) (q (q (w 0x16da554c13d0276 0x672393c70b0e4e 0x2a72555c5130302 0x12ac45f4aad8c8e) (w 0x2ac620285be955f 0x232559c0610345 0xafc18944038806 0x2ade263887c956b)) (q (w 0x4c00c801d0e5d 0x4c00c87329573 0x1ac454e4abb9072 0x2afe2558464957b) (w 0x179a560c2ed0d25 0x1de2561c5950b2e 0x2b1609d81410a32 0x1fbc563c5a70a2d)))) (q (q (q (w 0x2b2619783350fc6 0x16542cd86731065 0x2b3632989209597 0x19c2567c0c508e5) (w 0xb9c1884ad18b36 0x2b5632b867495a7 0x5ec29c4ad7856e 0x8043484ad98b92)) (q (w 0xcbc2314adb83fe 0x80434b4add8666 0x1bbc38b4adf83fe 0x192c1c6848a95c3) (w 0xd3c363870095c7 0x9ea572c32f005a 0x166428c4ae784b6 0x2b462ca8ad095d3))) (q (q (w 0x240a575c1df0cf5 0x2b52576c5b30696 0x24b43384ad58562 0x14ea577c5b307d2) (w 0x7f44cd4af180a2 0x141c28c42018402 0x2bd616a8ae695e7 0xd3a578c04f15e1)) (q (w 0x141c28b434f87d2 0x2be6168827e95ef 0x1a3a57dc2d51245 0x224257ec59b0b2e) (w 0x145a57fc2e50cb6 0xe342a64b0187ee 0x2c16157810e9607 0x1a0251ac63b1469)))))))) (q (q (q (q (q (q (q (w 0x16545744b078b4a 0x16d40ef867295d3 0x2c2e49686729613 0xc32586c041066d) (w 0x2c22587c2b105c6 0x1c8a584c5b511f2 0x2c46009801d0032 0x266a575c1e115d5)) (q (w 0x1e244c84b138c76 0x64c146499185aa 0x2c5e1708692962b 0x1232586c1431619) (w 0x1f4455c4b198996 0x2c661b88b189573 0x2c6e2ca85990a2d 0xce258ec65b0d21))) (q (q (w 0xfb44214b1f803a 0xb044784b2187d2 0x2c8e32a867491e3 0x2c9610f822b0dd5) (w 0x7400980190e69 0xe3c2484b279036 0x111c2314b298c9e 0x1a5c2fc86949657)) (q (w 0x1a5e2278ae28d2b 0xdaa571c3710919 0x2cb6239847507fe 0x2aea007c00f01b2) (w 0x9e255dc839003a 0x1242597c1470286 0xe3c58f4b318732 0x1c41e24b1f870e)))) (q (q (q (w 0x22b41b783c280e3 0xf1401b83be915b 0x2cd61b783be9667 0x9ea59bc8d91359) (w 0x86c1cf4a8f951e 0x2cee55688ed1673 0x1ec1ac843b0781 0x10ee22b833a80f7)) (q (w 0xc42569c22515a5 0x16cc28b4b3d8402 0xdaa1a1c62b0686 0x14c1c045b38802) (w 0x103c20585368703 0x2d060a5827c967f 0x1f5a59ec2e71679 0x2d0e198832f0756))) (q (q (w 0x56a5a2c4e70915 0xaf4339415b83ce 0x150c212839c968f 0x2d261ad81748a87) (w 0x14025a5c60113a5 0x18fc4f84b4d886a 0x35403a872093e3 0x3d25a7c0ef01e6)) (q (w 0x26325a8c07f01b6 0x263635982f505a6 0x25025a9c6b513d5 0x132c4484b558c92) (w 0x22ee27688ba96af 0x11e250fca1f0d0d 0x540434b598986 0x93a5adc0f301c6))))) (q (q (q (q (w 0x192417d4b5d83e2 0x2d7434442fb85f2 0x19345054b5d8656 0x2d7e2d38b0a9417) (w 0xeb2585c62b1615 0x15c1ce4b61868a 0x2d8e247849109c2 0x3c24f4c05513d1)) (q (w 0x2d7a5b2c28900aa 0x1e725afc633057a 0x1ac417d4b678ade 0x2da6358894085f7) (w 0x12425b5c07901e9 0x1d419d4b6d9186 0x171c1ba853696df 0x2dc61bb83aa86eb))) (q (q (w 0xd425a4c35d1691 0x5d25b9c6b90df2 0x2dde13e8b75926e 0x2de631380c510b1) (w 0x28b25bdc5bb0d0d 0x196c44a4b7d8ac6 0x1a5434984130b9a 0xaac4eb4b7f88fe)) (q (w 0x2a5e1a28a969703 0x20fa48dc6311235 0x86c50a4b838c82 0x2e162278490942b) (w 0x63c2eb8a4f13bd 0x2e1e2e5868e949f 0x106a0f8c1f10645 0xc8e2e583730832)))) (q (q (q (w 0x2b1a20cc63f12f5 0xcfc238441b8c56 0x2b1e227847092f7 0x1aa43538a150cd1) (w 0xd1428d4b8985fa 0x2e361ad84709717 0x90a5c7c4c30d11 0x31449b4243826e)) (q (w 0x2e4e11e85ec9723 0x1462480c90108cd 0xc4a5cac5070ab6 0x22125cbc2c115d6) (w 0x127423248858ca6 0x15bc564449d8932 0xaf43fa4ac98fc6 0x11c401f84728feb))) (q (q (w 0x2e6e285839c9733 0xa0413d825f1619 0xcbc1998466973b 0x19b45644b9f81a2) (w 0x15ec1d54ac98c46 0x17541c4854c9743 0x15dc28d4ba38c8a 0x2e9e0b48280974b)) (q (w 0x23aa5d4c64b1605 0x2eb611b8bab825a 0xcb25d7c4e50d51 0x9c25d8c01d0026) (w 0x1f6a5d9c0d10576 0x188c31387ef0986 0xcc42c083ac976b 0x54c5d24bb7865e)))))) (q (q (q (q (q (w 0x2e963148335065e 0x1f625dcc1f702e5 0x21407847d986b6 0x21d632588749777) (w 0x11d25dec52308ed 0x119c3ed4bbf86b6 0x2cd65998b349783 0x16ec33082d70d05)) (q (w 0x2f162f186949787 0x12425e3c4370a01 0x3ba5e4c48f0846 0x2040754bcb826a) (w 0x11cc1ff8474979b 0x2f4611b8310979f 0x2f4e10e82e10651 0x12325eac4c108f1))) (q (q (w 0x19bc28b4bd7872a 0x10a426584f88cdf 0x1a8c59c86a697b3 0x2f761ad852497b7) (w 0x9ea5efc0c504e1 0x27bc23c861f0cfa 0x6344fa4be181be 0x1a124fac3910a16)) (q (w 0x27fc3444be38c2e 0x1ad409a84fc93ff 0x10e41ab83c097cb 0x2fa62e2888497cf) (w 0x11e25f5c0c51145 0x2fbe06f8bed86b6 0x35412f84570185 0x124c460801897e3)))) (q (q (q (w 0x2fce04283c69183 0xca25d8c0191761 0xc4a5fac1b50426 0x1fac5d84bf7825e) (w 0x2fe62708bd69763 0x1d41c78be71181 0x2f9e06280ec9183 0x14a25fdc453177d)) (q (w 0x13744624bfd8a16 0x2ffe2728bb0918b 0xeb2600c6b51135 0x184601c32f0662) (w 0x13742708bb0980b 0x1f6c3148b9e980f 0x137c33384a89813 0x107c21086a88953))) (q (q (w 0x11c430b86809817 0xf02606c3f907fa 0xb0448b4c0f80fe 0x8f421885ec922f) (w 0x304e22a848e9823 0x24e260ac0d70659 0x8e42f64c1783d6 0x306e15e826e9833)) (q (w 0x305260ec45710e9 0x2143f64c1581ba 0xe261c483c48fdb 0x3b260fc07507b5) (w 0x1f41964c2180ea 0x6340db4c2380e6 0x309e06f889c984b 0xf0a563c35b158d))))) (q (q (q (q (w 0x2c7c5d8898b183e 0x123a60fc7eb0ed2 0x307c614c455180e 0xb841464c1f8c9e) (w 0x307c21c83c69857 0x115c43a876a983f 0x1d41968c2d84c6 0x2ec260fcc1f010a)) (q (w 0x193c21c8c299852 0x1fc1e383c3083a 0x37c5e04c1f983e 0x30be52d87aa9783) (w 0x1f6c196862702e2 0x113c22b83950a52 0xccc247848d0c36 0xe56603864f065e))) (q (q (w 0xa2414182610bb9 0x1e4c0c581b70372 0x1fac2b485810fce 0x193c1ca8c28980f) (w 0x30a62608470872b 0x186c2924c31889e 0x119c06280f09867 0x189c1978333186b)) (q (w 0xe561ca8c310fb6 0x15429480350659 0xa1c141861d04c6 0x30e61318288986f) (w 0x1f9c3c9818b1846 0x2d8a61dc5690b02 0x98c22b82890316 0x300a61ec64f1846)))) (q (q (q (w 0x1f5c1ca80611876 0x14921cac64f183e 0x2ee630d85291772 0xc325dbcbb70fad) (w 0x37c3d58c1f8576 0x11fc09084670fb6 0x4d406287c1090a 0xcc407980f1024e)) (q (w 0x1f7c31e832f0666 0x46460f4c3f872a 0x30de3248c3705c2 0x30dc620c4d70fe5) (w 0xcc431e847f090a 0x30fc19983950fbe 0xccc0628bc0872b 0x8dc3a24bc1865e))) (q (q (w 0x49c09983130f26 0x9f407782ab02d2 0x1eac12d8bc104f6 0x1d45db4395872a) (w 0x35c611832d0f26 0x271406284670fb6 0xe543e0813501de 0x30fc030832f0666)) (q (w 0x2ede32687e6872b 0x2fea61bc18b036d 0x1d40794bfb81ae 0x11e433f8c32987f) (w 0x96c06f827b13de 0x18a43f787db0f56 0xe561ca86230c4e 0xccc60180611869))))))) (q (q (q (q (q (q (w 0x2ec2619c627065e 0x124424784a30846 0x193c2278c3108e2 0x3cc09987449863) (w 0x30c461987da986b 0x2db2618c3950ab2 0x3140bc80f10776 0xcc431384670a76)) (q (w 0x156419a832f0666 0x160c3f3863b0c9e 0x2ca406e832c8777 0x1f6c2278bfb08ea) (w 0xe5461887d70776 0x30c615d830a8777 0xbe43e08c438472 0x171414187f305c2))) (q (q (w 0xcc429d853702f2 0x1d44d64c45866a 0x1eac06f89ef01e2 0x1f9c3c98769188a) (w 0xeec3ef863d0ab2 0x26b61ca85830b12 0xb843e08a6d0e89 0xa0c09381350106)) (q (w 0x3140bc80ef01e2 0x1f6c31384670a76 0xcc42c187e7135a 0x156419a832f0666) (w 0xeec3ef863d072a 0x114c03e8a7e8777 0x26b63b4847501e2 0x4cc5a184310e89)))) (q (q (q (w 0x26b406b8c2301e6 0x26b63eb8c330fb6 0x300c03080671869 0x1f5c2ac89ad0f26) (w 0x17ba1cac3bb072a 0xc2a1ddc6870b4a 0x4ac18949ad85c2 0x132c21484fe9867)) (q (w 0x301e61d8c06986b 0xccc19884d708fd 0x119c0998be69877 0x1b8a5f3c0670e8a) (w 0x14ea034c0690d9e 0x2e943c946cf82f2 0x311e17c8282988b 0x1f8a622c0851889))) (q (q (w 0x1f8a624c3950ade 0x2b22622c395188a 0x187c1434c4b872a 0x311460187d6989b) (w 0x18945cf4c4f80c2 0x113c3ed83950fc6 0x4d453087c0973f 0x311461e4c51824e)) (q (w 0x2e943c98c5101e6 0x216c3f983950fc6 0x31246274b9f973e 0x30f62618470974b) (w 0x130c622c6af10ad 0x31443ed87f3189f 0x3cc07880c51146 0xcbc5d285170b4a))))) (q (q (q (q (w 0xe543f18625066a 0x1f7c6248c4b0fde 0x62c1444b9f973e 0x312e06f827c974b) (w 0xcbc5e08b410a35 0xe543f18625066a 0x31245cf87ab04b6 0x2a5654a8c4a872b)) (q (w 0x12ac5da885d0fdd 0x28dc3088863148a 0x3bc51981350fe6 0x37c49b827b0556) (w 0x2e7e12d87eb0ed2 0x3c458683b71315 0x26025dac64f16ca 0x62461f8175026a))) (q (q (w 0x35458688c11106 0xe543f58041176a 0x96c32782890516 0x4d450e82789183) (w 0x193c12d8883187e 0xdc01f80f0943b 0x216c52c87f2976b 0x1f0407182bb08da)) (q (w 0x1eac0798127026a 0x11b600a8395176a 0x193c02a805716d9 0x1d1416188e29893) (w 0x18407981270266 0xd6c3eb857b1806 0x30140794c51872a 0xd6c3eb857b026a)))) (q (q (q (w 0x2b2462887c1072a 0x256e327895a9593 0x15642b48bb7180d 0x301626584fa976f) (w 0x1a9c20084df17fd 0x130c33086af10ae 0x29860958a6097ff 0x7e417e864917fd)) (q (w 0x1fcc357886710ae 0x130c5cf87ab14c2 0x1fbc1ca87eb0ed2 0x18f423f4b9f9592) (w 0x301e06f8af497ff 0x2f3c21184bf1761 0x113c247849108e6 0x2ec656487ef0c9e))) (q (q (w 0x2ec460a8c4908d9 0x301c31c8c3b0fbe 0x2b243f78b9f0f82 0x7640f8887e88db) (w 0xa0c13082171492 0xbe45b486b1050e 0x11b43f981f18c92 0x1fac3b48b9f0f82)) (q (w 0x762236cac90fde 0xa2414182610436 0x1fac3b4818b02ca 0x2e7e25586869593) (w 0xedc3ef8beb01e1 0x1f6c1ca832f071a 0x1845f343b788da 0xcbc1998bb71806)))))) (q (q (q (q (q (w 0x2ec623687db0c4e 0x118c3e0810d0619 0x3140778127026a 0xa1c3ef82e11146) (w 0x64c19682631316 0x2ec43eb83b70aa6 0x1f6c313832f0666 0xede285864d08da)) (q (w 0x2b241318c23036d 0x1e4c0c5854f0512 0xede285864d076e 0xd7c564cbb10fad) (w 0xdc0208c370f26 0x9f21dbc395076e 0x8dc1844bb184b6 0x49c0998745021a))) (q (q (w 0xa0c09a82e10f82 0x14ec062817901de 0xcc42b5846708c6 0x189c19a832f0666) (w 0x2ede31d846d0fb6 0x2f9e0b480d504f9 0x30ba5f5c08501e5 0xccc196826317ce)) (q (w 0x11b43ed8627065e 0xedc3f38bb70f26 0x6dc2b486ce982b 0xdc1af80410fae) (w 0x18ec1ca83350662 0xedc3f38bb70f26 0xc4409380f28d9f 0x177417987c11847)))) (q (q (q (w 0x6dc0dc82e1043a 0x30540c480730506 0x1f9c5db87930d9e 0x1a21dbc7eb076e) (w 0x2d0c2e4817f0862 0x18ec60185370a76 0x16242c287d70fce 0x240028331032e)) (q (w 0x161db8559066a 0x2edc3f385831591 0x161db80050f26 0x3102004c7ed01e1) (w 0x219426584f90d5e 0x230450e40698662 0x35419680690fbe 0xfe41ff87db0012))) (q (q (w 0x142368bb506de 0x2f02034c25b072a 0xede23687db0c4e 0x1e4c3a289610f81) (w 0x2140418127026a 0x1fbc1db80f101de 0x11b4604406980d2 0xdb2034c0690f56)) (q (w 0x11b40028069176a 0x138c3514005872a 0xdb6370818080d3 0x2ec20fac1f502e5) (w 0x74395439582d2 0xede40780190026 0x11b606a80db0e55 0x123424783990875))))) (q (q (q (q (w 0x8442ed443b8c96 0x5a412e82788d9f 0x1f0611f888a8e8b 0xdba3f6c64d0509) (w 0x15321b7c03f08de 0x12641e8446f8c8a 0x1934482486587ee 0x230602081729117)) (q (w 0x14dc29d820702fd 0x258628589aa920b 0x1b1a1bac56506e9 0x1b2250ec0cb01a6) (w 0x2312564c45301b2 0x62462c4bd08aa 0x2d525a1c4350872 0xa740ec4b5585fa))) (q (q (w 0x2ede342868103f2 0x2f0601e80330365 0x2d1632384551689 0x14aa601c2c70ce9) (w 0x16144b04c098b7a 0x21f6260887c92c3 0xe0a60ac6191399 0xbac46a4c2f8816)) (q (w 0x1de261dc4d70c72 0x15ac2ae875b072a 0x284e06d8a129883 0x27425c8cb9108c9) (w 0x27460a0813d0c86 0x31463bc85a71589 0x160c4d9c9b30ef9 0x31442ac8141027a)))) (q (q (q (w 0x314e31186390ab2 0xcfc1a289ef0ee1 0x31560a0813b0a36 0x1486625852113dd) (w 0xa240c484e10739 0x270c3b5848f0922 0x1dc422287750c9e 0x1db462a87790a42)) (q (w 0x4fc305844318a6 0x188c2ac825b0282 0x29ba290c6530c72 0xbf414249c381c2) (w 0x4e413e89370352 0x29be324825b0f02 0x28ca629c12b0619 0x1e0409c80df126e))) (q (q (w 0x1dc4290878b04b6 0x315e11c8aa898ab 0x16246284c598ab2 0x188c2ac8c590eb6) (w 0x36c0c4871c98a3 0xe545f38c5b8512 0x2e2c3bc4c5d84b6 0x15640a0813b18ba)) (q (w 0x14843c586490c46 0x314662a8c510eda 0x2e2e0a0813b1715 0x15646288c570eb5) (w 0x314451c876298a3 0x26ca290c5210f16 0x4f45c5876d0b0e 0x18e431285590282))))))))) (q (q (q (q (q (q (q (q (w 0x2e2c60387709717 0x277c3c581690ef2 0x14843c38afb0352 0x223c44f41a984b6) (w 0x29bc06a8c5a911f 0x2962537c25b0c92 0x64c2c64b8b8556 0x1cec11d8aa898a3)) (q (w 0x1e0409c86b50486 0x1e1c2ac81a90eb6 0x31643b141a98a42 0x4f44d945218352) (w 0x1e2c31c85590282 0x1cee290875b14de 0x1cea62ac0db14e1 0x1c740c482890c9a))) (q (q (w 0x1d6c62a825b01aa 0x4ac52c473b8a42 0x1cec62bc27b0556 0x14843ad8a6f0f16) (w 0x6a60d4876304b6 0x12ac34385a51589 0x15744ee88590f0e 0xb8413b81690ef2)) (q (w 0x6240398283036e 0x36c3b8871d0c4e 0x6a406280df01aa 0x1dd4324878b0c1a) (w 0x6a6326877d0c9e 0x96c4e880090ed9 0x1df4620864f0eea 0x6a60d483950c9a)))) (q (q (q (w 0x28cc0ec82f3146d 0x1e0409c8bb102c2 0x4e60d4828b1432 0x148606a80db0e39) (w 0x6a414481890272 0xb0c186413984b6 0x1cee2d38a928353 0x1d6a3b6c18f1351)) (q (w 0x21623bac1390afa 0x17143c547798c4e 0x1dd40a085391472 0x2c24d4c63b027a) (w 0x8e43b149d18266 0x14840c9877d1352 0x4e43ad87751552 0x184078825b0512))) (q (q (w 0x1dd409d813d033e 0x1e2a09cc1390eb6 0x18dc324864d1366 0x1dd409e81410272) (w 0x4f643c84828273 0x3ca0a0c4ed01dd 0x187c13e45219892 0x13142df86828c6f)) (q (w 0x1d6e0b689388b7f 0xeaa3bac50b1605 0x1840cf477d87e6 0x21e606f895c8f17) (w 0x1d7a4d4c2cd0e89 0x4fc13781390592 0x4e43af862f0276 0x153c212839a9367))))) (q (q (q (q (w 0x2aa603980ea94df 0x154a562ca6f1355 0x9ba581c18d0722 0x22fa620c7630576) (w 0x34413948bf8556 0x1d7c31a813f0276 0x3144b44c598272 0x316e098832892d3)) (q (w 0x2f8e2618be31489 0x2f9462ec41f0a05 0x10043b18019026a 0x198c38e8c3d0576) (w 0x1a1406e80d70c2e 0x1e041558be3171e 0x9bc26181390ebe 0x26cc3c3813b027e))) (q (q (w 0x1d7c3148c590ee2 0x1ad4620471d8272 0x26cc3c3813b027e 0x1c7409c875f0c52) (w 0x4ee326876c8273 0x2aba09fc55d1469 0x142c439471d8556 0x1d8e26289fe8ebf)) (q (w 0x1c423b6c44f1489 0xcd43864711866a 0xcd619a85088e1b 0x2f0a1b7c3ff06dd) (w 0x37c23645098d62 0x1dc62ae8b1288db 0x2e123c0c3fb1819 0x165443247878c9e)))) (q (q (q (w 0x1d7e2c2875e90cb 0x1f72439c55b11a5 0x15c452f47dd8c66 0x26ce3278b6c91a7) (w 0x22924ffc12d15a5 0x1abc54348a58d62 0x297e31a8a98946b 0x24c2540c0df1501)) (q (w 0x165439349318c5a 0x240e31889028e4f 0x221a543c62d15d9 0x191c59d45f58bea) (w 0x2a6611f8bf4910f 0x90a527c64d149d 0x190c10a42438d6a 0x106e2b7841a842b))) (q (q (w 0x2a2a3cac6330f29 0x18ac5774a8b8c1a 0x2b4e3168b20955f 0xc8a576c1dd1611) (w 0x19245c4432389a6 0x4f6320813c95df 0x15462a8860f0aa9 0x21ca2aac25f17cd)) (q (w 0x114c00748738c7e 0x2a1e2598a86801f 0x2aba527c2ff149d 0x12cc5694aaf87d6) (w 0x2bb63158aec95a7 0x146a191c42b0645 0x157428381530c66 0x246c38e87dc9613)))))) (q (q (q (q (q (w 0x9c238ec5750fc2 0x5641394b138c52 0x2cee09c8b729643 0x14da5b6c6af11d9) (w 0x2e262838b7386ee 0x2952588c8251621 0x17cc3c24b8f91b2 0x1cc0c481b68be7)) (q (w 0x5400680e28f0b 0x12cc48f84629787 0x19d401688f0923f 0x23c609c846508c6) (w 0x2daa5f3c1dd02bd 0x3540774b6b81b6 0x37c5ba8c4a97eb 0x303609a80f496eb))) (q (q (w 0x2482620c5a71729 0x1cc07848f991f2 0x260e2cf898298b3 0x64009801d003d) (w 0x317427e4c5f8eaa 0x7f410385ec98bb 0x18042fd8b8698c3 0x318e0c589de970f)) (q (w 0x2a4c3ca84610fb9 0x31960a985770b4e 0x179c2f681e10e4d 0x31a602b848c98cf) (w 0x14641f985ab1129 0x2622635c1390a36 0x1a3a4c4c64b071a 0xe0a636c659099a)))) (q (q (q (w 0x134c44a4c6f8e12 0x4a638c139099a 0x1a02639c43d086e 0x31de5268c758b76) (w 0x173a4bfc13912fd 0x4e43f445cf8272 0x2a6e09c8a9a8fd3 0x2a35cc1390d71)) (q (w 0x4e435e400b8272 0x23be09c88ee8d7b 0x1afa363c1390d8d 0x4e436246bf8272) (w 0x1bae09c86ea8d8b 0x1ba2376c1390dd9 0x4e40e246e98272 0x299609c8a64838b))) (q (q (w 0x2c9244ac1391129 0x4e45724b258272 0x2dfe09c8b7e95cb 0x24f209cc1391439) (w 0x6240dc493d8bfa 0x160c3ba4a1d80e6 0x31e636286ea8eeb 0x120a63dc37b0a75)) (q (w 0x212c1444c7d81ce 0x62c2c2854e98ff 0x54c3cd4c818a16 0x1ae43654c83902a) (w 0x321636286d88d97 0x1b840bf4c8782ba 0x134c34a4c898dd2 0x323603980f29917))))) (q (q (q (q (w 0x123a647c6c707a1 0x324e22b8c918c9e 0x6d264ac15304e5 0x1a0264bc1b9006a) (w 0x161c2a74c998c32 0x61a64dc61d0c26 0x31a40764187828a 0x187c3088286993b)) (q (w 0x10ec1ce848c993f 0x9c40158c869943 0x5bc2964c8784de 0x1a3c20685e69947) (w 0x9ac28e4ca58b96 0x18a41a2857508ce 0x134c1b9847e8a3b 0x74416d4ca78c72))) (q (q (w 0xe642a941d1838e 0x242a654c64b031a 0x242e1418a550306 0x252e25b80d11295) (w 0x29542a485bd1945 0x1ab21b2c3650512 0x18d45d94ca385fa 0x32ae1a08c8e9767)) (q (w 0x11e25d2c64d1749 0x11a2656c35d01ba 0x1a24657c4ab01a2 0x20d2658c3450b3a) (w 0xc5418c8cb118ca 0x32c60c5855698cb 0x92c2208caf0a05 0xe841a28c650f46)))) (q (q (q (w 0xc6418b83df07b2 0x2ea442c881a98cb 0x18a42d0859f0b0e 0x1e8c0a986c090b3) (w 0x20e2360c62910b2 0x20d426589db05f2 0x1b04255868909fa 0x34418c82e10b3a)) (q (w 0xc5c18a8c651002 0x119c19f85248d13 0x3445d4881b088a 0x16842ce859f0b06) (w 0x1a2634488250c52 0x1b062ce85a30d05 0x1de442cc0c501dd 0x31942718b2698cb))) (q (q (w 0x12ac26589db1072 0x1104657c5030a02 0xb841f183df07b2 0x1b0441a8689062e) (w 0x3ca344c319062a 0x20d43448caf0152 0xf8c1ef83d90d82 0xc5418c831705c2)) (q (w 0x1a263268c808153 0x1674657c58317b9 0x132c41f4cb38b42 0x20e465ac63912b6) (w 0x20e265bc2e105f2 0x206c17082f913ba 0x32ee02b839a9973 0x1b0441a8cb71971))))))) (q (q (q (q (q (q (w 0xc6418a80a9101e 0x32cc2bd88008153 0x68a65bc56f104a 0x37c0774cb982a6) (w 0x153c02e854c997b 0x1eec18b8cbc997f 0x26842ab4cc18152 0x330e2d0859f0326)) (q (w 0x9ec31080bf0ded 0x2fe2d085a3151e 0x2fa662c0c513c5 0x2a43dd83151986) (w 0x1c3c3828382817f 0x206c66288349987 0x2fc325868304f6 0xc5418c859d0b46))) (q (q (w 0x330440780a90f76 0x2a412d87ba817f 0x331440740a9817e 0x1b0441a40bf81be) (w 0x312440d84d713b6 0xb8417c883901e6 0x330618a8319062e 0x33163148445121d)) (q (w 0x3cc04289871001 0x92c62f82f91072 0xf8c1ef83d9043a 0x331e054882d062e) (w 0x206c34189dd1069 0x98c46188390ed6 0xb842ce85a305f2 0x330437b8cc7032a)))) (q (q (q (w 0x2a418a831903a6 0x2f72054c317138a 0xa1218ac5a10b3a 0x184079431782f2) (w 0xc663d185670342 0x134c1f68ae10865 0x28b409e85ed18da 0x18ec3f585930b8a)) (q (w 0x1dae0bc8282827b 0xc7c054821d0632 0x2b86571853c8633 0x2b8e2cf864916d1) (w 0x94c30383170a71 0x1de4593864f04e2 0x34457188390b8a 0xb5434087bb0956))) (q (q (w 0xf8c1ef83d90b46 0x189c31d85670b3a 0x319440d43178556 0x194c41c86a50c8e) (w 0x167c2d184ab0cea 0xc94155880f0c4e 0x19243524ae3906a 0x31962cf85a317bb)) (q (w 0x194c2f68c350d1d 0x2b8c63288390b8a 0x4dc1928317106a 0x874407863b0ace) (w 0x74c0e6824f0152 0x1a0218bc3190f46 0x2b8e2ce85a30986 0x17b426584290a01))))) (q (q (q (q (w 0x20d432981370d1e 0x319441c85c515c6 0x2a410e863b062e 0x159c0e981cd049e) (w 0x225218bc3190f46 0x37460643198b5e 0x200261ac07f0acf 0x1acc6324cc197d6)) (q (w 0x10c46604c658152 0x1a0c18d8cc190da 0x317c2ce85a3043a 0xf641f183df0496) (w 0x20e418b88350b8a 0xc6e41a86b518ca 0x20942c483151349 0x21b426585a70852))) (q (q (w 0xf8c1ec8419145a 0x158c329866d0b8a 0x87418b8c651072 0x10c443643158636) (w 0x317c10e83151002 0xf641f183df0496 0x319441c83170b8a 0xf7c6608c5e862b)) (q (w 0x20e42e283d907c6 0x319418b824b043a 0x31ba125c315063e 0x167429243158d8e) (w 0x31460643178b42 0x21418b833f08ce 0x20b4659880f0c4e 0x264436043178496)))) (q (q (q (w 0x149218dc83503a6 0x153a18fc5271182 0x111440d43df8c9a 0x1e8c4078ba9062e) (w 0x15f465b8801104a 0x92c416857b0ade 0xf7a18bc59f0b42 0xf8e0c5859f0b42)) (q (w 0x230612586c1905a 0x24240a585271049 0x1e8c2ce8179033a 0x31447049098b42) (w 0x230448483de91c3 0x16842cf821d062e 0xa0a18bc24b105a 0x229c37b48c18152))) (q (q (w 0x14ac01f80ea914f 0x54c0308131104a 0x6740d0824f0296 0x16842ce81d3039a) (w 0x8740bc87a30ab2 0x23042a38193114e 0x2a418b824b105a 0x23063228b688a8f)) (q (w 0xc5c2a381ad0505 0x2a450d43178152 0xc5c3dd824b105a 0x35406d86f68153) (w 0xc5e09588ea8497 0x2dd22a3c2eb0615 0x734126490984b6 0xc2a4d2c0a903a6)))))) (q (q (q (q (q (w 0xaec3dd4a2d8586 0x2dd62278c3c96d3 0x2ea6261844f1731 0x308a62fc8c3091d) (w 0xf8c0d8828305c2 0x2a43e8821d0316 0x193465843e3934a 0x4f24d2c5a10b3e)) (q (w 0x17fc5b9853708fa 0x158c2e2884d0d2a 0xf8c416863b043a 0x8740978310827b) (w 0x206c09e80a90fa2 0x2a43e882eb0c9e 0x203c50f883488fb 0x9ec06280df0586))) (q (q (w 0x287e155859d0b46 0x11f623e86491071 0x9bc611c2530509 0xc2c17085270296) (w 0x8742d0859d0576 0x2a43e8862908fa 0x2a415d87d098cb 0x32c6135846898df)) (q (w 0x167c2d184e30d59 0x32cc17588389967 0x874637830b05c2 0x31be05487d108fa) (w 0x32de05482eb0fa1 0xc4c30081170905 0x132c41a82bd1242 0x20e435286ad0d5e)))) (q (q (q (w 0x167c2d182e1196e 0xf8c416863b043a 0x87461880a90fa2 0x31bc40d80a90fa2) (w 0x120e23e8c65104a 0x30c61e880e50d8d 0xa22632c96d0fa1 0x120c3dd847d04b6)) (q (w 0x78c0f4851888fb 0x168c32380688907 0x20c1e240698b3e 0x95412b8a9a98df) (w 0x132c1758890996f 0x1b2c0354cc192b6 0x195425686708d97 0x1bec378834f198f))) (q (q (w 0xfa459f84330e32 0x146428b85ef005e 0x141c10e87eb0b26 0x20942d383e3105a) (w 0x18ec2ac83a10b12 0x188c04d83e3105a 0x32f41b4434f906a 0x14ac0998b6b07b2)) (q (w 0xa121ecc5a10b3a 0x9c412986fb8c92 0x49c17080f5018a 0x1eec15e83130616) (w 0x188c1a7858b07b2 0x93441a81b1035e 0x74c0e686af04a2 0xf8c05487d1043a))))) (q (q (q (q (w 0xb845ee41af88fa 0x28b20d8c59f0b46 0x2a43e881b1043a 0xaac341434f835e) (w 0x8742ce85a30616 0x6bc05487d10362 0x2da20d7c34f106a 0xd3e05487d104b6)) (q (w 0xd3c1ecc3010509 0x75c0e982eb0616 0x20e405487d1043a 0x4f21a7c64f035e) (w 0x734128809b144e 0x6bc41c80a903a6 0x65204dc34f1036 0x216a09ec0550356))) (q (q (w 0x69429341ab889e 0x26c2d0859d035a 0x6944d88824834b 0xd3e376872c835f) (w 0x74c0e681af0499 0x20b431d809b02f2 0x20b42b180a907c6 0x65c12641af87c6)) (q (w 0x11f605481d3039a 0x209423e81a50f45 0x10fc0d683c4834b 0x2a40e68251049a) (w 0x4fc1b881d3027a 0x26c0bc83e3105a 0xddc500881a8153 0x4fc1b880a91002)))) (q (q (q (w 0x20b404d8179034a 0x26e0d7883907c6 0x2252054c14b04dd 0x194c339413d8b92) (w 0x6b636286e2834b 0x22520d7c06f01e5 0xc2a126c5ab0b52 0x312437b42518556)) (q (w 0x271a1f1c0f3138a 0x110c232447d867e 0x168c32486ba8e5b 0x52c29546bb8b3e) (w 0x2da601e81729363 0x56e28d815b0a2d 0x68a5eec25504dd 0x4fa664c14f0456))) (q (q (w 0x146a09fc17d06fe 0xb9458e4ccb8056 0x102c5c3847e999b 0x334621f84fa999f) (w 0x32ca669c2390615 0x12643384cb38c8e 0xad43394cd58caa 0x1abc0d84cd78cae)) (q (w 0x336e2e686e899b3 0x2252128c2510d0d 0x1acc35d4cdd83be 0x337e119830a8d77) (w 0x167c2d186af109d 0x338e113889499c3 0x16b433883eb0bcd 0x103420883aa99cb)))))))) (q (q (q (q (q (q (q (w 0x33a62d385e699cf 0x33ae17482e50dd5 0x200461f824b01dd 0x92e4168a4306ee) (w 0x290e2e289b71099 0x296450685f1143d 0xa2a50fc25b0256 0x287c40d864f0602)) (q (w 0x1a2c0eb81d30fa2 0x20d435a831a943f 0x5e4125431b943e 0x18e414582830c9a) (w 0x247e222891e8497 0x92e50481350495 0x92c40d8bf507c5 0x31a437b424b826a))) (q (q (w 0x287a1f1c0f3138a 0x2e7a125c31b0496 0x734062877905b6 0x203c2ce81d70b46) (w 0x271407786f701ae 0x19342ab431b8496 0x8dc4c3882d143f 0x1bc03987550f46)) (q (w 0x3cc4d7880100ae 0x16842cf831b187e 0x23aa18dc8350fa2 0x4cc3aa8987847a) (w 0x196c4264b9f824e 0x1f445cf831a98d3 0x312418088a68637 0x74c5cf80f3138a)))) (q (q (q (w 0x193c3e8868b03ae 0x203a0e9c31b1036 0x18a406b831b9296 0x2e7e03780ec914f) (w 0x1bda676c03708f1 0x31940e94cef914e 0x206c660831a98cb 0x18a415e865318ca)) (q (w 0x74c3e8824b0f76 0x1b1c20983d083a7 0xbc1f884af0d32 0x9b4232847f0c06) (w 0x297c07380e504e2 0x164c26b84451082 0x34431486390fd6 0x38c22b89508637))) (q (q (w 0x206c32789c501de 0xcac17082ab0636 0x26c2d085a30652 0x203c09a824b0f76) (w 0x33ba18dc6b515c6 0xa0c4e280ef135e 0x282416f83208b27 0x4d404d81d7039a)) (q (w 0x26e125831b106a 0x312437b82c9114d 0x206c07989c501de 0xc6c41a81350136) (w 0x26e0e9824b0f76 0x5e403082390341 0x50467041cd8f46 0x1abc2d1859d0d02))))) (q (q (q (q (w 0x189c2228465018a 0x1a0457184ab101e 0x5062ce85a30d5e 0x192407881cd0511) (w 0x1f440a08835017e 0x269c40041cd84b6 0x2e940428179105a 0xe5441280f10512)) (q (w 0x2fc12d8649039a 0x26c41c8141106a 0x2fe04d88390d76 0x48408cc1190619) (w 0x2144b580f28283 0x269441683771002 0xdc415d8cd30f46 0x132c407844508fe))) (q (q (w 0x1abc66c8ce115c6 0x13c42c941cd8c7a 0xc3417081b10d5a 0x73441a82bd0256) (w 0x1f442cf85a30c92 0x2fc04d88390f76 0x2fe04d88390d76 0x49c0998a6d0ea9)) (q (w 0x1f442718c9307c6 0x1a465982e10d66 0x26c41c80bf1036 0x1a204dc57d00d3) (w 0x26c3d186c10ac6 0x14e2034c0690ab2 0x171420c809b8bfe 0x80c1048538817f)))) (q (q (q (w 0x73603e80f08363 0x24420e9c0dd01e1 0x75e0a983450be6 0x21ba125c4470941) (w 0x104c2f642df868a 0x1c2c0a786ea8637 0x12c02981a087c7 0x10342f645938706)) (q (w 0xafc675459d882e 0x1734555459f8626 0x2dc32c8c6d0c16 0x1c2435e86f10dca) (w 0x14419785930e06 0x164c617831a8b43 0x11fc02886c70e12 0xc6e222863d1082))) (q (q (w 0x17ba2d1c6af1539 0x12822f9cad30b5a 0x2c0423146998532 0x1b9c30546bb8696) (w 0x21da0e1c59b0386 0x1b06269847f0826 0x19ca373c5990385 0x1a6412c45b58b6a)) (q (w 0xa5412c46998c06 0xa2c3268830852b 0x7f40c046f79472 0x67a3aac19f0346) (w 0x1ad454f47a380a6 0x18f463647bb85aa 0x57c0df82588fa3 0x1a1c328868e8fd7)))))) (q (q (q (q (q (w 0x203e32b86729003 0x57c0d081bd0301 0x1d5240dc75517ce 0x87419348258dca) (w 0x197e32f860a905b 0x1b1436f86d91035 0x2f9c0d048358d7a 0xe9459d4839833e)) (q (w 0x8f42f7486f804a 0x19343248830914f 0x167c18849118512 0x9b22cfcaff164a) (w 0x1a524a8c1530576 0x7439c496b8a6a 0x2aae29a8754934b 0x962569c37d1129))) (q (q (w 0x1b945554ae38d8a 0x67c19883d118ce 0xae40ab826c9557 0xc2c6648cea9603) (w 0x167c097810900d6 0xf4438586d1164a 0x16d2084caff000a 0xb8464545b58582)) (q (w 0x1f34209864d0516 0x111431e847f06fa 0x1407286c707a2 0x111431e847f00a2) (w 0xbac64546d1869a 0x1b44084c1090826 0x18f423f805107e2 0xd141a68841088a)))) (q (q (q (w 0x1b4408487a88da3 0x14423283f1095e 0xd34420863d08fe 0x189c2228467068a) (w 0x1b4600989a48213 0x11941f880051861 0x1114233834d00a2 0x21ac51949a58c4e)) (q (w 0x1a43b287d30faa 0x24440a28a329893 0x3122632c06904b6 0x104c20584ab1832) (w 0x189c23284af134a 0x18f423f88410212 0x104c60c4109888a 0x4243d48c310816))) (q (q (w 0x11fc02883f1000a 0x12bc1a688410c7a 0x1114313846508ce 0x1441be8c308213) (w 0x102c2098ce8934b 0x12bc08489a51986 0x14423283f1000a 0xd34420863d08fe)) (q (w 0x189c2228467068a 0x35403a87308213 0x1aac5a880ef01e6 0x14343ddc1350f76) (w 0x104c2e285a0934b 0x11fc42086270bda 0xd141a684450c7a 0x26f426f86d08b43))))) (q (q (q (q (w 0x1d0411d85a10f7e 0x140c62e8429087e 0x22cc35a8be51376 0x14344d2891d0f7a) (w 0x4244f180690606 0x119c23283f10956 0x70a084c627088a 0x166430580b70016)) (q (w 0x141a681090b36 0x11fc028862708ce 0x42642084450c7a 0x31b41c185310c15) (w 0x206a0e1c3cd0936 0x1bbc38786d30dc2 0x1b4611c81a28b43 0x144d2c0e51675))) (q (q (w 0x1b96372881a9863 0xe941bb84af0b41 0x1441f889a506e6 0x1c3436986e4934b) (w 0x144d24335866a 0x111431e847f1082 0x19344b587cc8dcb 0x96c141828905c2)) (q (w 0x11fc3d489a582f2 0x2b4a645c4450c7a 0x1ba436181810386 0x2c9438381c50dbe) (w 0x7f46458aff0456 0x9401781a3033e 0x189c3728003068e 0x11fc02883f1000a)))) (q (q (q (w 0x70e42084450c7a 0x1b0e02883f11861 0xcd4305849b0b41 0xddc19ac835016e) (w 0x11143618373074a 0x168602883f1000a 0x1c32361cc490f51 0x1b960cf8533104a)) (q (w 0x9401786d10d85 0x12ac42086270b42 0x70c222863d08fe 0x1686158880e8387) (w 0x1b0e1a38373191d 0x119423389e30385 0x70e08484450c4e 0x182c36d85331071))) (q (q (w 0xd4405b849b0e02 0x1441f88b3b11ee 0x2aac11d84328da3 0x1f4437787170346) (w 0x1b44017819f0a6a 0x210402883f10c4e 0x18f423f837d06ee 0x14c43e846d1888a)) (q (w 0x23dc05b849b0c16 0xdf4368802510de 0x1441f8862706ee 0x2104222863d08fe) (w 0x1b7436d881a8da3 0x1b6e1a886f90e02 0x104c11785b70bcd 0x1c7c3838383185e))))))) (q (q (q (q (q (q (w 0x68c3aa86df0dc6 0xcd236dc6db005e 0x189c36d834706e6 0x1441f884450c7a) (w 0x1b6e072886e866b 0x1441f886d1066a 0x2104222863d08fe 0x20ec3068c00866b)) (q (w 0x1b4612d8a390512 0x1b463688c470f7d 0x2f9c36980e50d71 0x140d0819f005e) (w 0x1b440bc86db00a2 0x1441f884ab000a 0xb5435a832a8d73 0x1419a86b88da7))) (q (q (w 0x2104222863d08fe 0x119423381c313c6 0x42608484450c4e 0x17720e1c239154d) (w 0x1b4c13c83250cca 0x20cc16a8c010d6a 0x70c3e7813513da 0x16643dc860b04a6)) (q (w 0x119425581090b36 0x1a4222863d0c4e 0xdf40bd88948213 0xdb61b686e8866b) (w 0xa1a35cc2930c15 0x28a446646db85f2 0x64c2a946dd817e 0x1a1444983248e03)))) (q (q (q (w 0x194458b82868e0f 0x5140ec470d8c1a 0xa1c14482f305ee 0x12d4647471f80d2) (w 0x68a412c0cf095e 0x1f32449c0210056 0x28dc412864d06fa 0x2d43e780c5000a)) (q (w 0x18f423f80510212 0x2aae3458841088a 0x1b843aa82eb12d5 0x67c10f822b0dd2) (w 0x144010802b1126 0x41c0868a588057 0x312210fc1091556 0x25ae2558893896e))) (q (q (w 0x20ec555c25b118d 0x684051806a95a7 0xb9c1718181164a 0x10541b9837d024a) (w 0x1b7c37388250816 0x1af4362800b0d9a 0x33c083810b0206 0x14405a80050c4e)) (q (w 0x2104222863d08fe 0x166c2cc860a80d7 0x87c035896a8303 0x104c2f3421f8212) (w 0x2f2c10f4b178816 0x87e1338109018a 0x1e2a2cfc12b0b3d 0x9f40a580f1134a))))) (q (q (q (q (w 0x99c373859f04b6 0x11fc028800b0d8a 0xf423c5c0050c7a 0x3143c549a58682) (w 0x87c231802d016a 0x99c0848841088a 0x884374421f8c4e 0x1e2e09a86d28443)) (q (w 0x4240628bcb043d 0xae4136421f84ce 0x1b142cf4c01829a 0x2d402880050056) (w 0x4243dc87a915fe 0x111431e847f043e 0x77c136402b9082 0x196c560459f829a))) (q (q (w 0x167c56f86e89583 0x104c32c83d095bf 0x21ba617c6950d26 0x9b40d186070906) (w 0xbbc374814d04e6 0xfc45608adf185e 0x1afc313846508ce 0x18f423f80510d8e)) (q (w 0x2bf40028841088a 0x2b7e42080e50c7a 0x1ba437084190ea9 0x180c12a81df03fa) (w 0x9cc13681a3033e 0x119c56f8151004a 0x111423f80510c4e 0x2b7e31e8afd1082)))) (q (q (q (w 0x2b7a618c5cd0d29 0xae0158adf81a2 0x20d601683451069 0x87c08488b310b1) (w 0x1d52015c02b0606 0x1b2a10fc3a506ee 0xd1438e48598146 0xae56f802a8e3b)) (q (w 0x1b843aa84af0669 0x167e0fe859f0dd2 0x1a3c14a84130e15 0x2b7e57e8603127a) (w 0x312632d828f0d25 0x88c0d082070bd5 0x322e32486da8bd7 0x16dc12a85eb0dd1))) (q (q (w 0x1c4424d84ad0c16 0x1ca41bb86c30746 0x1afc362886f1676 0x5440a9814d0d8e) (w 0x126e1f88005088a 0x12bc0ce83350635 0x2cec24186e90446 0x1afc35e86df043e)) (q (w 0x144232846707e2 0x2104222863d08fe 0x9cc12a860704da 0x167c0d1421f8c4e) (w 0x95410f8025033e 0xfc4002849b04e6 0x144313846508ce 0x2104222863d08fe)))))) (q (q (q (q (q (w 0xc6e3858710843f 0x197a241c37306ee 0x126e1b984830e16 0x87e42080e5043d) (w 0x1b6c2cfc1c30f9d 0x20dc0c0864904a6 0x18f43138109043e 0x1f52084c02b088a)) (q (w 0xbe43b2421f9796 0x1a4324894116aa 0x8bc11186e88bd7 0x12cc256870e8db7) (w 0x886116822090df 0x8840fe86cb033d 0x7f600286bf0dd2 0x1ba2116c2b517b9))) (q (q (w 0x6825eec2e305ce 0x49404782050d96 0xc2415781010dd2 0x1435f8bdd0256) (w 0x209420a8124811f 0x20d2102c1070206 0x1ea2184c377074a 0x2aac3d4483592d6)) (q (w 0x195c15b867892d7 0x96c51d827a9967 0x216642c81a09983 0x44e08b81130535) (w 0x1454d81fd0339 0x336606881089993 0xc24035c06b08c5 0x338600284450c4e)))) (q (q (q (w 0x2f7459282af0619 0x1436286bf011e 0x8ac55a408f8256 0x2c09586e7011e) (w 0x11fc02880b5000a 0x2104222863d0c4e 0x23c016806a811f 0x14408480b519c2)) (q (w 0x111431e862708fe 0x118a035ccd91082 0x11141b98309104a 0xc260028858811f) (w 0x1b2a288c5110bcd 0x144442cc7550476 0xbc414b860b0e22 0x1b440bc830903fe))) (q (q (w 0x104c20a837d052a 0x41c41282050816 0x12ac41a84b70216 0x1b7c35f86f50d8a) (w 0x2c373808f0d7a 0x18f4222847f00a2 0x189c0028841016a 0x28c08e81108217)) (q (w 0x14cc0d086cb0252 0x19ec18a87150c16 0xf241e583e904b2 0x6fc0f181e703ca) (w 0x1b64363815f1676 0x28e02880050d8a 0x82410581290249 0x2a6c0d0899b0d96))))) (q (q (q (q (w 0x1ba41e680fb062a 0x17ba08ec0050d7e 0x197430541e38816 0xf4434c811d03cb) (w 0x144c1a5851503c6 0x1b1436380a3029e 0x14028800b0dce 0x30344b540a3888a)) (q (w 0x68c0ce806102f2 0x1ba2051c21f0146 0xf44100869903ca 0x1b1435f86c7062a) (w 0x2c5c08ec00b0dce 0x2f9c289834b0a2a 0x1b1436c844503ba 0x1b9430541e3800a))) (q (q (w 0x88457586cb0e2a 0x1afc363825903fa 0x1400586e70d8a 0x20e429a85e683cb) (w 0x1436286d90d96 0x182c04e86e483fb 0xa3c1488293024a 0x3e40fe81290222)) (q (w 0xfcc1fa831503ca 0x2cec1e483cb07d2 0x1afc36d409d800a 0x1b7c42c40f9800a) (w 0x472088c0050d7a 0x6fc088837d0a0e 0x78c04e834b01f2 0x23c08584630146)))) (q (q (q (w 0x314002800b0dce 0x189c23f8051016a 0x33c42084450c7a 0x1ac66c81090056) (w 0x119c1f88b3a8017 0x2694231402b88ca 0x126c35c827080d7 0x111424186c304ae)) (q (w 0x27657a87be811f 0x1ea43b28af90fa5 0x264414040a380d2 0x27604e883a81f3) (w 0x1b0a047c379011d 0x4e2084c34106f2 0x4241e8848501ce 0x42e06584450682))) (q (q (w 0x2aea088c4d5099e 0x12c3d1411d8cc6 0xc2a092c0e7090a 0x8e415d87f10236) (w 0xfa41f985ee8273 0x167408888f7037f 0x7d20f1c4cf01a6 0x2a01cc52b0072)) (q (w 0xbe455e41398272 0x39c24241e58c92 0x23dc363808f03eb 0x9b4138815104ae) (w 0x20ca047c3d1088a 0x1e0c41b87cf03e2 0x9a430541f180d2 0x17241038711033a)))))))))) (q (q (q (q (w 0x1c4c39382230bd2 0x1bcc15982c50dda 0x1354533808f07a2 0x119c24e83f1088a) (w 0x7c4002844508ca 0x1abc35a87d4811f 0x189c068808e83fb 0x23e09c800b0c7a)) (q (w 0x9b209cc063075d 0x23a100c14d058a 0x1b1a047c00b09ae 0x9cc1a6886504ae) (w 0x54c23284670f2a 0x344002844509aa 0x189c0478153024a 0x23e00584450c7a))) (q (q (w 0x81620684171831 0x82e32482f90d4d 0x87e1bc80630759 0x23e222897d011d) (w 0x12144f383a51035 0xd4436380b70443 0x1b4446387d48527 0x43c09584d7052b)) (q (w 0xa440cf81790956 0x9401482590532 0x1be41498003005e 0x1bbc1e886d90dc6) (w 0x94c002863d0e16 0x119423383f1093a 0xa4626a84450c4e 0x4e2149c6d90fd5)))) (q (q (q (w 0x1c2c1a88411081a 0x409282930dfe 0x12741f88291000e 0x18f4313846508ce) (w 0x23c0058005088a 0x70c26b81f0800f 0x2e2003c0070016 0x2c1205cc0f701ca)) (q (w 0x5ec1158b2512fe 0xa43aa819f0346 0x2e4363802f004a 0x1c2c1e886e30256) (w 0x60400284d507e2 0x2c24e863d000e 0x1114313846508ce 0x3de1bc81f48053))) (w 0x1b6209cc00111ee 0xebc41c83510dfe 0x10342428047009e 0x23c0010822))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,3407751853978984456186313899843604),(4,1026931228107227284),(5,6198574434810541547561),(7,1026937826452086931),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(20,27916303187795840665078291164100198406),(21,19275834390316237638592738916032364548),(28,71335072983970160288530573),(35,1315885540795222867401556191796951071764848647),(44,13825794191),(52,235),(53,67792980807015830055011877026336940098),(56,8560226109437932347527),(61,923348437818286213),(71,6198574430962116370473),(76,1035945575865442438),(77,4538430527368699109414),(78,9371815265544851914804),(81,475422778704764485921533329460),(84,743157714217508914),(92,391858250913579027),(93,12483518613),(95,4686004476659773456422),(123,531472590289051655),(124,7121258459652959666300),(132,2150158273491421285300415744196626),(133,160630891283259396478066472161507405111317),(136,19608263108480400939470256204157460501),(137,4501275802401721557015),(140,427877702889340951),(142,9372085538152712339582),(146,35667148993257142550298631),(156,160630891486090920759429394964380205465607),(157,1071984270167023791),(158,2251609940426824538008949281472556),(159,463926292795170823),(160,52231164887063),(173,5922750837791199965689772211765252),(174,10773348923201055662084),(175,10773348927599370608644),(185,810742502202318980),(186,1026915284316102788),(187,1026919682631049348),(191,1324083581899038726),(192,531488534885449778),(195,8634116660276118233255),(202,1035923583082487942),(210,572025879938302012),(212,68723839320096),(213,17114521813),(214,1328598175166021636),(215,10738606215),(216,4353900032388126728239),(223,57179772592176),(225,58830851940393),(226,1769972931565568044),(230,11342610565),(232,105565801316527),(233,14295302277),(235,3726625148993387438100),(241,1315888263718873664658292100767838515084263445),(242,140204712902849),(254,141304223744064),(256,29140078370836),(258,468426593350983721),(261,1153061709118423233),(266,4058752127208035762198),(271,3837314620635906121735),(272,220023592184912984244682083489919855990517503293964292),(278,563013729055580196),(289,1139539361538523281),(293,4501428942933745901594),(294,269902968825080357342314709038),(296,76473782525632612777050160),(300,1819486138784964626),(310,32988905898004),(314,900801844728102964),(321,1556646),(325,16510337205),(330,66497487867361660907290676),(336,75867068865325044331724948),(338,1108009767241474203),(339,563017031415668781),(360,9335106447525834768546),(367,35062686146501874832449572),(378,9408893426020367302818),(381,9408979016953409847456),(382,1148546560659128482),(395,8523358256),(396,2535571103424878000936832075251758),(397,262474119626695511910847709250),(398,990909030103941189),(399,71335183677961894102401192),(401,69824827482185),(406,80273342496835),(410,144296839210555928168030771995941166981159),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,4612154448320548937801),(423,1652879341253935148),(425,11953940565911115702276),(434,42374132417832454060905987653821022341),(436,954875284611965060),(437,1026932878649892996),(438,32040297616812779986280454),(439,125359158239381),(442,531481387455864905),(448,12027664488512367419431),(449,12027736546106405347334),(450,12027736550504854511622),(452,8560329696078257004680),(458,125906229469332),(461,963883583378350214),(462,1035941177416278150),(463,131407076245678),(475,981901280825409620),(477,76473782453557429170470960),(488,15053020595190753755202),(490,923326993851793540),(492,76775866208406612676559014),(493,932334193106534532),(495,1071984270166999206),(496,986377388634980484),(497,17614319690372888063741565640026431525),(498,119860593524899),(513,108313439215748),(524,69827176489054),(525,68726255534148),(541,1040453574143000708),(557,981902380739747986),(564,50583239688212),(566,99515802632276),(567,9408911461862038323398),(574,117107921231941),(576,51682885550102),(577,2150183035919168982243682177048642),(579,1148536116574019782),(582,14899929286),(585,14430101705),(590,522469789684899860),(596,1148538865957093530),(644,1148557008569901229),(654,32644723754748930249170997),(656,14429716615),(673,1076488417469587590),(675,69823350931504),(680,1071984270166769830),(682,125906229469331),(691,117110941483141),(713,807168341448865030987638505513),(719,105560297766953),(720,563013732344012859),(721,1148557009710989502),(729,1067478469435760772),(730,4612235521360380043309),(731,13429788191944442740780),(735,77380587633862830215102636),(736,138554371571884),(743,314470321470415540720478142508),(745,13503584176538181550126),(749,139654017433774),(750,1053947328648847525),(757,9445881522748464136256),(761,563007133730840624),(762,68725651431484),(763,1143996227424780340),(795,116010624778388),(815,67128569677793109026654640981081014322),(820,1148555905367113890),(821,1108009767845683387),(823,309522188570411273565680205885),(836,130857387729065),(842,69826371108926),(843,1040453574143418569),(852,1153061708313116862),(853,9298185943824139460677),(861,35062686146509021792321613),(862,1769950938648330244),(863,1787965337157812228),(864,4686036009552672604239),(866,1823994134176776196),(867,1842008532686258180),(868,945855437886095507),(869,21763099804354644795244548),(871,139654017433777),(873,1139516820744962208),(874,3219749),(875,3252517),(877,1783483730447704105),(878,572022030842257502),(880,3252519),(884,1783483730447679532),(885,1819512527466643500),(886,1842030525603495980),(887,14352044320389790793794),(888,14499618272979467206722),(891,869299193834881126),(893,140200484683942),(894,3252549),(896,9076843046387410583687),(898,3252551),(899,5192923322692747399731351181508702),(901,14942340130748496445506),(902,1130501371528659038),(903,14610298737421724516418),(910,633901768398830479986183807017),(911,135252883685548),(912,756685010740740136),(913,1026900988382969956),(914,900800198816596040),(915,307042076661112988414421516332),(917,954843394345042004),(918,950323299224297492),(919,864771401797632064),(920,1134987379439861884),(921,1143994578694602878),(922,963850593599782998),(923,1035908187637710950),(924,810728206269186100),(925,563007134804705316),(926,128658364154028),(930,1031427681311695017),(931,40136738152465),(938,88859885123832280323784710),(941,9335097462319832539309),(943,1040457422434017449),(945,1153060606586618016),(947,37782953658532082641051652),(949,1556519),(950,139102651064468),(952,60480052568102),(954,9076870067985376272585),(956,50583374045204),(958,4021858626415561875526),(960,1153060607123661005),(962,127554691563655),(963,14430150854),(965,139101174407344),(970,3984965149811403989012),(982,1031448572636463213),(989,564567155955470666310349398085),(992,8633945523490613698722),(993,567044849533374728412464906300),(1000,69826371084375),(1004,567040920708928434249730523196),(1006,3984965149812410720297),(1008,3837377668281373466665),(1010,9335011878529454473350),(1012,19275956037725488262696618095085256710),(1014,127006345150630),(1016,35737685065760),(1018,563005483121025065),(1024,626468994619173821209320996958),(1031,563013732343971899),(1042,262471398990104467993778077702),(1046,9445602264933595349041),(1052,722988418703555085364703068164),(1054,4353895523839958990921),(1055,572025880072405054),(1056,51682885672982),(1057,4612208495363965493316),(1058,69825297276990),(1059,1148538865218756768),(1060,463922444504735766),(1061,1071984270166614182),(1062,69827176489022),(1063,1153061709118554334),(1064,1153061708313116883),(1065,51682885394454),(1066,1153060608130326676),(1067,1153061709319864540),(1069,17114521810),(1070,572025879938170940),(1071,4353927054535982620742),(1072,1148557007965921468),(1073,120960574963893),(1074,15053034108739421585474),(1075,140204712886460),(1076,1148539965535690912),(1077,1148557007965823149),(1078,60480052396080),(1079,119688268305299409180672066),(1080,8597047484457519939624),(1081,69825901404230),(1082,127008023134409),(1083,572025880072536158),(1084,959377233696596128),(1085,7933005284632488460420),(1086,117112082899145),(1087,1153061709319864508),(1088,122060220735623),(1089,140202162593927),(1090,69827377872958),(1091,77380661434351023514378446),(1092,135802303979668),(1093,1126026915603955899),(1094,990909029768831124),(1095,1148515765876817952),(1096,69827176415294),(1097,66498004443749717105090624),(1098,262470492037476332793191841836),(1099,117110606307475),(1100,16510238783),(1101,9445872513898734166197),(1102,120960709206164),(1103,17114316978),(1104,12752068743),(1105,47834460618772),(1106,631425893227580086235621040293),(1107,486445939729899537),(1108,4280113054991763529764),(1109,633901773306272447823716139170),(1110,70126110207819738898301060),(1111,139654017376430),(1112,12752117929),(1113,98966851551284),(1114,116559037759552),(1115,117658549403712),(1116,4280113056093489889316),(1117,1139548159645024417),(1118,127554691555464),(1119,1153060607592603709),(1120,9408979019154983493822),(1121,1728678),(1122,139102919516314),(1123,17114218662),(1124,522464290582978580),(1125,140204712829116),(1126,69825901346878),(1127,77077581154466859448402056),(1128,4686004476659773489222),(1129,563005483657994257),(1130,4686004471161141313558),(1131,14429864102),(1132,1761443),(1133,563017031415988277),(1134,563013731874471996),(1135,88515048603696),(1136,10737590281),(1137,35738154696721),(1138,8560320698775009566884),(1139,522463190534496276),(1140,743151116342337574),(1141,69823350833184),(1142,9445881522749001547998),(1143,262468981064678267941168398340),(1144,11419342045013421804929676744779144666375417643014),(1145,76170960756909156876255428),(1146,623992510520599813130888511621),(1147,2150183033198643116711202311913476),(1148,37783211994028203464687652),(1149,9335097462319832735940),(1150,9335160511064610136211),(1151,99517748903997),(1152,35062833733974059618172948),(1153,3984965149814021595204),(1154,727944410248868925175312482310),(1155,3837377660034230853670),(1156,1026937825176912004),(1157,9408893424369824768162),(1158,572025879938302044),(1159,522468140014780469),(1160,97867675975782),(1161,8412616123095850721344),(1162,35738288988192),(1163,563017031415767085),(1164,97311141625888),(1165,454914145604223049),(1166,8412616116498780954676),(1167,4612235521359440683085),(1168,68727664844860),(1169,12617949348),(1170,860257356004376686),(1171,477901681171653233395591200878),(1172,125906699329709),(1173,554006529867948052),(1174,4538421519069932724292),(1175,8633945525140149616802),(1176,563000536661000252),(1177,454910296977907782),(1178,454899300049428518),(1179,99517749108884),(1180,9335097462319832473764),(1181,887272903971323924),(1182,69825297104947),(1183,887272904441110610),(1184,9445881522749001547966),(1185,8560320698775009263749),(1186,68727664844892),(1187,135254360342623),(1188,563013731270230067),(1189,563013730800468021),(1190,16510337075),(1191,1031445275242299525),(1192,454899300049428500),(1193,1126035161941188755),(1194,1040437078246555688),(1195,671100122327326802),(1196,564561111289186329257218555968),(1197,14899929301),(1198,110512261300372),(1199,292768064666337297),(1200,127008962560169),(1201,9298023809293577765012),(1202,68726255484988),(1203,1044961022799618212),(1204,120960573808661),(1206,69827377684545),(1207,4280131071041755045924),(1208,1044962122311188646),(1209,68725315903541),(1210,633896029395861152452834492561),(1211,633902377769060657947357741201),(1212,1153060604975915181),(1213,120960574963781),(1214,68725181661237),(1215,32039412254173030471008283),(1216,139650863194285),(1217,9408915964908889538722),(1218,77380070868302693309612176),(1219,69823350702097),(1220,127008291610825),(1221,14430027923),(1222,631420149317294895502663614612),(1223,140204511518913),(1224,869298644079460476),(1225,1062975421308764229),(1226,810727103200305204),(1227,454910297112084500),(1228,68916151280401209981665300),(1229,4353927054535982620710),(1230,69827377668156),(1231,5192923326925279062997258722361504),(1232,135253286338695),(1233,99515734925349),(1235,463926292795432998),(1236,1031430430090764457),(1237,1044962122311188649),(1238,105007723020336),(1239,11208491143),(1240,1062975421309026341),(1241,14430027942),(1242,9445732885816805957777),(1243,4538430527368699109446),(1244,1153042464644866208),(1245,1153060606586724512),(1246,1148546562806874247),(1247,9076838540034976899143),(1248,860257356205703262),(1249,959366238378991749),(1250,1310853),(1251,117111142907997),(1252,468414497984487432),(1253,4686004476659773513822),(1254,9445840957362442461344),(1255,1108012514678292655),(1256,936845489248256136),(1257,463922444504809545),(1258,8818075149170713051206),(1259,69827377725500),(1260,1153027619291521184),(1261,69827377741886),(1262,69827377684542),(1263,140200686010534),(1264,9076843046387409870919),(1265,68725315903508),(1266,16913170549),(1267,463918595878494230),(1268,9076843046387410083975),(1269,77380587377131808972079252),(1270,68725181661204),(1271,117112082825397),(1272,69827377815646),(1273,124807187701924),(1274,77077581330140232613699719),(1275,124806717800596),(1276,8781690634858913120422),(1277,9445809432165856174240),(1278,118211795779765),(1279,4362461201),(1280,17114521798),(1281,8449626707038779580580),(1282,3837283095438514528273),(1283,59378527240209),(1284,105011884302423),(1285,15503605895),(1286,69827176357953),(1287,1144019871287713966),(1288,1135012671898640556),(1289,125906229543045),(1290,135255970693295),(1291,1153061709319389359),(1292,16510263471),(1293,15503704245),(1294,127555161366663),(1295,1071983720075411622),(1296,8560329696077853819015),(1297,105011884302430),(1298,571992890830880800),(1299,1359935),(1300,516135),(1301,9445872513899875238061),(1302,68723839320112),(1303,8486367012868504215616),(1304,140750441799840),(1305,1148546559988039842),(1306,1148557008502956242),(1307,1144049558168707220),(1308,17114341557),(1309,77380661434353220322762914),(1310,633902378211985178799935684770),(1311,1134986279256465449),(1312,954842291477291049),(1313,4686004476659773259838),(1314,139102516822164),(1315,140752253616223),(1316,9335106449725394895010),(1317,138551150149807),(1318,9445872513899271258316),(1319,1153061707843117231),(1320,77380587633865579531305157),(1321,864796143695265936),(1322,1148546559786713250),(1323,117112082432069),(1324,69823350931488),(1325,522464291522641973),(1326,959359089606967336),(1327,382843355748802580),(1328,8523358261),(1329,8486403092793753395252),(1330,982960057972650308992139182084),(1331,14942340133497879494722),(1332,1035926878865449012),(1333,9371972920119111884869),(1334,35738288914449),(1335,4990047236500344315685013342699654),(1336,99517144924293),(1337,125356406022196),(1338,139653278580841),(1339,1144039663100477545),(1340,15302459497),(1341,138553766936681),(1342,125358553505876),(1343,950352440980553860),(1344,8117526758669507674244),(1345,15302295669),(1346,633901773896644841369205645522),(1347,563007134804648013),(1348,454896551270432809),(1349,75868618468384028733915198),(1350,103908211294240),(1351,103366241173637),(1352,14315051745353585434628),(1353,4612172464368527310884),(1354,527417167196472924055941169220),(1355,56826191711672146827321417),(1356,77379812613877415105822880),(1357,2150190453584585897409895756611588),(1358,9445881522749001416894),(1359,77380587534779238151790760),(1360,138005219827910),(1361,9445881521099733065823),(1362,35738154770464),(1363,7181500464),(1364,92919471177863),(1365,17114243238),(1366,9445881522747390746814),(1367,563007134804615245),(1368,130307430523052),(1369,617050326775963684),(1371,1139527817807634633),(1372,981897982156210240),(1373,1144034165945630846),(1375,995359295028215828),(1376,69826907979835),(1377,7181500496),(1378,4990047236500344315685011329433734),(1379,1031445275377049801),(1380,117110136324243),(1381,138546250604604),(1382,69827377799228),(1383,120960574963733),(1384,68727262240860),(1385,1135006623040782460),(1386,563013731270271035),(1387,68727262117947),(1388,4353900032388126597161),(1389,572024230804594735),(1390,63777849122883),(1391,21103887990178701400275674759837409298),(1392,67103315620048850452799526),(1393,19949416080169151068422148),(1394,25390246441303524251942918),(1395,12617949332),(1396,522476387627212836),(1397,563013731270139949),(1398,563007134804353069),(1399,77380661348778229594685602),(1400,4353900032388126400519),(1401,4280131071041889673252),(1402,139101174407316),(1403,4280131071041889673284),(1405,139101174407332),(1406,69826908086366),(1407,69825297129531),(1408,454899300049461268),(1409,74357498236005667703169159),(1411,1153060609606778989),(1412,463926291520200745),(1413,4612172464368527114300),(1414,108312969494662),(1415,68723839295520),(1416,1026940575633997924),(1417,32988906012692),(1418,1108012514678292615),(1420,14429184071),(1421,522476387627212868),(1422,572022031244574779),(1423,579421832775745762476176982148),(1424,4280099517803394138117),(1425,563013731270484028),(1426,14905446628855839596585),(1427,981902380337037398),(1428,118211594494087),(1429,522468140417458244),(1430,8412674679794329354372),(1431,12617949347),(1432,1108012516356276359),(1433,1044949476249747589),(1434,70126110207823587592184006),(1435,1035946125956546694),(1436,131407076245695),(1438,35667149065325183559393312),(1439,4353900032388126875727),(1440,99517748903973),(1441,1053962173599522951),(1442,140202431144134),(1443,4612235521360849805365),(1444,7859218307238809895077),(1445,553999385324347465),(1446,1153043564290711712),(1447,7416406361533509042216),(1448,110513066606725),(1449,9334921795541790883988),(1450,77380661434355422365843618),(1451,122604070322238),(1452,139102516707476),(1453,524947029589566527259731427460),(1454,5192923322692747399739050514710672),(1455,4612154448318535573557),(1456,3837377677628094857224),(1457,9076834030390989095049),(1458,135251876806791),(1459,125355600715816),(1460,810742502202318997),(1461,99516540919941),(1462,1148557009711120606),(1463,7785431311700773118084),(1464,3837386685927331012676),(1465,35667370430758769427931209),(1466,139102651064516),(1467,8412530547011919970436),(1468,81919790997589),(1469,9335178527112722612397),(1470,69826236964912),(1471,172883050658942744867023392294504266973228),(1472,103912372674652),(1473,572025878461734974),(1474,135254360367302),(1475,69825297277007),(1476,35667370430758769629257801),(1477,103912372183072),(1478,1031445275242807497),(1479,1148546562269790380),(1480,54710461157638724140048466),(1481,495453138984640529),(1482,522476937315917860),(1483,4612208486566060204064),(1484,120960574963845),(1485,8449631216137508806790),(1486,887312492832915590),(1487,87970863521927),(1488,43985364631620),(1489,9408884439714182586569),(1490,15503605929),(1491,1031427680908943508),(1492,139102651064453),(1493,69823350833169),(1494,69823350775825),(1495,1153061708312993982),(1496,12148048020),(1497,46733606690866),(1498,1613957),(1499,633901773896631326170330546338),(1500,70126147096801536703266948),(1501,13490266260),(1502,71637304411861567680061588),(1503,1031441426750709908),(1504,792726454291046533),(1505,116560313360519),(1506,572008835158884401),(1507,1153043564290375825),(1508,135254360342735),(1509,1581204),(1510,92919471177873),(1511,117112082899092),(1512,292768063391268881),(1513,1153027618216861745),(1514,117111747281044),(1515,122060220784775),(1516,140752253083729),(1517,77380661420849021262217422),(1518,1783483730917580844),(1519,671100120179580978),(1520,1157564206750924981),(1521,1153060607123488916),(1522,139103120883905),(1523,10773348927599706152964),(1524,69827377815614),(1525,13490266272),(1526,1031445275242733716),(1527,1031445275242733749),(1528,118209647952019),(1529,1044949476249731241),(1530,12148015251),(1531,35738154827793),(1532,14430101639),(1533,125908377215123),(1534,1044962122512498852),(1535,51682885648454),(1536,292763115857453076),(1537,4612235521359775965229),(1538,120960239009887),(1539,139102516682933),(1540,8449626711987856973988),(1541,1153061706366836926),(1543,936859236700815493),(1544,495453138514878481),(1545,135254830178519),(1546,9445863504498644082848),(1547,9335097462319832506541),(1548,495453138984640553),(1549,4612208471721847963684),(1550,127008023060627),(1551,35738289086496),(1552,110511657222279),(1553,135252682260531),(1554,8560329674634894049415),(1555,120960709206197),(1556,117112082899140),(1557,135251876954175),(1558,118210990243987),(1559,8275537590727082831315641160974398),(1560,69825297104943),(1561,4362567728),(1562,117111478820997),(1563,1044962118485704840),(1564,16510140563),(1565,69824827367446),(1566,139102516822212),(1567,13490192519),(1568,563013732008763428),(1569,35738289086505),(1570,140204713017564),(1571,17114341542),(1572,572022030170824763),(1573,117110136520868),(1574,16510509246),(1575,140204713017557),(1576,1049464068778549383),(1577,4362584124),(1578,12148088965),(1579,815249399022084161),(1580,11342610567),(1581,1153027620231053457),(1582,140752254001312),(1583,135254830145702),(1584,57179973738535),(1585,1148544911525953705),(1586,1148517422325547110),(1587,2515291169097210980392989583048770),(1588,69825901084731),(1589,157908632631880289472034510006674132418596),(1590,572022031244812375),(1591,1044949476249747601),(1592,2576128491667288936085707345477676),(1593,1053962173599064197),(1594,9445872513899338367149),(1595,9445872513898734256301),(1596,262463237744553761983627837444),(1597,35667149065323534828748807),(1598,531476438915366919),(1599,1108016365787996326),(1600,1108016365720871081),(1601,8412679160296561352741),(1602,1319590975911280644),(1603,19275834343267866352692088810019897350),(1604,32038674249289998237229062),(1605,17114341554),(1606,11342708871),(1607,262470492037476332790507159556),(1608,14899929298),(1609,14899929235),(1610,4280099517803394310164),(1611,1044931881915957381),(1612,1153060608667254963),(1613,8781690621112601616550),(1614,999917325514866823),(1615,1728702),(1616,67103316016415099577221252),(1617,631424986976139924156146090146),(1618,4686022498755199959119),(1619,572004986935435337),(1620,8560329705974398263431),(1621,17614096571487847391846150224063021060),(1622,120960574890117),(1623,8707903660214080676041),(1624,3394583752918373408805),(1625,563013732344234043),(1626,968391026396864574),(1627,2150190453584401461496005454520324),(1628,3837377660034230853640),(1629,963883583378350217),(1630,14295670944),(1631,9076870068535266394247),(1632,77380661434353219785736340),(1633,2150187984958800258232302042628102),(1634,50583374045237),(1635,563013732344225877),(1636,144297005627689582487645614026992335765508),(1637,35062686146509020650971141),(1638,572022031244599355),(1639,4686004471161141469263),(1640,999920077045498001),(1641,35738289143849),(1642,563013732344258651),(1643,563013732343963701),(1645,14610393324560650289196),(1646,2150158270771006118243477641109550),(1647,35738289143853),(1649,2150158270771006118245676664365100),(1650,4612235521360984342605),(1651,468426593351049284),(1654,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c41c804f0909 0x1c2c47b86d906f2 0x2a72023c001008e 0x96c3df87a905f2) (w 0x1ef20f8c61303fa 0x5e414a81f104b6 0x1b1c0178025033e 0x135c26580050172)) (q (w 0x11c01484ab07a2 0x119c24e846507e2 0x23c31380070302 0x18f422280050016) (w 0x164a003c00b09aa 0x39c5f3848506fe 0x33c4128125043e 0x1bc436c87030192))) (q (q (w 0x12d423084450e16 0x1424c84d50386 0x50c51940298c7a 0x20ec12d8bb1126e) (w 0x323a0cfc0690f7a 0x7c626784d5008e 0x2d436c86e30441 0x7c4533804711ee)) (q (w 0x11e26784d5005a 0x18f40e18239037e 0x11140148463000a 0x198410540298c4e) (w 0x1f520dfc7bf0f52 0x6fc57a87651982 0x132c0cf802903fa 0x2092014c069018a)))) (q (q (q (w 0x2d0409241f18192 0x2c26b802883eb 0x6fa003c007011e 0xa63df87a90d62) (w 0x1e343ea813513d5 0x2634192422183fa 0x5ca115c069026a 0x8e42f742918b76)) (q (w 0x88611087be8527 0x76214ac06905e9 0x1a445241d980d2 0xa6603488f4852f) (w 0x23ca162c0690e79 0x1a449742f180d2 0xc2603485dc85eb 0x292217ec06905f9))) (q (q (w 0x1a4168431580d2 0xd460348a3a85a3 0x25d21bcc0691465 0x1a452a43a580d2) (w 0x4e03480128793 0x25da1e5c069133d 0x1a445543cd80d2 0x66034801887eb)) (q (w 0x26f200ec0690039 0x1a44c6449b80d2 0xbee03482fa893b 0x2bba288c069163d) (w 0x1a4121451380d2 0x14ce0348bb68487 0x1f0229ac06916a9 0x1a45a1459d80d2))))) (q (q (q (q (w 0x184e0348c728bbb 0x328a32ec069171d 0x1a40c3469980d2 0x1ae6034890a830f) (w 0x48a034c06906c9 0xbd2080c101020a 0x4d411583290422 0x8ae35481058d66)) (q (w 0x94c47f43658d66 0x166c3dc81810cf2 0x57c09246798b2a 0x2bac36d86d70d7e) (w 0x18f431384450be6 0x32cc0cb8005011e 0x23c31e804707e6 0x3240cb800b000a))) (q (q (w 0x111425b8463019e 0x127411540478c4e 0x11c25b86788457 0x23c31e8627088a) (w 0x65c00380c5032e 0x4c39c404793c6 0x65c02380068be7 0x2a4c4d1867a800f)) (q (w 0x7fc2c940478b4e 0x4fc0738101090a 0x225438286bf0122 0x182a048c63d0e1e) (w 0x1454287812515c6 0x19ea080c49f19aa 0x4940a785150122 0x18f456b870f0d7e)))) (q (q (q (w 0x14047810109aa 0x33c06481970016 0x118c003891b150e 0x189c31e8ad7088a) (w 0x2b42048c4b70ef2 0x2463138091096e 0x40631384b70cf5 0x189c22280c908c9)) (q (w 0x3e4527882e893f 0x6fc3de40f995ea 0x27604e86b301f2 0x52c04e8bb10f51) (w 0x1c3c35f8125027e 0x132c00284d5099e 0x127c26b809d8c7a 0x23c005834d0696))) (q (q (w 0x3140488007032e 0x118c222862708ca 0xf2a07cc627088a 0x1ef2092c2d5165e) (w 0xd4454f40298052 0x1d943e987d503fa 0x324067809c837f 0x1eec25a8467018a)) (q (w 0x189c2228029037e 0x24407c84ab0996 0x2c04780070a1a 0x65c00584d7032e) (w 0x3e60f88466813b 0x39c24282390b25 0x32436381bf827e 0x133c38783d10e0a)))))) (q (q (q (q (q (w 0x14005863d09aa 0xd2c1a684651236 0x11140cb809d08c6 0x306224fc0070c4e) (w 0xb8c59246798852 0x121402685930246 0x1c3c09f80e70e0a 0x7c4081810714ce)) (q (w 0x1431e8445096a 0x135424c809d000e 0x7c2026c1970016 0x14230804d043e) (w 0x1360cb800b09aa 0x330c1e1852f0b19 0x121403f810786e2 0x1afc05980e50e62))) (q (q (w 0x18f40df41238e1e 0x22b46288ad2837f 0x48c00680751342 0x1aac3878705037e) (w 0xcfc1a683450696 0x96c324804d08ce 0x111422e883b09aa 0x1434002863d0c4e)) (q (w 0x127c24c809d000e 0x1360cb800b0122 0x144c091c145118d 0x6fe12d86af10d6) (w 0x111406281f503e1 0x12120fac0050c7a 0x1d435f80e5020e 0x35406d8733008a)))) (q (q (q (w 0x1c3c0cb88050012 0x119c19f834d068a 0x8140df84b503ea 0x189c222804d04b6) (w 0x1c28680050c7a 0x127c2558499013a 0x1360cb800b0996 0x2db42e1867909f1)) (q (w 0x1ef43df86af0c92 0x244265808f009a 0x2c24f84ab013a 0x65c00584d7032e) (w 0x27600e8730809b 0x41e21c84351575 0x4c00e80190e6d 0x1ac409a83ca83eb))) (q (q (w 0x143441b859f0f06 0x65c04787b9000e 0x135c048804d1066 0xefa003c1970016) (w 0x12741b2400b8b0e 0x246c402404d8eba 0x1e9c22280c512ba 0x132047c779000e)) (q (w 0x189c222813512ae 0x246c392404d800e 0x11e31380468123 0x1e241154205818a) (w 0x31410286b3026a 0xb4e1698294840b 0xc921a5c3290656 0x8fc12282f5052a))))) (q (q (q (q (w 0x8143bc434b8696 0x1e944be878e840b 0x22ca1b2c007088a 0x9ac48e43cb92e6) (w 0x169c54989030cf6 0x143431380c512ba 0x200a135c3cb0ef2 0x1194062895d1236)) (q (w 0x189c222826b026a 0x816265820506ca 0x23e1028135011d 0x11e5bc80470fa5) (w 0x23c0238cc50f51 0x7400c85f2808f 0xcac1228294811f 0x132c0264205864a))) (q (q (w 0x9ae068878e809b 0x11143d38465009a 0x9f2026c0070c4e 0x8aa1b2c1470286) (w 0x3141b286b3026a 0x344459422b8996 0x19d4328820a8797 0x1d8435982050556)) (q (w 0x127e26586270f7a 0xc8615582f90641 0x78c3b3821d0cf6 0x189c22284630216) (w 0x133c26a80d30c7a 0x200c085846283c7 0x135426781e312ba 0x1431e8627088a)))) (q (q (q (w 0x11c11583cb093e 0x1f0a085c04d018a 0x5a45d389f70556 0x78c08887be83c7) (w 0xcfc09a895d100a 0x42c41d882908c6 0x18f43138445018a 0x1360268005008e)) (q (w 0x42e0a3814513bd 0x1ea2026c04d0ef1 0xcfc0f1811181a2 0x1f2c062844508c6) (w 0x189c00387910fa6 0x11e3bc8047009a 0x9ec14b825d0b39 0x13616a8b2f0502))) (q (q (w 0x78e009801d0e41 0x140425e84350bba 0x246c3cb8be51376 0x8ae0038445026a) (w 0xb3c14a859d0651 0x976358820505ae 0x4400b895d0121 0x1341e5825d0036)) (q (w 0x4d4102404d818a 0x24635882d5165e 0x8163b088b304b9 0x1114115804d08c9) (w 0x132c02386b10c4e 0x314082826a809b 0x142414a86a908ca 0x189c222875d0f3a))))))) (q (q (q (q (q (q (w 0x812082c6b1000e 0x414048846501a2 0x132c3138445009a 0x344110404d808e) (w 0x19942df4091818a 0x25e42ce83f51352 0x41616a86d3047e 0xcac19282f30b39)) (q (w 0xc542ce89d8840b 0x1192115c205059e 0x189c222804d0122 0xd44573404d808e) (w 0x44406287650123 0x11c0fe87d50ef2 0x2e5c3754047809a 0x2bc4482404d95aa))) (q (q (w 0xc4c0ff830c8223 0x180c137404d809a 0xa5e2c28bfc84d7 0x27600980190139) (w 0xf2e15682b90dd5 0x1c3c09c80c90d7d 0xfcc161867a8273 0x9ae1358674893f)) (q (w 0x167e31382c311b9 0xb431e84450271 0x1354267849f0273 0x1114231859f15ba) (w 0x127e02387790c4e 0x1aac2cfcb791775 0x143423180070f4a 0x16fe24f8627088a)))) (q (q (q (w 0x16fc4138b790729 0x16fe003849f0f4a 0x127c2df890f0f79 0x144a24fc627088a) (w 0x1d743d386af1722 0x96c0038627088a 0x24635780908a27 0x29aa2dfcb7906ca)) (q (w 0x11141ca84630012 0x16fc5bc825b0c4e 0x2624f84cb0a26 0xabc53382590cbd) (w 0xc3c1f487270a1e 0x32411e85ed0bd2 0x1409381330e82 0x111431e84630ef2))) (q (q (w 0x19b426784d50c4e 0x76c1708b6d0b86 0x11c3578a9d05fa 0x1d84265849f0c92) (w 0xd0409c40478012 0x257448e87af0a1a 0x1e3c26a84cf008e 0x3140048005000e)) (q (w 0x189c22284630ef2 0x1efa023c77901a2 0x11140048047121e 0x16240db40098c4e) (w 0x5a414b404782d2 0x96619f89130273 0x221a5c6b30695 0x1abc27e449f896e))))) (q (q (q (q (w 0x144e0c488c68a1f 0x16fe00381bf0f49 0x35406d85130e61 0x6fc2df825b033e) (w 0x132c00484ab093e 0x16fe4ca83b0837f 0x17ce1b8896114c5 0x12ac27c84291725)) (q (w 0x1abc26581330e82 0x2db42e184fd0f7a 0x127c3de80290d5e 0x12ac26581bf0c92) (w 0x42c17d40298012 0x7741738894837f 0x9b4189830d04aa 0x4ac15d80d11766))) (q (q (w 0xbee5f587c485cf 0xca452582450cd1 0x1acc17c82050416 0x1a9c17f85328cbf) (w 0x198435786490cf3 0x12ac26587d30eca 0x1a9e09a8009096e 0x14355c4d505cd)) (q (w 0x126435586a68d63 0x2425a8029000a 0x1e940f287908d4f 0x1e2432f87d28d57) (w 0x132c00386ab0a1e 0x12dc01482670956 0x12d435886a70012 0xa601480090932)))) (q (q (q (w 0x20c2287c1691245 0x279c1b8865f92c2 0x29ac35f80e5090a 0x3dc1d087f3068e) (w 0x8aa353c4450c7a 0x1f540fe86ab826a 0x3dc40246b18f1a 0x111406281f11776)) (q (w 0x25a361c7f30c7a 0xf0402f84350432 0x141c023882880bf 0x228402f8371120a) (w 0x35439980450312 0x1a9c40280851776 0x189c2228467067e 0x96c5d288310c7a))) (q (q (w 0x1b0c023c0070f4e 0x4cc00387a718aa 0x1b8c24c84d50e1e 0x1fcc00484b514ce) (w 0x1a9c40240978052 0x11140238cd108ce 0x1b8400387a70c4e 0x12ac265870f0d86)) (q (w 0x2425a87f30932 0xa400387a718aa 0xb9a04bc4d5012e 0x1fcc24c84d5096a) (w 0x20ec35880970f7e 0xa400387a7093e 0x28e43c840098012 0x1a8a014c0070f1e)))))) (q (q (q (q (q (w 0x2642118097884a 0xb9e17e86b88433 0x3141ca8bbb12b1 0x127e31384450ef2) (w 0xb9a351c0291472 0x1acc17c8329048a 0xa445987a90ec2 0x12ac51c88928053)) (q (w 0x28ba014c0290d46 0x51c091425984b2 0x128632a84a08247 0x33c362812b0099) (w 0x119416180b5000a 0x11fc0288627088a 0x13642084450c7a 0x132289c25b0a25))) (q (q (w 0x24dc1bc404d896e 0x1a8e5bc812304b6 0x14ac2858a6308fd 0xcfc48e81650b76) (w 0x18f4313844508c6 0xb9c3de80070f1e 0x167c003878f0ec2 0x13435180070f1e)) (q (w 0xa2a2cfc0090052 0x19843578a190a66 0x1d743d286a38c92 0x62439846a7800e) (w 0x48c048819e8d63 0x2460048029009a 0x36c35186b115a5 0x1a9c091809101aa)))) (q (q (q (w 0xa4026859f0956 0x42407c40918012 0x12bc313844506e6 0x10d41cf884e81f3) (w 0xf0c1e0858709de 0x3140798467067e 0x3e43d780851776 0x189c222847f06e2)) (q (w 0xb9c0e380050c7a 0x394003878f0ec2 0x1ef4357866101ce 0x1342cf80911082) (w 0xc32014c0090052 0x98c5d2404d97ba 0x167e06880288123 0x1acc17c82450651))) (q (q (w 0x1a9e2cf89e28d47 0x1e443d28135037d 0x13bc1cf88ec8d63 0xf0c1e08587086a) (w 0x71c32486271276 0x21409a876505ce 0x25542c388ce89df 0x2eec5e184ef0432)) (q (w 0x111423d845d010a 0x4d43248133000e 0x12ac63a42198cc2 0x864277c4651332) (w 0x1f4c33086af05ce 0x189c22281350eca 0x13ba10cc0070d62 0xbec33086af0742))))) (q (q (q (q (w 0x48c17386a30fa6 0x189c22286b10432 0x99c2cf86a7000e 0x89405241238052) (w 0x1b420584150dd6 0xac366870f1602 0xbc35e86c50d7e 0x12bc07c825504da)) (q (w 0x1cfc0728bb30576 0x11941f88051000a 0x1b6313844508ce 0x1afc0158b010099) (w 0x95c1368109005e 0x49c5d982bb095e 0x119c2328051000a 0x78a015c627088a))) (q (q (w 0x10fc1e0404d8032 0x3e403687970106 0x1400380e50256 0xcfc232805106e2) (w 0x11fc2cf862708ce 0x2442084450c7a 0x200a036c0290246 0x2e943fe408397d6)) (q (w 0x1afc5f5870f06fa 0x95c1368109005e 0x2ecc15d84af04a6 0x144002802b00da) (w 0x24420863d08fe 0x167c233846507e2 0x189c0148123088a 0xae17981d88053)))) (q (q (q (w 0x20c2036cbeb1009 0x18f412d8ba5107a 0x11143df813500da 0x1f5400387a70012) (w 0x147458540a58052 0x25844148a6b0b4e 0x11141b883771062 0x11fc1d080070f4e)) (q (w 0x294036863d088a 0x1e9c3ea81350012 0xc52052c029000e 0x7f411541239462) (w 0x1f5409a80a51076 0xa43c680070f4e 0xddc32f8a6a814b 0x2e920f1c3710742))) (q (q (w 0xddc418821984b6 0x11145dd847f100a 0xa43d380090c7a 0x1de4112c0c5000e) (w 0x1c3c3718046882b 0x111423f837d0e16 0x20c411287f30c7a 0x2eec06d81330432)) (q (w 0x1b425a84af100a 0xa400480070f4e 0x864418883d082a 0x1e9c004863d088a) (w 0x1efa023c0070052 0x896014804701a2 0x2e9420ac61d1355 0x8f43f844ef8b0e)))))))) (q (q (q (q (q (q (q (w 0x49c09987590a3b 0x1efc00387a700da 0x78c01480a5008e 0x1e9c23f822508ce) (w 0x189c22280090052 0x2d3a004c0070c7a 0x1c3c7813516a2 0x11e26b80088053)) (q (w 0xb841bb8a1b0f3d 0x194c023869308fe 0x31409a8b530f4a 0x11143cb875d0c7a) (w 0x3e2036c009000e 0x286c170893d0172 0x189c22284650f26 0x11fc02883770f3e))) (q (q (w 0x1e5c03684d71082 0x11143c8878f0052 0xa600480070c7a 0x1b639b85871355) (w 0x412052c18b0fd9 0x2bec3c441058d6a 0x14c466141e38286 0x39456f81090c16)) (q (w 0x104c19780510c4e 0x111431e847f0d1e 0x210425984ad08ce 0x189c22286530ef2) (w 0x1b1c03542258012 0x120c305406b83e2 0x33c064806a83e3 0xaac444828a80d7)))) (q (q (q (w 0x3264ed899d05c2 0x1cc2015c2f70055 0x2cbc08240cf991a 0x6ca067c0cf0907) (w 0x1cc42ce818500e6 0xb344c882770f12 0x36c11280cf05aa 0x4d45e580c501aa)) (q (w 0x322067c0470052 0x11c0048225018a 0x1f1407c849e8193 0x3940738bbb08fe) (w 0x1431e84451082 0xdc402f8912859b 0x143c4508189067e 0x189c222846708fe))) (q (q (w 0x83c458405f8c7a 0x9dc16881850366 0x3a4397813300be 0xb3406280d501b6) (w 0x11c01480c90fa6 0xb3202fc0cf0eca 0x3260148047019e 0x119c23f83a104b1)) (q (w 0x18f4313844505f6 0x33c02f80c9018a 0x3ba02fc0470052 0x8aa064c05f1166) (w 0x8943de86b50ec2 0x1ea445980c9018a 0xa6014804700be 0x296202fc3471955))))) (q (q (q (q (w 0x96c62b40c9824e 0x330c15f85ce819f 0x1a54084830d0826 0xfc417580e50256) (w 0x3143bc8467095e 0x210423f8051019e 0x11143c9804715fe 0x189c0048029000e)) (q (w 0x1b439240cf8c7a 0x1734348406d867a 0x8962ff884c830b 0x1aa12ccbbb0ff5) (w 0x1441988a0d0cb2 0x1114653884108fe 0x11c004863d0c4e 0x12b40f8406b8052))) (q (q (w 0x18f431384450ca6 0x39407c41f18662 0x1de4028833104ef 0x18f4222847f00d6) (w 0x962035c0471082 0xb46654259872a 0x96435d83d10d8e 0x17fc32c86950826)) (q (w 0xcc40678a0d05d6 0x189c222847f00a2 0x210405a806b0c7a 0xb60048029008e) (w 0xbac07286c7185d 0x1441988259069a 0xfc4222863d08fe 0x1114016877908ce)))) (q (q (q (w 0xa402388410c4e 0xb603580cf0012 0x1a5420988cd1985 0xcc450682eb0cb2) (w 0x18f4222847f00a2 0x33e1f880091082 0x119a12cc2e11199 0xb40628779019e)) (q (w 0xa4222804700d6 0x1184478402d8c4e 0x2dc56f406b816a 0x12b466185310c16) (w 0xba4209806b0ef2 0x194c4ed8877123e 0x11fc028833115fe 0x210431e8627088a))) (q (q (w 0x3202014c0090052 0x1ae3268961115e 0x14401687ab01f1 0x119c05a846308fe) (w 0x2104313863d088a 0x2eec3d740b5808e 0x314003878f016a 0xb4313844508ce)) (q (w 0x33e2f9891c816b 0x1e3c07cc0c51775 0x10a463342cd800e 0x29a41e089cb18da) (w 0x1edc04287ab0c7a 0xe8401483f109de 0x13bc3db837d067e 0x33c166877906e2)))))) (q (q (q (q (q (w 0x1e3c31e844508fe 0xb402380b5000e 0x79c13740298012 0x2d656d830a805b) (w 0xcbc084825703e1 0x17342f440cf868a 0x34c35f886e8213 0x7c623384630196)) (q (w 0x33c38289f10705 0x194c48f84ad10de 0x14443b841303e2 0x189c31e800508fe) (w 0x34c63c42cd888a 0x11946018c490196 0x14410482cd13ae 0x14420847f10ee))) (q (q (w 0x189c222865313b6 0x11c01480090c7a 0x189c2228a5a859b 0x2e943bf449f8052) (w 0x1dbc1154531828e 0x167e5f5808305f6 0x9de028832f04ed 0x20c2cf86b505f5)) (q (w 0x1f344e588708107 0x1f1404284ef0786 0x298413b8083026a 0x1114420847f06e2) (w 0xa400480070c7a 0x127c19f82cd008e 0xa453080088107 0xb362e7869484ef)))) (q (q (q (w 0x104c2f68bd30d29 0x20c66242fb8816 0x12b406740838052 0x189c329891f03e2) (w 0x2d72067c445194e 0x90c35a8a31062a 0x1e4409a80cf0f4a 0x1e4c014800904ee)) (q (w 0x18f423f80510eba 0x1c0418841088a 0x330a067c4ab008e 0x1e9435a86dd05f6) (w 0x119c1f8897d095e 0x1e4409a80ef018a 0x2431380cf04ee 0x11fc02887930052))) (q (q (w 0x20c42084450c7a 0x189c4878047000e 0xeaa004c4450052 0x135c347402987d6) (w 0x242cb859b0c7a 0x62c29c882a808f 0xa242cc859702f2 0x192400387a10c7a)) (q (w 0x96c0238007906e 0x208a023c0090f72 0x1460a5816915d2 0x13e2041c0d1008d) (w 0x135c21488370d5e 0x132c2cb85950bce 0x20cc04187790956 0x24222804712fa))))) (q (q (q (q (w 0x11c3478006808f 0x18f430582530b2e 0x166431384450b36 0x29bc2a940078012) (w 0x11e457854e8013 0x326c141821b115d 0x20e0c584ef174a 0x33e21c83590781)) (q (w 0x96c49b871f146d 0x9de0b2893883e3 0x76217dc5c5136d 0x161c61243599272) (w 0x41609a810487d7 0xb443a289f306b1 0x16240db81bb041a 0x1cc2106c169010a))) (q (q (w 0x13e21acc07d00e6 0xf4c1eb83fd09d6 0x153a205ca4d0d02 0x42224fc6910b86) (w 0x1dc1f544ef95b6 0xc662d6831880ef 0x1d021f5c1330e81 0x19145b6459f847a)) (q (w 0xe2c00c45cf8baa 0x12f4262808e8be7 0x2d617480b48cbf 0x262351c2270211) (w 0x1a9e1e183c7083a 0x21ca2a8c5c30aa1 0x17541cd46b186ee 0xbe0178a5e8d73)))) (q (q (q (w 0x225235dc9a10671 0x12b444a46bd8b96 0xdc42a844ad8966 0x1ac10d82828aa3) (w 0x212a361c18b0d12 0x1b363f682611306 0x762368c58913e9 0x2332120c2470482)) (q (w 0x190441e46d385d6 0xfd610783f48daf 0xa5236ec6410db9 0x109c54e45098a12) (w 0x17a372c6610d4a 0x8043f4405f865e 0x9b445f87948dcf 0x1bd63218b728de7))) (q (q (w 0xaa37fc1f302e5 0x1c46192832b182e 0xc5401589fb0275 0x1c46285871105ae) (w 0xa4629282910a51 0x1e5a389c57d16cd 0x4d438847158afa 0x15642be875d0e7b)) (q (w 0x20a3a2c0070e26 0x4d410247678d16 0x1d143b3876f0ef3 0x22f42ce81b88ecf) (w 0x29e43b7873c8f47 0xb3c0c387a3010a 0x15643a2876705ae 0x15f43cf4745800e))))))) (q (q (q (q (q (q (w 0x1d143bf86ab0ecf 0x15f43d346ab800e 0x1eee2be875c8e8b 0x7400983370521) (w 0x2a7437284a30032 0x21fc20287bb0a12 0x142c3a2864510c2 0x23023e0c5590e26)) (q (w 0x1eec28483150bae 0x14263e087130e8a 0x22f212ec13504b9 0x153a3e0c76f010a) (w 0x201432287c38bae 0x6e40bb80850a16 0x16740c38c97036a 0x1de416b82cf062a))) (q (q (w 0x99c2ac85090f82 0x15f412e879e8a13 0x1aac28488310efe 0x15f43c7425d800e) (w 0x1c4c2ac873c8a13 0x9740038509165e 0x1aac16a85088d57 0x812355c25d000e)) (q (w 0x1f0412e81051166 0x81600385590d56 0x61c3d780850f45 0x81416b82cf05aa) (w 0x97400385590d56 0x15f4082879e840b 0x1c102877f0f6e 0xac162420584ba)))) (q (q (q (w 0x1c2bd820484bb 0xd7c0b58296840b 0x81635a820482d7 0x1a14bc57d0f41) (w 0x81610282cf8ac6 0x4ea355c7c10eb9 0x11c2a942118422 0x1cf62ff8418808f)) (q (w 0x7400980190e49 0x1e8e2b188208ef3 0x1e442b180830f99 0x1f1434580070afa) (w 0x61c3e147eb840a 0x23ea3e1c64503b2 0x116455c881b86ae 0x2e8c3e182650c42))) (q (q (w 0x142c0b5872f04ee 0x1f2c3e686d10c8a 0x1f54330856f0ac6 0x1e442bd87c50fd6) (w 0x1c2ac87650afa 0x193463f4205840a 0x11662b08af284cb 0xc7a2b0c39f1281)) (q (w 0x1c9a368c6810c2a 0xff452647eb87da 0x15863728560904b 0x31dc41ac29d05b5) (w 0x1a0241cc66110ce 0x1a342f64825904a 0x21062eb813a907b 0x116a09ec5c70279))))) (q (q (q (q (w 0x222c15480c1094e 0xec20140c184c2 0xaa632587748077 0x21da201c25b1425) (w 0x188c486445b8c72 0x70e2be81c2894f 0x23ba3bac13319a1 0x18cc590484b8666)) (q (w 0x21663218b88909f 0x317a34cc6490d31 0x1436548618c9e 0x21be3458c648d97) (w 0x2e2153c62f054d 0x18bc5a340b9889a 0x2226317894a90e3 0x93218cc5950631))) (q (q (w 0x18fc05f424d8b2a 0x4f62cb813c817f 0x146a449c6230ce9 0x186438648a58c62) (w 0xcd619883348e1b 0x1a2206c40d199d 0x2ba463540698022 0x22b63208b7e9157)) (q (w 0x120a2afc55f10b1 0xb24444448385aa 0x1036320840c90b3 0x265a034c64500d1) (w 0x49c5234889868a 0x22f60328c8e9163 0x135c36948bf885a 0x198c25e840a9183)))) (q (q (q (w 0xffe1ff8680918f 0x1834467c6190519 0xf1603a83c491bb 0x23be21c84350025) (w 0x15fc1d588bf0759 0xd3e1a785d2917f 0x3d607a836f0781 0x24e429583bd01e5)) (q (w 0xc242dd86830c2a 0xcac19282f30056 0x183c30e89cc85e7 0xef64f0869486df) (w 0x142c06089cf03b1 0x1eda060c2fd0c92 0x4d409245d381a2 0x23c60ed86e88c1f))) (q (q (w 0x23ce11982270dd9 0x1eec42082d10181 0x1d6c12d87450cc2 0x1c4c2b187670a16) (w 0x15ec38a40c18ab2 0x21063288a0c8e2b 0xda61d983f906d1 0x2a721d9c2eb0d29)) (q (w 0x13426f84bd1072 0xc0c5d186af0afa 0x1c54285881b040a 0x1d9c32687130ab2) (w 0xb1241cc0070ac6 0x1c2ac813b0436 0x135c1de847e91eb 0xef6222864d05d6)))))) (q (q (q (q (q (w 0x20e43a2863d0ab2 0x1c4c2b187670a16 0x11740608007040a 0xef2060c00708f6) (w 0x1c4c2b187670a16 0x18f406080070ab2 0x157441840c1840a 0x15743db42059052)) (q (w 0x15743bf43bd8f6a 0x15bc3d147458ef6 0x5dc01e8bba8f47 0x156461b81b903d6) (w 0x1e8c0c58a79010a 0x30410c80c1000e 0x1f0a0bbc0070f46 0xbf43f6861d04c2))) (q (q (w 0x15bc3bd47c38316 0x23de10d806a9073 0x1f0a47dc5630f6d 0x156447a806b0a62) (w 0x142c13b852f000e 0x3040bb80070ab2 0x2645e18bba80d7 0x2141e383c3086a)) (q (w 0x228c19f85630ffa 0x3042ac845d08f6 0x14c6003806b0af6 0x1ac29885630ba5) (w 0x158c3fe4531800e 0x15ec3e0820d0ba7 0x304003855900d6 0x1bca035c53102ee)))) (q (q (q (w 0x198c34040c182a6 0xa4401e8b5882ef 0x142c2c1835b11ca 0xa4601e8478841b) (w 0x215a298c3671286 0xa22379c6611456 0x2532451c147028a 0x23d6186827105c2)) (q (w 0x9c4015818f1845 0x193415582d7062a 0x1e562bb879491ff 0x1d52482c2e10309) (w 0x13141db475582a2 0x160c472490b897a 0xd84295490d8a16 0xfd419549138b72))) (q (q (w 0x83c0ec432b864a 0x62c3268ac487eb 0x14641f98c70923f 0x9a449e81850a36) (w 0x26aa134c6030c0e 0x1a221f9c33d0672 0x95413448f791ee 0x3262134c26d04e6)) (q (w 0x9ce30c861f150a 0x1baa497c5b30d0d 0x22a249cc2af057e 0x22a60ac884f0692) (w 0xeea497c2ab125d 0x3252183c2ab060e 0x24ee3e583bb8c66 0x183430a8651093d))))) (q (q (q (q (w 0x250e2108556893f 0xcda4a5c2370345 0xd841f28019003a 0x190446a494d86ce) (w 0xb6e14f82da91ab 0x17bc2f685b119b5 0x1b6e38786db085a 0x255635f80e714c9)) (q (w 0x140c2d284290525 0x196445649578d02 0xc142168891108a 0x2e92182c57b060e) (w 0x22b6314827104a6 0x1c824acc33f1879 0xc3411c82e1162a 0x9c4129812b0fe2))) (q (q (w 0x35c062864d0c52 0x11fa4aec2bb01ba 0x22b44ae4961937e 0x9a2456c0c50576) (w 0x314a134c2531856 0x64c146895d85c2 0x62c4ae87ec92d7 0x25ce530873292bb)) (q (w 0x25d611c823d0e7d 0x25de09381330fe2 0xc2c32882b90609 0x135c1758a0d11d6) (w 0x19344b58972860b 0x25ae15d84530c3e 0x25ac01b897701d9 0x291430f8b5912ba)))) (q (q (q (w 0xcaa01bc8ad0576 0x22b635a8a31062a 0x186447b892f04e1 0xa241418c3d04a6) (w 0x130c326818b1186 0x1c1a47bc0dd018a 0x132c51888a3062a 0x1cbc09a8be50d6a)) (q (w 0xe5c4a647078e66 0x198c24f8a8b0b22 0x1a1c28585b2893f 0xa34170849f0c42) (w 0x2aa24fc1930c9a 0x27a43a180930422 0x1e443a3803b03b2 0x1ad42d985bb0a3e))) (q (q (w 0x187413086850d0e 0x130c326849f0c32 0xee19f80170742 0x180c37389050519) (w 0x9c43e7879104a6 0x193401d82ab11fe 0xee0c98045002e 0x1f54049c8ff0655)) (q (w 0xec61e40ab83fa 0x31400280ab1186 0x64c00b83a111ee 0x35c06e86290e0e) (w 0x1d1a01dc64d0986 0x1d0c3c888c312b2 0x23dc01d8133026a 0x18a438381930742))))))))) (q (q (q (q (q (q (q (q (w 0x193426180d701ba 0x24e35a80928077 0x9a224fc08311ed 0x1f2c0a983bb0afa) (w 0x1f143c8820d0402 0x1405580930f9e 0x24e31484c30c9a 0xa2410682531275)) (q (w 0x24c09a87c50f22 0x1c1c00b8193093e 0x374062864d0c52 0x18f401d84c301ae) (w 0x19345b2403b806e 0x24c5da87068127 0x114c30f84c30c9a 0x1f52049cb59148a))) (q (q (w 0x2ae2658be509ae 0xdc31e803b0125 0x21144b08694806f 0x24e11c83168077) (w 0x836030806f0b7d 0x4cc134c59f062d 0x30f419f820d01e6 0x1ce40c9857b1186)) (q (w 0x1e3a106c0d701ba 0x8343d780830126 0x2ed439c420d8f7e 0x2d945ac8a4508a6) (w 0x19341068a450c3e 0x1ea445988ac841b 0xdc2618761041a 0x8364c08a52806f)))) (q (q (q (w 0x1a1224fc6b50655 0x49c52c82ab1082 0x167e4b78a888a3f 0x31418e45b382a6) (w 0x9b218ec0c10fc2 0x16fe0a987e112d2 0x1caa373c36b1879 0x31455480eb00fa)) (q (w 0x2445d2825304e2 0x1e6411c854681d7 0x1ec431482bb01d6 0x3ae03580371026) (w 0x10bc2c98065014d 0x4a438486c50112 0x196437686eb112a 0x172c2e68c7d01ca))) (q (q (w 0x2354349847f1892 0x135c0ed8695108a 0x29042be82e10056 0x90c3cc83250e96) (w 0x1dcc40680050456 0xaac03586b50c82 0x1ac3b9822a8113 0x23840d140a78d6a)) (q (w 0x16944c9442f84da 0x160c3fb8a070e8e 0x54c404850b0e22 0x1d2c520842f0296) (w 0x15f435a87730486 0x1ec405387990112 0x3ac3e3806b0a5e 0x22603580371026))))) (q (q (q (q (w 0x1ec40448a611169 0x22603580371026 0x29e136825715c9 0x3ae25f845108e1) (w 0x1882217c0c50181 0x51c0a483e508a2 0x29342008478897f 0x11c22a3c66110ae)) (q (w 0x2da423b45938c2e 0x37c13d47078a56 0x2d640208c4a9083 0x22b606f825b1212) (w 0x146e0aa83490a35 0x2d6430f89c306d5 0xdae261886301be 0x1b9e2618b990dcd))) (q (q (w 0x211a46ac35b01d5 0x198441288e1826a 0x37c2a348f78986 0xcec61e45478986) (w 0xf94009801d11ff 0x2f9426f849b129a 0x241662785b90986 0x1144254886305b5)) (q (w 0x11c216dc4c310ce 0x1e041f28019066e 0x231c30b80dd01ae 0x4d420588550a06) (w 0x4d462e440b8986 0x20d2497c4c31213 0x1084605885110c6 0x155a49dc4e509f2)))) (q (q (q (w 0x6462ec8191072e 0x130c47089051049 0x15ec2e943978cc2 0x9cc41a889e8ba7) (w 0x130c37988670a8e 0x130c484840a84e7 0x256612184408bb3 0x20943c086170dcd)) (q (w 0x294407546e78986 0xf9419d495d8cc6 0x20d40e8856092c3 0x25a626188670de6) (w 0x252a2e7c4e50b9d 0x24e4189494b80ce 0xaac2d2859e9273 0x19840a9868510ae))) (q (q (w 0x11640cc87708b3f 0x2c9449c47718c4a 0x24e606f847890af 0x1dc65be85c50ee1) (w 0xcc6198833308fd 0x2c1a199c5930d09 0x180436b45938ca2 0x164c5be46d78832)) (q (w 0xd6c38345938832 0x1b4430a86170b1e 0x14bc5be85a50d02 0x3340be86c68c2b) (w 0x534100819d018e 0x17b41f683d10e4e 0x1b462e28b7d0fa2 0x1c1e336859309a6)))))) (q (q (q (q (q (w 0xc742d98617160d 0x16ce09587f0863b 0x1f44455496b8472 0x25be2e2850702f6) (w 0x25524b9cb8b04f5 0x1f824aaca6501ca 0x29e0a98a89014e 0x26062e3837d10bd)) (q (w 0xf024c1cafd106d 0x142c2c745f38be6 0x16940a5852b0a5a 0x28142f781a3067e) (w 0x26361d0823b00ce 0xddc221897b0759 0x334454499193a6 0x264e2e287d09153))) (q (q (w 0xf1a4cac0d70e65 0x265e1ad80850b12 0xebc1d5802506a5 0xd4e30d881a804b) (w 0x20121d7c0c511e9 0x15743e548f58af6 0xd4c55b499f8f9a 0xf0c20e80990032)) (q (w 0xd6c042899701d6 0x15643d185d306a7 0x1f342b487c49343 0x2696009833a9347) (w 0x26ae41885691009 0x1f2a4dbc5630f99 0x135c5a549bd8ade 0x24dc5a449bf941a)))) (q (q (q (w 0x96c06f8c4b17c2 0x272e26b86d69387 0xc2c08b811b1091 0x1ac43d349cd8626) (w 0x273e35a879d11ee 0x13f43d384cb0dad 0x130c09a8909120a 0x1e5c3c889cf0d6a)) (q (w 0x23dc2ec49cf8f3e 0x1f5247bc47b0bb3 0x1f2c3d486b10b3e 0x276654184c311ee) (w 0x11ec4ec85d90f89 0x17643e649d98e2a 0x273e4e7847b13b2 0x274c19f84431879))) (q (q (w 0x13f421484cb0756 0xddc26181350a06 0x2416497890493b3 0x179c3bc85a502ed) (w 0x242428184290f02 0x276440285c5026a 0x5de48284c30e2a 0x16e449d82db1571)) (q (w 0x130c62788670de6 0x2ae05586d6925f 0x2766261892f0faa 0x25620bbc1770f8a) (w 0x4d448485030f02 0x1f344f0c77f0986 0x1f120bbc9cf02ee 0x1ad40fe87cd1396))))) (q (q (q (q (w 0x272e603817782ee 0x1f542e1886b0bd5 0x1f2a2f5c6b10abe 0x1f343e285eb13b2) (w 0x5de0bb84c31396 0x17fc0bc8a270d21 0x17141bb86f50a7a 0x1ad40fe87cd0f8a)) (q (w 0x5de38a863d02ee 0x1e9c2e186f30a69 0x1e5c3ce86b10abe 0x215a29ac4c30eba) (w 0x19414781b10d8a 0xc44302844d15e2 0x274c42489910626 0x13e409384cb0472))) (q (q (w 0x70c26186e70a06 0x20122f5c0050c7a 0x167c4c082ad12de 0x1fec49a8153063a) (w 0x130c00285eb0f5e 0x1c5429a863d1506 0x37c42a42ad82ee 0x132156c2ad063b)) (q (w 0x1bcc2dc893b05b6 0x14d62618c4f10ce 0x1e9c36b851f148d 0x147e18184c30a6a) (w 0x219c4ab82ab11bd 0x47229ac2390cc2 0x317428189570f02 0x1efc4bb811d8986)))) (q (q (q (w 0x1ac60ed87ea8bd7 0x18545be8c190fa2 0x14d42f585c50646 0x1434261866d0472) (w 0x1ac22f5c0050a3e 0x2df460c87d109a6 0x20142e285930c2a 0x17ac3cb82390a6a)) (q (w 0x130c38a866d000a 0x17ae15681770a1a 0x14d415588df0239 0x8e426180df17c6) (w 0x13fc0f488de823b 0x132c1f684290e4e 0x1b5c5be8c190fa2 0x8e408e85c50646))) (q (q (w 0x130c33680050a3e 0x49c51244ff8a1a 0x253449d8c5d100a 0x2d6422882ab05b2) (w 0x130c06f886317c6 0x13fc3cb82390606 0x5dc38a82ad0bd6 0x1e7443987a6855b)) (q (w 0x32dc06283ba89ff 0x116419f85ab16b2 0x141c0a98b090a36 0x1441487bf126a) (w 0x13fc54181c3137e 0xab4357817706ee 0x171466643bb8e2a 0x241c0a9898112de))))))) (q (q (q (q (q (q (w 0x1ebc3fd88050472 0x2a0c1dd87970fae 0x1abc0bb87150c7a 0xcd21ddc8ad055a) (w 0xfb43784459999a 0x8cc36f8b7d0bda 0xb941748c8902fe 0x1f442ff804f109a)) (q (w 0x171437a82150a7a 0x1e4c3d087a70646 0x274a27fc3770c7a 0x18142148133180a) (w 0x304437a8c190eb2 0x149430d8c3c8a37 0xa4c1d585a5067e 0x113457888bc8a3f))) (q (q (w 0x21244c886050896 0x4cc27d84cb13a6 0x10a421684310eb2 0x18f428d85c70a3e) (w 0x13ea28dc3770986 0x70c28d451f8266 0x3745dc451b800a 0x13fc4df851a8b8f)) (q (w 0x68a27fc6af0e2a 0x79c2198313013e 0x1bc4393871903d2 0x2df460c83ed081a) (w 0x20142e282390fa2 0x13fc3cb87d70ffe 0xab435783bb0a1a 0x5dc2c787150cda)))) (q (q (q (w 0x167c08e87b6813f 0x47626188310d5e 0xc7442a842f0f6d 0xc120f3c8210986) (w 0x8e441587e70986 0x1ff44108625023a 0x47445687b6823b 0x1c540bb809f0f3e)) (q (w 0x130c3578534823b 0x130c18287b6855b 0x20c411c882b0fce 0x5dc3cf87fd055a) (w 0x2b20bbc09f0e2a 0x1bc0998437011a 0x1d1c5408751012a 0xd841b3875b129a))) (q (q (w 0x2d6430d8451067e 0x163c0bb80df10c6 0x1ff43bf879f0986 0x102a04fc11d013e) (w 0x26ec1cb804d11aa 0x130c35a81351212 0x151c3088968823b 0x1e9a0bbc6af146a)) (q (w 0x4743c881771182 0x1e9a156c47b013e 0x132c357828d04b2 0xf0427d850300ba) (w 0xcec2ee807512ee 0x3ac3c786110c3e 0xd6c5f78b8d17f6 0x32b408e8791055a))))) (q (q (q (q (w 0x27c261875d08f6 0x134c39e8b3e823b 0x171431e86d10bda 0xab630381b084b3) (w 0x1f2a182c6b50bb1 0x1ea21cbc47b0bb2 0xe5c06088f7063a 0x130c2b18855018a)) (q (w 0xa3c05387a8872f 0x1f4419a88ad163a 0x16a409f88731336 0x1f2c2e287710b56) (w 0xe5c35a81fd0f9e 0x158c1d0863d00d6 0x4fe2ee83c4814f 0x231c439873906e2))) (q (q (w 0x32b418e85f701ae 0x2154261806b08f6 0x215406280c10a6a 0x1c1c41443358986) (w 0x208c18e81770f6a 0x130c2b18239066a 0x29c18180050b1a 0x26218ec09f023a)) (q (w 0xf1c1e184350bba 0x68c19f806101d6 0x116219ac1531612 0x266c3e885ab0b52) (w 0x1efc5348b7d10e6 0x270c0e182390c7a 0x158c04f847b066a 0xcd608e82390d5e)))) (q (q (q (w 0xe5e411823904b1 0xd541e2838b1621 0x2a045ac84510bba 0xe5c3da80df10c6) (w 0xcd43bd8829195a 0x14053831d0d5e 0x130c08e85630cda 0x17b2053c58d013e)) (q (w 0xc762e2859317b2 0xcd61e38057077d 0x2aea1cbc905125d 0xc21ddc7d51212) (w 0x225466483ef07d2 0x17fc32d80b9167e 0x5f40cc819b0c06 0x132c4c180bf0832))) (q (q (w 0x1f442f3842909f2 0x8bc2e280050c7a 0xe5c1dd831d0446 0xe8434085a50b72) (w 0x185c1ad80eb0ac6 0x130c5f680c5171a 0x16c4e887428063 0x9641e0821d0476)) (q (w 0x1cbc3d480750bba 0x7f43e78cad17de 0x19b400280310d6a 0xd6c075850d0ac6) (w 0xc62618b8d08a6 0x16e181826712d1 0x16c5f7893b011d 0x7e4181861101d6)))))) (q (q (q (q (q (w 0x1a042dc835b0666 0x16e2618b8d0c2e 0x41c2fb89770a05 0x1ac11c831d00b6) (w 0xd6c0758bed0ac6 0x130c04f811d0062 0xab43f4405b814e 0xaec022830b04e2)) (q (w 0x30040028cad0e66 0x1a1c0f98b688173 0x2e45be85a50a56 0x158c13386290386) (w 0x2e611c80c506b6 0x16e448986ff0d0d 0x17741e0838b0032 0x32b45f7873900ea))) (q (q (w 0x186c30b835b01d6 0x41e2618b8d08a6 0x185c5f6863d0172 0x130c5c684530c36) (w 0x29c02d86af0062 0x79a018c09f023a 0xc43b3879f0d6a 0xf141c581f480b7)) (q (w 0x1f9422883550bba 0x29e3bf8a4516b2 0x3144a880df0f6d 0x208402d87cd014e) (w 0xc43cf809f0b1a 0x16e448481f480b7 0xd6c07586b50d02 0x130c02d8b8d0c2e)))) (q (q (q (w 0x41a053c09f0062 0x29c3e682390b66 0x27c018879f00b6 0x32240ab88aa8063) (w 0x2334560837f0406 0x135c439899b0fa2 0x141c312863d0b8a 0x1f3c0cb863d1302)) (q (w 0x11ec18287d50f96 0x187c19f8a9480b7 0x16c3d488631272 0x1f2c0bb86250a0e) (w 0x14018847b060a 0x314a02dc7a30986 0xa0c170809f8576 0x2e63b589a6814f))) (q (q (w 0x201465689950fc9 0x1e3426188a10172 0x218c30881f08173 0x41e26187bf0bee) (w 0x41c04f82e10171 0xc403581771052 0x2df205cc05b0606 0x230405c41078466)) (q (w 0x148c340405b80b6 0x198c4ae80eb1532 0x2f9424f84eb062a 0x1f543c681351212) (w 0x11ec0fe84c3072e 0x4762c483528173 0x24ec16d894d16b1 0x16ec26188670d5e))))) (q (q (q (q (w 0xf9447f4177989e 0x35c06e8019129a 0x1abc0bb893b05b6 0x16ec2dc84c310ce) (w 0x4cc0794177989e 0x1fc20ccc08102fb 0x1d64096c23d025a 0x2e418181770332)) (q (w 0x1b7205cc03100b6 0x2df205cc0b909ae 0x1b7c11986f10b62 0x14f4027817f1912) (w 0x18f41bb8323042a 0xba417285c50fa2 0x5fe11286f4809f 0x7f41cb85f70441))) (q (q (w 0x4143e2419980d6 0x1a2c05587af0ede 0x130c4d080b90332 0x11ec018805b023a) (w 0x29140b486368157 0x5fa082c5f70f7e 0x18dc431417f8b8a 0x6663d7827502d2)) (q (w 0x171437a8599009d 0x5dc082819902fe 0x1ac08e80ab0606 0x268405c8005032e) (w 0xc402d84c308f6 0xae40168b7c809f 0x4744f0402d8466 0x11ec3e683050d6a)))) (q (q (q (w 0x9ca02dc04f0062 0x13c41880ab8d5e 0x16a05cc05b0606 0xf52082c0b914c2) (w 0x184430f836316ca 0xdac0078b59023b 0x4143db80df10c6 0x130c3bf80310742)) (q (w 0x49c4b9417f809e 0x37c43188790c3e 0x5fc3fe81050f6e 0x13c26180310172) (w 0x298441840b980b6 0x2e402d830302ee 0x187c625405b809e 0x16c3db816910c6))) (q (q (w 0x13c26180310172 0xc1405580368063 0x2c0a027c03108f6 0x16e30d86110b0e) (w 0x472055c8ad009d 0xdac0078b5906ca 0x13c26180df10c6 0xd943f2400f8156)) (q (w 0x3c06f8a4500b6 0x3e018804f0156 0x186430f8bbd0d0d 0x13e16a88410502) (w 0x16e343852304fd 0xc401b86af072d 0x148c34340ab801e 0x2ae40c882d10146)))))))) (q (q (q (q (q (q (w 0x1d941b083670e5e 0x185c30f845308a2 0x218c0278b590c22 0x130c285866d01be) (w 0xc400780ab04ce 0x28e1b3852a809f 0x3c0188177006d 0xcdc0c882d0806f)) (q (w 0xd9c4a6805b06ca 0x185c30f845308a2 0x37c4318b590c22 0x28a02dc4c30a16) (w 0x16c01b40a382e2 0x3c018804f0606 0xc6271848a801f 0x15bc3ff875f1045))) (q (q (w 0x318a01bc2970af6 0x185c018404f882a 0x1d4a018c64f131e 0x13c3d0823b18de) (w 0x2b0c2148aa7071a 0x13e40c8837006e 0x79419382ab1595 0x1d4c27186b3026e)) (q (w 0x1ee202dc2f90862 0x208c28c81530dee 0x13c2c385830f42 0x2b0c10e805b0ffe) (w 0xbe42cc8595154e 0x206441b882b006e 0x14602881b4809f 0x1abc13b82fd1559)))) (q (q (q (w 0x1443dc88711066 0x1e0c2ca850b0b0a 0x1460c584e30b36 0x8643e781c30f41) (w 0x16e41b882b1472 0x2ae02781c30f9d 0x2e61c685870aa5 0x142082c3451149)) (q (w 0x13c3e78aa7043a 0x1ee431480ab0f42 0x20ac411803700b6 0x2a01bc819106e) (w 0x20341a287ff071a 0x2b0c419842916ea 0x20ac2cd859510e2 0x13a005cb1b067e))) (q (q (w 0x2a027c0370c4a 0x1e8402787cf0c4a 0xdc31288190156 0xde2b780368017) (w 0xdc005805b0f71 0x5e431d853e8017 0xdc42cc859710c2 0x122a01bc4e31402)) (q (w 0xdc005404f889e 0x251a005c819106e 0x260c32782870c3e 0x166c49286390d16) (w 0x1a5201bc6390b2e 0xa0c43082e10996 0x16e22b8b6280a3 0x2e40c80370015))))) (q (q (q (q (w 0x1c3a01bc8e708c9 0x2ae00286bf0962 0x47623c85c708e1 0x5de2d385730bd1) (w 0x11020bfc6af110d 0x20920c8c3d707ba 0x12f43318191171a 0x2a34342419188a2)) (q (w 0xa7c05d80f08333 0x231424683b90d0a 0x2ee25e84f90cc6 0x49c331823d0331) (w 0x22da0ccc4bd09fa 0x66425e84fd0176 0x2ec3a6419980d6 0x12f427c843f0332))) (q (q (w 0xaec52f40bb80d6 0x4cc220419981a2 0x13f427c83d707ba 0x2ee05d819b897a) (w 0x7963e3800f0f91 0x1d2c09388e30f8d 0x10fc0c884fd17ca 0xaac27c819b0176)) (q (w 0x2ee33184bd0d0a 0x6461eb83dd12b1 0x66e48e89010f69 0x1d1a0f3c05d0519) (w 0x137405d41f3868a 0x1eca0fec6b503eb 0x82a10cc7b100d6 0x1ac395420b89be)))) (q (q (q (w 0x160c3884221801e 0x17141268817102a 0x17b42f785cd0b96 0x132c21481911582) (w 0x12f424b84fd0a06 0x198c105881f0fbe 0x1ad4115879b0476 0x7f43bb82430e9a)) (q (w 0x82c40f86390afa 0x1ad4115879b0cc6 0x64609a81fd0eee 0x204c04486dd1015) (w 0x1e642be806b001e 0x2ec3b984cb0456 0x4d40c8806b001e 0x198c10584bd1136))) (q (q (w 0xac19240898d6a 0x64657d82d502da 0x1a420fec3870915 0x13840fe42258136) (w 0x9ce177818483fb 0xbca14bc4e11699 0xab609a86b50246 0xab416dc8d90eed)) (q (w 0x160c18f42ad80d6 0xc5412c836f1016 0x201c52082d70cfe 0x1ec414b824305e6) (w 0xedc3b9880d0f32 0x6fc044866d1026 0x4d435a89bb000a 0x6fe156850d0986)))))) (q (q (q (q (q (w 0x19b40df81e30321 0x3d20dfc1350d6a 0x78e28084231566 0x1d3421a8c830476) (w 0x9663cd8b270f66 0x3bc4e2801d01c5 0x962156c135052e 0x78a12cc9bb00d6)) (q (w 0x2024520843502a6 0x90c12c83b70f32 0x2244dd82ad0432 0x1ad40df81250986) (w 0x1ac3b941e3826a 0xab40f182598eee 0x26ec04481bf024a 0x6fe26181350d6a))) (q (q (w 0x78e3cd85771029 0xab40f1806b14f9 0x1ad44dd8089024a 0x4960df84c3026a) (w 0x1e6a0f1c57d0f31 0x64415642e58afa 0x78c03582e511b2 0x26ec04481bf024a)) (q (w 0x2fac26181350d6a 0x193c2484125826a 0xedc0358b27037f 0xcdc19c833b187a) (w 0x31741f2801d0026 0x1ad461f89bb024a 0x1d8a044c1350112 0x317428184410246)))) (q (q (q (w 0x90c04481350d6a 0x2c9c03583b68247 0x78e46c8258824b 0x3c16d42598246) (w 0x183a091c2590246 0x130c0f1822b0322 0x64609a86b50246 0x64407789c516b5)) (q (w 0x130c0f1822b0486 0x1ad409a80890246 0x48e3238b6c8113 0x64620e80190739) (w 0x1ec20f1c4e1178d 0x2a82115c6270c52 0x17c433d42438c1a 0x15945b842598cee))) (q (q (w 0x21dc2a8847e855b 0x2184271830085b7 0x9842ce8283041e 0xb9646c864f0512) (w 0x83c130859d0601 0x168a179c2830512 0x30a2180c64709c6 0x2d5c2474305929a)) (q (w 0xc5630686170ca2 0x96218ec61f179d 0xa7c16e43338b4a 0x115c13180c285bb) (w 0xce419d848a8187 0xdae00387c886a7 0x10c44c641e583ca 0x1bb439485b686df))))) (q (q (q (w 0xb1410d826486ff 0xc62132c1c7031e 0x1202162c6570caa 0x22521cbc2151546) (w 0x1f41f943b78686 0x2440c581b70f0a 0xeee3118c1a8773 0x31430d89b104d9)) (q (w 0x12ac2d28bed171a 0xfbe1ad86750ce6 0xe340a281490aa5 0x8621f9c7770c96) (w 0x27e210cc7b3001e 0xc2a205c149028a 0x73c457440d857a 0x1cd4325854f0aa6))) (w 0x6c00887890442 0x10560a28149002e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,6980034645),(4,609136625549358436973267959942),(5,876630),(7,16980287575),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,802216581217963559589350285382),(20,3837341644433029382212),(21,106115691282594),(22,38387674881296076217139245),(23,3136216737647807332357),(24,140202162569409),(27,4280059002999605207060),(28,71335072983970160288530573),(29,4990044759106894469259077324824638),(35,76775866388575340004229286),(38,981897982156013608),(39,1108007568553976006),(40,118208641097838),(44,13825794191),(45,9076834030390317572233),(47,262470492295739760873408970758),(52,77077544427631691666178181),(53,16979255381),(54,59848063728020279710761032),(56,8560226109437932347527),(59,1040442026183917703),(61,923348437818286213),(65,139653480521897),(68,2072769),(71,981897982156111924),(72,15503532179),(73,8523358249),(75,77380661420849020725223623),(76,1035945575865442438),(77,4538430527368699109414),(78,1135026966690889852),(79,4362584117),(81,8707894651364685815941),(82,127006345150633),(83,11140603957),(84,743157714217508914),(85,309517049787010576661472133124),(90,4686022498752313917487),(92,74357461319993474833260710),(93,140754468716763),(95,572014334193680422),(96,633901772789241148365995319316),(97,118207835963539),(100,88519209394236),(103,923348437818212485),(117,139102919499972),(122,68916926115773679280586888),(123,531472590289051655),(124,13490266133),(128,68726725189692),(130,3837377684775725768740),(131,572016533216698413),(132,572016533283668015),(133,17114341539),(136,727944410248868925175312482327),(137,4501275802401721557015),(140,427877702889340951),(142,70126147137343280272277672),(145,1148557009174118615),(146,9335034403677772824780),(150,4362510353),(156,1040457421158785193),(157,1071984270167023791),(158,33551491928950896100589612),(159,1044954973807886471),(160,52231164887063),(173,5922750837791199965689772211765252),(174,10773348923201055662084),(175,10773348927599370608644),(181,1040457421494231173),(185,810742502202318980),(186,1026915284316102788),(187,563010433339228201),(190,1187976),(191,9408979014756333183182),(192,531488534885449778),(194,572024230804701231),(195,1040433780048076967),(200,8486484173537817460935),(202,1035923583082487942),(204,46733808115765),(205,4624884620054237022499286485991444),(207,1134988478414553140),(210,572025879938302012),(212,68723839320096),(213,17114521813),(214,1328598175166021636),(215,10738606215),(216,4353900032388126728239),(223,14430126278),(225,7181180969),(226,1769972931565568044),(230,11342610565),(232,105565801316527),(233,14295302277),(235,3726625148993387438100),(236,102266259734690),(241,1153039715999678609),(242,1139528366354661440),(243,1107994922492248199),(248,139654486990996),(249,454910296507883537),(250,140754468692183),(254,1108003719927685321),(256,29140078370836),(258,1144040764491153513),(261,1153061709118398657),(262,1144019871287615632),(264,1044962122512343215),(266,4058752127208035762198),(268,139102583685172),(271,3837314620635906121735),(272,1139490979067232343),(274,38387748699819012279222310),(277,14228553845),(278,563013729055580196),(288,837766848812695697),(289,16846086342),(293,4501428942933745901594),(294,32946955232168386186657838),(296,76473782525632612777050160),(300,68726725247036),(302,127006546428066),(306,15571148975),(308,810727106287247412),(309,4612208486565724725284),(310,32988905898004),(313,69827176611887),(314,900801844728102964),(315,9335097462319832473769),(321,1556646),(325,16510337205),(328,990909029164556421),(329,486445939729899561),(330,1148524020670759074),(331,1153039716000014496),(332,76170886956420413016080517),(336,75867068865325044331724948),(338,1108009767241474203),(339,68727664451629),(340,1071983720276877513),(342,463918595744276548),(354,4612240021110173220910),(358,2576121063724932449364843182899244),(359,6912925781),(360,1139514621721690274),(361,9408708777335999340706),(365,4706091006520444934059429586460754),(366,1135012671898615963),(367,35062686146501874832449572),(370,118209379639462),(371,140199276650658),(376,9298203974172413624516),(377,9372053972270907179170),(378,869298644079460514),(381,4686027002354558885958),(382,140200551743650),(384,140204712845502),(386,8449590687589824315597),(387,626473225859164144200652922913),(388,105015844151461),(394,138003138732094),(395,8523358256),(396,37782953658532082238308398),(397,262474119626695511910847709250),(398,117111747141780),(399,71335183677961894102401192),(400,1148524019664027709),(401,69824827482185),(405,77380587498735597725696160),(406,80273342496835),(408,64877494984771),(409,130300517253180),(410,1044949476249731207),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,4612154448320548937801),(421,9408708771837098868896),(423,311994441502579288907440308268),(424,9445881522745175875746),(425,74357129229031411410845828),(428,1135000024628928636),(434,12148039828),(436,954878033323925636),(437,963875880353570880),(438,32040297616812779986280454),(439,8449365447675876810769),(442,531481387455864905),(444,140199880655010),(447,307042076882518952194490089516),(448,12027664488512367419431),(449,12027736546106405347334),(450,12027736550504854511622),(452,8560329696078257004680),(458,125906229469332),(459,5192928283521803164900275335512086),(461,963883583378350214),(462,1035941177416278150),(463,131407076245678),(466,77378373754332164943773841),(471,74354435558486954620657696),(473,69826371108929),(475,1393940871913751135491817438233121715793543212),(476,1044962118485704866),(477,562985691106394148),(478,1035953270701236276),(482,1044949476249747591),(484,140199679328418),(485,14905446628856040955950),(486,77380661164111952100982929),(488,15053020595190753755202),(490,923326993851793540),(492,76775866208406612676559014),(493,932334193106534532),(495,1071984270166999206),(496,986377388634980484),(497,17614319690372888063741565640026431525),(498,119860593524899),(501,98966851452944),(503,567040920708752779570007474229),(505,1044962120633180246),(506,860289795288826018),(511,9445872513899808006341),(513,15369412741),(517,1071983719337214115),(518,562985691710398512),(522,1144041864204411004),(524,69827176489054),(525,68726255534148),(541,1040453574143000708),(557,69827377872990),(564,50583239688212),(566,99515802632276),(567,9408911461862038323398),(574,117107921231941),(576,51682885550102),(577,1139516820744904864),(579,1148536116574019782),(582,14899929286),(585,14430101705),(589,140202699489415),(590,77076142303932107277467796),(592,4612109407376003186714),(595,69827377856604),(596,1148538865957093530),(598,2535563671855448907461402672087084),(607,9224480039474923405475),(631,4686022498755199959087),(644,98967321649204),(647,125906699329705),(648,65894390187793823386845316),(649,140199880630407),(654,35737684934673),(655,122060556337297),(656,14429716615),(664,8560320698775479427205),(665,77380587633858430155210914),(673,1076488417469587590),(682,125906229469331),(687,495452590638293065),(688,77380661434359820144066734),(691,117110941483141),(718,869296994543542434),(720,563013732344012859),(729,4362510384),(730,4612235521360380043309),(735,66498778860209895488528425),(736,138554371571884),(743,140204712976591),(745,15436677225),(749,139654017433774),(750,119860794826887),(761,65894131933376791251583111),(762,68725651431484),(763,1143996227424780340),(777,119860794368133),(795,116010624778388),(814,140202162405548),(815,1139532215585505332),(820,1148555905367113890),(821,1108009767845683387),(823,309522188570411273565680205885),(828,633902378470293669816945049762),(836,130857387729065),(842,69826371108926),(843,1040453574143418569),(844,9408965508355497230498),(849,572016533283807279),(851,70126184003803232857030790),(852,1153061708313116862),(853,127554288156712),(860,77077839584549018143350918),(861,9076694398458353827972),(862,2576140874392338474293128824471596),(863,1787965337157812228),(864,4686036009552672604239),(865,139653480751273),(866,1823994134176776196),(867,1842008532686258180),(868,945855437886095507),(869,2656412220204165152772),(870,77077581330118790190776482),(871,139654017433777),(873,69825901346881),(874,3219749),(875,572013783833829449),(877,65799361919847723191458143597205340201),(878,572014334193680471),(880,3252519),(882,9445881522749001294014),(884,1783483730447679532),(885,1819512527466643500),(886,1842030525603495980),(887,14352044320389790793794),(888,14499618272979467206722),(889,1153061709319733421),(890,4058752127208774099017),(893,140200484683942),(894,3252549),(896,9076843046387410583687),(898,3252551),(901,14942340130748496445506),(902,137997233078366),(903,14610298737421724516418),(905,15302197353),(906,13423149161),(910,633901768398830479986183807017),(911,135252883685548),(912,756685010740740136),(913,1026900988382969956),(914,900800198816596040),(915,307042076661112988414421516332),(917,954843394345042004),(918,950323299224297492),(919,864771401797632064),(920,1134987379439861884),(921,1143994578694602878),(922,963850593599782998),(923,1035908187637710950),(924,810728206269186100),(925,563007134804705316),(930,126459139350633),(938,727940178934488086356751859717),(947,126455112343654),(950,139102651064468),(952,572016533216993321),(954,122060556279953),(956,981897982156275784),(958,4021858626415561875526),(962,127554691563655),(963,14430150854),(965,139101174407344),(970,486444288650321940),(977,15436906601),(982,1031448572636463213),(989,11275624553),(992,127554691555400),(993,9408884439710558396578),(1000,69826371084375),(1004,567040920708928434249730523196),(1006,3984965149812410720297),(1008,3837377668281373466665),(1012,19275956037725488262696618095085256710),(1013,307042076661112990063823175724),(1014,127006345150630),(1018,563005483121025065),(1024,626468994619173821209320996958),(1031,563013732343971899),(1037,9335097462319832735945),(1046,9445602264933595349041),(1050,864796144500637868),(1052,15302156393),(1054,4685941421315644186672),(1055,572025880072405054),(1056,117110606307506),(1057,4612208495363965493316),(1058,69825297276990),(1059,1148538865218756768),(1060,463922444504735766),(1061,32039670540121858879045636),(1062,69827176489022),(1063,454892702778163205),(1064,1153061708313116883),(1065,51682885394454),(1066,1153060608130326676),(1068,8389304373),(1069,17114521810),(1070,572025879938170940),(1071,4353927054535982620742),(1072,14899929254),(1073,120960574963893),(1074,15053034108739421585474),(1076,1148539965535690912),(1078,60480052396080),(1079,140199880654950),(1080,563017030878896181),(1081,69825901404230),(1082,127008023134409),(1083,572025880072536158),(1085,7933005284632488460420),(1086,117112082899145),(1087,1153061709319864508),(1088,122060220735623),(1089,140202162593927),(1090,69827377872958),(1092,454910297112125460),(1093,1126026915603955899),(1094,990909029768831124),(1095,1148515765876817952),(1096,69827176415294),(1097,68727664771132),(1098,262470492037476332793191841836),(1099,117110606307475),(1100,16510238783),(1102,120960709206164),(1103,17114316978),(1104,12752068743),(1105,2015395),(1107,486445939729899537),(1108,4280113054992099090437),(1111,139654017376430),(1112,140752253083681),(1113,98966851551284),(1114,116559037759552),(1115,117658549403712),(1116,4280113056093489889316),(1117,1139548159645024417),(1119,17614096554155175573891340048665821190),(1121,1728678),(1124,522464290582978580),(1125,140204712829116),(1126,69825901346878),(1127,138005219623078),(1128,4686004476659773489222),(1129,563005483657994257),(1131,14429864102),(1132,1761443),(1133,563017031415988277),(1134,16845881510),(1136,140202498195649),(1137,35738154696721),(1138,8560320698775009566884),(1140,743151116342337574),(1141,69823350833184),(1142,9445881522749001547998),(1143,119860794826885),(1144,1783520567308533806),(1145,1842030526073356337),(1146,139651399532649),(1148,37783211994028203464687652),(1149,126455917649972),(1150,9335160511064610136211),(1153,3984965149814021595204),(1157,1139532215988371540),(1158,1040457422299799716),(1159,522468140014780469),(1160,97867675975782),(1162,35738288988192),(1163,563017031415767085),(1164,97311141625888),(1165,454914145604223049),(1166,8412616116498780954676),(1167,70126220951341722898866310),(1168,68727664844860),(1169,12617949348),(1171,477901681171653233395591200878),(1172,125906699329709),(1173,554006529867948052),(1174,4538421519069932724292),(1176,563000536661000252),(1177,454910296977907782),(1178,454899300049428518),(1179,99517749108884),(1182,69825297104947),(1183,887272904441110610),(1184,9445881522749001547966),(1185,74357461319990176701268134),(1186,68727664844892),(1188,563013731270230067),(1189,3837251565841264443409),(1190,1031444175731146949),(1191,1031445275242299525),(1192,454899300049428500),(1193,1126035161941188755),(1194,119990241451739539671891972),(1197,14899929301),(1199,292768064666337297),(1200,65894242622850078675615876),(1201,9298023809293577765012),(1202,68726255484988),(1203,1044961022799618212),(1205,4362510377),(1206,69827377684545),(1208,1044962122311188646),(1210,92368640942129),(1212,1153060604975915181),(1213,120960574963781),(1214,68725181661237),(1215,32039412254173030471008283),(1216,4353900032388328251471),(1217,139645896450142),(1218,77380070868302693309612176),(1219,69823350702097),(1220,127008291610825),(1221,14430027923),(1223,140204511518913),(1225,69825901322327),(1226,9371905338087692075134),(1227,1031441426616492201),(1228,68916151280401209981665300),(1230,69827377668156),(1231,1035953271506542656),(1233,1035937878343753792),(1234,65894242622850079749456006),(1235,463926292795432998),(1236,1031430430090764457),(1237,1144040762612105321),(1238,105007723020336),(1239,11208491143),(1240,1062975421309026341),(1241,14430027942),(1242,9445732885816805957777),(1243,126456722956352),(1244,1153042464644866208),(1246,125357211328576),(1248,860257356205703262),(1250,1310853),(1251,117111142907997),(1252,468414497984487432),(1254,3800421132488285847600),(1257,463922444504809545),(1258,8818075149170713051206),(1259,69827377725500),(1261,69827377741886),(1262,69827377684542),(1263,140200686010534),(1265,68725315903508),(1266,16913170549),(1267,463918595878494230),(1268,9076843046387410083975),(1270,68725181661204),(1271,117112082825397),(1272,69827377815646),(1278,118211795779765),(1279,4362461201),(1280,17114521798),(1281,8449626707038779580580),(1283,59378527240209),(1284,105011884302423),(1285,15503605895),(1287,1144019871287713966),(1288,1135012671898640556),(1290,135255970693295),(1291,1153061709319389359),(1292,16510263471),(1293,15503704245),(1294,127555161366663),(1295,1071983720075411622),(1296,8560329696077853819015),(1297,105011884302430),(1299,1359935),(1300,516135),(1302,68723839320112),(1306,1148557008502956242),(1307,1144049558168707220),(1308,17114341557),(1310,633902378211985178799935684770),(1311,1134986279256465449),(1312,954842291477291049),(1313,4686004476659773259838),(1314,139102516822164),(1317,138551150149807),(1323,117112082432069),(1324,69823350931488),(1326,959359089606967336),(1328,8523358261),(1329,8486403092793753395252),(1331,14942340133497879494722),(1332,1035926878865449012),(1334,35738288914449),(1336,99517144924293),(1337,125356406022196),(1338,139653278580841),(1339,1144039663100477545),(1340,15302459497),(1341,138553766936681),(1343,950352440980553860),(1344,8117526758669507674244),(1345,15302295669),(1348,454896551270432809),(1351,103366241173637),(1352,14315051745353585434628),(1353,4612172464368527310884),(1355,56826191711672146827321417),(1357,2150190453584585897409895756611588),(1358,9445881522749001416894),(1362,35738154770464),(1365,17114243238),(1367,563007134804615245),(1368,130307430523052),(1372,981897982156210240),(1373,1144034165945630846),(1375,995359295028215828),(1376,69826907979835),(1377,7181500496),(1379,1031445275377049801),(1380,117110136324243),(1381,138546250604604),(1382,69827377799228),(1383,120960574963733),(1386,563013731270271035),(1387,68727262117947),(1388,4353900032388126597161),(1389,572024230804594735),(1392,67103315620048850452799526),(1394,25390246441303524251942918),(1395,12617949332),(1398,563007134804353069),(1400,4353900032388126400519),(1403,4280131071041889673284),(1407,69825297129531),(1412,463926291520200745),(1413,4612172464368527114300),(1414,108312969494662),(1415,68723839295520),(1416,1026940575633997924),(1417,32988906012692),(1420,14429184071),(1422,572022031244574779),(1425,563013731270484028),(1426,14905446628855839596585),(1427,981902380337037398),(1428,118211594494087),(1429,522468140417458244),(1430,8412674679794329354372),(1432,1108012516356276359),(1433,1044949476249747589),(1434,70126110207823587592184006),(1435,1035946125956546694),(1436,131407076245695),(1438,35667149065325183559393312),(1442,140202431144134),(1444,7859218307238809895077),(1448,110513066606725),(1455,4612154448318535573557),(1456,3837377677628094857224),(1458,135251876806791),(1461,99516540919941),(1462,1148557009711120606),(1463,7785431311700773118084),(1466,139102651064516),(1467,8412530547011919970436),(1469,9335178527112722612397),(1470,69826236964912),(1472,103912372674652),(1473,572025878461734974),(1474,135254360367302),(1475,69825297277007),(1477,103912372183072),(1478,1031445275242807497),(1482,522476937315917860),(1485,8449631216137508806790),(1486,887312492832915590),(1487,87970863521927),(1488,43985364631620),(1490,15503605929),(1492,139102651064453),(1493,69823350833169),(1494,69823350775825),(1495,1153061708312993982),(1496,12148048020),(1497,46733606690866),(1500,70126147096801536703266948),(1501,13490266260),(1503,1031441426750709908),(1504,792726454291046533),(1505,116560313360519),(1506,572008835158884401),(1508,135254360342735),(1509,1581204),(1510,92919471177873),(1512,292768063391268881),(1514,117111747281044),(1515,122060220784775),(1517,77380661420849021262217422),(1519,671100120179580978),(1524,69827377815614),(1525,13490266272),(1526,1031445275242733716),(1528,118209647952019),(1529,1044949476249731241),(1530,12148015251),(1531,35738154827793),(1532,14430101639),(1533,125908377215123),(1535,51682885648454),(1538,120960239009887),(1540,8449626711987856973988),(1541,1153061706366836926),(1543,936859236700815493),(1544,495453138514878481),(1545,135254830178519),(1546,9445863504498644082848),(1548,495453138984640553),(1550,127008023060627),(1551,35738289086496),(1552,110511657222279),(1555,120960709206197),(1556,117112082899140),(1557,135251876954175),(1558,118210990243987),(1560,69825297104943),(1561,4362567728),(1562,117111478820997),(1564,16510140563),(1565,69824827367446),(1566,139102516822212),(1567,13490192519),(1568,563013732008763428),(1569,35738289086505),(1570,140204713017564),(1571,17114341542),(1573,117110136520868),(1574,16510509246),(1575,140204713017557),(1580,11342610567),(1581,1153027620231053457),(1582,140752254001312),(1584,57179973738535),(1588,69825901084731),(1592,2576128491667288936085707345477676),(1597,35667149065323534828748807),(1598,531476438915366919),(1602,1319590975911280644),(1603,19275834343267866352692088810019897350),(1604,32038674249289998237229062),(1605,17114341554),(1607,262470492037476332790507159556),(1608,14899929298),(1609,14899929235),(1614,999917325514866823),(1615,1728702),(1616,67103316016415099577221252),(1618,4686022498755199959119),(1620,8560329705974398263431),(1622,120960574890117),(1623,8707903660214080676041),(1624,3394583752918373408805),(1626,968391026396864574),(1628,3837377660034230853640),(1629,963883583378350217),(1630,14295670944),(1631,9076870068535266394247),(1635,563013732344225877),(1638,572022031244599355),(1641,35738289143849),(1642,563013732344258651),(1643,563013732343963701),(1646,2150158270771006118243477641109550),(1647,35738289143853),(1649,2150158270771006118245676664365100),(1650,4612235521360984342605),(1651,468426593351049284),(1654,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5140a18081036d 0x6c2bd8c11003e 0x1402217c0170022 0x10a409384e30d5e) (w 0x1c8411c8c190622 0x441108735085e 0x30ac2bd80170036 0x192c2a785c3082a)) (q (w 0x51c3c482210e6a 0x443928149028a 0x30aa20ac01b002e 0x10be0a2864b028e) (w 0xcfc3ae81390ef5 0x24c43b082391236 0xb0c42c830b0bea 0x14b43bd44598956))) (q (q (w 0x10f41b489330b82 0x4cc22c84fb0852 0x19b40a181c909c6 0x73c457842f06e2) (w 0x1dcc608801f0aa6 0x524325854f0b86 0x5c008801b028a 0x6ac39943698af6)) (q (w 0x170c2178369110a 0x5240a2864b0a9e 0x6c00b80110e4a 0x221b4c77f082a) (w 0x19340a48145002e 0x443bf872f06d2 0x462004c01b002e 0x121432886ad05c2)))) (q (q (q (w 0x18f42fa889317fe 0x155c1b882210f12 0x5c00d87330c8a 0x5140a4877f0022) (w 0x112c24c8bfe8233 0xa61f8802886d3 0x16143918aed19c5 0x4400d8b250eba)) (q (w 0x1da43858559002e 0x179401244158f06 0xc2c20a880f0b4e 0x1c3c37e80070586) (w 0xdc41b487690052 0x1dfc39986450aae 0x156431181450292 0x6c00b82210f12))) (q (q (w 0x1202217c7830022 0x1054189811b022e 0xda4014842f05c6 0x155c1b884230232) (w 0x5240a287330c8a 0x8843c482c30efe 0x1564008801b002e 0x24392896d0812)) (q (w 0x6c39782210f12 0x287a08bc0170022 0x5143bb81170736 0x45e00b877f0292) (w 0x5140a3868b07b1 0x1dfc32581d5039e 0x138c0914119822e 0x51c0e4865c8237))))) (q (q (q (q (w 0x4408b81190e66 0x13ea08bc01b002e 0x30ac4424119887a 0x1dea0eac145028e) (w 0x179c3ae85a70b0a 0x280439943699832 0x5c008801b03aa 0xeca0eac5410b86)) (q (w 0x150c3c6848d0996 0x1cbc08b85c30012 0xf6600b80110036 0x140427e83fb07c9) (w 0x138c357813303ea 0xf642ea8c11003e 0x1c9439781d50f12 0x170c2ac801b0022))) (q (q (w 0x2408b80170a86 0x15641b4401f8efe 0x7d633384be83ab 0x1694295894d06c2) (w 0x161439082390bd2 0x50c00b80110036 0x10521b4c5590292 0x24842f4880f0caa)) (q (w 0x10ac1b487230b4e 0x6c2ea81d5085a 0x170c2ac80170022 0x25b43c641d58a82) (w 0x1cac161862303aa 0x1ddc11080070f12 0x242ac8117003e 0x4400d872f0e4a)))) (q (q (q (w 0x5da004c77f002e 0x161c39187210472 0x5c008801b0b06 0x10a45f9875c803f) (w 0x17a42f3833f0472 0x243439185a71616 0xfcc003872b0586 0x5c008801b003e)) (q (w 0x1f043dd401f8286 0x7c2ac83a1022f 0x4400d872f0efe 0x123200fc009002e) (w 0x5140a3828d0d42 0x4400d82210e6a 0x109c24641d5802e 0x192c1c681d50bb6))) (q (q (w 0x7c3c482210e6a 0x4400d81cf0b86 0x7e004877f002e 0x1c8a0e7c38d0815) (w 0xb0c48681d59242 0x1dfc0a180070e56 0x5c11087890ca6 0xf7c2ac80110036)) (q (w 0x73c3bb8149028a 0x12ac12c43698efe 0x1d8423683d988f2 0x1cac16187f50b4e) (w 0xed400387230e42 0x155c2ac85830b0e 0xda439986450a9e 0x73c3bb82210f12)))))) (q (q (q (q (q (w 0x5143bf8009003e 0x4400d872f0292 0xfbc0ea4009802e 0x37c39c82710c06) (w 0x5c008801b018a 0x50c0a38c4a803f 0x2d7c23e8258839f 0x1ce43ec87230b4e)) (q (w 0x1cac161801f039e 0x188c0a18559000e 0x6c39782210f12 0x1ce200fc0170022) (w 0x19d430181cf1512 0x11e404284ab0e42 0x1c8c161847b0d4e 0x14bc0a4814311ca))) (q (q (w 0x1e2431180090e5e 0x4400d80170442 0x7560a986aa839f 0x73c19f85a715ed) (w 0x50c47287230e8a 0x188c004852f0292 0x4400d82210f12 0x1dca0e7c01f002e)) (q (w 0x73e00481cf059e 0xe84003856b0d55 0x1c8c0ea826c86d3 0xb0c23688e50e72) (w 0x73c06283690e56 0x240a48143003e 0x6c39782210f12 0x7e1d080170022)))) (q (q (q (w 0x73e0a481430a4d 0x5c11085a70f11 0x4420eac0110036 0x1c2c44a86e3029e) (w 0x19544f38bff082e 0x19cc40785190c02 0x269c1a1820703aa 0x1e0c3b485070abe)) (q (w 0x15a431182c306ee 0x5c11087890c76 0x17020a7c0110036 0x1dec0e7852906c2) (w 0x5240a181c9029e 0x8842b480070e56 0x53e008801b002e 0x1be401285e31399))) (q (q (w 0x1bd45ff84170dde 0x17fc30086550052 0x1e0c3b4867304b2 0x15a4311800706ee) (w 0x6c00b82210f12 0x4840d440258022 0x12ac26584fb024e 0x17fc302889317fe)) (q (w 0xeac2148537042a 0x942d2852b067e 0x1dec0a481430586 0x5c11087890ad2) (w 0xddc31d80110036 0x14ac19f83ab0bbe 0x50c3bd80250b4a 0x15a416183770292))))) (q (q (q (q (w 0x7c39282210f12 0x4400d872f0012 0x14342c54025802e 0x7c392814f004a) (w 0x5c008801b0e5e 0xf62004c0090a5e 0x1cd200fc33f0a2a 0x44004802591b2)) (q (w 0x5fa004c0170036 0xdec35f412189c6 0x5fe20e839c829f 0x12ec260843507c9) (w 0x26e20e7c4fd0a02 0x139426f83e50982 0x27c20e7c6b3039e 0x8843c481d589ae))) (q (q (w 0x6c00888d90eee 0x24085878d002e 0x81e5138be88217 0x85635984e30a01) (w 0x17040a4814312cd 0x193c14643438a4e 0x50c0e4834286d3 0x253429541c98292)) (q (w 0xd0e2f385d50b4a 0x7d61ee83d703e9 0x5240a185c30685 0xd042d688428687) (w 0x14e41c0853686f7 0xe763d686708703 0x7262ac81c91071 0x1fb21dac5f513d9)))) (q (q (q (w 0x1e345048145028e 0x6c00882210f12 0x81c39b4147802e 0x1e243c68145028e) (w 0x5c00d80110442 0x1dec0fa8342828f 0xf920fac5e70b4e 0x14021a1c4c10976)) (q (w 0x1acc470834309ca 0x10744a14343826a 0x7d21ecc149028a 0xf641cd85570b86) (w 0x1dfc32283430852 0x72409a81cf0216 0x1e2423d8149028a 0x5c00d80110442))) (q (q (w 0x45a085c1470012 0x1dcc00385590af6 0x6c00880250216 0xce42484011802e) (w 0x191c00bc0110676 0x42e259837a804b 0x5c32588cd0e6d 0x5e01287330996)) (q (w 0x4400b864f06a5 0x5e012873305d6 0x6fa012c3751129 0x45e008833b0672) (w 0xe020a2c6531289 0xbc458841478e0a 0xfba0a4c5590ade 0x2efc06282c91256))))))) (q (q (q (q (q (q (w 0x271a0dfc72b0c5e 0x54c3ca8a93018a 0x1cac0df87230b4e 0xcec19b857d000e) (w 0xf541ed8117164e 0x884398801107c2 0xf541ed8117164e 0xf843bc801107c2)) (q (w 0x6fe00883d507b6 0x55c32a84b90279 0x335c49082590bce 0xb242d38633172a) (w 0x10a42ac85890e46 0x1cc404283c10786 0xce419b832d187a 0x6fc39087790676))) (q (q (w 0x441f083d507b6 0x161c04283c282af 0xce419b81570e6e 0xf541ed83e10ef2) (w 0x55e0df87210022 0xce4003856300d9 0x2c9c39581bf0e42 0xf541f0811702ae)) (q (w 0x1caa036c01107b6 0x8840a4800713de 0x2c9c19d8337067a 0xf541ed83e1022e) (w 0x1b603687390022 0x280a0a4c5c10a55 0x180c449415783d6 0x13bc44a41bf9626)))) (q (q (q (w 0x12e425882b70596 0x15340c585908393 0xcec23841cf8aae 0x1b42bd80070e56) (w 0xf541ed8117164e 0x7d6008833707c2 0x7d4196c4ab11b5 0xcec19b89ef0e72)) (q (w 0x15ec003872b0c46 0x45c59382210e62 0x441f083d507b6 0x2a429541f580da) (w 0x9642d285a71622 0x188c19b833d0592 0x45c59382210e62 0x441f083d507b6))) (q (q (w 0x1ce2054c1f50c06 0xcec19b80a913de 0x1b42bd80070e56 0xf541ed8117164e) (w 0x11c2054c01107c2 0x1cac05481f58956 0x2c9c036857b000e 0xf6c1ea833b022e)) (q (w 0x1b600883e1066e 0x1212054c13510d1 0x2ea08bc5f90c02 0xb2c33940bb8d5e) (w 0x11d2110c6ed0632 0x724490433781ba 0x169c32984a7194a 0x1e403787348393))))) (q (q (q (q (w 0x1cc03e87348677 0x2ecc06888c8867b 0xd4e4a48a888687 0x118a1e1c23717ed) (w 0xa4216fc63105be 0x180c49042918082 0x1c7c13081d887ab 0x25346148aba87b3)) (q (w 0x256c22784e109ba 0x12ec00943df9026 0x20c2148c2910982 0x12ec23943e19172) (w 0x81445c43e5889e 0x113c0a588751062 0x2cb419f88290c4a 0xf821f7c041089e))) (q (q (w 0xe644ca43e18c4a 0x104227864b0922 0x8141f0404187de 0xcfc414814b0082) (w 0x20ea020c81307be 0x310441d43e18e76 0x52c4188b750c4a 0x2aec1c9849087df)) (q (w 0x192c22780eb098e 0x52c23884ab07c2 0x29d441483ef089e 0x10640983df0082) (w 0x962075c50b12e1 0x2b221efc2cb0b5e 0xdf423f42dd85ba 0x12c4375889514ce)))) (q (q (q (w 0x224c41881e107ee 0x180c30480a50ce6 0x188c3f9883704a6 0xb7439940a58c7a) (w 0x96c0b081671082 0x2c3c05283bb0f7e 0xb84181814b1142 0xb0c189830d03fe)) (q (w 0x207c409800f1076 0x9b42fb40a58082 0x1e9a16ec14b018a 0x20ec16180a5154a) (w 0x204c020881f001e 0x32f43df40a58256 0x2943ea81351026 0x2f2c16482dc86fb))) (q (q (w 0x20ec05287d506fa 0x204c020881f001e 0x1c3c0558b228083 0x2ae1618bf6814b) (w 0xcda16ec4dd1825 0x17fc337433786ba 0x114c06c847286fb 0xf405e83388777)) (q (w 0x14441c38012817b 0x1ce447e818687c3 0x32a432582770172 0x142447d850b02d6) (w 0x23a05cc55914e6 0x61e251841f07f6 0x23a13bc36117a9 0x1a921f7c43d086e)))))) (q (q (q (q (q (w 0x172c25643f3930a 0x51e0a386e88817 0x81a03dc07b0e81 0x12b2103c53d02f2) (w 0x7745ca441585da 0x77631285ab16fa 0x1eda20fc3990f0d 0x109e1b8838d10e6)) (q (w 0x17ba217cc0b0a01 0x852117c57f045e 0x23a22cc3031166 0x15ec3d74305860a) (w 0xe340c383be88fb 0xd6c56388fb0d2e 0x1206539855908fa 0x123e3258b310e71))) (q (q (w 0x127e3d980070f61 0x10dc3d482690f7d 0x8640c380890246 0x2aa091c65f0842) (w 0x2fac2844269847a 0x23a256c4f508fa 0x23a25fc4351312 0x131e25d83fb086a)) (q (w 0x1ec400384bf0f65 0x12fe25683fb098e 0x1eca263c9d70f7d 0x12943d880071922) (w 0xfec0c3808f0976 0xdbc3da44eb895a 0x68c4e485ef0a2a 0x13be3c7823b00ce)))) (q (q (q (w 0x195c1148235076d 0x25142f785ff0caa 0x1a243da43b78b4e 0x10a43dc87ab076e) (w 0x10dc3a084210812 0x13ac21b874109de 0x1ef425684ab0852 0xede25f87af0246)) (q (w 0x1d841f084a51921 0x61c24683fb030e 0x5fc5e18c9c894b 0xb8419387a882ff) (w 0x275c5f482ab0586 0x8740bf8b450f7e 0x2b5c1ef813d0bda 0x125c25d87b106f6))) (q (q (w 0x61c25584290f56 0x12943d784ad0c46 0x48c3de83b70f6e 0x121a0bfc4f509e6) (w 0x20b43d4432790a2 0xaac60885ed05c2 0x1efc4eb8a6917d2 0x6442108741064e)) (q (w 0x13d40bf808f07de 0x61c255842909e6 0x12943d784ad07f6 0x48c3de83b70f6e) (w 0x12ec605808e82ff 0x1ec41fd82f909e6 0x12b40bf87b3000e 0x9a43a041878f52))))) (q (q (q (q (w 0x48c3de84bb07de 0x5fc3d980070f62 0x31c20c3c187095a 0x10642d685ed0452) (w 0xfbc5348ad70e82 0x275c25381e90976 0x1ec40c387bf0ca6 0x1edc0bf87b3000e)) (q (w 0x1ef431184ad076e 0x10a43dc87ab0246 0x257c3a041238956 0x108420e832682ff) (w 0x6462d0813c830f 0x1ed43a085a7114d 0x48c2148b8d087e 0x28043d943278ac6))) (q (q (w 0xb840bf437b800e 0x1fc07982870266 0x324c648806d0c3e 0x191c1c782c30256) (w 0x5fe00387b309c6 0x188c0bf885d0f7d 0x1efa0bfc4b70586 0x123450084cb13e2)) (q (w 0x1edc00387b302fe 0xe3450084c682ff 0x12dc00387b302fe 0x1a4047417f8586) (w 0x324416e8ca10c3e 0xe4c27186470ec2 0x188c231891d0732 0x275c3df837b0bea)))) (q (q (q (w 0x1ecc16184b702fe 0x4f429b4069800e 0x2b5433a85ff0caa 0x1a43db863b07be) (w 0x1efc3d5837b06e2 0x17d4231834113ae 0x1ebc25b86230586 0x2e410c406982fe)) (q (w 0x170c1548a688173 0xdee04487a882ff 0x23a0b5c16b00d9 0x160c2ea881b168a) (w 0x8641c682a90a16 0x5fc08d87be8553 0x14da0bfc2190b86 0x110c302848b06e2))) (q (q (w 0x49c53683ea871f 0x1abc1708b39052e 0xdec10c811b0602 0x1d41e042978552) (w 0x1edc1758a428553 0x132c2468371071a 0xa5c3df86390766 0x2e410c837b02fe)) (q (w 0x132c24682188173 0x2e43da8219084e 0xe3424640b98766 0x23c5d5807a82ff) (w 0x64c03682190926 0x11543c785570472 0x307443a80830c36 0x29a41c6864b0b86)))))))) (q (q (q (q (q (q (q (w 0x1ee34582190172 0x12241e0840107fd 0x2e603f8b6e8107 0x124c32f821b0a65) (w 0x1d8408d83010d5e 0x1ec3df86610432 0x24b4448407b86f6 0xb3657f82cc852f)) (q (w 0xeac1d8804b0709 0x142c2c28ca886f7 0x140409184fc870b 0xfae3278c38876f) (w 0x2cb21ffc0dd19d9 0x13041ff873901ae 0x138426e8305011e 0x1e1a1ffc44f12b6))) (q (q (w 0x2aa1ffc3ff00ae 0x13041f04401846e 0x35c44e83e51316 0x1d403f873907cb) (w 0xeda1ffc76107fe 0x107627183b78d66 0xffe1ff88b301e5 0x6ac3df82eb1969)) (q (w 0x2c64369442787fe 0x123c3db82eb1486 0xffc5d48a4501ae 0x1efc31c84270f7a) (w 0xffe240844f0356 0x23a213c4c1011d 0xc4222ac4dd09c2 0x28a405f448183be)))) (q (q (q (w 0x188c0d240bf919a 0x12263338bda834b 0x109a245c6610cf1 0x5b45d844278976) (w 0x1ab2247c86f01aa 0x12b632484a5919e 0xb3415f8231061d 0xa740f683f48463)) (q (w 0x112c22688be853b 0xe601c8406857f 0x37c13382eb033d 0x3c3d282390622) (w 0x1fbc00787da833f 0xc3e16187c6859b 0xfd632683990e01 0xae01582f51251))) (q (q (w 0x1b2203c25b1415 0xaa203c4070806 0x443268a1b1432 0x14bc2478a36889b) (w 0x1136203844d0c9a 0x96c49b83c9146d 0xed616183b4891f 0x101e22680d5080d)) (q (w 0x11363cc806b0f35 0x3c225fc94d0a49 0xd84036805701c6 0x193435d44c7880e) (w 0x30a407144eb8022 0x131c275861f01e2 0x1b402b8019080e 0xc2c2f08690898f))))) (q (q (q (q (w 0xaf432988710c72 0x35c06e83da89d7 0x12ec260804c87b7 0x1cfc4ba8bf689df) (w 0x98418444f38586 0x2e9414181b90613 0x62c2c383b9010a 0xa56008829489eb)) (q (w 0x1ab227fc6af0915 0x144632885ff13aa 0x13ec32f83930919 0x9462dc82508a2b) (w 0x24743da824d052d 0x196444a823304a2 0x22442e685cb0ca2 0x197c1f382eb0d2a))) (q (q (w 0x132c270845515fe 0x8ac3d887ab0f72 0xb74309422b87fe 0x8ac21d851504a3) (w 0x1ec3d7857b0ec2 0x1ef44b687b2852f 0x78433944558432 0x1df228ac2c10616)) (q (w 0xa601484a707da 0x146e5c1820910ed 0x242a291c5630ecd 0x137c05d45338986) (w 0x2f60a180bc8177 0x82a0a1c1350429 0x18bc66b420b8cce 0x61e2748186842b)))) (q (q (q (w 0x331a015c2f70055 0x190c4c042f78c5a 0x14fe2ba8b608a6b 0xdf21bfc59506fd) (w 0x18bc135437d8be2 0xb7e1a282de84d7 0x123a2a0c63f1485 0xcc44aa436586ca)) (q (w 0x123e31988a88663 0x73a179c8a305e5 0x18ac1a941cf8c9a 0xe3e2fd838e86a7) (w 0x20a0e4c56f0391 0x15fc36d40838c2e 0xdbe0cb836e8a87 0x209a2a3c357078d))) (q (q (w 0x5aa2a8c82f0aba 0x4d45f5407780ee 0x15762be87a482d7 0x1ac0b5850910b2) (w 0x101c291416b800e 0x5ac5f580070e26 0x158c417416b826a 0x1c2c0c286ea8abf)) (q (w 0x1c4c20385088aeb 0x15744be80070a46 0x15fe0358007088a 0x344136814b0771) (w 0x278a2c9c7d30576 0x1da07cc57f01f2 0x164c3de81690aaa 0x156407c8a7b0abe)))))) (q (q (q (q (q (w 0x1ac0b58011000e 0x2417e40778afe 0x15ec4014009852a 0x11f449f813881f3) (w 0x174c53c871510b2 0x4c0364139896e 0x1ac09c80f882d7 0x1dc00384450c4e)) (q (w 0x1c5423d891e80ef 0x174c53c850b0ab2 0xc6c3054139800e 0x135c16d41818302) (w 0x3e447a8139031a 0x1ac31e87150ba6 0x4e60038559088a 0x1e3a14ac4070f5d))) (q (q (w 0xa5614a8581080e 0x8820efc1df0349 0x8861e886530c46 0x202216dc1c71421) (w 0x1dc3e4431b80d6 0x3c40545558f8e 0x138427d457f80d6 0x15fc40b4593886e)) (q (w 0x1e9400787988aff 0x80c104853c8b2b 0x14f60998bcc8407 0x2e322bcc5791971) (w 0x6d22ccc4510976 0x166e0b489a90b3a 0x29ec2af86c30ab9 0x354398459d800e)))) (q (q (q (w 0x144e289859f81b6 0x1e1450e81eb05cd 0x157a2d0c7890e62 0x168e2ac87890772) (w 0x5942d080910aa1 0x15462ac85a302c6 0x1e242a887c30abd 0x1574003859d0ab2)) (q (w 0x30541274551800e 0xca419281ed07e6 0xb6c0ec43f385f2 0x1b2444b8937053e) (w 0x1cc214fc45304be 0x96c53889631142 0x15444088789053e 0x1bc398429f9796))) (q (q (w 0x12ec431455f80f2 0xa7c5bb459d88a2 0x309c23c881d06c6 0x37c260831d04ee) (w 0x4cc4a587568b43 0x1e942ae80ef1006 0xa7c3e9814b1692 0x11e45e58c4b126e)) (q (w 0x2074431861f01be 0x67c40e455d984e 0x274272812b12b6 0x67e3e9859d0b42) (w 0x4d4359849d085d 0x37c3c484e5033e 0x67e2ce85a1013a 0x4cc3e98bad0ead))))) (q (q (q (q (w 0x67c41d8cbd026a 0x29643e9419f8f4a 0x191c04b8486893b 0xb6c150849d1076) (w 0x4a43c4813509ee 0x2074270853d0eae 0x2e7407782ab053e 0x27f422784e117ae)) (q (w 0x15740cf829f103a 0x37c2ce85a1013a 0x36c06a86ba812f 0x261c3e9409d84b6) (w 0x4cc09a883b0eae 0x1cc45f581271106 0x20442a8881d01aa 0x4a65dd80db012e))) (q (q (w 0x3c41ac825f04f9 0x3c40d383ea833f 0x20740cf81670e62 0x316404b88110aa2) (w 0x2074396885a833f 0x189c0cf80c50aa2 0x212a0d3c0971022 0xd041a3884509b2)) (q (w 0x20ec175846908ca 0x1140628833034e 0x204409488030c4e 0x36c06a8731012e) (w 0x69e09a87d3033e 0x110c42284cb1921 0xdc42a0429f85d6 0x20bc11884cb091a)))) (q (q (q (w 0xa7c4448827070a 0x207406287ef05d6 0x200c09380f90aa2 0x36c06a87310252) (w 0x4cc3ab81350fa6 0x67c0d384af096a 0x20ea07cc0971022 0x3cc0cf80f90a26)) (q (w 0x3e60cf80d506b2 0x1194223844900bd 0x148440e405f88d2 0x4a604b88110aa2) (w 0x3ba0cfc25b11ad 0x216a094c1290b3e 0x4cc3ab41a788ae 0x49c41d88eb046e))) (q (q (w 0x280404e83648463 0x1e243e982310c8e 0x25c4088551103a 0x4d407c81290f4a) (w 0x33340a340978252 0x22241fb884a81f3 0x17a094c34508d2 0x30fa02fc627096e)) (q (w 0x36c39a87f9116e 0x4f437a414781aa 0x9642ff86550b5a 0x22cc1db413d8cea) (w 0x26b435642318f52 0x1edc11386450baa 0x96409e8651058a 0x1eac1ef8ad70cea))))))) (q (q (q (q (q (q (w 0xc2a09ec4090c46 0x2ac21985ed0412 0xb1437782270e2e 0x19d412c86550b5a) (w 0x2ae31187ab0f72 0x12ac2138409027a 0x1a43d883ff0f66 0x9a43ba8740827b)) (q (w 0x1ef214fc7af046f 0x31409442a18112 0x184032806301da 0x280411587be868f) (w 0x1ef410c807b091a 0x3b4062819a8457 0x14fc2158061068e 0x4cc11583710756))) (q (q (w 0x15cc28687b9068a 0x1ef4312807b0f5e 0x1ec20cdc2a10f52 0x1ef410c819b07fe) (w 0x1ef41ff82188337 0xa840f987b08543 0x1ec3d7819b0e82 0x1bbc548419b8f7a)) (q (w 0x55432a837d03e7 0x15cc549894504b2 0xf8c28c41558b4e 0xc2c2ff86550412) (w 0x103c315880f1242 0xa4c557823902ee 0x66c16185730b4e 0x1c2104c7ab0f72)))) (q (q (q (w 0x190436040718722 0x1eac3dc81c88527 0x129a150c19b0c7a 0x8c427d87bf0956) (w 0x10a42d384cb1166 0x2ffa1a3c19b0412 0x554300837d0746 0x1c2d3894504b2)) (q (w 0x1efa0aac573155e 0x55425588470392 0x103c21483471166 0x1ee431e81770bde) (w 0x1ea42d385730f56 0x1ec20aac19b0412 0x5543d983ff096e 0x11643df43478336))) (q (q (w 0x8243d48347028a 0x10a40aa87b30336 0x66c2d385730bde 0xd1e31c81c882ab) (w 0x1eac3dc841d0f7e 0x8ec3a081310336 0x1ea422e849f02aa 0x1efa1acc5730412)) (q (w 0x169c25382590642 0x8ec3a08131043a 0x66c10487a902aa 0x2a426f83ee8337) (w 0x1efa190c131108e 0x66c25583210542 0xd643d883ff0f66 0x1ea40aa823b0e82))))) (q (q (q (q (w 0xd8c23c41558412 0xe4c270848c8337 0x8ee0aa87b48413 0xdbc3a08133052d) (w 0x86403d87af0b02 0x193404487a90476 0x2704143407b8f7e 0x1ce421d82630996)) (q (w 0x1d844598521138a 0x1a43df86390c9a 0x65c1ff87b10a12 0x1efa11dc07b0f7a) (w 0xa5e03d87bd12da 0xa0a150c1930e71 0x35c39c81931446 0x135c4e287bf01de))) (q (q (w 0x1dc3d882971166 0x1ec3de823b0f66 0x10043a0407b8f7e 0x8ee06e80ed00f2) (w 0x1ce403e8bc101e1 0x19344d982f30732 0x1ec3c7818b0122 0x62c50482828123)) (q (w 0x1ef43d9807b0f1e 0x1ee3df80910432 0x2462c281650771 0x14642ff82c31241) (w 0xa5e10c87bd0b4e 0x73e0e786a10929 0x58c39c82970732 0x311c3d4864d0296)))) (q (q (q (w 0x13d423e807b0316 0x1d840488a830f6a 0x73e32681ce852f 0x1ce403e82e50365) (w 0x24427a81cf0732 0x244430e8263052e 0xa0c461852f0d16 0x1ec3b082e70316)) (q (w 0x20412081b2839f 0x8643de88d30e82 0x2443da8297039e 0x1d8417384f50f5e) (w 0x311c3d488c30506 0x244413082630c3a 0x62c03d852f0d16 0x2440aa878e8123))) (q (q (w 0x906359820a839f 0xa5e4a68c09011d 0xb960ec86691115 0x474292840505e1) (w 0x864284849f06b6 0x1ed428580910b06 0x133c23f411d839e 0x2cc10f82bf117e)) (q (w 0xa641788739067e 0x64c1cd83d30812 0x1ee4237854f06e2 0x1e3c03d864d0f56) (w 0x24414a849f0a16 0x1ecc3d7863d0432 0x152421184ac843f 0x4740e787b5043e)))))) (q (q (q (q (q (w 0x137c356429980f6 0x5400684c711ba 0x19342a482990736 0x1ed408e807b043e) (w 0x8e4474400d839e 0xb9433387a9052e 0x98c22989531916 0xa5424f878f0e72)) (q (w 0x4743b0807b0122 0x155c0c9818f02f2 0x1ed4285864d001a 0x5bc14b4015839e) (w 0x87e3b086670cd2 0x5406e8277011d 0x24408e8295093e 0x11da14bc1cf0f6a))) (q (q (w 0x1ab414b84510946 0x5406e8367043e 0x47414a849f00f6 0x342ab818f0122) (w 0x73c3da850b0c9a 0x5bc255839c802b 0x185c328866908ee 0x1d841b384e50d5a)) (q (w 0x32140af421f8c46 0x6740d0806500c6 0xb943d481db0472 0x2cc13184531916) (w 0x541ed821f0e72 0x155c0bc818f0326 0x19343d58761001a 0x8643de878f00f6)))) (q (q (q (w 0xa5424f87af0a16 0x73c3da8091023a 0x23c2de84be801b 0x151439c89530cce) (w 0x1754285864d0326 0x3f4254401580f6 0x23744a98427060a 0x1d8417281cb002a)) (q (w 0xa5424f850b0c9a 0x175c0e787b50122 0x47403d800d0baa 0x114c150828c802b) (w 0x127c32680150c3e 0x73c3da811d052a 0x101429840158122 0x1fb2059c3670a4a))) (q (q (w 0x114404780b30a8a 0xa5424f850b0c3e 0x5404881cf0f6a 0x47403d800d0baa) (w 0x5406e836708ea 0x1ed408e8295093e 0x1ab2006c091039e 0xda200ac4950a96)) (q (w 0x185c30f86ad0a96 0x19342718a0110b6 0x28b2006c00d00f6 0x4ac3d440b38472) (w 0x47603d800d05f2 0xbe43d489150f1d 0x1ec048800d05c2 0x23ec034400d823a))))) (q (q (q (q (w 0x10940904069801a 0x3447d811b0456 0x117447d849f0f7a 0x2332034c069001a) (w 0x343db85411632 0x127c03487bf05d6 0x1a622e800d11f6 0x1a43d883ff08a9)) (q (w 0xc4c050874080f7 0x10a427d82c30266 0x7d419f83ab075a 0x8643de84ab0996) (w 0x1ec41ff87b306ee 0x343db856900d2 0x10a44bd83aa8123 0x49c050c56909f6))) (q (q (w 0xffc3d983770122 0x132c03487b10956 0x282048c00d0f6e 0x1ec41ff87b306ee) (w 0x343db84cb00d2 0xb0c09e40a1824e 0x132c03d87bf0142 0x28600687b70ad2)) (q (w 0x1eca08ec4c309fd 0x13e1b88a63009e 0x6a433a82e10a21 0x244050804f0586) (w 0x1edc31d83a10ad2 0x4743de8623001a 0x1ec3df86490996 0x13e3b080690f62)))) (q (q (q (w 0x1ecc33a8141022d 0x12ac21381fd0586 0x1ef4311804f0f5e 0x1efc32484cb023a) (w 0x1d8403487b100f6 0x141c4bd841a8123 0x1ebc0488b8d0f6a 0x132c08e87bd009e)) (q (w 0x1ec403d87bf0c92 0x343db876100d2 0xcfc04283c08123 0x55420d83270f1e) (w 0x2865c687b50a0e 0xc4c18681ff0589 0x19d412c812b0f56 0x104405084ab0586))) (q (q (w 0x13c3d7809106e2 0x1ef4311800d0f6e 0x1efc32484cb023a 0x1d8403487b100f6) (w 0x102416180aa809f 0x126a048c4ab084e 0x35c39c829f10fa 0x1ed40aa878f1776)) (q (w 0x1ec3df8cad171a 0x1ec41ff82190f7a 0x23ec04887af00d2 0xffc10c87bd001a) (w 0x1292050c0690f62 0x14dc29d85c302f2 0xddc05040ab8c92 0xffc3d9800d0f6e))))))))) (q (q (q (q (q (q (q (q (w 0x64208bc0690f62 0x180422585b50b4e 0xef408b847f10be 0x23c18283e70f6a) (w 0x18ec3d584df09ca 0x1ec3df800d0f6e 0x1ef431187b3009e 0x1a43d883ff0432)) (q (w 0xac40898b0e811f 0x172417080b31912 0x245c37a853b0156 0x1824300860515e2) (w 0x2841bb89d31092 0x1ec3df87b911f6 0x18ec04787b3009e 0x1ef4311800d0f6e))) (q (q (w 0x1a43d883ff0432 0x29fc06e81cc809f 0x13c22987610f1e 0x2ee203dc0690f62) (w 0xfbc27d823b08d6 0x163c1b787410266 0x1ef447d84510742 0x1ed40cb844f0432)) (q (w 0x24411b408f82aa 0x132c03d808f0f5e 0x110c3db863b08fe 0x113c10c87bd0f66) (w 0x23ec03487b1009e 0x48c1e0408f801a 0x1632048ccad06ba 0xf140cb83c106b6)))) (q (q (q (w 0x24439c807b0bba 0x23c1b88a630172 0x1144229800d0ec2 0x1ec4027844f0f66) (w 0xe7c51e404f80d2 0xca42728a4b03da 0xbe43598231064a 0x22400687610c92)) (q (w 0x1a602788b30f52 0xc6444a81df0bd1 0x134426c82ed05de 0x29a45f4807b99ca) (w 0x1edc3d587b90ca6 0x1ea404487bd0c46 0x23e00688fb009e 0x23c034c0690f7d))) (q (q (w 0x23c4f88068811f 0x1ea404487bd0f6e 0x8ba006c00d009e 0xf74244404f8b5e) (w 0xe442c1813e80d3 0xc6440b87f9092e 0x172c2e685c500be 0x11440387df1032)) (q (w 0x1d34218814680bf 0x23c19d80f2811f 0x72440a805f0bda 0x31418187df1032) (w 0x18e406a80db0e6a 0x12dc253821d026a 0x189c56b80df100e 0x23e06f8807096e))))) (q (q (q (q (w 0x19d402f82ab124d 0x20640e48815094e 0x4d431c86270fbe 0x2b5c3298807096e) (w 0x36c39a80c5011e 0x201c25b862701aa 0x6342cd405f81be 0x15bc3cd8817102a)) (q (w 0x1ddc2ac857d0ac6 0x35406d873500be 0x25419d80ac80bf 0x2c9c046824f086e) (w 0x25e426284bd041e 0x1e2c1958483064a 0x17c04b82d50d6a 0x35406d87350eee))) (q (q (w 0xbd4006405f826a 0x137c2728b26811f 0x28630883648123 0x1c4a055c00f0635) (w 0x15d2059c7a309ea 0x44e41f8691082e 0x66a08bc2fb0831 0x96c625411d8982)) (q (w 0x20742a888108247 0x1a62738068827b 0x1b209fc4ab06a5 0x51e60e838d0552) (w 0x22320aac4e71825 0x30fc036415f8982 0x1b20c7cb5117ea 0x30fc5f589c5185a)))) (q (q (q (w 0x2ce00880b28323 0x66e02e80550781 0x205a0cec2c90349 0x204a0e5c63d0c76) (w 0xa0a0e6c81f00ee 0xb741f0405580aa 0x202a0e7c64f1316 0x6720efc81700ee)) (q (w 0x85444a41f58b4a 0x2ae05588148433 0x1b210fc60310e1 0x96c06d80d51416) (w 0x8be03385788457 0x13ea10fc21f04e1 0x10f4026423184a2 0x4fe09f85be846f))) (q (q (w 0x8ee2d3862b11f1 0x2a5a10cc2a70431 0x17545d7424f8ae2 0x7400b812484a3) (w 0x131426180130032 0x317426f8236802f 0x49609984fd0a06 0x8de1e682d30749)) (q (w 0x169c585801f0475 0xa364f48a20803f 0xa563cb83450f31 0x269214bc8ef1665) (w 0xa6621c84350bba 0x1e92009c01312c1 0xa863c8829f8586 0x232154c2c30f91)))))) (q (q (q (q (q (w 0x23605880ad03de 0x7600e801902d5 0x2b62ea84e911d9 0x72009c0190025) (w 0xfa42f740b18872 0x137c00e416b8fba 0x140c27e843d03df 0x118412c42c5826e)) (q (w 0xf543178b0b04e2 0x10fc27942d38b4e 0xb964a6847085ab 0x32f400642f389de) (w 0x121c21288ec85eb 0x322a17dc64709d2 0x2a3c006430584c6 0xc860a187a68637))) (q (q (w 0x140428184e509dd 0xc843cd80770f32 0x32190c7a70d66 0x26242208859046e) (w 0x13425e80690f4a 0x1acc3ae83fb030e 0x1dc3cd86470642 0x1e6c27184fd0f4e)) (q (w 0x8de3d386b300ee 0x10e421a85990099 0xfca193c7150e26 0x1acc27782c50c92) (w 0x8de11b87990f4e 0xc8411b82f91815 0x8de09a87a70d66 0x3ba190c0770f31)))) (q (q (q (w 0x4d461f832b94ba 0xd4e2d3819c8677 0x130439083bb02e5 0x149417880350b7a) (w 0xd6c486850b078e 0x15643898523064e 0x1e64003879a806b 0xbc6003859482e7)) (q (w 0x32ba01ac0350e29 0x16942d3879d0a16 0xd7626588cc86b3 0x1e6a1b1c66d0541) (w 0x4c4077436980ee 0x123402e8b3686fb 0x3202ecc9110c2 0x6bc52e425f84be))) (q (q (w 0x47606e811c835f 0xc761298bdf0639 0xe162e68adb0bd9 0x20321c8c83d0621) (w 0x1b721cdc833001e 0x2dc242439d8ac6 0x1afc10182bf0302 0x33940bb83a70752)) (q (w 0x2b6c0c283850a86 0x188c2c081c10b9a 0x18c31c83230ca6 0x3012031c00500ca) (w 0x1d4c4c181310852 0x16040e187cf1586 0x12e4110406780ce 0xc6425384ab00ce))))) (q (q (q (q (w 0x18e4191868b00c6 0xcc43744063800a 0x2ffc28d83a7009e 0x18c1e7844b099a) (w 0x32031c0650c72 0x61a033ccbd0592 0x3205bc1430d66 0x9e4006413182c2)) (q (w 0x5de13e800c82c3 0x320c2c28b0019 0x37c006418784f6 0x70613f800c81bf) (w 0x38a0e1c2810019 0x35400640e384ce 0x36606c800c81ab 0x3206dc0db0019))) (q (q (w 0x59c00640e181c2 0x96e12d800c82cf 0x320b4c1690019 0x5c4006416d82da) (w 0x9e616c800c82e3 0x3213dc8630019 0x28e4006427d9246 0xa064f7800c84ff)) (q (w 0x32145c9370019 0xb4400642bf92c6 0xb661a8800c85a3 0x321a8c3790019) (w 0x99c5254379874a 0xe96540800c8747 0x321d3cae70019 0x11b400643a997e2)))) (q (q (q (w 0xe561ca800c876f 0x321dccbf50019 0x99c5e143bb96d6 0xf1650c800c877b) (w 0x7421e6c4030019 0x2aac00641d184ce 0x7c60f8800c879f 0x321eac50f0019)) (q (w 0x99c18f434b8696 0xf7e420800c863f 0x321f1c2671069 0xac00640a38146) (w 0xd961b2800c8057 0x3201cc2670071 0x16740064267880e 0x67e0cf800c87d3))) (q (q (w 0x3204bc0970019 0x27400643ef8c6e 0x48e091800c813b 0x32115c22b0019) (w 0x17c006418f831e 0x286050800c80bf 0x213a006c24f0019 0x732127c34d1192)) (q (w 0x2e041ea434d933a 0xfdc0a2881487ef 0x34c017826c828b 0xbe41bc83f2805f) (w 0x1ddc35988590c92 0x4d4044813d100e 0xfde2bd836e86f3 0x194c17b8ca50431))))))) (q (q (q (q (q (q (w 0x4f442c880687ff 0x17c0c344018112 0x4f4403834d0556 0x100412d81cd0112) (w 0x51202fc19706f2 0x1ddc1a581cd096e 0x4d4044813d100e 0x201c42c805f0f36)) (q (w 0x9b202fc089027a 0x1acc2174145829a 0xf6a0a6c4e505f2 0x17c0778283135e) (w 0x72440a41cd8eee 0xd3618c819c8697 0xde62e685cb0fbe 0xa6c33a810304e1))) (q (q (w 0x1a341bc82b504aa 0x194c2e2881704ce 0x40e044881d0c46 0x40c41f82ed06f1) (w 0x99c044881d0c72 0x11c2081c5c5102e 0xb840e6894d189a 0x40c24b84d1107e)) (q (w 0xc0c45b8267065a 0x188c31c865300be 0x205c3268089103a 0x1f7c40c834b0b8a) (w 0x40e044881d0c72 0x33541478adb19b9 0x22140d28ca50bd2 0x188c31c8ce510ee)))) (q (q (q (w 0x1ec43b41cd8ca6 0x194c31c8103110a 0x207431187df1032 0xb9c1f9407b8112) (w 0x7b400e84c1058a 0x53419283290416 0x40e32482f90d66 0xcf43cd857d00f5)) (q (w 0x207c07780f301ae 0x22dc3bb805f0206 0x10d4058407b8606 0x40e50a839e8163) (w 0x26a105c44f05c9 0x303c0a3409b8bf2 0x3744a74147871a 0x87e317821e858b))) (q (q (w 0x113c5948cad00d9 0xb9400d83e485cb 0xb9626c824c8037 0x113c00e864f03f9) (w 0x6e00d84c10976 0x7f625e84c507c1 0x1542173c2c904d5 0x12ec55c432d80d6)) (q (w 0x284648433d8982 0xde609983ba8697 0xe7e378871b09b5 0xe92139c63904e5) (w 0x1af21d2c0df173e 0x135c43b8ac10a36 0xde31a80368777 0xf4c1ee84c918b9))))) (q (q (q (q (w 0x50c1fd80a887bb 0x22dc07740a989c6 0x1ec3e4414381be 0xf9625588b087c3) (w 0x17021f9c14b0209 0x37c1ca43fb8cfe 0x4cc1e1874c872b 0xe543cd82f50286)) (q (w 0x50e06f83a70556 0x207c17ac23911d5 0x1e6c13e816d06a2 0xaac3bb812b07aa) (w 0x61e12f818682db 0x207c170825b113d 0x5b40958a59061a 0xd4602f87c882db))) (q (q (w 0x10a0a1c14302da 0x10e0b7852b03f6 0x1e9c17882bd13ad 0x23420b6c79b0f22) (w 0x9ac137882f0c0e 0x3c2e0852b0296 0xb41bf416f8c52 0x181c5be82e907da)) (q (w 0x334c4eb8c19199a 0x1f242e285370472 0x18a4286816f102e 0xaec3e4402d8396) (w 0xaec17387d282df 0x3c2e0852b0296 0xb6255802d02de 0x207c020800f0291)))) (q (q (q (w 0x12ac22e816d005a 0x2fb41e983710ab2 0xce430d80430d32 0x10941c5842307b6) (w 0xd6c1e083c70b06 0x113c5fd80b9132e 0xce461a80110c2e 0x4405c83c10716)) (q (w 0x702016c35b17f6 0xb40b880a307f6 0xf6c19c8bed0086 0x186c30f83d30716) (w 0x2fec00880b90782 0x66c461402d86b6 0xf042c1802d0132 0x2e4227835b078e))) (q (q (w 0x2b62016cbfb0022 0x80413887e90c0e 0x114414c802c8087 0x17ca016cbfb0022) (w 0xd6c2cc84c10bba 0x2fec0368075171a 0x4a016c02d066e 0x14b2009c45308a2)) (q (w 0xac14140a38666 0x43c013826c8057 0x2e61968594804f 0x45c3cf841f0655) (w 0x2e143d383710c72 0x256c32784cb09c6 0xc5c0d587a6821f 0x4d439f8791047a)))))) (q (q (q (q (q (w 0x6c38a810f0266 0x1bc04a808c8037 0x1d741ed813301ba 0x4cc077843707a6) (w 0x2561348790811b 0x12e425885af0775 0x4d403389d7034a 0x1e4c3d08095046e)) (q (w 0x6c3cd863d0172 0xcd2046c08d0e7e 0x1c54389832706b6 0x6c3cd800f006a) (w 0x4944ba40358ab2 0x2e427883630626 0x234277801b0f36 0x256093833b0f22))) (q (q (w 0x11ca087c77509e5 0x13bc0af81258026 0x13bc04a810e8293 0x2e4046833b0f22) (w 0x1bea04ac01b0f36 0x297406f819b063a 0x1a7c26f801d06aa 0x13bc04a850309f6)) (q (w 0x234311814906c6 0x6c3cd80b90676 0x132c4f8879e812b 0x1adc0d284f906b2) (w 0x13bc00780950f4e 0x2e419d808d06c6 0x1e4416a801b0f36 0x6c3cd80b90676)))) (q (q (q (w 0xdcc0118c8e812b 0x11c419f83ab0762 0x95c39f843d0026 0x9c413484b90962) (w 0x37c02281bf04da 0x1e84062836314ba 0x1e4421484ef0f26 0x11e41fc81248027)) (q (w 0x2342778013008b 0x1e5c05c8623006a 0x4e00d879b012a 0x2342208137035d) (w 0x11c2087c013012a 0x43c1fc808d09de 0x9b44d8879c824b 0x4d406f80670392))) (q (q (w 0x8dc31e87930f42 0x6c3cd80b90026 0x43c1fe83f9018a 0x13bc02281250c36) (w 0x7243ce4013811a 0x11e42398451129a 0x23427787930f42 0x6c3cd863d0172)) (q (w 0x1e840e44045846e 0x18f405c82370f26 0xe2033c01b0f36 0xbcc30d80df03ea) (w 0xf5c033879d06c2 0x1e6c05c808d09de 0x11411b80130036 0x6742d683ba8073))))) (q (q (q (q (w 0x1e4c3d080df054e 0x2e411b86530c7a 0x125c022801b0f36 0xe60468039003a) (w 0x214a022c2ab003d 0x3340138c87023e 0xcc40018001091e 0xe940ff82330dd2)) (q (w 0x4ac58781a90626 0x132c26f801d023a 0x4cc28184fb0d6e 0x13bc3c9875d0f42) (w 0x4c04a8797011a 0x9a439f800f0542 0x1e4431e8623006a 0x6c3cd80b90072))) (q (q (w 0x4e05884f88007 0xc2a00dc0531911 0x9e11985e903d2 0x1e9404486d30f21) (w 0x138c245403593e2 0x1d7422686af0c8e 0x164c02640398006 0x464323813302aa)) (q (w 0x1e44134873f0266 0xe411b84e30f4a 0xda401a80538f4e 0x30c201ac0030f32) (w 0x2243d2406785d2 0x99a04ac653011b 0x1e7c001879910b2 0xaf45fb40b9806a)))) (q (q (q (w 0x19442e58180821f 0x337a08cc6871002 0x172c08c88950556 0x19c34a893d108a) (w 0x16e417586930cb2 0x13431c8aff07ce 0xe410487a705ba 0x189c28687930f42)) (q (w 0x2e43d287990c96 0xd43cf871502e6 0x2dea08cc7910006 0x18e412e870d05ae) (w 0x2e43d28119046e 0x2e601a879f0eba 0x46600183690f31 0xefc3908357039d))) (q (q (w 0x26240588297051a 0x192c2c1850b0eba 0x2e408c811f871a 0xffa01ac0350f3e) (w 0x18e401481cd0b9a 0x764335804c8053 0x142c3ae85bb0b72 0x10ac2f340b98c96)) (q (w 0x42c014839f082e 0x4ec05c87a505ee 0x1e4c3d0871504ce 0x1e5c313847b006a) (w 0xdc40018799023e 0x192c285854d0726 0x324c58640298b4a 0x132c01485250a4e)))))))) (q (q (q (q (q (q (w 0x192c2858cbf006a 0xc42c87988053 0x179c2d2831e8173 0x13ec2ed8429038e) (w 0x304439f81330b26 0xe438a80890f22 0xd426580b90f4a 0x170c08f87970a16)) (q (w 0x1e92014c2670052 0xc3cc88590072 0x1e9201cc7a704ce 0x13ac1858315060e) (w 0x10c460883910d1a 0x10ea05cc73f12ea 0x2e432581330462 0x1e5c01a84cb0eba))) (q (q (w 0xe40148559023e 0x572014c79104ce 0x1b6415a822d005e 0x9cc10c870b0632) (w 0x194c15384d109b2 0x1e8404487a50216 0x1e5c313850d0f26 0xa413380030f32)) (q (w 0xa601c811f006a 0xbe3c886b51369 0x10a4218851f0e7d 0xe62e281e110da) (w 0xeac0108449029d 0x10b423484630762 0x1bb41bf88650682 0x1e8418c80390dd2)))) (q (q (q (w 0x189c2b284cb0f26 0xba010c0030f32 0x10c444a873f020e 0x179c3d28429085a) (w 0x1e4c3d08021039a 0x13442e285650996 0xa43cf850d006a 0x1e7a010c03509b2)) (q (w 0x26a017c2ed18d2 0x171431f838518c2 0x1a4404a87908073 0x10b444287270d46) (w 0x17142b2863f0f26 0x136426881bd0f3e 0xa4017802105de 0x8401c850d006a))) (q (q (w 0xa43cf8565005e 0xbe240830c8043 0x105204ac4d90069 0x2fa42d7809504e6) (w 0x1e4c3d085c5039a 0xa43cf80030f32 0x13641e840958ca6 0xbbc37680b989a2)) (q (w 0x17146728be9051e 0x19d40f487930f42 0x1e6431384a70ca6 0x1e7c01a80950006) (w 0x1c0c1c040958052 0x2c7434881c50bfe 0x1fac35141078c7e 0xbac01381070072))))) (q (q (q (q (w 0x2243c840278b8a 0x1e9426884d9004e 0x14343c987a1012a 0xa43cf847b006a) (w 0xa429140218042 0x1e641b480530042 0xed43cc40218006 0x9e01084ab0006)) (q (w 0x1e7a012c1b10049 0x44c38a802504ce 0x11a430284470682 0x224c16582b713da) (w 0x1e4411b86390ca6 0x12ac3c987a1004e 0x1e643cb88590042 0x2f2c15040258006))) (q (q (w 0x9e01280c50cda 0x1e9c11b84e30695 0x94062802713ae 0x1e6c01084ab10b2) (w 0x96001879900ee 0xbec390861f0635 0x13845eb86af034e 0x1dc246879a804f)) (q (w 0x172014c0030f32 0x13427080290726 0x943d284c5097a 0xc3cc80770f36) (w 0xc19040258042 0x17427681908053 0xa43cd811f0042 0x163459a4021804a)))) (q (q (q (w 0xf4c010800302fe 0x843894025870e 0x2cac24c868e806b 0x17b4113824d0cb2) (w 0xe63188ccd0bce 0x4a40ad80cb0d8d 0x141408285170046 0x1c0c384854d0daa)) (q (w 0x17143cf837b0c96 0x12c1b880390b86 0x1e4c3d083b10756 0x11ec00187990c62) (w 0x8e010879d0ae2 0xb7a01cc0d3049d 0x104407c404b9962 0x77459e88730b8a))) (q (q (w 0x1e743d085070da6 0x18e401a80290042 0xabc11382e4809b 0x118c5958903108a) (w 0xcfc1758a59062e 0x1e7c4c480b1028e 0x1e743188793009a 0xe8400187990042)) (q (w 0x4ac01a80290f36 0x1e9414f896480a7 0x9202ec0210f3a 0x96014879b0842) (w 0x94058801709f1 0x17408d86af0176 0x1e6c02987a709c6 0x2ec00940258052)))))) (q (q (q (w 0x1e7a009c4e30d5e 0x1cfc4c4812f009a 0x1e9c1d0843f0162 0x1e6425b87a50026) (w 0x1e6c01284ab0006 0x25d418b404d8052 0x4c27d81330f4e 0xc3cc84b70f4a)) (q (w 0xa43cd80250956 0x1af434a404d809a 0x19c09582eb005e 0x1e9c02684cb15fe) (w 0x12dc25a87a50026 0x1e8401284ab095e 0x1e6c00187990f26 0x12dc02e40258052))) (q (q (w 0xbe00187990f4a 0x122c1688027002d 0xc0435780bb0436 0x1d7432384e30236) (w 0xa543188343005e 0x1e64010879d004a 0x9e014879b0006 0x78c255867d0019)) (q (w 0x10c439f81330a3e 0x102427080230852 0x18c41a1802f0b22 0x1e740128797052a) (w 0x1e6c00187990042 0x9c3d386390052 0x1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14295564328),(2,67),(3,6980034645),(4,17114325164),(5,876630),(6,113810728296488),(7,16980287575),(8,163),(9,1148557007966101705),(10,5172633493308279950223075567976615),(11,1139532216391024705),(12,119860593524871),(13,32039153918680209994088487),(14,14631420108),(15,7858979576871576707132),(16,15369306152),(17,315817762912776899557818552328650383433768),(18,110512193413160),(19,140199007363112),(20,11275001896),(21,1031430428681322548),(22,15369674953),(23,138549739921448),(24,140202162569409),(26,11275149352),(27,414377898989232148),(28,522473087816867845),(29,4990044759106894469259077324824638),(32,139649050722388),(33,160632553142814776682393439485304676450310),(34,7859164237102091927653),(35,76775866388575340004229286),(37,257522056942888122233301475381),(39,562993938785738793),(40,118208641097838),(42,12751806599),(44,13825794191),(45,9076834030390317572233),(47,117661972832342),(49,38388006850636207333122057),(51,69825297129519),(52,9445881518899636953303),(53,16979255381),(54,9798992004),(56,8560329696077853892743),(59,712789),(61,14362878038),(65,5192923323600253524790751226568840),(68,2072769),(70,106114147385384),(71,869298643609600052),(72,1148540514888941654),(73,8523358249),(75,16912449588),(76,1035945575865442438),(77,554003234286264358),(78,1107994920612962356),(79,4362584117),(80,116011362844724),(81,70126147029229946415054908),(82,539028040743222646325279454808432212754436),(83,11140603957),(84,140202162626753),(85,139103523487844),(86,77380661434359820211380431),(88,14631444681),(89,15302467689),(90,4686022498752313917487),(91,140202162643137),(92,15053115179580162408514),(93,17114833115),(94,896314743211597958),(95,69825968529502),(96,633901772789241148365995319316),(97,118207835963539),(100,88519209394236),(103,923348437818212485),(106,10000425012),(108,117107988783156),(109,10000310324),(111,14295408692),(112,117107988668468),(113,954845044417790005),(117,1044962122512515238),(122,68916926115773679280586888),(123,531472590289051655),(128,68726725189692),(129,1108016915409387698),(132,572016533283668015),(135,562985691106377745),(136,727944410248868925175312482327),(139,4686004476659773456454),(142,14295867525),(144,1148557008637190350),(145,14295531572),(150,4362510353),(152,95119098552372),(156,139651399213141),(158,138552828133500),(159,64379912048927321551708201),(160,52231164887063),(161,125908443381812),(162,270245117720600596),(166,140201625657504),(171,1031448572636569773),(175,117111747322004),(176,103366039732276),(179,92919806599220),(180,125905424130100),(181,32644834507268216423055401),(186,1026915284316102788),(187,97867541938228),(190,1187976),(194,16510337076),(195,103364026327092),(199,13490192436),(200,14430052512),(202,1035923583082487942),(204,46733808115765),(206,69827377856565),(207,14429765684),(210,69827377856572),(211,17114521747),(214,1328598175166021636),(223,563000534983155732),(225,103365100077108),(228,4686036009553947828290),(229,15436791927),(230,38388006954238243437871170),(232,105565801275445),(233,14295302277),(234,69827377815639),(235,3726625148993387438100),(236,102266259734690),(238,69825901404205),(239,126458200227942),(242,1139528366354661440),(243,1107994922492248199),(247,140202699505868),(248,139654486720564),(249,2150158272584468679683760567369732),(254,9335047915025672495266),(256,29140078370836),(257,4353900032386247680047),(258,1144040764491153513),(259,38388006990268139834236998),(260,15503909071),(261,8449599697538193727694),(262,1144019871287615632),(264,1044962122512343215),(266,68726724976693),(271,4612172442925298786324),(272,2576175536713438473953523349798958),(274,38387748699819012279222310),(277,15503368244),(279,3726571094802407170065),(283,106114147401768),(285,563007134804443172),(288,17114554561),(289,16846086342),(293,4501428942933745901594),(294,32946955232168386186657838),(296,1153061707843231934),(300,68726725247036),(301,1466420),(302,127006546428066),(303,12013690932),(306,15571148975),(307,15504023604),(308,8389140497),(310,32988905898004),(313,8523825199),(314,900801844728102964),(315,125908377247892),(316,139100905906228),(317,120960574963764),(318,12617809972),(319,17114341428),(320,117112082825268),(321,1556646),(325,97868145918004),(328,117111814135941),(329,572025877991931983),(330,7822320299544079278120),(334,105016045478050),(338,1108009767241474203),(339,68727664451629),(340,963875881762865213),(342,463918595744276548),(351,9298023809293376192564),(354,125908847075461),(358,68175560081475),(359,6912925781),(360,1139514621251829812),(361,4612154448319676383285),(364,9445881522745175719988),(365,138551351550127),(366,16510574807),(378,69823350775840),(381,9445881522746920943823),(382,140200551743650),(386,17114341523),(388,105015374389413),(391,954868682508107837),(395,8523358256),(396,37782953658532082238308398),(401,69824827482185),(406,8322211925),(408,14647246270964299276292),(414,995412629463236672),(419,572025879267156034),(421,999917327662350388),(422,314474552231114797312517775406),(423,311994441502579288907440308268),(424,117661971955776),(425,69827377799221),(430,122604070166590),(434,135252816330804),(437,963875880353570880),(438,32040297616812779986280454),(439,1031381494171770897),(442,531481387455864905),(444,9731874868),(446,12953223313),(449,12027736546106405347334),(452,8560329696078257004680),(455,74357129229002821289697363),(459,5192928283521803164900275335512086),(461,68176902283348),(462,69825901346903),(465,138551150108725),(468,118207835955252),(471,74354435558486954620657696),(473,69826371108929),(475,81922609545268),(476,10738622516),(478,116558232870965),(481,35738154770449),(482,16510214196),(484,140199679328418),(485,14905446628856040955950),(486,15369019444),(487,17114120244),(488,15053020595190753755202),(490,125906699231284),(492,1107991622883573922),(494,1153060057300721824),(495,117110606282804),(496,14362001472),(497,864796144500572213),(498,140743864459297),(500,14698586164),(501,14429765779),(503,116009483796532),(505,6087893974217313132617),(506,1044962122311327879),(507,125898980663313),(517,21104030009140724628202379155176013868),(518,562985691710398512),(525,68726255534148),(527,127008023158919),(557,69827377872990),(581,77380661434359819607441570),(582,14899929286),(585,14430101705),(592,4612109407376003186714),(595,69827377856604),(596,1148538865957093530),(611,69823915673428575634210948),(650,4612235521357964099629),(653,4686036009553142407215),(654,35737684934673),(655,122060556337297),(656,14429716615),(665,139103053660244),(666,468430992874070095),(672,572014334193483838),(673,8032148671855894959514784274792489),(675,8560320688878868045960),(682,117661972824128),(687,1134987380178100348),(688,77380661434359820144066734),(691,117110941483141),(703,139103657705574),(729,4362510384),(743,140204712976591),(745,15436677225),(762,68725651431484),(851,70126184003803232857030790),(852,1153061708313116862),(860,77077839584549018143350918),(861,9076694398458353827972),(863,1787965337157812228),(866,1823994134176776196),(869,2656412220204165152772),(870,77077581330118790190776482),(871,139654017433777),(875,572013783833829449),(880,3252519),(882,9445881522749001294014),(884,1783483730447679532),(886,1842030525603495980),(889,1153061709319733421),(890,4058752127208774099017),(893,140200484683942),(898,3252551),(910,633901768398830479986183807017),(911,135252883685548),(915,307042076661112988414421516332),(919,864771401797632064),(938,727940178934488086356751859717),(950,139102651064468),(952,572016533216993321),(977,15436906601),(1000,69826371084375),(1008,3837377668281373466665),(1014,127006345150630),(1062,69827176489022),(1066,1153060608130326676),(1068,8389304373),(1072,14899929254),(1080,563017030878896181),(1082,127008023134409),(1083,572025880072536158),(1085,7933005284632488460420),(1087,1153061709319864508),(1088,122060220735623),(1095,1148515765876817952),(1097,68727664771132),(1098,262470492037476332793191841836),(1100,16510238783),(1103,17114316978),(1105,2015395),(1114,116559037759552),(1117,1139548159645024417),(1121,1728678),(1125,140204712829116),(1129,563005483657994257),(1131,14429864102),(1137,35738154696721),(1144,1783520567308533806),(1145,1842030526073356337),(1159,522468140014780469),(1160,97867675975782),(1163,563017031415767085),(1164,97311141625888),(1168,68727664844860),(1176,563000536661000252),(1178,454899300049428518),(1184,9445881522749001547966),(1192,454899300049428500),(1193,1126035161941188755),(1197,14899929301),(1205,4362510377),(1206,69827377684545),(1215,32039412254173030471008283),(1217,139645896450142),(1221,14430027923),(1223,140204511518913),(1225,69825901322327),(1228,68916151280401209981665300),(1231,1035953271506542656),(1233,1035937878343753792),(1235,463926292795432998),(1237,1144040762612105321),(1239,11208491143),(1241,14430027942),(1243,126456722956352),(1246,125357211328576),(1250,1310853),(1257,463922444504809545),(1259,69827377725500),(1261,69827377741886),(1262,69827377684542),(1263,140200686010534),(1266,16913170549),(1267,463918595878494230),(1268,9076843046387410083975),(1270,68725181661204),(1272,69827377815646),(1279,4362461201),(1280,17114521798),(1283,59378527240209),(1285,15503605895),(1287,1144019871287713966),(1291,1153061709319389359),(1306,1148557008502956242),(1311,1134986279256465449),(1312,954842291477291049),(1323,117112082432069),(1324,69823350931488),(1328,8523358261),(1334,35738288914449),(1339,1144039663100477545),(1340,15302459497),(1357,2150190453584585897409895756611588),(1358,9445881522749001416894),(1362,35738154770464),(1368,130307430523052),(1375,995359295028215828),(1376,69826907979835),(1381,138546250604604),(1382,69827377799228),(1383,120960574963733),(1392,67103315620048850452799526),(1394,25390246441303524251942918),(1412,463926291520200745),(1428,118211594494087),(1430,8412674679794329354372),(1438,35667149065325183559393312),(1458,135251876806791),(1462,1148557009711120606),(1466,139102651064516),(1474,135254360367302),(1475,69825297277007),(1477,103912372183072),(1482,522476937315917860),(1485,8449631216137508806790),(1488,43985364631620),(1497,46733606690866),(1506,572008835158884401),(1508,135254360342735),(1509,1581204),(1512,292768063391268881),(1524,69827377815614),(1531,35738154827793),(1532,14430101639),(1544,495453138514878481),(1550,127008023060627),(1551,35738289086496),(1552,110511657222279),(1561,4362567728),(1564,16510140563),(1565,69824827367446),(1567,13490192519),(1569,35738289086505),(1570,140204713017564),(1571,17114341542),(1575,140204713017557),(1581,1153027620231053457),(1592,2576128491667288936085707345477676),(1597,35667149065323534828748807),(1598,531476438915366919),(1603,19275834343267866352692088810019897350),(1605,17114341554),(1608,14899929298),(1609,14899929235),(1615,1728702),(1629,963883583378350217),(1638,572022031244599355),(1641,35738289143849),(1650,4612235521360984342605),(1651,468426593351049284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8a00bc4bd002d 0x1e6c2188c110b96 0x16443ce82950052 0xc01287970042) (w 0x9c3d38639006a 0x104c67383b2809b 0xa43cd83ab0046 0x1e5c01a82950b22)) (q (w 0xc010879d004a 0xe01387a70c72 0x132c1758bc5062d 0x1cfc00184290a3e) (w 0x1e9c0068017009a 0x232001c02f004e 0x1e4c010879d0392 0x1e4411b86390f42))) (q (q (w 0x28413d40038006 0x744342400d81be 0x1a12010c6610ac2 0x31c2011c6831562) (w 0x27c46728ccd05d2 0x194c48b85c517d2 0x171404d884c804b 0xa615e82d2804f)) (q (w 0x31ea017c3d50005 0x95c0a880431536 0x9b42fe860704aa 0x154a01ac56d04e2) (w 0x1d32021c54f0d72 0x1f22026c74b00d6 0x6ec001405384fe 0x1ae06d8bca80bb)))) (q (q (q (w 0x1ac09a83b900d9 0x2360b4800280d7 0x1ec03581350a41 0x35412f817680d7) (w 0x25606a818680f7 0x1a04dc87b0921 0xddc10340a18afa 0x204c13a85d30b8a)) (q (w 0x22413f8c3f012e 0x4d4321852f01be 0x2f2c0358077076e 0x2f2c06289ec81a7) (w 0x1ae0358445065a 0x282a039c0730005 0x3d428140f984b6 0x34c07c880a81eb))) (q (q (w 0x2f2c06f806b076e 0x34e0db800280d7 0x1f8207ccc1d00d9 0xd140eb845f0096) (w 0x7dc13e404b8e3a 0x41e19682cc820b 0x242085c32d0735 0x156c29a409189c6)) (q (w 0x1a632380688227 0x146a056c6450159 0x228c1ec41198c82 0x2ce0598a788237) (w 0xd2a08fc597069d 0xcbc0f9412580d6 0xe631a80388253 0x3209bc2bd043d))))) (q (q (q (q (w 0x1914021400d80d6 0x5632280148087 0x45a05ac6530169 0x16a40b541178c7e) (w 0x51e12280028277 0xa0a4c2470005 0x4c4001414f82c6 0x54611f80028263)) (q (w 0xa0aac5850005 0x161c001415b8b12 0x206040800282bb 0xa042c0850005) (w 0x59c001407d80fa 0x59e0c1800282c7 0xa0b4c18d0005 0x594001416b8316))) (q (q (w 0x5b60c4800282cb 0xa0b7c1b50005 0x6e400141718366 0x5ce0cb81948007) (w 0x163a0bac19702e9 0x65c043417f832e 0x9631f8024810f 0x1f2c3e2802d0f8d)) (q (w 0x60e32480408303 0x1720c3c16d0e5d 0x96c1ef418981d2 0x1f41f5806c8317) (w 0x6560428002831b 0x1b20cbc08501a5 0x186400a419b82da 0x5664f8c471916)))) (q (q (q (w 0x6a60b3820f0505 0x207a0d5c16b13bd 0xc620d2c81d034a 0x6760ce89d70962) (w 0x159a0d7c0d701dd 0x15403641b180fa 0x18c3aa41b381e6 0x187401d40638002)) (q (w 0x5ac141828905c2 0x1b201dc6390c9a 0xea0dac0f300e6 0x1940d0403b89ae) (w 0xf2c15c836d0d8a 0x8e466980e501ce 0x135c1758c3b00ce 0x1b84031833080cf))) (q (q (w 0x194c08c82a70dd2 0x260c03381e50fa6 0x11ec34584d71582 0x1d52031c57b0c72) (w 0x1b84198800100ca 0x9742e688f08003 0x260c00085430fa2 0x4434584d71582)) (q (w 0xc8c002803b00c6 0xd32000c57b0c72 0x46443b85cb000a 0x18e401dc4d71582) (w 0x4e43fb800f1006 0xe0c23f40638d16 0x1c14031844b18fa 0x21dc08c86e90b96)))))) (q (q (q (q (q (w 0x1ffc31c82a71582 0x3c401865309ae 0x434581390fee 0x14164819c8003) (w 0x276c17682ef0646 0x15fc41784d70ffa 0x1fda000c00108f6 0x116c36b8803001e)) (q (w 0x426b82cf0b8a 0x18e04080f28003 0xfac44f82ff02e5 0x1d40368c1d04c6) (w 0x196078807f010a 0xa12033c16b11ad 0x2d9415f82db02e6 0x1ac324825b0316))) (q (q (w 0x1f40e9411981be 0x36c30f809a8273 0x26e04a81c302c2 0x2b820b0c16d188d) (w 0x2fc02884cb02f2 0x5ac46140518b8a 0x58c0e140bf90ea 0x15c5c2419d81b6)) (q (w 0x6360b5818c8343 0xfac143821302e5 0xc2400141b784c6 0x7620dcc2830512) (w 0xbf4130828302ce 0x5044e941bb8792 0x554075414193ce 0x6e406940eb82d6)))) (q (q (q (w 0x131425e801c837b 0x49604e81248383 0x122a0e2c0890f8d 0x4432380ad0382) (w 0x7f450040ad89c6 0x72009c0110026 0x1a605b80690152 0x4d40d883050365)) (q (w 0x47400e40a985f2 0x4d4182814d0366 0x6d205bc24105f2 0x47609a81af0362) (w 0x40a0a6c4e503dd 0x263c354838d0c32 0x191c27182f90062 0x1cc03e806c8207))) (q (q (w 0x6e40a7819a80fb 0x6c61a28198829f 0xd920d9c13104f9 0x36c0cd41b581aa) (w 0x19240da8365079e 0x6e644c830c8337 0x6ca0e3c16d033d 0xdac3e341b384f2)) (q (w 0x6cc01780228393 0x6ce008866105b2 0x307a0e7c8f307a1 0x3cc44f812705c2) (w 0x1f42718c910c3e 0x73c61941d1834e 0x9541f884af06ea 0x2ecc0cc80370c0e))))) (q (q (q (q (w 0x2c31d82bb01a2 0x243a01bc00500ee 0x122c17d84ab0886 0x138c32386af0242) (w 0x4401b85550fa6 0x7440ef40378c4e 0xde42c80370f9a 0x1dc3fc81d10f89)) (q (w 0x1abc0d94037806e 0xde01b819a8243 0x6ce21e84370039 0x3cc30f81270371) (w 0x138c0d3807d1922 0x7440cd41a78c8e 0x6b20cdc0370f8e 0x9bc643811102b2))) (q (q (w 0x6ec304860503b6 0xe5c07280e70282 0x1f6c35786610c92 0x18a440383770c76) (w 0x21c41ba831881cb 0xb8c30086050896 0x18ec1bb82030282 0x21c42f086f481cf)) (q (w 0x39c3008605081a 0x39440880e78282 0x202c40387db0022 0x39615d87f70ba6) (w 0x4ac18682e10309 0x1f1c07287c70c92 0x204416180370336 0x1f1c0cd80e50242)))) (q (q (q (w 0x54408d4037806e 0x192417c8329028e 0xde01b86b3026a 0xdc00988590fa5) (w 0xaf440840e583a2 0xdc3e38013034e 0xcfc0cc401381ca 0x39605d80b1078e)) (q (w 0x394088c8590279 0x1dc40a815b010a 0xb8450b856081cb 0x19245d9809f04a6) (w 0x394014813d0d5e 0x4c0ef8563006e 0x1f342b181c88053 0x132014c0130052))) (q (q (w 0x14cc2818133047a 0x27c18982e10dca 0x2c432482bb0256 0x1d2a026c6af0176) (w 0xdc042826902fa 0x1f1c01b804d1022 0x2462009c0130052 0x26c02e81270556)) (q (w 0x2802014c085031e 0x442718647024a 0x40202ec013009b 0x48409e85a70552) (w 0x26e0038143102a 0xda02ec01300ba 0x4432385590052 0x1743d1808d136e))))))) (q (q (q (q (q (q (w 0x158c2bf40298026 0x24c419f80a2813f 0x27c09e84b70586 0x156400987a3011a) (w 0x1744db802900ba 0x195425c81288053 0x5b41db405d8226 0xdc04283cf01e2)) (q (w 0x622009c0290026 0x1940dd814f028e 0x4404283050322 0xe1c08140298c92) (w 0x4c01b86b30062 0x1961af86a68063 0xc402fc07700bd 0x19403640318026))) (q (q (w 0x21418281610052 0xa601b801302b6 0x58407a83dd0131 0x1acc0428069026a) (w 0xa40e282410162 0xdc00980310606 0x5ac0c681bc8027 0xa60aa850b07ea)) (q (w 0xc6009816b014d 0x55402189e90379 0xde0b586450a16 0x2182021c6af0159) (w 0x196009816b09c6 0x2052034c0370025 0x15543fc80690362 0x1b32032c07700ca)))) (q (q (q (w 0x65c00181eb0012 0x1a60b5815d010a 0x196008801300ca 0x4c17c816b0505) (w 0x19a032c0650133 0x19e032801304b6 0x50a04fc25b0355 0x26a051c07700ca)) (q (w 0x28c40a856f00ca 0x194035807700ce 0x19401887c680cb 0x2040b840318132) (w 0x1fdc469874b0292 0x1f1c17e813100d2 0x27c3f688111012 0x96c090816b04ce))) (q (q (w 0x19401880130022 0xe3c0688abe8063 0x1abc5b685c30916 0x1f4a032c4e30c8e) (w 0x185c4c7806792d6 0x15ac03284e31922 0x19600886270062 0x1ab437d821702e5)) (q (w 0x2164032406983ce 0x2061708c4280cb 0x187c4c780690f9a 0x191c5008c910c2e) (w 0x196018806509c6 0x1a635780811539 0x170c2f485a51889 0x5c35782391282))))) (q (q (q (q (w 0x15ac324806909ca 0x2043e4803103be 0x17c08880310f92 0x52032c06500ee) (w 0x2164271806705f2 0x5603280430062 0xf0a021c5b91889 0x1b2c36289ff0796)) (q (w 0x3040d180490196 0x54c01c89350096 0x1a40488043102a 0x28440c87df0afa) (w 0x1f2400b86af0472 0x173c01880a100be 0x5403281110c8a 0x96c095888e802b))) (q (q (w 0x13200bc0310472 0x2840294039802a 0xc401c8015002e 0x21fc0828022802b) (w 0x5e357866105b2 0x54018896b0389 0xb8413385608047 0x96c1888017142e)) (q (w 0x4432480230256 0x540e282390d5e 0x5e00a88110062 0xca41d181ed0235) (w 0x22d435982f9064a 0x19b432485b30f8e 0x316a011c015002e 0x1acc520821d05f2)))) (q (q (q (w 0xc401182390f8e 0xc3c5524023802a 0x1ac3e380170256 0x5601880150046) (w 0x5200bc06b0f95 0x31409b402392b6 0xe606e806c8063 0x8a021c13f0f95)) (q (w 0x192c014402389c6 0x12e01189ab14ee 0x512026c13300c5 0x13841054053858e) (w 0x1734205405f89ba 0x124c16e801c80c7 0x19e00881d880cb 0xb42034c011011d))) (q (q (w 0x4414e40818022 0x24600886ba811f 0xaa04cc0110139 0x440dd402b8022) (w 0x26e06b807c8023 0x5c2028c63f00a1 0x8341cc80f1017a 0x333400d409d80fa)) (q (w 0x17c260801c813f 0x153a02fc95b09c2 0x286285816b02aa 0x128201cc0d70071) (w 0x6ca051c4cf01f6 0x29e27e850309be 0x13c2288acf0069 0x13e31784290366)))))) (q (q (q (q (q (w 0x12a4152895301f9 0x2b632484510cce 0x2ee0c984c70aad 0x42205ec02d104d) (w 0xd2060c7270446 0x1bc01c403580a6 0x2014016882880a7 0x2f605e88028197)) (q (w 0x20ba050c64d0141 0x2243e440dd8afe 0x306060889481cb 0x2b0417681150535) (w 0x194c31c82b504aa 0x3ee0e2881081eb 0x6e29b801b0a71 0x3ea072c0e51039))) (q (q (w 0x207ec0e50eda 0x18a401a41018742 0x20c40118816806b 0x1f5401187c88207) (w 0x193c131871e820b 0x95415982708213 0x3ac40441118c52 0x1dc00780fa822b)) (q (w 0xbbc112411b81ca 0x15ac31d85d102f6 0x861f180208243 0xa4a092c0151025) (w 0x7a094c4d3170e 0xc615e85a70062 0x29e43d180bf1029 0x1b3c00141378ade)))) (q (q (q (w 0x1fe40168085002a 0x2840758029084a 0x151a014c64d02d6 0x21416e80650162) (w 0xa440b85d30c9e 0xa62ac857b026e 0x4de290818d01e5 0x39209eca610205)) (q (w 0x50640a835314c2 0xe41f181690df5 0x232c42a861f03f2 0x207462786af146a) (w 0x5440a83030062 0x1f220a2c141103e 0x207c00a81450152 0xa601488170282))) (q (q (w 0x235c4d9809d0505 0x8c0b583eb009a 0x27409a8136813b 0x20ba09bc029013b) (w 0x20843e6808906a6 0x40a09bca61026e 0xa60148137013a 0x11a081c005068d)) (q (w 0x554326816b04ca 0xa440b868b0a16 0x540168036826f 0xa440b8137103e) (w 0x38a04ec09d0053 0x64407989c500b6 0x4d4327811d01de 0xa404e813d0f9a))))) (q (q (q (q (w 0x27608e89bc8053 0x214326816b0379 0xa4000813782ba 0x1d3c11e8bf6827b) (w 0x1d5a018c2bd0062 0x2cc018812d825a 0x1dc092800f009a 0xcc2059c029027a)) (q (w 0xdcc26a8ba10692 0x8542f386e9023e 0x10c45038229046a 0x1f4c3a187c50b4e) (w 0x13409b87cb0f9e 0x3c04e863d023a 0x4f403b81250166 0x844001409d8052))) (q (q (w 0x3ac02384251976 0x554326816b0142 0x43a001c0370a16 0xb40014037847a) (w 0x11e014847b013a 0x26e077809b01e5 0x109400186cf0329 0x143408a816b0142)) (q (w 0x274023801502aa 0xe014807708f6 0x1d42023c12711c5 0x11ec06e804d006e) (w 0x1f3201bc0290006 0xc0ef8037023a 0x14bc001c02908f6 0x27661c807c806f)))) (q (q (q (w 0x192401b858b0379 0x14344d38179013a 0x114c52b409d8c92 0x18403e80e9075a) (w 0xcfc21882ac80c3 0xa240b8861d02ae 0x4e40b280d7030e 0x184324801101e2)) (q (w 0x1d0c04d809d0f96 0x1f543e28377009a 0x18601b87cd1346 0x27615e800501cd) (w 0x13404d80470e91 0xc2e982bd013a 0x4b2030c03700c2 0x3c03087d3009a))) (q (q (w 0x9640ac805c80c3 0x141c20d823b1242 0x267c0c082c90b4e 0xdc3e687cf0fa6) (w 0xb41d0800f08ba 0xb4018405d80c2 0x1e8c030805d009a 0xb6030802d006e)) (q (w 0x49c026851d0ead 0x3c02e802d0136 0x11c3a6402d823a 0xb415e804d0136) (w 0x232c37980208063 0xc440e84c30d5e 0x1f2440f8649006e 0xb440f80a9005a)))))))) (q (q (q (q (q (q (q (w 0x840ea80028043 0x8453087d2805b 0xb608e800f005a 0x8415e80c90135) (w 0x82018c02d07c2 0xb401880e514c2 0x204c16788308043 0xb601b80210026)) (q (w 0xc01684d70739 0x3d428a86ec8007 0x18a41758a590172 0x206415e8653000a) (w 0xaf405a88930966 0x4c40f8653100e 0xdc00181cb0042 0x4c40f881713e2))) (q (q (w 0xd4400180370042 0x207a016c0030042 0x84009800314c2 0xb400180e5006e) (w 0x11ec02880288007 0x16c03e40138006 0x86001864f006e 0x3cc0788127075d)) (q (w 0x1f4001864f0c52 0x1d62014c2bb04c6 0xb84186812f009a 0x41415d8029050e) (w 0x193c011847b0026 0xd5c3d140138006 0x21403280b1078e 0x193c16e8559006e)))) (q (q (q (w 0x29844d140298006 0xb600980370052 0x4c01680290095 0x21401040038006) (w 0xe001813501e6 0x115c2708b9b0c41 0x193c4c58c9304c6 0x4c33280fe8027)) (q (w 0xa010c06d0186 0x45c3e6402992d6 0xc61b884cb005b 0xfdc4cc4037983a) (w 0x12443a180d10886 0x15c03787c70f8a 0xa400181a11842 0x10a023c0ed0c9e))) (q (q (w 0xb2442c87c700be 0x193c16e80290006 0xb61b8802c8087 0x1b427d80371315) (w 0x124c03f80b10382 0x193c16e80230faa 0xde01480430fa6 0xc03c83f70e85)) (q (w 0x75c3e580210052 0x3b402380370f8a 0x34432782dd0006 0x11ec02187d301fa) (w 0x13c404140218052 0x11e05888811652 0x12e0eb83f70f95 0xa43a180d10006))))) (q (q (q (q (w 0x1f1403a8046809b 0xb745fc8019009a 0xa402187d30c9e 0x2e408b40198266) (w 0xe343e681210dda 0x44400280cf06e2 0x1941f380030402 0x1f3c01187d50c9e)) (q (w 0xc4649404d8052 0x13403680f91316 0x3f4010801901a2 0x1f5423d80430fa6) (w 0x1f12018c0290046 0xc018804b8096 0x84099874301a2 0x11ec02187d301fa))) (q (q (w 0x30740db40318052 0x193c001807f00da 0x1d0c00c80310096 0x3f406880210266) (w 0x10c3e9847b0006 0x2c243e640198052 0x17c20f833f0f96 0xb7400183bd16ea)) (q (w 0xa402187d30c9e 0xb44c540218032 0x13ec07180f90996 0x124c058804d0382) (w 0x10c3e9864f05ba 0x31401480230faa 0xb600c80210072 0x3044bf84af0495)))) (q (q (q (w 0x1a3c1f382ef0b96 0x1384328801d0d26 0x1464980130996 0x804088864f05ba) (w 0xc0eb87cb0c72 0x8401c87c70f8a 0x1f540218019018a 0x4e01487cf0046)) (q (w 0x14ac296850b02fd 0xc6001801d0b72 0x2f2430d817f0a51 0xfc01e80310412) (w 0x75c3e5801300da 0xb74001802d0f8a 0x31402187d30c9e 0x6401080390f8e))) (q (q (w 0x3e40db402d8052 0x193c001804d01c6 0x640108039018a 0xb409987430096) (w 0xe43e380c50006 0xb601480190042 0x3a401b801301c5 0x8401c802d0066)) (q (w 0x15f400140138032 0x4d40c840138026 0x22c05740198026 0xe4c1248059003a) (w 0x262c0db810907d6 0x1484043806d0366 0x4d416e89c501e6 0x193c00980190006)))))) (q (q (q (q (q (w 0x1afc31480a48027 0xa41f04019800a 0xdbc3ab40138026 0x4c0078003017a) (w 0x8bc41340218a1a 0xb60018a3f0eae 0x3cc61f807f00d9 0x840164031835e)) (q (w 0x1240638ae48043 0x25443f0813b0346 0x1c15d8239126a 0xb600181530026) (w 0xb43e981350061 0x4c00780bd1006 0x32c0188000805b 0xa40c080b7026a))) (q (q (w 0x1c01682c9027e 0x82000c0030026 0x4d407981af0abe 0x400780290fa6) (w 0x14c07940218026 0x1f543ac813506fa 0x4c0808000805b 0x13ec13b814c8063)) (q (w 0x1401a804f018a 0x1b2019c1330006 0x1a7427289530176 0x2b40d984fb0d36) (w 0xb1401987cd0a16 0x841648acb014e 0x1d0c0998649001e 0xdbc018802d016e)))) (q (q (q (w 0x400180130c52 0x3dc00c40338052 0x102406680c70b5a 0xcf40df82590bea) (w 0xb2456580330956 0xb405b800f0042 0x18a431e836f0062 0xa400080030026)) (q (w 0x1f2c05b88288003 0x4fc01480310002 0x600180210592 0x400a8a611025) (w 0x3ea00cc013000e 0x400c8013000e 0x19d4258803a8033 0x5440986530592))) (q (q (w 0x4c31e80070002 0xc2be80190c52 0x8c32781f08003 0x50a001c00101be) (w 0x40018097001e 0x4e00080968007 0x3c200cc0010285 0xa041b3806d00e6)) (q (w 0x23406f83ef00f6 0x403540218002 0x112c25880a28053 0x16b425c84a6805b) (w 0x12ac4eb80408063 0x62c155800d0232 0x4336845d0246 0x8400182670067))))) (q (q (q (q (w 0x23c02a40038002 0x860b6816f01a6 0xb413982ed0441 0xb6018865313ba) (w 0xc6000806b0209 0x70a01ac00102ed 0x406a40378002 0xee00080d88073)) (q (w 0x38201ec00101b5 0x412d403f8002 0x10e000827c8083 0xa2a024c00100d1) (w 0x4040404b8002 0x13e00083a8809b 0xf32028c0010771 0x40f840538002))) (q (q (w 0x15e00083de80ab 0x37a02cc00106c9 0x4133405b8002 0x17e000819e80bb) (w 0x48a030c0010131 0x411540698002 0x1be00083e880d7 0xaa03ac00106f1)) (q (w 0x4046402b8002 0x1f6000809480f3 0x3203fc00102c5 0x4098400d8002) (w 0x20e00083c48103 0xba03dc00100f5 0x40c5402f8002 0x22e000819c810f)))) (q (q (q (w 0x71a046c0010369 0x400b408f8002 0x60008184802f 0x207a04ac0290f8d) (w 0x27c0134097802a 0x1b2013c5c50a82 0x1ee03c805300f6 0x8403d4099811e)) (q (w 0xbc03c80070ab2 0x5c2010c0990032 0x1e403d80730352 0x1ce017804d02ce) (w 0x4942b189e50049 0x26440387db101a 0x1cc408805d1016 0xaa012c0210006))) (q (q (w 0xc3e3804902ce 0x860108025005e 0x4ac18882e10001 0x9601082390c9e) (w 0x10402980910919 0x24c010402b8c9e 0xc03b8124805f 0x9601780250032)) (q (w 0x1f34170835d0055 0x1740148001011a 0x6600c864f004a 0xa43e6856b0391) (w 0x8402e800308f6 0x940184003804a 0xe00180190006 0x6601f807f0069))))))) (q (q (q (q (q (w 0x64036803b00b1 0x663278041011e 0x860958b8b010d 0x3c401c803d00d9) (w 0x19a012c08f010a 0x13c01b82a30102 0xae045806d0072 0x5d2017c00f0fa5)) (q (w 0x187c59640318096 0xc05588268073 0xfe4d7806c8077 0x40418a0f0055) (w 0xae014808f0c9e 0x12623d811b0025 0xc600180310069 0x2fc0998a6d0ea1))) (q (q (w 0x1c403640358322 0xaac03a843f00fa 0x29b452c815d0e9a 0xd61758035102e) (w 0x13e231810d08cd 0x276c4eb83e50619 0x11c0b940538586 0x17c03282dd00d6)) (q (w 0x20c012805501d2 0x9634581910c9e 0xd40ee8b3d004d 0x15bc005812b05d6) (w 0xbd400188150c72 0x26ba012c12b004a 0x1b424682431176 0x17c026803d00c2)))) (q (q (q (w 0x193c0418055011a 0x18141f940278d16 0xd14155804f0086 0x84312880714b2) (w 0x4ac0128a790ff2 0xc1818027102a 0x41708052804b 0xb0403140358c9e)) (q (w 0x69425381cd0562 0x842d3856f100e 0x2c002868b102a 0xd400180250026) (w 0x1a2c01286b70026 0x333400d40058606 0x17142838b3d03ba 0x224013401b8c72))) (q (q (w 0x8600280e50026 0x40c0018005002d 0x1dc2002c00b0042 0x44c4c98ccd049a) (w 0x41c3208b3d0036 0x171401d856f0216 0x124002847b0256 0x5ac144400b800a)) (q (w 0x2c06e864d0082 0x2e049800508f6 0x2e00580490009 0xb200bc00512da) (w 0x143f188230252 0x25200dc0030016 0x6c56682ab010e 0x1403b80170016))))) (q (q (q (q (w 0x15c0458038800b 0x4440f400b8006 0x10400c805b0096 0xac04b4011800a) (w 0x141818011002a 0x1a40c180588023 0x5e002845d00b6 0x49400a8205000d)) (q (w 0x14bc1818011002e 0xe22008c0050006 0x2140af801d0162 0x66037805b02ba) (w 0x1441880170029 0x5c0b58910802f 0xc0c00880050082 0x5e01487d48023))) (q (q (w 0xda00dc0050022 0x7c5ca82ab0296 0x16c00c87cd0b4e 0x443e58625137a) (w 0x1f2401787c50006 0x6c01181250022 0x2a00cc029000a 0x1f2c017805b008a)) (q (w 0x8c09280110f92 0x642bd83a10036 0x2e0148003000a 0x6c005845d0029) (w 0x4627b82508017 0x4200bc005002d 0x3407782910012 0x1a4019804b0062)))) (q (q (w 0x26005804100b6 0x8e418982ab010d 0x14092800b0256 0x3c0048012801b) (w 0x3400b802307c2 0x1174004c005024a 0x1d4028803e801b 0xb845e887590266)) (q (w 0x4ac327800100be 0x15dc00380970faa 0x3400580051052 0x3400a80030012) (w 0x52 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h56 h60 h64 h75 h76 h78 h91 h92 h108 h112 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4109,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨(R u76 Z184 76),(R (R Z1340 u92 92) u122 122),(R (R Z2192 u44 44) u171 171),(R Z3205 u122 122)⟩,⟨(R u14 Z677 14),(R Z1603 u79 79),(R u112 (R Z2486 u108 108) 112),Z3641⟩,⟨(R Z962 u27 27),Z1787,(R u60 Z2667 60),Z4006⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1188,(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z372,(R u85 Z1482 85),(R Z2299 u173 173),Z3257⟩,⟨(R u15 Z743 15),(R Z1653 u92 92),Z2583,Z3773⟩,⟨(R (R Z1014 u28 28) u148 148),Z1818,(R u101 (R u85 Z2745 85) 101),Z4028⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R Z2060 u120 120),(R u57 Z3011 57)⟩,⟨(R u65 Z450 65),Z1515,(R u112 Z2366 112),Z3322⟩,⟨(R u21 (R u1 Z849 1) 21),Z1723,Z2625,Z3901⟩,⟨(R u21 Z1052 21),(R Z1866 u108 108),(R Z2803 u120 120),Z4065⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1274 91) 121),Z2135,(R u121 Z3132 121)⟩,⟨Z505,Z1553,(R u112 Z2413 112),Z3501⟩,⟨Z920,Z1755,Z2651,Z3984⟩,⟨(R u21 Z1080 21),(R u101 Z1898 101),(R u56 Z2863 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1144 21),Z1958,(R u57 Z2928 57)⟩,⟨(R u14 Z262 14),(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2207,(R Z3210 u122 122)⟩,⟨(R u14 Z687 14),(R (R Z1627 u28 28) u160 160),Z2511,Z3651⟩,⟨(R u91 Z970 91),Z1797,Z2689,Z4014⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4147,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 Z1192 56),Z2011,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z398,Z1496,Z2325,Z3261⟩,⟨(R u15 (R u14 Z779 14) 15),(R Z1657 u92 92),(R Z2591 u122 122),Z3817⟩,⟨Z1019,Z1831,(R u56 Z2765 56),Z4035⟩⟩,⟨⟨(R u1 Z91 1),Z1222,(R u57 Z2074 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u14 Z466 14),(R u14 Z1519 14),(R Z2380 u78 78),Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),Z1728,Z2630,Z3906⟩,⟨(R u85 Z1061 85),(R u37 Z1873 37),(R u56 Z2813 56),Z4069⟩⟩,⟨⟨(R Z162 u12 12),Z1293,(R (R Z2143 u44 44) u170 170),(R u121 Z3144 121)⟩,⟨(R u76 Z602 76),Z1562,Z2425,Z3521⟩,⟨Z924,Z1760,(R u60 Z2655 60),Z3991⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u121 Z2937 121)⟩,⟨(R u15 Z317 15),(R u21 Z1452 21),(R (R Z2220 u75 75) u108 108),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2548,Z3666⟩,⟨Z981,Z1801,(R (R Z2699 u120 120) u124 124),Z4019⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4153,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1196,(R u56 Z2030 56),(R u57 Z2954 57)⟩,⟨Z404,Z1504,(R u14 Z2339 14),Z3294⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1672 1) 37),Z2606,Z3866⟩,⟨Z1034,(R (R Z1844 u44 44) u164 164),(R u56 Z2769 56),Z4039⟩⟩,⟨⟨(R u1 Z103 1),(R Z1232 u120 120),(R u121 Z2096 121),Z3105⟩,⟨(R u14 Z478 14),Z1533,(R u15 Z2398 15),Z3359⟩,⟨Z897,Z1735,Z2643,Z3911⟩,⟨(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2824,Z4074⟩⟩,⟨⟨Z174,(R (R Z1311 u28 28) u154 154),(R (R Z2164 u108 108) u122 122),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z1575 u27 27),(R u112 Z2471 112),Z3559⟩,⟨Z929,Z1765,(R u56 Z2659 56),Z3995⟩,⟨(R u85 Z1106 85),(R u37 Z1910 37),(R u57 Z2915 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1464 21),(R u37 Z2278 37),(R Z3237 u191 191)⟩,⟨(R u15 Z731 15),Z1641,(R Z2563 u178 178),Z3690⟩,⟨Z990,Z1811,(R u37 (R u21 Z2719 21) 37),Z4023⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1200 56),(R u112 Z2048 112),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z429 u137 137),Z1511,(R u14 Z2349 14),Z3317⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3872⟩,⟨(R Z1040 u92 92),Z1851,Z2796,Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R Z1256 u27 27),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨Z495,Z1544,(R u15 Z2402 15),Z3495⟩,⟨Z903,Z1751,Z2647,Z3917⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1892 101),Z2851,Z4080⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1336 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),(R Z3183 u190 190)⟩,⟨(R u15 (R u14 Z621 14) 15),(R u91 Z1586 91),(R u112 (R Z2482 u108 108) 112),Z3632⟩,⟨Z936,Z1774,Z2663,Z4001⟩,⟨(R u85 Z1111 85),(R u101 Z1932 101),(R u57 Z2919 57),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨(R u76 Z185 76),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2193 u44 44) u171 171),(R Z3206 u122 122)⟩,⟨(R u14 Z678 14),Z1606,(R u112 (R Z2487 u108 108) 112),Z3644⟩,⟨(R u91 Z967 91),Z1788,Z2676,Z4007⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1189 56),(R u101 Z1995 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z377 u136 136),(R u85 Z1487 85),(R u101 Z2304 101),Z3258⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1654 u92 92),Z2586,Z3774⟩,⟨(R (R Z1015 u28 28) u148 148),Z1819,(R u101 (R u85 Z2746 85) 101),Z4029⟩⟩,⟨⟨Z87,Z1216,Z2064,(R u57 Z3013 57)⟩,⟨(R Z455 u75 75),(R u14 Z1516 14),(R u112 Z2367 112),Z3323⟩,⟨(R u85 (R u65 Z862 65) 85),Z1724,Z2626,Z3903⟩,⟨(R u21 Z1057 21),(R Z1868 u108 108),Z2806,Z4066⟩⟩,⟨⟨Z151,(R u121 (R u91 Z1277 91) 121),(R (R Z2138 u44 44) u170 170),(R u121 Z3137 121)⟩,⟨(R Z510 u78 78),(R u15 Z1556 15),(R u112 Z2414 112),Z3505⟩,⟨Z921,Z1756,(R u60 (R u56 Z2652 56) 60),Z3987⟩,⟨(R u21 Z1081 21),(R u101 Z1901 101),(R u56 Z2869 56),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1145 21),(R u37 Z1959 37),(R (R u57 Z2929 57) u185 185)⟩,⟨Z289,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R Z2217 u108 108),Z3211⟩,⟨(R u14 Z689 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3661⟩,⟨(R u91 Z971 91),Z1798,(R (R Z2694 u120 120) u124 124),Z4015⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4148,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R u56 Z2017 56),(R u57 Z2951 57)⟩,⟨Z400,Z1500,Z2329,Z3262⟩,⟨(R u15 (R u14 Z780 14) 15),(R Z1658 u92 92),(R Z2592 u122 122),Z3823⟩,⟨Z1021,(R (R Z1839 u44 44) u164 164),(R u56 Z2766 56),Z4036⟩⟩,⟨⟨(R u1 Z92 1),Z1225,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨Z469,(R u14 Z1520 14),Z2382,Z3351⟩,⟨Z883,Z1729,Z2639,Z3907⟩,⟨(R u85 Z1062 85),(R u37 Z1875 37),(R u56 Z2814 56),Z4071⟩⟩,⟨⟨(R Z163 u12 12),Z1305,Z2148,(R u121 Z3150 121)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u15 Z1563 15),(R Z2434 u79 79),Z3524⟩,⟨Z925,Z1761,(R u60 Z2656 60),Z3992⟩,⟨(R u85 Z1103 85),(R u37 Z1907 37),(R (R u56 Z2882 56) u184 184),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u121 Z2938 121)⟩,⟨Z332,(R u21 Z1456 21),(R (R Z2221 u75 75) u108 108),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u15 Z725 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2551,Z3668⟩,⟨(R u91 Z982 91),Z1808,Z2700,Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 Z1197 56),(R Z2033 u48 48),(R u57 Z2955 57)⟩,⟨Z406,(R u14 Z1506 14),Z2346,(R u112 Z3300 112)⟩,⟨(R u112 (R u76 Z821 76) 112),(R u37 (R u1 Z1677 1) 37),Z2610,Z3868⟩,⟨(R Z1036 u92 92),Z1845,Z2770,Z4040⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨Z479,Z1537,Z2399,Z3488⟩,⟨Z898,Z1737,Z2644,Z3912⟩,⟨(R u85 Z1068 85),(R u101 Z1889 101),Z2832,Z4077⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1312 u28 28) u154 154),(R (R Z2166 u108 108) u122 122),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u91 Z1580 91),(R u112 Z2475 112),Z3560⟩,⟨Z930,Z1770,(R u56 Z2660 56),Z3996⟩,⟨(R u85 Z1107 85),(R u37 Z1911 37),(R u57 Z2916 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),(R Z1983 u167 167),(R u121 Z2942 121)⟩,⟨Z353,(R Z1470 u157 157),(R u37 Z2284 37),Z3240⟩,⟨(R u15 Z734 15),Z1646,(R Z2565 u178 178),Z3752⟩,⟨Z995,Z1813,(R u37 (R u21 Z2720 21) 37),Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 Z1201 56),Z2050,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z437 65),(R u14 Z1512 14),(R u112 Z2356 112),Z3318⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3898⟩,⟨(R Z1041 u92 92),Z1854,Z2797,Z4045⟩⟩,⟨⟨(R u65 Z127 65),(R u121 (R u91 Z1265 91) 121),Z2112,(R u57 Z3118 57)⟩,⟨(R u76 Z499 76),(R Z1547 u78 78),(R Z2403 u48 48),Z3496⟩,⟨Z904,Z1752,(R u56 Z2648 56),Z3981⟩,⟨Z1076,(R u101 Z1894 101),(R Z2855 u120 120),Z4081⟩⟩,⟨⟨Z180,(R (R Z1337 u92 92) u122 122),Z2170,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 (R u14 Z622 14) 15),Z1588,(R u112 (R Z2483 u108 108) 112),Z3633⟩,⟨Z943,Z1775,(R u60 (R u56 Z2664 56) 60),Z4002⟩,⟨(R u85 Z1112 85),(R u101 Z1933 101),(R u57 Z2921 57),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4113,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1141 21),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨(R u76 Z187 76),(R (R u91 Z1389 91) u92 92),(R (R Z2194 u44 44) u171 171),(R Z3207 u122 122)⟩,⟨(R u14 Z683 14),Z1609,Z2488,Z3645⟩,⟨Z968,Z1791,Z2677,Z4008⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,(R u101 Z1996 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z378 u136 136),(R u85 Z1490 85),(R u101 Z2307 101),Z3259⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1655 u92 92),(R Z2588 u122 122),Z3811⟩,⟨Z1016,Z1822,Z2753,Z4032⟩⟩,⟨⟨Z88,Z1219,(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨Z459,(R u14 Z1517 14),(R u112 Z2369 112),Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),Z1726,Z2627,Z3904⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1869 u108 108),(R u56 Z2811 56),Z4067⟩⟩,⟨⟨Z157,(R u121 Z1280 121),(R (R Z2140 u44 44) u170 170),(R u121 Z3138 121)⟩,⟨(R u15 Z525 15),Z1557,(R u112 Z2416 112),Z3506⟩,⟨Z922,Z1757,(R u56 Z2653 56),Z3988⟩,⟨(R u21 Z1082 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u121 Z2935 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u91 (R Z1393 u75 75) 91),(R (R Z2218 u75 75) u108 108),Z3231⟩,⟨(R u14 Z690 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3663⟩,⟨Z972,Z1799,(R (R Z2695 u120 120) u124 124),Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4149,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u56 Z2023 56),(R u57 Z2952 57)⟩,⟨Z401,Z1501,Z2335,Z3263⟩,⟨(R u15 Z785 15),Z1659,(R Z2593 u122 122),Z3825⟩,⟨Z1022,(R (R Z1842 u44 44) u164 164),(R u56 Z2767 56),Z4037⟩⟩,⟨⟨(R u1 Z101 1),(R Z1230 u120 120),(R u57 Z2080 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u14 Z476 14),Z1527,Z2394,Z3352⟩,⟨Z894,Z1732,Z2641,Z3908⟩,⟨(R u85 Z1064 85),(R u37 Z1879 37),(R u56 Z2815 56),Z4072⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z1309 u28 28) u154 154),Z2152,Z3158⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u15 Z1569 15),(R u112 Z2465 112),Z3525⟩,⟨Z927,Z1762,Z2657,Z3993⟩,⟨(R u85 Z1104 85),(R u37 Z1908 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨Z333,(R u21 Z1458 21),(R Z2222 u75 75),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u15 Z728 15),Z1634,Z2560,Z3670⟩,⟨Z985,Z1809,(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4159,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1198 56),(R u112 Z2042 112),(R u57 Z2956 57)⟩,⟨(R u1 Z408 1),Z1507,(R u14 Z2347 14),(R u112 Z3306 112)⟩,⟨(R u112 (R u76 Z822 76) 112),(R u37 (R u1 Z1678 1) 37),Z2613,Z3870⟩,⟨(R Z1037 u92 92),Z1847,Z2771,Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u76 Z488 76),Z1539,(R u15 Z2400 15),Z3489⟩,⟨Z899,Z1749,Z2645,Z3913⟩,⟨(R u85 Z1069 85),(R u101 Z1890 101),Z2849,Z4078⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1314 u28 28) u154 154),(R (R Z2167 u108 108) u122 122),(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1583,(R u112 Z2476 112),Z3609⟩,⟨Z932,Z1771,(R u60 Z2661 60),Z3997⟩,⟨(R u85 Z1108 85),(R u37 Z1912 37),(R u57 Z2917 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z359,(R u85 Z1475 85),(R u37 Z2287 37),Z3245⟩,⟨(R u15 Z735 15),Z1647,(R Z2567 u178 178),Z3756⟩,⟨(R (R Z1011 u28 28) u148 148),Z1814,(R u101 (R u85 Z2736 85) 101),Z4026⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1202 56),(R u112 Z2052 112),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z440 65),Z1513,(R u112 Z2358 112),Z3319⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),Z3899⟩,⟨(R u21 Z1044 21),Z1860,Z2798,Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),Z2117,(R u57 Z3124 57)⟩,⟨(R u76 Z500 76),(R Z1550 u78 78),(R u112 Z2409 112),Z3498⟩,⟨Z906,Z1753,(R u60 Z2649 60),Z3982⟩,⟨(R u21 Z1077 21),(R u101 Z1895 101),(R Z2856 u120 120),Z4082⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1338 u92 92) u122 122),Z2188,Z3200⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u91 Z1592 91),(R u112 (R Z2484 u108 108) 112),Z3635⟩,⟨Z946,Z1782,(R u60 (R u56 Z2665 56) 60),Z4003⟩,⟨(R u21 Z1130 21),(R u101 Z1934 101),(R u57 Z2922 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z1957,(R u57 Z2927 57)⟩,⟨Z190,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R Z2195 u44 44) u171 171),(R Z3209 u122 122)⟩,⟨(R u14 Z684 14),Z1620,(R u57 Z2490 57),Z3649⟩,⟨Z969,Z1796,Z2683,Z4013⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u56 Z1191 56),(R u101 Z1998 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z379 u136 136),(R u85 Z1493 85),(R u101 Z2320 101),Z3260⟩,⟨Z777,Z1656,(R Z2589 u122 122),Z3816⟩,⟨Z1018,Z1825,(R u56 Z2764 56),Z4033⟩⟩,⟨⟨(R u1 Z90 1),Z1220,(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨(R u14 Z465 14),Z1518,Z2372,Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),Z1727,Z2629,Z3905⟩,⟨(R u85 Z1060 85),(R Z1870 u108 108),(R u56 Z2812 56),Z4068⟩⟩,⟨⟨Z160,Z1288,(R (R Z2141 u44 44) u170 170),(R u121 Z3143 121)⟩,⟨(R u15 Z530 15),(R u15 Z1561 15),Z2420,Z3519⟩,⟨Z923,Z1758,(R u56 Z2654 56),Z3990⟩,⟨(R u21 Z1083 21),Z1905,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u121 Z2936 121)⟩,⟨(R u15 Z308 15),(R u21 Z1449 21),(R (R Z2219 u75 75) u108 108),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R u14 Z692 14) u142 142),(R (R Z1630 u64 64) u160 160),Z2547,Z3665⟩,⟨(R u91 Z980 91),Z1800,(R (R Z2698 u120 120) u124 124),Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1195 56),(R u56 Z2027 56),(R u57 Z2953 57)⟩,⟨Z403,(R u14 Z1503 14),(R u14 Z2336 14),(R u112 Z3293 112)⟩,⟨(R u14 Z791 14),(R u37 (R u1 Z1666 1) 37),Z2594,Z3854⟩,⟨Z1028,(R (R Z1843 u44 44) u164 164),(R u56 Z2768 56),Z4038⟩⟩,⟨⟨(R u1 Z102 1),(R Z1231 u120 120),(R u121 Z2093 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u14 Z477 14),Z1530,(R u15 Z2395 15),Z3357⟩,⟨Z896,Z1734,Z2642,Z3910⟩,⟨(R u85 Z1065 85),(R u37 Z1885 37),Z2823,Z4073⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1310 u28 28) u154 154),Z2161,Z3167⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u15 Z1573 15),(R u112 Z2470 112),Z3557⟩,⟨Z928,Z1763,(R u60 (R u56 Z2658 56) 60),Z3994⟩,⟨(R u85 Z1105 85),(R u37 Z1909 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u21 Z1462 21),Z2276,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z730 15),Z1640,(R Z2562 u178 178),Z3689⟩,⟨Z989,Z1810,(R u37 (R u21 Z2716 21) 37),Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,(R u112 Z2046 112),Z2999⟩,⟨(R u1 Z420 1),(R u14 Z1510 14),(R u14 Z2348 14),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u112 Z823 112),(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3871⟩,⟨(R Z1039 u92 92),Z1848,Z2778,Z4043⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R u76 Z489 76),Z1541,(R u15 Z2401 15),Z3491⟩,⟨Z901,Z1750,Z2646,Z3916⟩,⟨(R u85 Z1073 85),(R u101 Z1891 101),Z2850,Z4079⟩⟩,⟨⟨Z177,Z1331,(R Z2168 u122 122),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 (R u14 Z619 14) 15),(R u91 Z1584 91),(R u112 Z2477 112),Z3613⟩,⟨Z934,Z1773,(R u60 Z2662 60),Z3998⟩,⟨(R u85 Z1109 85),(R u37 Z1913 37),(R u57 Z2918 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1187,(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z371,(R u85 Z1481 85),(R u37 Z2290 37),Z3247⟩,⟨(R u15 Z736 15),Z1652,Z2579,Z3765⟩,⟨(R (R Z1013 u28 28) u148 148),Z1817,(R u101 (R u85 Z2742 85) 101),Z4027⟩⟩,⟨⟨(R u65 Z70 65),Z1213,(R u112 Z2055 112),(R u57 Z3010 57)⟩,⟨(R u65 Z441 65),(R u14 Z1514 14),Z2361,Z3321⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R Z2620 u179 179),Z3900⟩,⟨(R u21 Z1046 21),(R Z1865 u108 108),(R Z2802 u120 120),Z4049⟩⟩,⟨⟨(R Z139 u75 75),(R u121 Z1271 121),Z2124,Z3129⟩,⟨(R u76 Z501 76),(R Z1551 u78 78),(R u112 Z2411 112),Z3500⟩,⟨Z908,Z1754,Z2650,Z3983⟩,⟨(R u21 Z1078 21),(R u101 Z1896 101),(R u56 Z2862 56),Z4083⟩⟩,⟨⟨(R u76 Z182 76),(R Z1339 u122 122),(R (R Z2191 u44 44) u171 171),Z3204⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u91 Z1597 91),(R u112 Z2485 112),Z3639⟩,⟨(R Z957 u27 27),Z1785,(R u56 Z2666 56),Z4004⟩,⟨(R u21 Z1131 21),(R u101 Z1936 101),(R u57 Z2923 57),Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
