import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 1433773) (lf 1695949) (lf 140203773255855)) (node (node (lf 110512261177481) (lf 12885819456) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 14698602707) (lf 17114816731)) (node (node (lf 1237127) (lf 1925232) (lf 1237127) (lf 1237127)) (lf 12819325107) (lf 6241820749) (lf 3318163)) (node (lf 29140078338053) (lf 35738356162593) (lf 495453140528414790) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 13423149096) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 5167947789) (lf 2023669)) (node (node (lf 13892968591) (lf 917571) (lf 13892968591) (lf 13892968591)) (lf 12282405043) (lf 51682885550102) (lf 9445872513900345000124)) (node (lf 1270064576834265106) (lf 4362575917) (lf 69825498701911) (lf 3326235)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 7449747535) (lf 16980582645)) (node (node (lf 3422740499) (lf 17047289982) (lf 3422740499) (lf 3422740499)) (lf 1098981675319574676) (lf 15101239497) (lf 141304358887615)) (node (lf 855771900466610318) (lf 1135011022429913260) (lf 53332690051153) (lf 3244331)) (node (lf 127005338427527) (lf 13758931077) (lf 909419) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 62128917192783) (lf 16577781943)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 1107989974220161190) (lf 14967087323) (lf 141304224751841)) (node (lf 15101075617) (lf 12953575607) (lf 1892579) (lf 3227973)) (node (lf 128104984289447) (lf 8486430125394151096454) (lf 139104127393965) (lf 12215148598)))) (node (node (node (node (lf 155655) (lf 1335408) (lf 155655) (lf 155655)) (lf 1433763) (lf 1695939) (lf 62129856946257)) (node (node (lf 9887797121270329483268) (lf 1638467) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390276241) (lf 51132995510293) (lf 2072701)) (node (node (lf 14429642887) (lf 16913358972) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 139103322218709) (lf 3326217)) (node (lf 95119098552453) (lf 35738289045536) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 14832771277) (lf 2007219)) (node (node (lf 2951623176328392572936) (lf 16913031292) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12282388627) (lf 14967038103) (lf 2089087)) (node (lf 2214813717) (lf 68723570810925) (lf 12913288357932669026382) (lf 3227941)) (node (lf 56628540203047) (lf 581699) (lf 16712016103) (lf 3162491))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 7449862223) (lf 16980549845)) (node (node (lf 14161191059) (lf 14227955796) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 2040021) (lf 9445881521099734106334)) (node (lf 999903581619536014) (lf 35738356211759) (lf 53332622934096) (lf 3178801)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 1958123) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 12396644407632502292496) (lf 17249018089)) (node (node (lf 12147925125) (lf 15772418144) (lf 12147925125) (lf 12147925125)) (lf 9076653868811560468630) (lf 53332555817045) (lf 1157564759124410592)) (node (lf 1335331) (lf 17114341567) (lf 15906414757) (lf 3211591)) (node (lf 1044931881915957412) (lf 14027399365) (lf 62129856897103) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 1925339) (lf 508967238281003056)) (node (node (lf 112161729912964) (lf 14362001475) (lf 112161729912964) (lf 112161729912964)) (lf 797232803100295312) (lf 50583239688212) (lf 68727664771132)) (node (node (lf 14429905047) (lf 16912449648) (lf 14429905047) (lf 14429905047)) (lf 4362575931) (lf 1135030266232520916) (lf 3244303)) (node (lf 11342749829) (lf 141300197744817) (lf 135805189808295) (lf 3228003))) (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 13758931085) (lf 2023603)) (node (node (lf 6493974569610265067656) (lf 14362935382) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661720085) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 6241394709) (lf 139101174472891) (lf 15101321423) (lf 3162407)) (node (lf 88859811120685952352403462) (lf 1728707) (lf 128108608430249) (lf 3309947))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 14966972615) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 2040009) (lf 9445881518900173848766)) (node (lf 6509830161) (lf 69823216672815) (lf 53332488618016) (lf 3227955)) (node (lf 22542605918217) (lf 12027736546106338197510) (lf 68727060930637) (lf 136349106503696))) (node (node (node (lf 13490004103) (lf 13087801408) (lf 13490004103) (lf 13490004103)) (lf 35737416605713) (lf 114912724066449) (lf 8389615707)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 8254890043) (lf 6241869909) (lf 3162371)) (node (lf 811043) (lf 12819292335) (lf 1099005867595432100) (lf 3342663)) (node (lf 1044931881915941000) (lf 15638012041) (lf 69826438291535) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 6241787981) (lf 1007715)) (node (node (lf 13892722831) (lf 15436636262) (lf 13892722831) (lf 13892722831)) (lf 3557187603) (lf 52232641372183) (lf 141304224653501)) (node (node (lf 1319061) (lf 139654889193596) (lf 1319061) (lf 1319061)) (lf 8389107771) (lf 1826911) (lf 3293463)) (node (lf 12148056197) (lf 141300197630113) (lf 9076843046387410583718) (lf 3309933))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 1925320) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988905898004) (lf 1843415) (lf 141304358985967)) (node (lf 270233571573268492) (lf 139101174472877) (lf 17114587351) (lf 3309863)) (node (lf 100616656707719) (lf 13758963909) (lf 136904835670185) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 13423263798) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 14966972559) (lf 17114783975)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 34088551759894) (lf 8255152219) (lf 141304359002305)) (node (lf 1319057) (lf 106115691405495) (lf 17248821457) (lf 3277119)) (node (lf 468400752277372936) (lf 127008023109831) (lf 13429788191944845393964) (lf 11275624488))) (node (node (node (lf 13490004101) (lf 123158187999296) (lf 13490004101) (lf 13490004101)) (lf 62125695639569) (lf 1008921229322158224) (lf 8255135803)) (node (node (lf 1252047976952643590) (lf 136354877866086) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 8254873627) (lf 68725987057741) (lf 3227907)) (node (lf 1859747) (lf 9371810785588751548590) (lf 61029942616135) (lf 3260747)) (node (lf 483375) (lf 745551) (lf 110621361574202983892762670) (lf 15033172003))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 1417379) (lf 1679555) (lf 1076488969238724782)) (node (node (lf 13490266249) (lf 136352327729216) (lf 13490266249) (lf 13490266249)) (lf 97318524493969) (lf 14698569875) (lf 17114816699)) (node (node (lf 1499287) (lf 16643981419) (lf 1499287) (lf 1499287)) (lf 12819325083) (lf 8389369941) (lf 3326211)) (node (lf 10773096719422698307588) (lf 292768064666468384) (lf 495453140528414758) (lf 3162463))) (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 7315628109) (lf 2056437)) (node (node (lf 927837190414786694) (lf 1597552) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840499) (lf 14967038163) (lf 9445872513899808129212)) (node (lf 12550627475) (lf 68723839311917) (lf 69825498701903) (lf 3211553)) (node (lf 30239321546759) (lf 1153027620231053472) (lf 62129454243881) (lf 3309935))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 6375989319) (lf 2040053)) (node (node (lf 225194276496244755) (lf 117661971955796) (lf 225194276496244755) (lf 225194276496244755)) (lf 1098977826827436180) (lf 1843413) (lf 141304358756543)) (node (lf 999887088542466190) (lf 1564735) (lf 53332690051105) (lf 3260715)) (node (lf 127005875298439) (lf 14295801989) (lf 876643) (lf 13422952464))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 62128917192781) (lf 16577650871)) (node (node (lf 12147925139) (lf 139652339056726) (lf 12147925139) (lf 12147925139)) (lf 1107989974220161174) (lf 14967070875) (lf 141304224751809)) (node (lf 12953329809) (lf 140200686117047) (lf 15906660517) (lf 3293509)) (node (lf 97318121808009) (lf 13490512069) (lf 1135037413930401964) (lf 12885426211)))) (node (node (node (node (lf 286727) (lf 16643981347) (lf 286727) (lf 286727)) (lf 1532079) (lf 1794255) (lf 62129856946225)) (node (node (lf 95117487743109) (lf 1638595) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 6174711876) (lf 68726792364093)) (node (node (lf 14429905047) (lf 17046683755) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3178765)) (node (lf 11611218085) (lf 35738154827808) (lf 128108608413863) (lf 3342687))) (node (node (node (lf 4630618117) (lf 11275165736) (lf 4630618117) (lf 4630618117)) (lf 11879686285) (lf 14027432077) (lf 2056439)) (node (node (lf 2951695233922430500872) (lf 17046683715) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12550824083) (lf 16577650887) (lf 69827243663455)) (node (lf 4093911067) (lf 8389107765) (lf 140202833862875) (lf 3260709)) (node (lf 56628540137479) (lf 811075) (lf 15638257865) (lf 3187075))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 4058707078566841466894) (lf 16980549813)) (node (node (lf 14161207443) (lf 15772319828) (lf 14161207443) (lf 14161207443)) (lf 34638307680295) (lf 16711950537) (lf 9445881521099734106302)) (node (lf 999903581216882830) (lf 69823350956087) (lf 436900847076114464) (lf 3211569)) (node (lf 8486322024707295297670) (lf 56630151012359) (lf 1925347) (lf 9664552976))) (node (node (node (lf 1188959098322862084) (lf 138550679928886) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416605737) (lf 12396716465226540220432) (lf 1153058410315284712)) (node (node (lf 14295408773) (lf 15033303136) (lf 14295408773) (lf 14295408773)) (lf 1531963) (lf 68725987057755) (lf 1157564759124213952)) (node (lf 303139) (lf 12819325111) (lf 1099008067021586628) (lf 3227975)) (node (lf 8560081976655523119240) (lf 15638012101) (lf 62129856897071) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 4169459615997977296944)) (node (node (lf 1216014783430647814) (lf 14362894422) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1466419) (lf 14832804037) (lf 563017030879117372)) (node (node (lf 118209782145159) (lf 17046683760) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311931) (lf 1135030266232520908) (lf 3211543)) (node (lf 99517413499013) (lf 106115557105825) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 15906611405) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 15034024032) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012708) (lf 16711868629) (lf 69827176546366)) (node (lf 6241624097) (lf 139100906021045) (lf 17114603743) (lf 3211559)) (node (lf 100617059377319) (lf 1859779) (lf 16712016073) (lf 3342715))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 16040714439) (lf 17114800375)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 34088551858214) (lf 1117015867253227720) (lf 9408965512754617893054)) (node (lf 6510092321) (lf 11732417495893935570990) (lf 15101321437) (lf 3277107)) (node (lf 26940786663433) (lf 127007486189767) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 110512261111943) (lf 13423345728) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 123709085556881) (lf 8389615675)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 4228341811) (lf 53332555767885) (lf 3187075)) (node (lf 1351843) (lf 140200551833775) (lf 1099008066618687652) (lf 3162443)) (node (lf 385069) (lf 647245) (lf 69826438291503) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 105564391079976) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 7315529805) (lf 1007667)) (node (node (lf 113811198713999) (lf 876611) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 6308945990) (lf 139104127525053)) (node (lf 1220745) (lf 35738221977645) (lf 53332690034775) (lf 3326231)) (node (lf 6641602578041397330052) (lf 869299194305052832) (lf 9076870068535266164902) (lf 3342701))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 1695823) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 1638512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 16711868617) (lf 141304358985919)) (node (lf 414364153214615564) (lf 139100905971885) (lf 17114587343) (lf 3326247)) (node (lf 127005875314855) (lf 14295834821) (lf 1117020816129196200) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 116560447045686) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 16040714383) (lf 17114783959)) (node (node (lf 3556941829) (lf 15772336214) (lf 3556941829) (lf 3556941829)) (lf 105015642841255) (lf 8255168603) (lf 141304358969569)) (node (lf 1581217) (lf 12953575611) (lf 9445746397716005126304) (lf 3326271)) (node (lf 468400752277356552) (lf 127008023044231) (lf 16980484301) (lf 12080021539))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446929) (lf 1008921229187940496) (lf 114248139091603012690067514)) (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (lf 12819341499) (lf 6510321741) (lf 3252619)) (node (lf 1351717) (lf 1581121) (lf 61029808365639) (lf 3293515)) (node (lf 876591) (lf 876623) (lf 140203773452495) (lf 15033720928))))) (node (node (node (node (node (lf 286725) (lf 1925283) (lf 286725) (lf 286725)) (lf 1532077) (lf 1794253) (lf 1144045712696787118)) (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783057) (lf 8043744303020015894674) (lf 16846119099)) (node (node (lf 1761431) (lf 16644923512) (lf 1761431) (lf 1761431)) (lf 16845889723) (lf 139103322218715) (lf 3350935)) (node (lf 10773132750418740527108) (lf 35738289143856) (lf 468430992672604198) (lf 3211615))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 3984766962290204639244) (lf 7315496973) (lf 2007267)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 14967038151) (lf 9335178535360133824700)) (node (lf 14698373275) (lf 8389140541) (lf 69825364451415) (lf 3178789)) (node (lf 56628540153895) (lf 1153027620096835744) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 7449731143) (lf 16712114357)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 9002857884217955877012) (lf 16711852233) (lf 140204578824415)) (node (lf 999903581619568790) (lf 35738356244535) (lf 53332689952801) (lf 3309867)) (node (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 1007723) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 53331750395921) (lf 2039929)) (node (node (lf 14295408787) (lf 126458870415456) (lf 14295408787) (lf 14295408787)) (lf 1107986125593821334) (lf 14698569883) (lf 141304224555201)) (node (lf 15101075617) (lf 12953575599) (lf 15906709669) (lf 3342661)) (node (lf 128104447385737) (lf 15638012103) (lf 1957999) (lf 12886237248)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 1925327) (lf 62129722695729)) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (lf 106114751733905) (lf 6174711828) (lf 68727664902236)) (node (node (lf 118209782145171) (lf 17047576702) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 139103053717709) (lf 3326221)) (node (lf 99517145063557) (lf 106115691421873) (lf 127008828350631) (lf 3162467))) (node (node (node (lf 2483200005) (lf 15771959336) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 14832738501) (lf 2023651)) (node (node (lf 2951695242168969052172) (lf 17047249022) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 6863008549520194945170) (lf 14430036119) (lf 69827243532351)) (node (lf 6241624091) (lf 8389107757) (lf 140202833862871) (lf 3309861)) (node (lf 88858040197222780681601030) (lf 1614019) (lf 15638257833) (lf 3195259))) (node (node (node (lf 4764803079) (lf 12080513076) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 14966989007) (lf 2007253)) (node (node (lf 12013756563) (lf 14227996756) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 1843401) (lf 9445881521099733975230)) (node (lf 1318945) (lf 69823350956079) (lf 53332622934048) (lf 3309873)) (node (lf 1384489) (lf 56630687883271) (lf 2056427) (lf 15771762704))) (node (node (node (lf 9731907719) (lf 139650191573046) (lf 9731907719) (lf 9731907719)) (lf 26941055115281) (lf 114912858284177) (lf 2056315)) (node (node (lf 14295670933) (lf 136354475212896) (lf 14295670933) (lf 14295670933)) (lf 4228358203) (lf 6510321755) (lf 1157564758855778496)) (node (lf 319523) (lf 140200551866551) (lf 1099008067021586596) (lf 3260743)) (node (lf 1044928033423917192) (lf 13490495625) (lf 69826572574799) (lf 1638435)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1679437) (lf 508967238012370992)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 3691421747) (lf 9003002017000365523092) (lf 68726725247036)) (node (node (lf 1237141) (lf 138555109113976) (lf 1237141) (lf 1237141)) (lf 4094124085) (lf 1135028616763703500) (lf 3227927)) (node (lf 12148121765) (lf 141300197728433) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 14832738445) (lf 2056403)) (node (node (lf 7674638247921714299016) (lf 15436677222) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012692) (lf 1761493) (lf 69827176415294)) (node (lf 6241296397) (lf 106115557138605) (lf 140202699612375) (lf 3227943)) (node (lf 96218610196615) (lf 1613893) (lf 16712016041) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 13893165199) (lf 16712130791)) (node (node (lf 3556941843) (lf 123159664394326) (lf 3556941843) (lf 3556941843)) (lf 34088551858198) (lf 1794139) (lf 141304359002361)) (node (lf 53330676293649) (lf 11732696719620923932718) (lf 15101321425) (lf 3309875)) (node (lf 468400752277372964) (lf 127008023060679) (lf 62129722466349) (lf 139647641436176))) (node (node (node (lf 9731907717) (lf 116561118134336) (lf 9731907717) (lf 9731907717)) (lf 35737416572945) (lf 1008921229322191048) (lf 8523833435)) (node (node (lf 47832446984199) (lf 15772467302) (lf 47832446984199) (lf 47832446984199)) (lf 4228341787) (lf 68725987057749) (lf 3195139)) (node (lf 1368227) (lf 17114325175) (lf 1099008067021340836) (lf 3195211)) (node (lf 483373) (lf 745549) (lf 110620845065368920025317422) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 6241755205) (lf 811059)) (node (node (lf 11745222791) (lf 1925187) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 6308945942) (lf 9445872513900345131228)) (node (lf 87970997764232) (lf 4362575925) (lf 69825498701915) (lf 3244315)) (node (lf 1368103) (lf 1153027620231151792) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 5436465223) (lf 1728691)) (node (node (lf 1543675923) (lf 16644636792) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 1761481) (lf 141304358953199)) (node (lf 414364153214566412) (lf 864795044787683500) (lf 9371954918371161194702) (lf 3162411)) (node (lf 127004935774343) (lf 13490495621) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 17114783927)) (node (node (lf 5704425477) (lf 14362214486) (lf 5704425477) (lf 5704425477)) (lf 100617327796375) (lf 8255135771) (lf 141304358969537)) (node (lf 1843361) (lf 140200686117051) (lf 1859683) (lf 3350935)) (node (lf 97318121824421) (lf 8486466157489772093634) (lf 16980484269) (lf 12080930868))) (node (node (node (lf 11342585993) (lf 12885778496) (lf 11342585993) (lf 11342585993)) (lf 91880723694654925561987088) (lf 14698586323) (lf 17114833147)) (node (node (lf 12282159251) (lf 139653412798566) (lf 12282159251) (lf 12282159251)) (lf 12685107355) (lf 8389402717) (lf 3260675)) (node (lf 29140078370853) (lf 35738356260913) (lf 56631493189671) (lf 3342667)) (node (lf 876603) (lf 876635) (lf 140203773452463) (lf 15435874339))))) (node (node (node (node (node (lf 548869) (lf 917539) (lf 548869) (lf 548869)) (lf 1925293) (lf 1925325) (lf 62129856946281)) (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 12282159239) (lf 16912449643) (lf 12282159239) (lf 12282159239)) (lf 12550824091) (lf 139103053766869) (lf 3178761)) (node (lf 99517413531813) (lf 35738289143840) (lf 495453140528185382) (lf 3277151))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 14027432133) (lf 2007251)) (node (node (lf 26940249612297) (lf 16644595832) (lf 26940249612297) (lf 26940249612297)) (lf 12550856883) (lf 16577716439) (lf 9445872510601273245884)) (node (lf 119859250946194) (lf 4094074925) (lf 69825364418639) (lf 3195173)) (node (lf 56627600613383) (lf 565315) (lf 66528037642281) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 5302181903) (lf 2072821)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 1098981675319459988) (lf 1745097) (lf 140204578824383)) (node (lf 999903581619568782) (lf 69823350956091) (lf 53332555735073) (lf 3326251)) (node (lf 8486322024707362447522) (lf 1630279) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 12214730806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 62128917192721) (lf 17249018101)) (node (node (lf 117110136283283) (lf 15033262176) (lf 117110136283283) (lf 117110136283283)) (lf 1107989974220062870) (lf 1810525) (lf 141303956119745)) (node (lf 123708011454609) (lf 140200686117039) (lf 15637979301) (lf 3162439)) (node (lf 792726454291169416) (lf 13490512009) (lf 69826572574823) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 1794243) (lf 508967238281003088)) (node (node (lf 94567664820356) (lf 14228676692) (lf 94567664820356) (lf 94567664820356)) (lf 864788446912544936) (lf 5704810516) (lf 68727664902204)) (node (node (lf 12282159239) (lf 16643981424) (lf 12282159239) (lf 12282159239)) (lf 35738222026805) (lf 1008927827197329612) (lf 3211535)) (node (lf 12148088997) (lf 141300197744829) (lf 131407143297191) (lf 3195235))) (node (node (node (lf 4630683653) (lf 11275206696) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 15906480325) (lf 2023635)) (node (node (lf 97316511015049) (lf 14228717652) (lf 97316511015049) (lf 97316511015049)) (lf 1482805) (lf 122609976533143) (lf 69826438225983)) (node (lf 4093911061) (lf 106115557187765) (lf 140202833862863) (lf 3326245)) (node (lf 88859811084653856798556166) (lf 1630403) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 16040730831) (lf 2007221)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 2040033) (lf 9445881521099197104318)) (node (lf 4362346513) (lf 69823216705591) (lf 53332622835744) (lf 3326257)) (node (lf 26940786663461) (lf 12027664488512300269574) (lf 1941613) (lf 9664593936))) (node (node (node (lf 11342520455) (lf 12885450816) (lf 11342520455) (lf 11342520455)) (lf 62125695672361) (lf 123709085573265) (lf 8523849851)) (node (node (lf 954862087049461892) (lf 138553498501216) (lf 954862087049461892) (lf 954862087049461892)) (lf 4094124083) (lf 68725718605909) (lf 1157563659344150720)) (node (lf 417827) (lf 17114325179) (lf 1062977070576468132) (lf 3293511)) (node (lf 1044931881915957384) (lf 15638077641) (lf 69826572574767) (lf 1638563)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 5436448837) (lf 508966138500743216)) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 3959857203) (lf 1761367) (lf 141304224768237)) (node (node (lf 1319063) (lf 139654620758136) (lf 1319063) (lf 1319063)) (lf 68723570860085) (lf 1135030266232471756) (lf 3277079)) (node (lf 11611185285) (lf 141300197728417) (lf 8781695141208057757862) (lf 3195245))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 15906480269) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 1638507) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140413874196) (lf 15101255881) (lf 69826371108926)) (node (lf 6241624085) (lf 139101174472885) (lf 17114587355) (lf 3260711)) (node (lf 127005338443943) (lf 1459208065340948484) (lf 15638012073) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 16040845519) (lf 16712130743)) (node (node (lf 5704425491) (lf 126458199326806) (lf 5704425491) (lf 5704425491)) (lf 30239925518358) (lf 6376104027) (lf 141304359002337)) (node (lf 1297089473536073744) (lf 11732696719070832541742) (lf 17248821471) (lf 3211583)) (node (lf 468396903785332744) (lf 127007083520135) (lf 13429734148749316948012) (lf 11274616867))) (node (node (node (lf 11342520453) (lf 117660629778496) (lf 11342520453) (lf 11342520453)) (lf 62126769446953) (lf 941365585509941392) (lf 8523833403)) (node (node (lf 1252030384766599174) (lf 15435956326) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 8254906427) (lf 6510321749) (lf 3219847)) (node (lf 1466531) (lf 17114325167) (lf 1892455) (lf 3244363)) (node (lf 385059) (lf 876621) (lf 110621361578709332567638062) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 7315497029) (lf 8188084274)) (node (node (lf 13892706439) (lf 1925315) (lf 13892706439) (lf 13892706439)) (lf 92484965266054652776169490) (lf 5839044630) (lf 9445872513900345131196)) (node (lf 1269787) (lf 68723839311925) (lf 53332690001999) (lf 3277083)) (node (lf 30239724216359) (lf 1153027620231151776) (lf 1908841) (lf 3260783))) (node (node (node (lf 13221601413) (lf 13423247412) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 6376005711) (lf 9224480056518695862450)) (node (node (lf 3422724115) (lf 16913072252) (lf 3422724115) (lf 3422724115)) (lf 1098981675319574692) (lf 2040023) (lf 141304358887647)) (node (lf 12819030159) (lf 1135012671898730668) (lf 1843297) (lf 3195179)) (node (lf 127005875364007) (lf 14295867589) (lf 893035) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 1712209) (lf 16577781975)) (node (node (lf 5704687637) (lf 136353804124246) (lf 5704687637) (lf 5704687637)) (lf 855784546461073558) (lf 549490837760466970) (lf 141304358772929)) (node (lf 12953329809) (lf 106115691372719) (lf 13060772241828601151522) (lf 3178821)) (node (lf 128104447402149) (lf 7896134315035445444742) (lf 15906480301) (lf 12214255651))) (node (node (node (lf 13490069641) (lf 15772155968) (lf 13490069641) (lf 13490069641)) (lf 91882494649641645491191824) (lf 14295916691) (lf 16980598971)) (node (node (lf 14429642899) (lf 917611) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 68725718556749) (lf 3293443)) (node (lf 29139809902597) (lf 35738356260897) (lf 61029808136231) (lf 3178833)) (node (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 131407143362735) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ea48dc3ef08e9 0x1684433467b8b8a 0x18c4173491d90c2 0x18a416342df85be) (w 0xa8417142bd857a 0x247e33786b485cf 0xd761ae83670425 0x1a8e35386230d45)) (q (w 0x15be2b786250ae9 0xd442bac19f05a5 0x1c943a0818303fe 0x1bc437c86f30df6) (w 0x96c05146a7801a 0x18c431d85949243 0x24962f386b29247 0xb52493c61b05a9))) (q (q (w 0x19f434e4929852a 0x3a4010492b8c92 0x404010492d81c6 0xa9c093492f81f6) (w 0x1e8439b49318552 0x23bc0b088848e6f 0xd6c1b282129267 0x24d60c781ec86b7)) (q (w 0x132449bc4d1115d 0x22f426388ce9273 0x133c459493b9272 0x133445e493d89a2) (w 0x250649e88ed127f 0x250e41f84c71081 0x251633e86d90d41 0x251e36e86d51109)))) (q (q (q (w 0x251c48c86e3110d 0x25263d78774928f 0x404983ff0e1e 0xda40a04007800e) (w 0x208c26188269297 0x253e33e86a0929b 0x254619b864b1289 0x1b5c33e833b0d41)) (q (w 0x255626388c492a7 0x130c45749579166 0x256e4ab8959899a 0x23524aec5a10c29) (w 0x22c24afc8b3097a 0x257c4b0c4b9099a 0x245c36c888292bf 0xb7a4b1c947122a))) (q (q (w 0xdd4171496586ea 0x131c43a49678cba 0xf542cc496990e6 0x137417c812092d7) (w 0x221c4b3885485f3 0x252e0ad894a89bb 0x25b643984cd10f1 0x25be46084cd11e1)) (q (w 0x216a4b8c67d0d3d 0x1ad24b9c859098e 0x1b5c4a749758696 0x25e638980f692ef) (w 0x84a4bdc6310581 0x1344427497d850e 0xa5415b497f907e 0x139c2e786a49303))))) (q (q (q (q (w 0x22bc076883e9307 0x19143208850930b 0x213c07688ce930f 0x1c0638087189313) (w 0x1c6642980ed11a5 0x262e42680ed1199 0xffc3a287890ef5 0x1904427498d83fe)) (q (w 0xa94160498f8c96 0x111c24d40e781ce 0x264e19b86a09323 0x26560ad83690745) (w 0x1d1e0ff87050e8d 0xb7a4cbc65d05c5 0x266e1b089998372 0xe724cec3690291))) (q (q (w 0x267e19b818706ba 0x84a4d0c2a905c5 0xd0c1c449a38cfe 0x1c563d38714934b) (w 0xb024d3c62905c9 0x1c1438d49a98542 0x84a4d5c0f70e37 0x229c01049ad844e)) (q (w 0x134446f48a7901a 0x12fc45849af897a 0xb7a4d8c9af117a 0xdb410949b38366) (w 0x194c36a866a936b 0x21140b28838936f 0x5cc0ba81ec9373 0x26f629981489377)))) (q (q (q (w 0xb924dfc6750d69 0x4724e0c62f0c7a 0x197417249c382b6 0x1d163a281fe938b) (w 0x26760b085331339 0x24ba4e3c28103dd 0x272608287f71126 0x24be44787f3125d)) (q (w 0x1f844e5c66305c9 0x1a424e6c17502ee 0x274627e89cf8656 0xc7447086e310ed) (w 0x5341c549d38656 0x275e337869093ab 0x275a4ecc34b05a5 0xa5415949db863e))) (q (q (w 0x277e21785e293bb 0x11444f0c4e30a79 0x15c24f1c1490282 0x34c15c49e58776) (w 0x27a619582b293cf 0x126a4f5c61b0d21 0x25243ce49ed8a42 0x15b24a4c5f507fe)) (q (w 0xe2a4f7c1d502f6 0x186c4ba49f1864a 0xe2a4fac9d913e7 0xa5416949f7863a) (w 0x27ee33e86c893f3 0x343a087a70df1 0x15c411985e293fb 0x8cc0f849ff8ad6)))))) (q (q (q (q (q (w 0x18fa500c5e3045a 0xcec1094a038d0e 0x281e1608a058666 0x2d2504c03103ad) (w 0x1bdc4bc4a0b8122 0x1b4a37bc00d0dea 0x1aec1714a0d8c6e 0xb4a35dc2a90c7e)) (q (w 0x13f42a84a0f8686 0x284e093814a9423 0x27fa50ac19d05ad 0xa841614a178786) (w 0x286e1da848a9433 0x15b250ec5db0ad5 0x19fc31f4a1f8bb6 0xc341604a218556))) (q (q (w 0x28960ca82be9447 0xde2513c18f0ad9 0x28a60a481430606 0x342381c7050e05) (w 0x8b44ef40d1854a 0x63c2b681f10ae2 0xdac11782128e0b 0xa8417382c30582)) (q (w 0x28ae153863e93bf 0xeda516c36105c5 0x1dcc517c6f30ebe 0x19b435a4a3187fe) (w 0xa9c1094a338686 0x28de337868c946b 0x123251cc34b13f1 0x28f627b8a3b81be)))) (q (q (q (w 0xe2a51fc61b05a5 0x97c1c54a4184ee 0x2916321866a9487 0x84a523c31f0715) (w 0xa5416b4a498d06 0x29362e9868e9497 0x153a527ca3910e9 0x19143354a5188ce)) (q (w 0x1bec37c800c94a7 0x1bee321856a8df3 0x1a3252aca1b0ae1 0x7742b74a57883e) (w 0x6fc51a82e294b3 0xa8415f4a5b82ea 0xc16182863e94bb 0x84a52fc2a50041))) (q (q (w 0x27f40ff4a61836e 0xb040cc8a5e93fb 0x65452e4a63857a 0xe421783c494cb) (w 0x63c382856d0ae2 0x186c15a4a678c8a 0x29ae14a82b494d3 0x1d040ff4a6d863e)) (q (w 0x1dde3bb83fe8e83 0x297a537c32f0425 0x297e16382c1031a 0x71431b82530da5) (w 0x29ce02082c094e3 0xab253ac22f0581 0x119c3e140cd819a 0x29e62ee856c94ef))))) (q (q (q (q (w 0x3253dc61b0d69 0x1232379c6f30de2 0x28bc3784a7d89ee 0x13dc2a646f1801a) (w 0x29fe1b186ca945f 0x8406480c50d75 0xa8452e82c10082 0x29262e68a488d77)) (q (w 0x1b4a540c4f50a99 0x120c31f4a838a6e 0x2a1e0af839a950b 0x1dd43d7875706a5) (w 0x27b44a34a8987fe 0x2a2e51c885c928f 0x1b2a546c9ed10a5 0x1a5c5154a8f8cfa))) (q (q (w 0x31c0934a918426 0x7141508a069527 0x19145314a0782ea 0x144e289849494c7) (w 0x1b4a54ac5210a99 0x27ac15a4a9786ea 0x2a6614982b493d7 0x15b254dc0f105ad)) (q (w 0xcac15a4a9d83ba 0x2a861b089e2953f 0x522551c66f13a1 0x34c24a4aa581e2) (w 0x20942908834954f 0x11fc154863e9553 0x2aae1b786d288ff 0x214442186d51519)))) (q (q (q (w 0x2302546c4bf078e 0x134433289b113da 0x298a556c3c70daa 0x714100820b067e) (w 0x299c1bd8175125a 0x1941d783c7128e 0x12124a3c58d0b16 0xbfc173863f01fa)) (q (w 0xb04117821305f6 0x251c15081bf1432 0x2a344968aad11c2 0x13441ef840d0816) (w 0xebc32a8175097e 0x13244c3858d00ca 0x261c2c586550cd6 0x251e067848485ff))) (q (q (w 0x15b453c84851521 0x298e1e280450022 0xa9c00884850c7d 0x1a5c2ee82130336) (w 0x22fc531856b0ae2 0x10040df82af02ea 0xebc1ef86430816 0x6ec2c684bf00ca)) (q (w 0x29142c5865505fe 0xf7a34bc58b0caa 0x134434b840d097e 0x1a5e03283af0992) (w 0x67454583c713d9 0x1a5e25f869705fe 0x2e405b80750121 0x21da533c15914c7))))))) (q (q (q (q (q (q (w 0x1a5c33586e313da 0x12fc2c583c70caa 0x132451e88d28d2f 0x19ac36a82ff1517) (w 0x1a5e2c586550d2e 0x2a3624f85191549 0x1a5c51e84c911a1 0x11440a442ff85fe)) (q (w 0xbfe32182fe8d2f 0xcac548c0df0569 0x2ab6069848c954b 0x273e17f84f5139d) (w 0x33434389470c7d 0xebc4f181430606 0x2abe26883de928f 0x19bc4e74ab188a2))) (q (q (w 0x2a8443a49cf85fe 0x13f42a6814d02a6 0x12fc26883df08aa 0x14fc03283af0992) (w 0x56c5274aa185fe 0xf7c2058455128e 0x232c42d84bf09a2 0xebc0ba819d0992)) (q (w 0x251e157853f00ca 0x1941d784bf155d 0x1954550894708a2 0xbfc32186890b1a) (w 0x12fc4614947939e 0x251c2908a4f8992 0xab45014947939e 0xc24183863e939f)))) (q (q (q (w 0x51c18083049407 0x3ec24289cf1406 0xf7c20584550206 0x132425f84d1022e) (w 0x1941d7865502ea 0xabc17f86890b1a 0x2ac208bc9470c86 0xc0603283af095e)) (q (w 0x45c2068105155d 0x1941d789470602 0x174c194868e822f 0x45e08b8a8a8603) (w 0x1a0c0e2836d0da5 0x2aaa182c1750416 0x1dc010436d8d06 0x251e12a80a2895f))) (q (q (w 0x21d24e7c4670a91 0x28f408b86dd0992 0xebc22a8aae9517 0x9ec1c54aa180ca) (w 0x49a555c1590f8a 0x2abe0a4814701f6 0x54c4fc83431556 0x233426883df0816)) (q (w 0x1941d7819d0992 0x1954550836d063e 0x2a2c51e81170b1e 0x28344b34a8b85fe) (w 0x132442d810306ea 0x45c545858f0caa 0x1941d78ab1147a 0x5542a84117897e))))) (q (q (q (q (w 0x2a2e268883e941b 0x119c2a84117822e 0xe3c52f81c49543 0xebc0ba825306c2) (w 0x280c0934aab80ca 0x51c0a480fb090a 0x14fc375815b1556 0x5d449684c90d12)) (q (w 0x1154228840b0c8a 0x1941d784d107be 0x29be19a8a6e9557 0x195408b858d1555) (w 0xcfa555c2ff097e 0x1aec1828ab1845e 0x19540ba81bb1432 0x163c2c68065075e))) (q (q (w 0xb0a182c6dd0c8a 0x1a2419f458d8332 0xa94257436d86da 0x8a40e282c303e2) (w 0x24b41b68201045e 0x29c4160422f82ea 0x1b74182822f14be 0xbfc344858f1556)) (q (w 0x11443228175125a 0x162c08b84d107be 0x19425f83af0caa 0x804105833e822f) (w 0xbfe2e78694845f 0x2912182c1510a99 0x45e08b858b0caa 0x23c21b6c5ef0d61)))) (q (q (q (w 0x5ec15c44af899e 0x10bc2b6458b8ae2 0x24b608b893c8d77 0x1a4252fc10305c5) (w 0x2aae1958a718a06 0x37c559c5030919 0xe7c1428a6e956b 0x17741ae4ab78746)) (q (w 0x19f419b869f073e 0xe94145835c9573 0x89c15f4abb873e 0x2af6116869f0c6e) (w 0x1ac255fc0970171 0x15842cc4ac18bce 0x84a561c6550b52 0x8a41484ac58bfa))) (q (q (w 0x2b1e1d1839f04a2 0x29ce1508a7314b9 0x2b261d282270579 0x2b2e348866f122d) (w 0x24245374acd8dbe 0x34c1604acf866e 0x2b4e2d4866a95a3 0x2b4a56ac5330d99)) (q (w 0x1941724ad38caa 0x114c3024ad780c6 0x17c42f9898c95b3 0x2b6e2b085948be7) (w 0x160256ec1a50b0d 0x19bc3584adf8c32 0x273608589cc95c3 0x2ac2571c3c70b39)))))) (q (q (q (q (q (w 0x2ac616182c105f6 0xd6c572c24b0745 0xd6a573c33514de 0x2ba61cf83a50516) (w 0xd6c142809704b9 0x2ba419a8a6f15ce 0x1a8431b82c084bb 0x122c24784e701a6)) (q (w 0x2bae0df82e095cf 0x1612576c50313ad 0xd641094aef878e 0x19741b182e095e3) (w 0xd401b82bc95e7 0x2bd62e78572806f 0x2bde46685e7118d 0x2aca4d6c24d1359))) (q (q (w 0x16c2cc4af981a6 0xb1c15189ac95f7 0x2b82163c3a50582 0xe5455f4afd8bce) (w 0x189431d82be95ff 0x2c0e32c85989603 0xb0a582cb010ad9 0x242583c6250c76)) (q (w 0x1c0c0064b09886e 0x158432c85948e07 0xd7c57282e09617 0x188c3108a7e961b) (w 0x2c3e0e182e494ff 0x2c4648982790fa9 0xaf22c6c64f0b19 0x25c0a44b138332)))) (q (q (q (w 0x26d61b989b4962b 0x1b2c58bc25705c1 0x2c6632e867d06e6 0xa84173825305c9) (w 0x2bae3308aea9637 0xb0a58ec66105cd 0xd0c16f4a7594ea 0x179c3084b1f833a)) (q (w 0x2c8e2f286d29643 0x2c9613b82750f9d 0x522593c0e90b19 0x2ca61b882df04aa) (w 0xb9a595c24b05bd 0x19b43524b2d936a 0x2c6c4ef4b2f8b9e 0x2cb632e8b2c93bf))) (q (q (w 0x2cc61b1865d05cd 0x2c661508b191409 0x2cce3e982791221 0x2cd63e282791199) (w 0x2cde45d82790f85 0x2ce60b0835b0745 0x273259dc06105c1 0x133441f49cd8592)) (q (w 0xce41988212967b 0x2d06323869e967f 0x2d0e100820b0681 0x2d1659f8251151d) (w 0xe8a5a3c6370d95 0xb7a595c35f1656 0x19bc3594b4986c2 0x2d362e88a309697))))) (q (q (q (q (w 0x259a5a7c5a71175 0x15ca5a8c2a10206 0x2d5634e8b538c66 0x2924109836f0d99) (w 0x18dc2e3869e96af 0xcdc1cf82c1058e 0x1b3c31586d0858f 0x1b4622d89208d9f)) (q (w 0x71a490c05d128d 0x5dc15641c782ea 0x1a1e2e68686855b 0xf72301c5c90c05) (w 0xebc1f043dd875e 0xf7e1d783de87c3 0xf12242c3b10909 0x5d40e243c5875a))) (q (q (w 0x72e0ba81ca838b 0x18120e4c1750391 0x171c2f146058b92 0x66e0b9819a8bc7) (w 0xb9a4a3c64514b9 0x191450c4b598cae 0x33618380cc9433 0x26b2183c65714a5)) (q (w 0x172456c49ad82e6 0x17662df85d895b3 0x6b22ebc5bf0bad 0x5b40d841ad82da) (w 0x6be0b681ae8363 0xeda14fc16f053d 0xea41e743b7874e 0xf461d483d0879f)))) (q (q (q (w 0x17e22fbc5c10bed 0x17042fa45f98b82 0x157e2e1855e8beb 0x6120c1c16b0305) (w 0x192c4a9418582d6 0x266e087899a92a7 0x279250fc647143d 0x191c53c49e58c9a)) (q (w 0x2d563238b5494f3 0x296a55ec33b1579 0x171c5004a5b8cc2 0x2ba60af8ae89403) (w 0x285a4c8c5271321 0x1b9c5664a178c9a 0x281e3258a06959b 0x2d325a2c3951689))) (q (q (w 0x17042f94b4d8b7e 0x9760af825c8be7 0x1c124cfc173133d 0x191c55c47058c8a) (w 0x2b9e3258ae69573 0x32353c16b0d4d 0x1bd400646ff8dfe 0x3637e800c8deb)) (q (w 0x7fa37ec73d03fd 0x1d0c0ff473d8e7e 0x1cfe3a8829e83ff 0xa7a3a1c753053d) (w 0x1dcc1ff429f8eaa 0x1d4e3ba83fe8ea3 0xffa3aac77907fd 0x1df41ff47738ef6)))))))) (q (q (q (q (q (q (q (w 0x1dd63c8855e87ff 0x157a3bcc7950abd 0x1e4c2af477b8f1e 0x157e3c6855e8efb) (w 0x19ea3c6c7b30cf5 0x1ec433d478f8f5a 0x19ee3d4867a8f23 0x1d9a398c7ab0e61)) (q (w 0x1eac3c147678f56 0x1bf63d586fc8f07 0x157a3a8c7ab0ea1 0x1eac33d455f8f56) (w 0x1c9e3d787268cf7 0x1bd23c9c7af0f2d 0x1ebc39e46f58f5e 0x1d4e3d787528e7b))) (q (q (w 0x1e3a3bdc7af0ef5 0x1e9c394478f8f5e 0x1cd63d387348e53 0x1daa3b0c7a70ec1) (w 0x1e9c39f476b8f4e 0x1dd63d387748e7f 0x1e7a395c7a10e55 0x1e843b647958f42)) (q (w 0x363d0800c8edb 0x1d520ffc7a103fd 0x1e243b147558f42 0x1dbe3c4876e8ec7) (w 0x1dca37fc7890dfd 0x1d743ad47738f12 0x1cbe3ae872e8eb7 0x1cea390c75d0e41)))) (q (q (q (w 0x1d74384473b8eba 0x1c363ae870c8e13 0x823a7c75d0e9d 0x1024010475d913e) (w 0xec61d880208813 0x821d6c3ad0041 0xebc01047898fce 0xece1d98020875f)) (q (w 0x82201c4030041 0x207c010440f881e 0x1e7e44580208f2f 0x823d0c88f0041) (w 0x22a401047a790e2 0x1eae45680208f53 0x823d6c8a30041 0x215c01047af9126))) (q (q (w 0x1ece44c80208f63 0x823f3c8970041 0x1f04010481f907a 0x7e00f84128043) (w 0x104a3e0c7eb0825 0x6c2094015802a 0x104e40287c08037 0x3323aec8050eb9)) (q (w 0x5a43c440cd82ee 0xece0bc83b28f13 0x1de23e0c64514e5 0x5c43be477982e2) (w 0x157e0b8855e8efb 0x1dd23bdc1710ef5 0x1f643cb477582e2 0x1e7e3f7879e8f2f))))) (q (q (q (q (w 0x1e9a3d0c7f30f41 0x20443d447a78fca 0x1eae40a87aa8f53 0x1eba3d6c8090f59) (w 0x1f843d847af8fee 0x1ece3ff87b28f63 0x207a3f3c7fb0fcd 0x1edc01047eb8fba)) (q (w 0x1ede3258abc8043 0x2d1240fca5b05bd 0xe9c5a6483d871a 0x1c162da870490af) (w 0x1e9a438c6d91571 0x1a52445c10701fa 0xa5c4fe488f95ea 0xae415a817f0532))) (q (q (w 0x6c00f88a69127 0xeb244bc905002a 0x229a44cc10701fa 0x166244fc10701fa) (w 0x22a60dd88a38cc2 0xb02456c2370d41 0x18dc3418a75067e 0x63c15282c294b7)) (q (w 0x2ae64da899694e7 0xb0a55ec27b0711 0x2d1632582a1031a 0xec252dc62314b5) (w 0x1e5a4e0c9c10372 0x16525a6c10701fa 0xd9c1d14b5b8376 0x2bc241ecb3f107a)))) (q (q (q (w 0xe941cf82850516 0x2d761af83a295e3 0x2bc65788b3f050a 0xafa41ec83d073d) (w 0x8b44d140418082 0x27f24d1c6a30d42 0x1b324fec1a1034e 0xa141094b5f8cfa)) (q (w 0xd0c1cd4b618516 0x26fe28e89be96c7 0x2d96230846307fd 0x185a5b3c6370d49) (w 0x18424c1c5511306 0x7525b4c5bf0b82 0x1f425b5c16d02d6 0x2db6406890516c2))) (q (q (w 0x1ef443287e116c1 0x1dcc3cc85d896df 0x2dce14e82d496e3 0xa845bac1111459) (w 0x13a42454b778cc6 0x2dee28e854c96f3 0x21b25bec65b16bd 0x76a5bfc36106d2)) (q (w 0x2df25c0c17b00d2 0x2df636c853906d2 0x2d945bdc4ed16f5 0x2e16190838a9707) (w 0x1e9a5c3c4330d41 0x2e2600a801b003e 0x17b43078b2f0d61 0x2e2e0d182d6965f)))))) (q (q (q (q (q (w 0x243400a801b0f55 0x2e3e36c8b5e971b 0xe825c8c5cf0c1d 0x19dc1a94b9386d2) (w 0xd841cd4b958eb6 0x2e662318550972f 0x16fc2e2868f120d 0x2e763388b649737)) (q (w 0xbb41aa81ff0eb1 0x2e862e2868c973f 0x1a425d1c29b0c3d 0x2e9e18c8ba58ce6) (w 0x2ea612082430d65 0x1ada5d5c3a70915 0x1aca5d6c2410486 0xe825d7c5c50b82))) (q (q (w 0x28fc5d44bb186b6 0x1d2251fc241047e 0x1dfa3a4c27f0dfa 0x11ae2358bb38ea2) (w 0xb4a5dac8ff1142 0x2d7a5dbc29b069e 0x95c5024bb986ea 0x16125ddc1750b92)) (q (w 0x8fc16c4bbd8c3a 0x9041694bbf8482 0x2e862df8ba09783 0x2f0e0b6816b03ad) (w 0x2e925e2c2190d29 0x1442c243138626 0x2f2619b82c4978f 0x2f2e32583371351)))) (q (q (q (w 0x2ec25e3c04f178d 0x205448687d502be 0x2f3617b83549763 0x2f3e325833714b9) (w 0x2f4616286370d41 0x2f4e2e285c10d61 0xd1c5eac6770d69 0x21f44a8890a97af)) (q (w 0x1b644404bd9920e 0x2f425edc9111226 0xf542c94bd18c96 0x2f7e02283ac97bb) (w 0x2f125f0c02d03ad 0x1bbc3664bc58436 0xcdc4088ace97c7 0x2f7e0b98bde959f))) (q (q (w 0x1aca5c4c87f1711 0x48409d4be58cee 0x2fa620b848a97cf 0x1dda5f5c7a50be9) (w 0x19c43484bed8ed6 0x984135874497df 0x2fce1a6838897e3 0x7c00a801b0f5d)) (q (w 0x1d641ab4bf591b6 0x2fde1b5821286af 0x1b3a4f9c9f305a9 0x13f42a64bf986d2) (w 0x13f4192869097f7 0x2bbe57784b097fb 0x1476291851d0eed 0x2e36486801f1719))))) (q (q (q (q (w 0x1ada5ffc5391181 0x4444b34c018bca 0x301636a89709807 0x29ba603c4530da5) (w 0x2ba412e8ab704b2 0x11942a8425d82be 0x5dc0b982be88cb 0x302e31b82c29813)) (q (w 0x1ac2606c2cd0c3d 0x9743e24c0f8a3a 0x1eb2608c7f31196 0x304e480801f0036) (w 0x27ca60ac3230715 0x95c0e249f38696 0x153a60bc5990b26 0x1041604c198a32))) (q (q (w 0x306e0d281d48083 0x301260ec2590c05 0x2eac4464b87970e 0x307e29c86d2980b) (w 0x175c1db87630f31 0x1234110802f0f33 0xd240d482d29843 0x30960d582d69847)) (q (w 0x309e220843d0b01 0xce05c8033016d 0x160a614c1b305c1 0x19b430c86d30bca) (w 0x24b42ca4c2b8d22 0x30b6329892d8b26 0xf82617c31f0d1d 0x12122c4c58908a6)))) (q (q (q (w 0x101428840cb8196 0xcdc16045118a2e 0x30c60a98a2e8a2f 0x242619c6030d95) (w 0x2e4115803b086a 0xcd4564403b8166 0xb1a564c6df06ba 0x30d637282c78c96)) (q (w 0xe7a61bc65d151d 0x40c1b08b2b167e 0xd8c32e883c9873 0x2c3e3308b0e907b) (w 0x15ba17ec2fd024d 0x16457d4c3b8b9e 0x30f62ee869e95f7 0x72241ec6d91079))) (q (q (w 0x163e03282570b1e 0x185a61fc6d9151d 0x179c35b4c4188ce 0x311612882909887) (w 0x1b4a623cb070ae1 0x19840e446d18da2 0x11141e84c4984aa 0x17bc33b898c9897)) (q (w 0x126c35b86b5088a 0x1b4631b86d0989b 0x522627c1950579 0x19543354c51894a) (w 0x15a62b4849498a7 0x165262ac5650d3d 0x1bea62bc593022e 0x2c5a37dc5a90ac2))))))) (q (q (q (q (q (q (w 0x70c5614b1784b2 0x195c59d8b5898b3 0x115c3014b3b8542 0x17f45a38af298b7) (w 0x1840e44b47837e 0x317e0ce82de98bb 0x315a630c25f0c21 0x318e32a85a90ac2)) (q (w 0xe72632c5ed0d61 0x26442254c67845a 0x264619a8a248897 0x28960af8b610735) (w 0x2bc2555c66f1555 0x43c1724af182ce 0x13ac28d854c98d3 0xc8c5e2838a98d7))) (q (q (w 0x31be26b848c98db 0x31c60b6816f05a5 0x31ce32185610c7d 0xb5a63ac237067d) (w 0xa945ef4c77834a 0x187a5efc2bd0582 0x17946314c79852a 0x14846184c7b8d6e)) (q (w 0x1b3c12d814898fb 0x3206263888898ff 0x164a641c1990589 0x321632c85fb07a6) (w 0x27b2643c18f0579 0xbc45d14c898752 0x32361d4849e9917 0x37c647c31d0569)))) (q (q (q (w 0x29ca649c2951923 0x13dc44a4c958c9e 0x22346028889099a 0x37c24748899902) (w 0x1b3a640c3a7180b 0x14ec3674c978a66 0x19f419c869e9933 0x60a64dc5dd0c8e)) (q (w 0x56c1cf4c9d8e52 0x158e2b186a4993f 0x472650c3770291 0xe1a651c15900fa) (w 0x19141604ca58696 0x32a63378974994f 0x32ae50f83c50ae1 0x66a656c017024d))) (q (q (w 0x16a45224caf8bbe 0x18cc6164a458caa 0x32ce26484849963 0xb0a65ac3a90935) (w 0x32e63188cb7831e 0x1b263648c1d0d99 0xeec2b54c1d8ca6 0x32f62908ca89977)) (q (w 0xe6a65fc0d30569 0x6f45814cc186b6 0x472581c3d70ac2 0xa5454f4cc38202) (w 0x33162f38b4a953f 0x178a663c14f0715 0x15842b84cc98472 0x264e37289929997))))) (q (q (q (q (w 0x1b3a666c34b0709 0x2932667c44d089e 0xd2c16a4a4d8646 0x8dc2f14cd1852a) (w 0x31ce32a8c7299a7 0x185266ac22714f1 0xc7c1594cd784ee 0x336e0a989f699b3)) (q (w 0x122a66ec153070d 0x2c042b84cdf89ea 0x338e0aa8abc99c3 0x29ce32780e314e5) (w 0x156a672c19d0b09 0x33a628c8ce788be 0x2a5a675c66305d1 0xd8c16f4a978cba))) (q (q (w 0x33be0dd82e499db 0x33c607686510585 0x30e2679c0ed1795 0x25c261cc1650dca) (w 0x193c1614c6798ce 0x63c67bc2a119eb 0x5400f87a099f3 0x1e8267dc8cb0036)) (q (w 0x181267ec0e301d2 0xa8c15f4cff84a2 0xf244f64d01831e 0x25f6140897c9a07) (w 0x164a682c66105c1 0x197c1ef4d078cb2 0xffa684c5950b2e 0x28aa685c42309ae)))) (q (q (q (w 0xd444c64a2b8cc2 0x1140cd4d0d869e 0x34460698cb69a1f 0x1c0a689c5611151) (w 0x49a68ac0d901c2 0x26d461b43038606 0x8dc17d8212986f 0x304a68bc6a10d3a)) (q (w 0x342a609c901002a 0xad4347802d0e06 0xb7a68cc2b30d22 0x34764908d1b8206) (w 0x1a420a1c3030285 0x1fc26943038652 0xc437b4d1f823a 0xad415c82950532))) (q (q (w 0x16b468946f78912 0x3d45c581829a27 0x1d143a086ff0e52 0x348e10f86949a43) (w 0x349612d845b0c05 0x348e1948d230565 0x3d416b8053093d 0x34a621e83d09a4f)) (q (w 0x34ae0b8816f0c3d 0x148424e4d2d8cde 0x1ed403e87d69a5f 0x1282698c27b04ee) (w 0x2c9c3c44d33878e 0x34d6150810701fa 0x281415f819517ed 0xa84400816906e2)))))) (q (q (q (q (q (w 0x34d45ac4d378c8a 0x8a40f34d379a6e 0x34ee1af8c289a73 0x34f601a85b503e1) (w 0x204a69fc5e70b05 0x34dc4078b511a5a 0x35062908ac09a6f 0x201c69fcd3f0ff9)) (q (w 0x77c4da82e09a87 0x20040b482c314ea 0x31a20efc65d0542 0x201a634c7890372) (w 0x167c5b58d4584ee 0x352613b8b6a9a8f 0x1fb46a385b70fad 0x1f8c69a8b309a97))) (q (q (w 0x34b669688131a96 0x34b4407818f179d 0x38c0748c689a97 0x192c150865d03be) (w 0x34fa0efcd2d101e 0x201c0ef88130b5a 0x77e2cf817102da 0x31a60ef8d470fad)) (q (w 0x1f8c5e580d314f9 0x31a6696880f18d2 0x1254081862f13bd 0x1fd4290854d09ce) (w 0x1f8c0a98567096a 0x1fc467980ed19e2 0xa84400816918d2 0x31a6696880f0c96)))) (q (q (q (w 0x1e2408381951659 0x10416082bf01c6 0x192c150880102d2 0x2cb269fcd2d101e) (w 0x204c69f833b1a6a 0x203c400816918d2 0x9e45b54c699a5a 0x2bc43da88071a7f)) (q (w 0x1f5c40081690dca 0x34b4407859f1a96 0x1f8a634cc690ff2 0x2d12634cc691a8e) (w 0x77c3eb4b4581d2 0x1bc49a41df98d2 0x38c07487890372 0x1e220efccf903be))) (q (q (w 0x127249ac0e301d2 0x2b6a634c6d30a32 0x169c4034adb837e 0x34dc40581df0fae) (w 0xd846a287e29a5b 0x77c3eb8d2d16d6 0x350c40941df85ce 0x5c40ef865d0cc2)) (q (w 0x77e69a8d2d02da 0x34b60b7816d13b1 0x352269ac1df0fbe 0x18f41614d378b4e) (w 0x5bc0b682d69a87 0x351e680897c9a8b 0x6f4502893517bd 0x15840f68571036e))))) (q (q (q (q (w 0x352669b880697bf 0x7a26a5c4cd0fd9 0x3404109897d036e 0x16843eb87fd031e) (w 0x5a42ee88070b4e 0x167c19b864b1002 0x353e2da866a9a9b 0x29e26a8c4d10fd9)) (q (w 0x1edc1ad4d53832a 0x5a40ad83a5073e 0x1aa6aac3371002 0x17dc13a87a50e12) (w 0x16141e481d716d6 0x140b685a50b06 0x7dc0b8816b0016 0x2e1a18c70800b))) (q (q (w 0x1ff4041818f17bd 0x169c2d087ed0fae 0x192c40081690b3e 0x7de4038d511016) (w 0x97c3f183370739 0xd0c4038b6b1a6e 0x1f7c6a8880b18e2 0x1f8a0fbc1f703be)) (q (w 0x77c3ef8d2d1aaa 0x6d449a8ca28f4b 0x34c413d81e70f6a 0x28140a9838b04be) (w 0x1fe44008169061a 0xb5c07888071a96 0x1f5c0c7816f02da 0x24d60ef87df03ee)))) (q (q (q (w 0x3b4273848d0fe1 0x24d464386a101a6 0x19f40fb87d70c96 0xe723d2c7a51026) (w 0x1e943f183371a8e 0x31c41a181f70fae 0x1f7c325880102d2 0x29f43f841f783be)) (q (w 0x352c3fc80d301da 0x173c18686a48f4b 0x154430b838b09ce 0x24d613d846702aa) (w 0x2c160c785b71609 0x351407887a51945 0x24d43da8d370fae 0x1b5440581df0fbe))) (q (q (w 0x19f436c87e3100e 0x192c6a587f903ee 0x2f762b08bdc97bf 0x2942698c4e70a91) (w 0xa343da8d4782a2 0x352c3fc815b0736 0x2a1a6aac807066e 0x34fc5b587b504be)) (q (w 0xd0c3578d550fae 0x1f8c403833718e2 0x1f7c5ef88131a5a 0x119c3da4a8783be) (w 0x34fe12f828d0c2a 0x5340af8a510f69 0x34fc5b587d68f6b 0x2c3ef4b6b84be))))))))) (q (q (q (q (q (q (q (q (w 0x1ab430f400b83be 0xe6c3da8c711a7f 0x201c5438b6b0016 0x204c69687e3066e) (w 0x1f7c0b8816f17be 0x2e6a587f903be 0x2c123dacd351025 0x169c3eb87ed1a9a)) (q (w 0xcdc37188071016 0x248a543c1f70c96 0xafc10985fd036e 0x63c40081691a02) (w 0x63c2b68a790d32 0x16843eb87fd0ac2 0x1b54403880b0b4e 0x167c54387e30f6a))) (q (q (w 0x2e0fb864b0016 0x7de2f285190d9d 0x12c23dac42f0789 0x19aa543c6d30c6a) (w 0x3502582c6530db6 0x14843584b6b8cde 0x1b745294bdf8cde 0x350627a848c9a6b)) (q (w 0x352e06980ed0fe2 0x1bbc366851917f5 0x34b4409853f06f6 0x2c4078c710686) (w 0x19b40ef87df1aa2 0x126a6c1531a56 0x353432c87fd1a6e 0x35444058d2d1026)))) (q (q (q (w 0x32da002c1df0fbe 0x1f5c6a686310c42 0x2c4078d4b000a 0x1dc0378788800b) (w 0x19643664789823a 0x35446a4880a996f 0x1f5c53987889a6f 0xb5c078815d1a6e)) (q (w 0x77c3ef816f02da 0x163d280050ff2 0x354440585a1100d 0x14e454347898ffa) (w 0xd0c2f283c70cb6 0x160c2c2881301e2 0x1e2469682d718e2 0x5c40b7816d0ffa))) (q (q (w 0x143fa81df0fbe 0x2f8c336861e8f13 0x31c440983430a72 0xdec0b8816f1a5a) (w 0x77c3ef8d510016 0x143fa87890cbe 0x1425c87f482e3 0x1c460b400582e2)) (q (w 0x1e9408e83e70106 0x3c4409865902b6 0x16ac69582d70cde 0x77c3ef816f02da) (w 0x2c40780050fc6 0x3302005c7ed0ac2 0xcbc680416d82b6 0x20c0f841718c9e))))) (q (q (q (q (w 0x5c44be818f0b6e 0x20040b480050fc6 0x1e944e141698fda 0x1a407880050fc6) (w 0x77c3ef8d451786 0x1ff40b487d70b4a 0x166a8880b0016 0x1654005c45307bd)) (q (w 0x41c037811c82d3 0x1e262f2860e83bf 0xada3d2c1bd07bd 0x5ae0b5816f01be) (w 0x134a0b7c4e71435 0xf423ebc11d0106 0x13cc5cc47df8ed2 0x140b587da8fc7))) (q (q (w 0x5ae32b8d4e800b 0x1fb23edc6570cd5 0x1600287f1098e 0x27b23f6c283157d) (w 0x198456d47f1887a 0x1fe621985e28feb 0x1dd23bec3ab0ef9 0xeac3bc47758756)) (q (w 0x157e1d5855e8ef3 0x33221d5c3ab0ef5 0x1b6464d4437886e 0x1ff60768cfc8ef7) (w 0x315a400c6531a69 0x192c4c948078caa 0x203e2df8d0a9017 0x296a409c64f1a01)))) (q (q (q (w 0x19f45c349938cfa 0x267e36c899e94b7 0x2d1a543c5bf16e1 0x1b945784abf8cc2) (w 0x2bc61398c1495b7 0x11e623d840108f1 0x11ee2cb862d0b35 0x2afa2cbc6d514b5)) (q (w 0x13fc5f4459b86e6 0x13a427983fe94b7 0x2f4431a8568957f 0x187a2b4c6a10d46) (w 0x143784b478ef2 0x2dc636b89fa8de3 0x222a5c3c65d1771 0xbbc169488b81d2))) (q (q (w 0x1b6465b4b9985da 0x197431f4bb98cfa 0x2d4448c4bc38cfa 0x7b25e8c85110d6) (w 0x3ba5f1c06f0372 0x14a2077c017001e 0x242c5f4c7530f0a 0x13bc24548ab9156)) (q (w 0x1438186f107fe 0x3cc14e82d6982b 0x13fc52b848a98af 0x31c610b818494af) (w 0x79a64dc4fd13ad 0x10dc0234cb784ae 0xcdc1e18573086f 0x1dc0c682bd160e)))))) (q (q (q (q (q (w 0x144a660c0ed0ca2 0x144e201840f075a 0xb0c0bb863d0202 0x3b43288a73031e) (w 0x270a664c3371982 0x5dc31e851300de 0x1944539818f0586 0x332419b8cc101da)) (q (w 0x1af435c863e8a27 0x270e2fe86d28d7b 0x144e0768513190d 0x1f9a660c1b503cd) (w 0x17245624cc981f6 0x33f632c859d158b 0x124e24987f90ad5 0x823fcc4671175))) (q (q (w 0x1f3400d8015003e 0x342e27a85489a03 0x34ae11f82470c29 0x2bca696c36915a9) (w 0x86c5434d358376 0x3e269bc60f0c2a 0x3e616a82d3009e 0x351633a85250d61)) (q (w 0xf42493c9270d65 0x149c4c64d498ee2 0x2e1a6a5c0050a4a 0x177434e4d4d8dae) (w 0x153c20c854c9a9f 0x17ce00285f29aa3 0x27f2449c0051125 0x1437949fd800a)))) (q (q (q (w 0x36002800c8de7 0x1c0a37ac0050de9 0x1437c4703800a 0x1bfe00286fe8df3) (w 0x1d1a3a2c0050e89 0x143a04747800a 0x1bf600286fc8e83 0x7fa39ec0050e79)) (q (w 0x144c641ff800a 0x2fc60028bf0931b 0x2e7a3a4c0050e91 0x146264b9f800a) (w 0x34360028d0c989b 0x346237bc0050ded 0x1468a4d19800a 0x160028d209a2b))) (q (q (w 0x348603781b903dd 0x1d125eec5ab17b9 0x9c44c64d558dfe 0xb926abc46b04e3) (w 0x134445a4d599246 0x6ec2d685949ab7 0x1bcc3834d5d8ac2 0x60c37f872c9abf)) (q (w 0x19ac329886c9ac3 0x1cd40d64d638fb6 0x149c35b41ad8e82 0x194c32a88fc9acb) (w 0x5400d87e69acf 0xffa6b4c8e9003e 0xd145f84d6b8e06 0x2fea6b6c3870716))))) (q (q (q (q (w 0x18742c14d6f82a6 0x18a457a4d7185ae 0x188434e4af58c76 0x29826b9c67d151e) (w 0x42c1714a6182ea 0x35826bac63d0c5e 0x35de15982b5005a 0xcf24bcc6f512f1)) (q (w 0xd5a6bcc2010416 0x146c3bb435783fe 0x90c2fa4d7b8a3e 0x2ae40d98a348beb) (w 0x37c4f54a3585be 0x19846774d7d8a06 0x35fe26788e899df 0x2d026c0c1bb0b39))) (q (q (w 0x24245a0c5c70b9a 0x36163308d5c9b07 0x16ac65d4d8790ca 0x32ee2e585c70c9a) (w 0xda44868521123d 0x16c1ef4d898686 0x7741f1856e9b17 0x171c2e485950b26)) (q (w 0xf8c23d4d8d8b96 0x18842b6856b03ba 0x172c2e385c91b1a 0x36362d3890087c7) (w 0x22e25adc66116b5 0x1942c94d8f898e 0x36462e585c90b2a 0x364e3bb876b07a1)))) (q (q (q (w 0xf7a6cac7750eed 0x18c402043e587ca 0x42c1724d978c42 0x366e325869e9b33) (w 0x232a6cec5c70b9a 0xb4a6cfc0ed15f2 0x6940ec4da1834a 0x368614a8da09b47)) (q (w 0x3f46d2c1070eb9 0x36a626888b89b4f 0x10346b48d891b05 0x22e26c1c411080e) (w 0x360e6c18d89899a 0x2fd46d5c4bd1171 0x104420684071b06 0x24021c6c38d0722))) (q (q (w 0x19342b54d838b42 0x36b62e585c70776 0x36be0a884f70aa1 0x2fd26d8c1510aa1) (w 0x306c4324db38222 0x36de17088649b6b 0x1a426dcc19d034a 0x28c4338848d0562)) (q (w 0x1524231846119be 0x1ba427a86d30a32 0x31bc3a94dbb9ad2 0x305423480d90f02) (w 0x1ac42e8843f009a 0x2c8433786150b0e 0x14fc36f890d0bce 0x101c2e485cd1b76))))))) (q (q (q (q (q (q (w 0x22742de8411081a 0x7640bf89091202 0x36e442588cb03aa 0x193c32686430c8e) (w 0xe3412f86210c52 0x29441689010b46 0x36e610682070522 0x15dc33283eb0b75)) (q (w 0x36ec33489049b77 0x7540bd856d0ae6 0x24042d185cb0b8e 0x19a42dd4dbb905a) (w 0x1146d343eb87d6 0x172c2e383eb0ada 0x69443282df0aee 0x3692022c19d105a))) (q (q (w 0x81c0cd89a9018a 0x20b40d2886505be 0x2ecc23443eb833a 0x351429085270836) (w 0x179c590849d0c2a 0x27a25d9c89d0b7a 0x1b6457989090526 0xb7c0788bb3121a)) (q (w 0x664425811111b6 0xb7c05285a307d6 0x67441681a510ca 0x171c0e880450ae6) (w 0x11641689010b96 0x179c57085211b65 0x1b744848d69121a 0x101c2dd86e30dce)))) (q (q (q (w 0x24042bb8411081a 0x2941de8da6814b 0x76c0bd856d0ae6 0x69443282df008a) (w 0x97c6dc8dbb033a 0xa441c685cb0b8e 0x24042d1820d040e 0xe7a022c395105a)) (q (w 0x2964eb830d02be 0x123407880d31a3d 0x146446d849d02be 0x243436586cf0cb6) (w 0x17242e684f5014a 0x1a721f5c8cb0a7e 0xfac48486470a1e 0x104420385cd0a7e))) (q (q (w 0x172464b43eb8b8e 0x212c2738a3a8dcf 0x173432383370d3a 0x101c28a4da58b8e) (w 0x33a435845158822 0x24342f3866f0c2a 0x369448485150dce 0xfac4748167073e)) (q (w 0xe3412f88cb0b46 0x240410682070522 0x16ea1f5c045105a 0x171c2b685730776) (w 0x36d2373c64d0b96 0x17242e686cb0cba 0x1be46074ce98b46 0x69c06a861b08c6))))) (q (q (q (q (w 0x75415c82b30c2a 0x66c28480231ad2 0xcdc34e830d1096 0x101c2e682071682) (w 0x171c2de8411081a 0x193441685a3113a 0x292607c5e702f6 0x168c35886150a82)) (q (w 0x124a052c66f0bce 0x117c2ad84c10b76 0x59c35886150a32 0x240432685cb040e) (w 0x35a20b3c9090cde 0x303c4848167014a 0x5ec674890d0bce 0x101c12f83eb0dce))) (q (q (w 0x15dc1c68411081a 0x168c10682070522 0x296022882d1202 0x236a0b3c5b31b59) (w 0x174c4c643eb97be 0x2f7c25f8bf48927 0x294208840d080e 0x292a260c9010bce)) (q (w 0x13046bf45bb834a 0x28ec46544c1814a 0x171c34e84e70a12 0x22e2607c6430b9a) (w 0x1044203850f02ce 0x17342e3869d181e 0x2d0419b884b0c86 0x29402284c11212)))) (q (q (q (w 0x130632986ca82cf 0x1140528167121a 0x1161c685c90b9a 0xb8a052c6dd0981) (w 0x15b20b3c2e118ba 0x363c46544c18c42 0x21941868a6b01be 0x30fc310865d0d3e)) (q (w 0x17241c685c70db2 0x1b646ce4b418b9a 0x303e1068909159e 0x16dc02180ed0789) (w 0x63c161856d0ae6 0x31762e585c7080e 0x185a674c5b71b59 0x35a46bb84670ba6))) (q (q (w 0x3d464f8533061a 0x212c14a849d01e6 0x146446d886518ba 0x1884318865b0cba) (w 0x103420386cb0d9e 0x17240e6889d0822 0x35dc4254c5d8b9a 0x232c4c685130536)) (q (w 0x3d427a84eb0d16 0x16f424e854901e6 0x10346b481cd113a 0x28a345c411080e) (w 0x8340a28149195a 0x32b6208840d0422 0x60c42583170565 0x4043ae80231b2e)))))) (q (q (q (q (q (w 0x1ca414d8cad01f6 0x146c6bd86d3131a 0x17ac2f4868b0a32 0x185c4ae85d10ba6) (w 0x24140e6889d0b7a 0x119c2e685c9014a 0x340462e86df1ad2 0x17a62038411081a)) (q (w 0x17242e6865b183d 0x24c649882e28d17 0x197468e81031296 0x1a2c46d85e910ca) (w 0xe541cc8411081a 0xa34680825f18ba 0x24042038411081a 0x2944828d83008a))) (q (q (w 0x2962e685c9071a 0x24246078b411095 0x362447440a5814a 0x97c4ae84670733) (w 0x1044206828d1a02 0x11448085e7080e 0x143a2f4c0a5121a 0x104420384cb098a)) (q (w 0x1904371869d1172 0x173448485e9120a 0xfac6b445e98b8e 0x101c45c84cb0976) (w 0xfae2f38411081a 0x36b40b085150ab5 0x117c23388e90b6e 0x179c560895d0a32)))) (q (q (q (w 0xfac482866f0d12 0x340448080a5121a 0x101c208840d051a 0x22e42f4825f008a) (w 0x36a46c486e8808b 0x1142f480a50d12 0x28c401882b8808b 0xfae67488ca814b)) (q (w 0xb0a25dc6590d95 0x352228ac6310c42 0x13042ca45e98e06 0x7640ed819d02f6) (w 0x133c4038d688983 0x1141f188f48d17 0x8345678d9c87c7 0x17242604b419212))) (q (q (w 0x15aa260c5cb0b8e 0x81c60fc56d1a1e 0x188462ec5cb0b8e 0xf8c4164cad8b2a) (w 0x1a2c48285a71172 0x10442e5804511ea 0x1a2e2e48407081a 0x236a1f1c3e31171)) (q (w 0xb8c078810b093e 0x164c6c883c7038a 0x5ec2b686210c52 0x171c106819d03aa) (w 0x32b42e485cb105a 0x97c480868b07c6 0x23d41c685cb0b92 0x232a1f1c2af008a))))) (q (q (q (q (w 0x16ac45c468b81b2 0x1141f188f5195b 0x146408f814487c7 0x33a6079849d0186) (w 0x26863ae8da71341 0x30fa680c0f30939 0x2c9c6d34c3f8cb2 0x212c150866105ce)) (q (w 0x11447a838d07c6 0x14641e3849a9a1f 0x19643698d071a93 0x35fe2e585c90b9a) (w 0xa344908a8d0935 0x164c6c883c7038a 0x172c0ad820d0b2a 0x23d468785c9081a))) (q (q (w 0x1d72546c38d008a 0x284a6c1c0e301d2 0x362600b806300be 0x8446c484cd07bd) (w 0x284a6c8c411081a 0x365e00b806100ba 0xafc0a380e305f9 0xa340ee89210a2a)) (q (w 0x8441068d97038a 0x212c1c68411081a 0x18840ad8d0f07c6 0x27b46b441478c62) (w 0x51c23d83c71b22 0x101c2068411092e 0x23d46bf890d0b92 0x14f4546838d008a)))) (q (q (q (w 0x196432f88db099a 0x10342e485951a12 0x11447a85cb0822 0xf5454688da828f) (w 0x11447a81470b22 0xa340518c508a2b 0xf7c5bb8105038a 0x103410681470a2a)) (q (w 0x49a0a3c15b071a 0x2bc08e851581c6 0x8340a281490146 0xe34208840d0422) (w 0xf9408284a502b6 0x212a057c40d028e 0x2432057c0af07c6 0x14646c441478976))) (q (q (w 0xe3420882110936 0x2bc1ed88db078e 0x2b3a057c04511ea 0x24221f2c30d15da) (w 0x123455984e70d4a 0x24341f282c101a6 0x173431086310cb2 0x1a922c8c5c7041a)) (q (w 0x2d04372864b0a1e 0x104420385cd1212 0x363c6cf8a8d8b8e 0x51a5a0c3e31096) (w 0x17345a0839507ca 0xf8c425838d041a 0x232c02288f50b92 0xe4c15e41479b1e)))))))) (q (q (q (q (q (q (q (w 0x7540bd8147023a 0x18402c859f105a 0x164c0ce81e1038a 0x343c42585910b3a) (w 0x172c10685c907c6 0x2bc02288f504be 0xe12022cd8f1196 0x81c14740af864a)) (q (w 0xe360228147841a 0x171c51343e38b5a 0x17245ad43e58b96 0x54c1c445918b96) (w 0x1644432834b144f 0x23a412f83e3121a 0x2d061c6804510fe 0x289a5adca7b05a5))) (q (q (w 0x2d0432c86d30686 0x97c2e485cd11d2 0x2ba5a0c04510fe 0x1b4c48480af8686) (w 0x17242e6865916e2 0x2d04022887f04be 0xaf454981449683 0xb64186814d01e2)) (q (w 0xde41a58ccd0712 0x6740ee8b41121a 0x97c2088211041a 0x11443f82c9071a) (w 0x2a4e31083e483bb 0x172c2e481dd0b2a 0xc741c241dd871a 0x11443f825f1683)))) (q (q (q (w 0x243432c86d298a3 0x17242e683430696 0x774628884a9a13 0x16b4022887f1a12) (w 0xe342e48d87071a 0x314604880b283bb 0x14641ed849b11b5 0x2432687c3c703ba)) (q (w 0x12941ef49f593ea 0x343e0ee840d1a1e 0x172c2e486611b01 0x17241f1847a9aff) (w 0x78468389f487c7 0x35fc43283e3033a 0x11443f85cb0b92 0xf8e0ee8519071a))) (q (q (w 0x7741ea8d4911b5 0x26320eec3e31a1e 0x106c1108c271846 0x2f9430d86190cea) (w 0x179c4928b210c2a 0x97c44e85bd0b42 0x21fc1a581dd11ea 0x97c6668901008a)) (q (w 0x2eca1f1c04510fe 0x1adc30c85810932 0x24042d085e7124a 0x27d60ee88f504be) (w 0x21fc12f814f0711 0x198c46d89f5008a 0x346a4fac3e310ca 0xf8c43289f50686))))) (q (q (q (q (w 0x5ec18e82b287c7 0x2a4c42582950ada 0xf8c486865d10ca 0x21fc2e585c70c42) (w 0xa546db43e3808a 0x27d60bd82b30526 0x191c4658d7d1211 0xd0c4fa856d0c9a)) (q (w 0x172c2e3831d070a 0x11443f83e304be 0x1d760c6875c87c7 0x193c1f249f581f6) (w 0x2a4e24c82d887cb 0x212a5d9c1050239 0xb7a1f1c3e307ca 0xc7c1c24c278216))) (q (q (w 0x35262a086169a1f 0xf8e1f18da91209 0xafa6bec3751a35 0x36061088207067e) (w 0x27626c3c62905c1 0x1dc25dec1a5177a 0x357c0354d8f8e06 0xf3407a849e9abf)) (q (w 0x81c1f1828e9b23 0xa3a1f1c045041a 0x1141068207039a 0x369612f83889b3b) (w 0x36b633884ef0d19 0x81c14785b71171 0xf8c6d9c045041a 0x17241a18c9687c7)))) (q (q (q (w 0x36de0a683889b6b 0x36e63108631057d 0x2d6a6ddc0d912f1 0x6941a58bbd1526) (w 0x171c0f08a9c9527 0x193454ec3e30b96 0x78452c438d871a 0xe141a18a5e94b3)) (q (w 0x28e44848865063e 0x212c31086290c8e 0x67412f83e5153a 0xf8c0f0804510fe) (w 0x1141068207051e 0x36d42ab86d294bf 0x173418e83850686 0x11443f825f0b92))) (q (q (w 0x2a743108a5f121a 0xf944258d9d105a 0xf8c6ce882d03c2 0x5ec15941e191d2) (w 0x16141e58a3091d3 0x107c30c86710de2 0x1a4434a802f01b2 0x16f418f89eb19be)) (q (w 0x23d41f1819d113a 0x13d4022887f03ba 0xf2e0f0838d1196 0xf9432789ef1059) (w 0x67412f85cb0b8e 0x2a7462e49ef87c6 0x212c1e589090c8e 0x24221e5cdb313de)))))) (q (q (q (q (q (w 0x296432383b519be 0xf2c2d2882d153a 0x77447a83e30b8e 0x7760f0838d1196) (w 0x2a740ee86431209 0x1a3a022c045028e 0x17c1f041478cde 0x78613b838483bb)) (q (w 0xaca1c6c30d1935 0xd1c5f243cb852e 0x1d040d186f887c3 0x27be32f8bdc87c7) (w 0x296633884d70d19 0x2632373c17b0dcd 0xf1c6bf4a5f89f2 0xc343514a9d91ea))) (q (q (w 0x18c1ef4bbd89ce 0x6ec6bf85b105be 0x1b2a2c8c40d0b22 0x19742e485cd06ea) (w 0x2b3c5464bdd921a 0x118c27d855098bb 0x36760698cf89aff 0xe1a6d9c73d0e65)) (q (w 0x10643074db58686 0x6ba20cc5d10d1a 0xe341ce4db39b66 0xd341a387449b7b) (w 0x179c56f89249b7f 0x360c65181c8924b 0x5243308d971242 0x84410682e705be)))) (q (q (q (w 0x37060818411081a 0x328c08e806f0145 0x51428a840d041a 0x8441bc84111452) (w 0x11141ff40a3841a 0x145636f899486f3 0x3334484830d1b35 0x32a62e385cd1952)) (q (w 0x1f341a181591b81 0x54c1cc8a510712 0x9dc3768ca910ca 0xe64486853f06f6) (w 0x33cc5464ca99b52 0x36f2546c689066e 0x2a3448486e906c2 0xe64486853f008a))) (q (q (w 0x2fb46944a8d9b52 0x118c23081a313da 0x15245ad8c43137e 0x1a941cd84e70686) (w 0x16f42e6864b066e 0x1484022889d0b8e 0xe925f6c39902b6 0x11448486e9071a)) (q (w 0x24341cc853f1b52 0x2a34432815b17da 0x14fc29e8ca910fe 0x148424b8411081a) (w 0x2d8a546c399121a 0xe64022891f071a 0x20b45468900871b 0x24d40ac87cc951b))))) (q (q (q (q (w 0x24241a18dc10c96 0xe642e68afd1886 0x40c67788f51202 0x103429f853d0542) (w 0x243429084970822 0x1f325b1ca8d0732 0x11146a8838904e2 0x91c4f6814d02b2)) (q (w 0x2d6c35b89bf0146 0x21944f9834b01e2 0x16f41bd8bd716c6 0x103429f853d113a) (w 0x243429084970822 0x2a02051ca8d0732 0xe64290838d029a 0x21fc28988cb18ba))) (q (q (w 0x14fc1068a8d0146 0xe2a051c399121a 0xe642e3854d177a 0x297a138c39902a6) (w 0x275c27583010bda 0x2424337831f17be 0x1bb45a0834d04e2 0x14fc44e85bd04ee)) (q (w 0x2f5c1bd80a31096 0xe6448685211b52 0x54c1cc4271905a 0x9c61388900871b) (w 0x179c56086190b05 0x16440ce88f514bf 0xe6429084971a36 0x310c54e89ec8b23)))) (q (q (q (w 0xe6429085910686 0x60415945919202 0x1ccc39e86f50636 0x27b4123857f035e) (w 0xd2c07980f50d6e 0x16f414a89f31472 0xe642908bd7113a 0x27cc2c8886493e7)) (q (w 0x212c4868271039a 0x198449842718146 0x51416f805d0392 0x8341b081030292) (w 0x1a2a106c15b0822 0xb40be80051976 0x22742de8a6b0566 0x5fc002468b852a))) (q (q (w 0x16f4097898119d2 0xd3c1a18295113a 0x2e0c2a7493186a2 0x16f419387471262) (w 0x212c1cc8521113a 0x24341a8834f0146 0x140d28c569263 0x1a2c016817d11ea)) (q (w 0x22742de8a6b0566 0x3c424e468b852a 0xe64290893113e7 0x2434138887f02b6) (w 0xd3c34588b89263 0x24c4480468b86a2 0x28c425890d0d16 0xf1c656847a8d17))))))) (q (q (q (q (q (q (w 0x36840ce89ed11ea 0x834432868b13f2 0x103429f853d0b92 0xe6448684970822) (w 0x9c443f80a31096 0x37c465420d905a 0xe6c1868a6b098e 0x16c40f7440d808a)) (q (w 0x27e4621819d11ea 0x2434022840d0686 0x22e40ad89010106 0x21fc106859110ca) (w 0x1484051884b04e2 0xe62051c399121a 0x20b413b820d99b6 0x2d44425887f04e3))) (q (q (w 0x323a206c9010146 0x1f34651859181a6 0x29cc4e0468b926a 0x2d143258da70c7e) (w 0x19742e588050b9a 0x36a437782a10146 0x14fc05186a917ba 0x1a2a486c40d0732)) (q (w 0x40c4b382930c52 0x2434425840d0b9a 0x28c1cc890110fe 0x1aa45ee8da90dde) (w 0x10361cc853f0146 0x47402c80391341 0xacc069817b0ae6 0xb7c2e585c7056a)))) (q (q (q (w 0xa4c314839b061a 0x2d444b3815b1096 0x197420683630206 0x306a01cc0a3008a) (w 0x34244c688f5043a 0x11842a685190a36 0xc34352898309ce 0xd241c6838b1afe)) (q (w 0x171c2de85cd068a 0xe6401c8865113a 0x289c13b884b0c96 0x1036480839904ee) (w 0x357c18681551ad9 0x5ec01382c50dfe 0x36446d18c5703aa 0x23d43108631034a))) (q (q (w 0x17242e684bb0d96 0x2194051889d0b7a 0x9dc05783990072 0x367c29f89010dde) (w 0xe646d4887f1212 0xb446998cfc815f 0x8444028207033a 0x1fc05c41558b96)) (q (w 0x1184276898c840f 0x22742de854f0a9a 0x2632108c3991afe 0xd14108851f0a36) (w 0xe2c1c3824104e6 0x21946bf889d0b7a 0xaf2108c3990072 0x2546c18ca313ea))))) (q (q (q (q (w 0x139c2a8845f0172 0xe34108830d0d4a 0x20b43e6815900fa 0x1734325840d126a) (w 0xe6442580450b8e 0x4043ae8d808423 0x328c310863101f6 0x9ec1a187cd0d96)) (q (w 0x17242e6838b070e 0x21fc4848d9f0146 0x172e1868c86881b 0x367c416838d081a) (w 0x84448480af0dde 0x21fc425853f1202 0x1192057c3991b52 0x1fc45c421189f2))) (q (q (w 0x367c24e80f1023a 0x28c0578c0f02b6 0x92430a438d9096 0x2634695826505a6) (w 0x1f341c6851f0a8a 0x219444e85bd02a2 0x1a542e985d1174e 0x13f434886710c36)) (q (w 0xe6c18680390732 0x303c0ad804506d2 0xe3642580a3015e 0x19640cf858311e9) (w 0x147c30486d3131a 0xe342a685510a32 0x17442e986190ce2 0x13f434a8ba70d22)))) (q (q (q (w 0xda40ad839b061a 0x22742de85c90b9a 0x2bc6078865008a 0xe41cc884b0146) (w 0x6940aa88f4871b 0xe361c6890082ab 0x1274338851f10ad 0x3c448086910d2a)) (q (w 0x56c1cd87d7061a 0x122c24b804506d2 0x14fc28988cb09ea 0xbc6d48399181e) (w 0x232c27a848d0916 0x367c1c6882d0a26 0x14fc42580af181e 0x9c4057c0a30732))) (q (q (w 0x143a138c90110fe 0x35cc18682b30dce 0x172436c8c3f0742 0x1142e38411080e) (w 0xe366d483990a7e 0x315c24e80f50df1 0x18542338d5e880f 0xe62206c399113a)) (q (w 0x2e74348441189fa 0x3d438184110a92 0x22742de8c57093a 0x32b426044118732) (w 0x6940e881cf11ea 0xa54159817f0822 0x1196057803910ca 0x7640ea817f0819)))))) (q (q (q (q (q (w 0x1274132824901ea 0x16f40aa8b9f18ae 0xe443280af0d52 0xcac23241558146) (w 0x2e7c68c440d815e 0x161c30c82490983 0x315c16b84990b0a 0x23d46d081a51b22)) (q (w 0x150c3698d230cb2 0x173420685190a3e 0x1aa444e85bd0b92 0xe443280af052a) (w 0x1d1a206c3990146 0xc5c19481550aea 0x1194275846107fe 0x16f42a6854f1aa2))) (q (q (w 0xe44328295113a 0x13020aac399015e 0x161c30c82490602 0x315c16b84990b0a) (w 0x23d46d081a51b22 0x146428f86d30cb2 0xe34484840d02aa 0x9c41bd836902b6)) (q (w 0x16f42e485cd1202 0x20b414a86a9113a 0xe44328399015e 0xb4424e41558146) (w 0x832138c03910ca 0x9c4203874104e6 0x22742de83450692 0xa5415a82b3005a)))) (q (q (q (w 0x836057803910ca 0x9c607a80f31aed 0x8341c282d504e6 0xa540aa81cd113a) (w 0x2404057803910ca 0x2652106c0af063a 0x11420889090db2 0x79c04188b88603)) (q (w 0x28c0228301033a 0x5ec0aa820d10fe 0xa5415a82b3005a 0xc06057803910ca) (w 0xc021c6c0451329 0x1b6448089090656 0x28c106887f071a 0x32743a0420d815e))) (q (q (w 0x185a1c6c5bd0603 0x9cc10f838b0a8a 0xd141a4838c880f 0xad40168155039a) (w 0xa541598901080e 0x2194057820d10fe 0xb52206c3990072 0x2404203840d04e2)) (q (w 0x8340aa81cd113a 0xa541cc82b310fe 0xc74057803910ca 0x203a138c0af10fe) (w 0x1a3c34881830e5e 0x9242c14407913a 0x19cc1c6840d848a 0x147c0e684070c32))))) (q (q (q (q (w 0x23d436786d91212 0x173428c86d30cb2 0xad4159802d0b92 0x8340ad839b061a) (w 0x9c40518369008a 0x219414a839902aa 0x348a208c0af0072 0x119610f82171a92)) (q (w 0x19cc16981a90719 0xb423284070822 0x242447a82b50566 0x1b6432c830d1202) (w 0x56c36786d30736 0x146428f827106d2 0xa540aa81cd041a 0x28c01c8865015e))) (q (q (w 0xe6402285c90b9a 0xe46d588da8073 0x27e40e782b28073 0x3438b4045870a) (w 0x13d434840a381f2 0x5561928cdc815f 0xe20d4c15b0735 0x73e6d489051b1a)) (q (w 0x20b401c859f07c9 0x28f44254039839e 0x20b41f580390732 0x76201cc8b9039e) (w 0x73e1e8804d00a6 0x836224843f0c29 0x9c61c583211b7d 0xe121c6c5331a99)))) (q (q (q (w 0x127a1ccc389025e 0x363c69443e58886 0x101e07a870287d7 0xffc1db84d70915) (w 0x12c24f44118eca 0x11960d383cd03b2 0xa7c17982ef0709 0x15d62fb85828983)) (q (w 0x149c24d844515c1 0x171e694849a8b7b 0x36fc29385f517c9 0x2fba2e6c7410b93) (w 0x13a43bb468b89de 0x126c6a8854d087a 0x2c7443646e78a9e 0x1d765bf894511fa))) (q (w 0x21e442a838d110d 0x1f3419b875c8f9b 0xbcc14f475d8c96 0x203e1b082e6900b) (w 0x23ec43588850cc2 0x105b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,32039854985043496312889349),(5,1076477972109123718),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,7674638256168252850309),(27,103366240837765),(28,235),(29,66800826099900788803485832),(32,1098981675319574661),(34,19647332235249081842548777),(81,212945636320753039272520499204),(82,2150158270771006131757025436540948),(87,563017030140862524),(101,981902380739747991),(102,100067639189659),(104,7748447747163028619411),(115,1098995419684708499),(119,116560313360519),(124,10256777048639016419346),(139,1121523314164293729),(161,67103426629303556386209934),(163,69827377856572),(170,68725986828350),(179,74357424264358147099312296),(180,4990047236500344315685013342699654),(181,1153058410180567209),(182,8633945524590058242210),(183,14832672853),(184,106115422920873),(193,1315075283132653572),(194,1315079681447600132),(205,810742502202318980),(212,106115624304816),(214,262460819745340580137078677510),(215,10847144907794660253702),(216,10847144912193109417990),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(231,98531291680769657035685929),(238,1035941177416278159),(239,824251651279978631),(240,508942496182009897),(251,1153061705090981983),(255,1806001728584532012),(259,7674750854956036792462),(262,508963938873499696),(264,563003284902903825),(279,138551351550127),(302,9445786914167115235473),(312,122106193731489567728861216),(335,14905230450026009223186),(342,837769598330101906),(350,103366241058964),(355,77380587377131808972079252),(367,104465886920854),(371,1107989974220185750),(380,155039394127890),(382,119859452272786),(383,130300517253180),(384,32038674249289998237212676),(385,563017029805056045),(386,53332622934033),(387,1153058409375260853),(393,68725651284027),(427,38085074311363111413989420),(429,1053948428495978658),(430,9408893426020367302818),(438,572024230469419055),(444,123314529255307582965866562),(454,140204712927415),(460,35738289045525),(469,26374619235),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(475,178125984538628),(482,954875284611965060),(485,32989308690468),(487,1468220762757849094),(488,1468229558850871302),(494,1035945575865450695),(495,963883583378350214),(496,69826370871355),(497,17613609726801645310645872814238875652),(498,52232641437718),(501,30830597092504843537399812),(511,15053020595190753755202),(513,923326993851793540),(515,123615875086332472095555588),(516,932334193106534532),(518,468430992672546863),(519,986377388634980484),(520,1010191112096354314850010677252),(521,119860593524899),(524,4612235519711716900941),(539,76171071275208273185276037),(549,38387453479846891496267846),(562,3837386685925183266823),(565,277330608654923736974124138512),(572,123159329702032),(573,1071984270166769830),(575,75566940623001156706558099),(578,981902380739747986),(585,20771479616327491572077834781940203566),(599,139654687866976),(605,9445881521099197178046),(608,122103906101030099490308114),(622,7084351447509968093238),(648,138553499295956),(649,1008923427472842921),(650,140202833617072),(651,9335151485721131761812),(654,119688342092277903713206338),(687,26106183779),(689,76473782561665268489617573),(692,633901773675207343042540773524),(695,129757942939812),(698,7423673909680171626895559952285734),(708,1076488417469587590),(709,73753035303663852841246740),(710,99517748904069),(711,131404995559591),(712,81917978779698),(715,9408979025203169960124),(717,9445881510650816422063),(733,463901001746030614),(734,69827377684559),(739,12027736554903505084422),(740,4505248724592124453935993383109682540017229868),(741,99517144924221),(742,36907332388349096686604411876596165335405618905132),(747,1639371844329504812),(748,1639378441399271468),(753,138554371571884),(756,30830486412040401280090116),(761,314470321470415540720478142508),(762,13503521126143398363185),(763,13503584177088541343790),(764,13503584176538181550126),(769,131407076245678),(770,139654017433774),(829,14352134411077055889466),(835,1144052860663316666),(837,68725584339004),(843,7637848367305944383630),(849,1153060608667254972),(851,172881056005563541084852520398541734068228),(861,9003056067342384013476),(862,77682892848727232232439986),(868,77380661420849021262217422),(871,1153061708313116862),(872,631423777164660390964994629766),(883,980480551227332701892322541600),(888,2804215883863232135172),(889,1751936540138848260),(890,1769950938648330244),(891,230282539526695494737429979142),(892,1787965337157812228),(893,136905037242564),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,76171514168236915129917576),(900,3350793),(902,3350797),(906,3252503),(908,1143996227424780340),(909,3350807),(912,3350811),(915,3219749),(916,3252517),(917,3285285),(919,3350821),(920,3186983),(922,3252519),(923,3285287),(925,3350823),(926,1769972931565568044),(927,14646976032994075500562),(928,1783483730447679532),(929,14757656497436332810258),(930,1819512527466643500),(931,1842030525603495980),(932,277330607695589446404865884176),(935,3350833),(936,14352044320389790793794),(937,14499618272979467206722),(938,14794766178158820032578),(941,3350847),(942,5131994378050586112873327795634230),(944,3252549),(945,3318085),(947,3187015),(949,3252551),(950,3285319),(951,3318087),(953,14942340130748496445506),(954,26643054691),(955,14610298737421724516418),(956,27381252195),(957,140204712665261),(958,27112816739),(961,3187039),(964,1076422440597127248),(966,15053110685878018850874),(967,14499708363666732302394),(968,14905536733288342437946),(969,3219821),(970,3285359),(971,756685010740740136),(972,4132561606656395673604),(975,109960961769604),(976,954843394345042004),(978,69823362217059870284521639),(979,864771401797632064),(980,1134987379439861884),(981,1143994578694602878),(982,80273342496880),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1067469673342738564),(987,1153060604975915181),(992,1121499673590669445),(998,9334917261701163778102),(1003,614085967227608355171910992020),(1005,1153058410180968631),(1007,1765467134257324038),(1009,508960089911697440),(1011,1008886589873487968),(1013,810728206269186100),(1014,7674633757517434462344),(1016,572010484829134927),(1018,1071984270166646959),(1020,109957673000977),(1022,99515802632276),(1024,1148554809747972277),(1026,14905252968024146075666),(1027,9187550532977523703905),(1029,9335178524913699397813),(1031,1107991623487627414),(1033,103366643851433),(1039,8634116662475879710870),(1046,76169005032684441536299062),(1054,77078356106882334879662240),(1067,37783101318059662709923844),(1080,77078356106882334745444512),(1092,67),(1093,7084373982552213594176),(1095,73752813807609391681863740),(1097,2150098844208105591415721020260358),(1099,1117012568181407864),(1100,887309742778802308),(1103,1116993323036344440),(1105,8560329705973257527462),(1107,1116972980930379896),(1108,8560329705973257527465),(1109,76771438557433324471173196),(1110,77380587633871627382128813),(1140,90713736257586),(1165,1049461872507076812),(1166,1035927977974374454),(1167,69827377741886),(1168,113260906021007),(1169,1071984270166614182),(1170,4685981958661636407358),(1171,572017629976780822),(1172,34088551882774),(1173,9445881522748330311893),(1174,9187586565073144701154),(1175,116558367064148),(1177,1134995625105686592),(1178,626473226744648405331644784657),(1179,16711843924),(1180,2039892),(1181,983124),(1182,2039904),(1183,16644841592),(1184,983136),(1185,12080283700),(1186,9408979022452780179644),(1187,1121499673590669476),(1188,2271904730338006202848682145497134),(1189,1148524018187550862),(1190,92365419872296),(1191,9445881522748867182780),(1192,1148557007965921461),(1193,9408979012007419617453),(1194,123158791979092),(1195,15033172052),(1196,1843284),(1197,786516),(1198,4464621033075656753200),(1199,786518),(1200,1843286),(1201,1157494381789249600),(1202,140200014823574),(1203,140200014921878),(1204,12885590080),(1205,74357498236005668642955430),(1206,12885688384),(1207,17046683744),(1208,9445881522748867313852),(1209,12214501430),(1210,572024229194113079),(1211,9408979022453115945148),(1212,2435213424755130548228),(1213,1112523260997050516),(1214,8633945523490613698722),(1215,12080578612),(1216,30240126828564),(1218,109961162686516),(1219,136905640345652),(1220,1116974629257904180),(1221,81921133150260),(1222,262470492037476332793191841836),(1223,139104663568436),(1224,1098984424098644141),(1225,1148555906575147156),(1226,140754602696880),(1227,1148522370866495638),(1228,855784545856962695),(1229,106115154387079),(1230,1148541612990840974),(1231,631425893227580086235621040293),(1233,5192923329947815094563755007525026),(1234,105007722922016),(1235,1108020210789826710),(1236,1098981675453816980),(1237,1842001935952134150),(1238,1053947328648847525),(1239,13489864790),(1240,983126),(1241,855784546259771542),(1242,9408893424920318804130),(1243,1148557009912496360),(1244,810736450055700532),(1245,127554691555464),(1246,9408852891972372971662),(1247,69825498669118),(1249,77078245480481981489201327),(1250,1148518522240155798),(1251,8560158541147924643976),(1252,10134519894),(1253,968374537145335958),(1254,14429905059),(1255,508960090515800081),(1256,68727664812085),(1257,9482747967847440818229),(1258,88515048603696),(1259,69827377725500),(1260,571992890495352870),(1261,572025878327337013),(1262,32989040255012),(1263,609140252437304072374580330644),(1264,9371954918370892693659),(1265,628941247698974383220416757902),(1266,1044959372659728548),(1267,81917643235364),(1268,68723033915428),(1269,563000534983155732),(1270,69825498636358),(1271,130857387614409),(1272,68723839205408),(1273,10134208599),(1275,35737685065760),(1276,34088551882790),(1277,9445881522749001547998),(1278,2150190453584585897409895756611588),(1279,76171329700799479589470404),(1280,9298226493818341236872),(1281,9076897086833086128283),(1282,9335106447525834768546),(1283,626468388717354948293882445958),(1284,3837233538248413872133),(1285,515044718053547153251739172996),(1286,436899746759057425),(1287,105007051849766),(1288,68725986951200),(1289,67103426624814250410000526),(1290,91812912316438),(1291,76170960756907506736398469),(1292,1121496924677243028),(1293,13221199957),(1294,9335151507164628623556),(1295,1139538264241840292),(1296,76473634987712128386293907),(1297,1098977826827305021),(1298,70729281746455554384216209),(1300,628940642424331266672850813070),(1301,75566866777478066511241399),(1302,1107991623487602838),(1303,53332622876704),(1304,32039854985043497856811012),(1305,138001528119390),(1306,631420149206578397316054794390),(1307,69827377856604),(1308,571992890495377446),(1309,6174711861),(1310,6510256181),(1311,69822679752751),(1312,508942496047636512),(1313,97311141625888),(1314,17181909223),(1315,562985691106377760),(1316,1148555905367113890),(1317,30240126844950),(1318,563017031214440493),(1319,16710811732),(1320,508960090515308561),(1321,1153058410315186357),(1322,9003056067339631689813),(1323,68727664713805),(1324,68726725271643),(1325,68725181653069),(1326,1098981675453816996),(1327,4685981958661636603942),(1328,8634116660276118233255),(1329,62871669684270893737582734),(1330,1098981675453817005),(1331,7674764365755724210318),(1332,67623992074260),(1333,32989040254996),(1334,562985691240636436),(1335,8633945525140149616802),(1336,68727664713788),(1337,12148088979),(1338,1098977826827509908),(1339,900799097895395409),(1340,1139538264241578148),(1341,69825297104947),(1342,6510256148),(1343,9445881518350417797303),(1344,563003286044188704),(1345,9408965512754617868478),(1346,75566940623001157109170323),(1347,37480722203628425615786028),(1348,17614096554156082120664082384234659886),(1349,16711581748),(1351,9445881522749001547966),(1352,46733271146546),(1353,38387232159450402621153321),(1354,572010485164728352),(1355,1148555359906676919),(1356,98410317651988),(1357,83016819294246),(1359,68723168157716),(1360,508960090381090833),(1361,69827377766453),(1362,68725181423666),(1363,9003002017000365522965),(1364,9371909852130196578344),(1365,69827377668149),(1366,9999974485),(1367,8191336257911895883918),(1368,76171329511625752231428244),(1369,8389304340),(1370,8389304373),(1371,633896029395861152452834492561),(1372,77077654900915705845399702),(1373,633902377769060657947357741201),(1374,508942496181780497),(1375,123314344747336099095494722),(1376,572024230469492830),(1377,136904701427878),(1378,9408915964908889538722),(1379,77380070868302693309612176),(1380,5172593872878760172897590335242388),(1381,9372062950879570657340),(1382,77681785814336549386158140),(1383,869298644079460476),(1384,1098981675319574549),(1385,140754200461543),(1386,9445881521099733999806),(1387,1107994922022486151),(1388,139654017376430),(1389,76473192180267822683013265),(1390,4058752127206894788649),(1391,554003234286264390),(1392,69827377872990),(1393,9076870067985174544455),(1394,9445602264932722991264),(1395,9445872479811255574596),(1396,9445786914167584997521),(1397,1040435979809603759),(1398,69827377668156),(1399,4990022472863264745527480802885670),(1400,563012080190726176),(1401,1148524020133937318),(1402,107764153352301),(1403,1035944471051493460),(1404,10000244821),(1405,9076843046387410083975),(1406,572025879736934494),(1407,636364051456599911014700556424),(1408,124807187701924),(1409,9408884439712504553607),(1410,1148554810553598177),(1411,124806717800596),(1412,130303671771268),(1413,1148548762434330790),(1414,77380329122715877623849120),(1415,1040432131183132807),(1416,1143993478645424169),(1417,103366240927877),(1418,8191210148874247389329),(1419,1108016912255041711),(1420,633902378470221580884208165026),(1421,1107986125795221654),(1422,1040435979809628310),(1423,100615380787239),(1424,4685981960860727042096),(1425,9408965512753543889007),(1426,79169199677481),(1427,12148162693),(1428,999899734335553686),(1429,9445602261084432236694),(1430,77077654900917355112841366),(1431,42041784819391696973237508598538043471),(1432,1148524020133961878),(1433,1134986279256465449),(1434,954842291477291049),(1435,109960826855465),(1436,77379886544978794094362786),(1437,1121500773102297223),(1438,15100969012),(1439,9335106449725394895010),(1441,138551150149807),(1443,224308560183346),(1444,106115154362518),(1445,69827377872958),(1446,824251100920053800),(1447,109959283810345),(1448,17114259637),(1449,1130537662727880868),(1450,9445872506202152796324),(1451,633902378211967181993612247202),(1452,1121500773102297238),(1453,572008833883758630),(1454,9445602261084499468448),(1455,9445881522749001416894),(1456,8633945523490613641361),(1458,123314603042287727034376258),(1459,9335151509363249086643),(1460,62129588469808),(1461,4686036006804967399511),(1462,9150454357554480742416),(1463,7121280982050014674960),(1464,9408979023553500029150),(1465,34088551628819),(1466,1108003718786638002),(1467,118210453495989),(1468,53332421550148),(1469,69825498669088),(1470,140204712845505),(1471,106115690905654),(1472,743169262042349609),(1474,35737349496864),(1475,1153061709319749815),(1476,981897982156210240),(1477,247725470047715335),(1478,1144034165945630846),(1479,9408979023552426025150),(1480,1067415241476603984),(1481,9445881489759759892640),(1482,123617351082568498106777646),(1483,869298094457880736),(1484,33539064520742),(1485,16912310332),(1488,8389484636),(1489,67076786446391),(1490,68725651243067),(1491,8389361723),(1492,69827176046639),(1493,6174711875),(1494,69825296998447),(1495,8523702334),(1496,633902074024950215651345022992),(1497,118208238616712),(1498,4132476041012858945552),(1499,69822948237350),(1500,9408979015306088816830),(1501,1139542110049312935),(1503,30239858483222),(1504,247725470584791078),(1505,77078356151936474907336882),(1506,68725651152941),(1507,468430992672219143),(1508,76473560971027511392895124),(1509,1139516820879220884),(1510,11732696752056584101934),(1511,1139516820879220900),(1512,1134976383651856436),(1513,8523702366),(1514,69825297104955),(1515,69825297129531),(1516,8117382613242311696448),(1517,1157494381789184064),(1519,572025879535558743),(1520,3837107435808439205893),(1521,1044935730206638215),(1522,69826370846779),(1523,698225990771489792647470661644),(1524,311992929976338370547801489474),(1525,15053047628335000698926),(1528,14905446628855839596585),(1529,571992890025566240),(1530,981902380337037398),(1531,8633936514641890214050),(1532,1153061708313116865),(1533,68725987065888),(1534,68727664812097),(1535,122609976541310),(1536,131400163115070),(1537,140202162446514),(1538,5704810549),(1539,77078245480477032680317118),(1540,134153036538019),(1541,1130537659036631188),(1542,549493034837270551),(1544,9445687834975312445456),(1545,119860593524848),(1546,2535563669437339004807910449528836),(1547,609136625549358428175966994566),(1548,122602056712224),(1550,77380661420850670529659086),(1551,73753182904654541010337960),(1552,33853944753795585637130301),(1553,463906499438460975),(1554,463901001544548359),(1555,118210252169382),(1556,9076653868811560542377),(1557,42374132388109497791028127430919815206),(1558,9408961004756541432034),(1559,563017030878896181),(1560,53332622876737),(1561,633902378359595182179011248302),(1562,76472859994752709356159124),(1563,633902378470239620021729198242),(1564,9335106467317849448610),(1565,127556503502957),(1566,9445872513900344737965),(1567,9408979019154983493822),(1568,4169450606599229276177),(1569,572019281996005438),(1570,1076457629264707728),(1571,9003056050848098713748),(1572,9113515823514512384134),(1573,1468234508263809030),(1574,21103786607842453527173193406737793068),(1575,103366241132692),(1576,515044717905919157466534314116),(1577,1153058410180968679),(1578,77380587633871627113431205),(1579,47832447107091),(1580,1121523314097315975),(1581,131407076384942),(1583,104465886789671),(1584,797199263834407016),(1585,136905171460193),(1586,572024230469419087),(1587,633902378470266619079974944941),(1588,77078245480485827631570966),(1589,563003285842878496),(1590,563000535318634528),(1591,52232909922324),(1592,1315079681783144452),(1593,1126036811544150194),(1594,1135037411111706810),(1595,463901001544704022),(1596,67076786413621),(1597,9187518950046777983038),(1598,572010484829167681),(1599,77380661294717441678770326),(1600,5704802357),(1601,9002857884217955745925),(1602,9408884439714182586569),(1603,103366241099924),(1604,69825498636355),(1605,53880163885111),(1606,5839020054),(1607,35737685082132),(1608,46733606690866),(1609,46733606707253),(1610,99517144924307),(1611,1153061708313141438),(1612,1153061708312993982),(1613,69827377766460),(1615,140750441922748),(1616,9408839372927153651854),(1617,92918800089233),(1618,571992890830938144),(1619,1121499673456427156),(1621,626471412913706091757287276676),(1623,8744680027829260558468),(1624,9408970018003512787175),(1625,1121516168345706642),(1626,6308945987),(1627,8818336396986193051784),(1628,1112523260527190164),(1630,4686035998007800373303),(1631,81917643235378),(1632,6494042136800291520647),(1633,87970863448199),(1634,572025879736934462),(1635,35738154827793),(1636,1008889338652557408),(1637,1099005867930976420),(1638,571992890830938160),(1639,1153061706366836926),(1640,571992890495377430),(1641,138554371571901),(1642,1139538264241610925),(1643,4169459613797343305769),(1644,562985691106394148),(1645,53330676457520),(1646,53330676531260),(1647,68725986992196),(1648,9003056050848568615076),(1649,508960088569397265),(1650,752158319288533062),(1651,9445746397716004733009),(1653,7932955736241568268438),(1654,1148524020133838998),(1655,1040432131183288470),(1656,117110136520868),(1658,99517749035156),(1659,100617461989524),(1660,100617462030484),(1661,981901280825409620),(1662,631419243840446821342454792354),(1663,139654017433777),(1664,51682885427219),(1665,572013784035156047),(1666,1040435979809603750),(1667,9408911461862038323398),(1669,563003286044188752),(1670,2576128490155799620174094440783916),(1671,562985691710398512),(1672,1098977826827477013),(1673,127006882062505),(1674,15089819494550180372486),(1675,5192923331761572821935160869372066),(1676,170161456337575601869779096912309474443270),(1677,12752183462),(1678,927845989125062799),(1679,614085967227608350223437562001),(1680,1044935730676441223),(1681,563000534513369133),(1682,16040902799),(1683,47832447205383),(1684,1468229559052197894),(1686,9445881521099733999809),(1687,69825498636310),(1688,121502545199184),(1690,9408879915220948369577),(1691,2515298598550982996049172416266306),(1692,6973648475517619568776),(1693,9076667379610442653865),(1694,9187271275161513533573),(1695,572011035121672242),(1696,68725986992148),(1697,1098994319703179412),(1698,69826371084375),(1699,62128917299217),(1701,2576128491667288936085707345477676),(1703,9445872513900345000109),(1704,53332622811168),(1705,1139538264241643693),(1706,262463237744553761983627837444),(1707,152464114477142015958780054190553332850734),(1708,74357719601440899416244374),(1709,16711991398),(1710,1108016365720494249),(1711,2435051291319650533380),(1712,19948899517284195091136516),(1713,9445854496202494558262),(1714,572017631654699070),(1715,136905774579814),(1716,1008926177124515936),(1717,262470492037476332790507159556),(1718,122105418783588137889505312),(1719,68725987065921),(1720,4058752127205888016406),(1721,77380661434355422500454590),(1722,118211661512887),(1723,163426221028544491710826299398),(1724,105565801316527),(1725,119687567288493311217205314),(1726,17114259622),(1727,62128917159968),(1730,130857387352233),(1731,1108020211259728038),(1732,8191336262859966857351),(1733,963883583378350217),(1736,56630687752199),(1737,262474119257666047147430658054),(1738,32040297801484556246286402),(1739,8191336257911895941255),(1740,1108003718115508390),(1742,100617462030357),(1744,463904850171043881),(1745,3837386668332997222408),(1746,97311141642272),(1750,68726725238869),(1751,53332018855953),(1752,53332488618001),(1753,262474118076930293647676858374),(1754,105007723020320),(1755,88515048620080),(1756,135802303979684),(1757,210469755947025351500909035524),(1759,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c0ed823f0361 0x219629387cc9097 0x149c24f80f10eb9 0x14c0eb475d8886) (w 0x22761b48bb890ff 0x22e60c281f5053d 0x6c2465c2a11389 0x31c40c281d903e6)) (q (w 0xcdc5cb48db9096 0x24065a4886a91eb 0x1aca482c4170aa1 0x75c484c6770afe) (w 0x1cb46388bf10702 0x8743568384921b 0x13042be81850c3e 0x1cb448681d903b6))) (q (q (w 0x130622186ff0bd2 0xe1c2bd82ef0c3d 0x2fc46df867717ca 0x68c2f4490d84d6) (w 0x32341a58a9305b2 0x1b4a498c49f0886 0x31c40eb49838f12 0x17a439681a51b46)) (q (w 0x254443649a18dfe 0x31c40ec49c190d6 0x1e2436749f583ae 0x289e01486f08f13) (w 0xd2c493857f05b1 0x1bd42f487850a52 0x30bc43e4a8d8886 0xe2254ec5bf0b8a)))) (q (q (q (w 0x2f5c5f8827184e2 0x21141c688529683 0x2d8e41b8851168b 0x212a5c1c57f0d6d) (w 0x11144c64b978afe 0x2e761d48ae117a6 0xa7a5cfc3c91319 0x295c1ff4bb98dfe)) (q (w 0x2ef629285270cde 0xffc69b873b172d 0x1bc239dc1d70752 0x13641bc4b97882e) (w 0x1bfc6df86b50d6e 0x247c1248b9c86f3 0x9245444b9d95c2 0x17f41bb8a8e9513))) (q (q (w 0xe344604bdd8cb2 0x2d444784bed90b2 0x38c3f34bef90be 0x2d4442c4c0f8386) (w 0xb940208c0e9837 0x26a615089a90cc2 0x35141e8857b0c3d 0x1aa607c3f909b2)) (q (w 0xf245a088db029e 0x1cbc3848c0f1462 0x1d943b187310ece 0x1bc41db80c10ebe) (w 0x126c028841d1112 0x107444486f101e6 0x12744b6849b00a2 0x19845c1887a8e13))))) (q (q (q (q (w 0xa8416f82e50686 0x300423d4b41833a 0xb440d2887b0b56 0x20e44398b4110aa) (w 0x67424d83c701e2 0x6c46078b9e9683 0x1cf439987410e7e 0x2a4c62586b68e7f)) (q (w 0x2fc43b7873f0696 0x8fc5a08bd704d6 0xa401881db03ae 0x107444487090006) (w 0x1c2624e849b00a2 0x2f4439fc4cd17d9 0x222402886f101e6 0x2d4442f4b83883a))) (q (q (w 0x2d8c5c18bee973f 0x107444486f101e6 0x1c5407b4b8380a2 0x2fb638080f68e2b) (w 0xf4430f876f0ef9 0x22ea1fcc3f909b2 0x23ac13b8c01899a 0xc40ed896d04ee)) (q (w 0x126c24e8b830052 0x6140ea47098e12 0x69450486f09707 0x2acc3844a09944e) (w 0x27d2384c48d091e 0x1d9430f872f0afa 0x28c41db80c109b2 0x303e028841d0de2)))) (q (q (q (w 0xcdc5678b2b10d5 0x1b944884c4b874a 0x312e47581651896 0x76c39d827908d1) (w 0x312e625884c8e77 0x35143a8877f0e76 0x76c0eb825f0afe 0x10740788c0f0062)) (q (w 0x126c1e4849d00a2 0x187c2bd8d44981f 0x289c51880c109b2 0x10741e48c0f0052) (w 0x136624e849b00a2 0x1d94398872f11b5 0x183a398c3b70ebe 0x312c46dc26f0bb2))) (q (q (w 0x1dbc1e88d29088a 0x97c39987390f26 0x1cc401881db1096 0x1cc6028841d01e2) (w 0xcdc42f89a911c9 0xdec416880b0c96 0x20b659e88448f27 0x157c30f866d0f26)) (q (w 0x289c1db80c10ebe 0x3c426c87310052 0x126c028841d09ce 0x11146b244d9893a) (w 0xb4416783f91b26 0x289c378803103ae 0x107402880f31412 0xfe624e849b09b2)))))) (q (q (q (q (q (w 0x23c448c862b1015 0x27041508b3105ca 0x214c676883689b3 0x1d8c1db44d989b2) (w 0x23c23c9c72d0e63 0x2f445b189510e7e 0x1b941d2473f89ce 0x145448c49a9866e)) (q (w 0x23c228ac1651352 0x270628a88ef12a2 0xc40ed825f105a 0x1cfc0798a270de2) (w 0x1074273888907f2 0x2acc24e849b00a2 0xfe6246848f0e12 0x23fc384c27716d1))) (q (q (w 0xe7c33f89ac8e7f 0x202c37289a9057e 0x2acc483880b866e 0xa4c39f887d02ca) (w 0x239c424861f0c9e 0x139c1fc85c50b86 0xde21fcc039091a 0x6844c643798e06)) (q (w 0xc07b4c0f8792 0x222455f8a310e36 0x2e4238dc4e9083a 0xb8a5c8c43d088a) (w 0x13dc1fc4c4b86c6 0x2c7c62143f9891a 0x70c2cc4c5d94be 0xd7c0ba8212991b)))) (q (q (q (w 0xe417182e506b2 0x13c42808d6a993b 0x2d040eb4ca981ba 0x2d0624e8025005a) (w 0x10f422288db0c29 0x1c0c2808ca90f36 0x14405e88891682 0x22045e9849d0936)) (q (w 0x2f8246dc3f90d12 0x3744bc4b41804a 0x9401681da97c3 0x1adc2228ca8995b) (w 0x14405e88890696 0x32ee5e9849d0936 0x236e46d85031109 0x2f46568bed17e1))) (q (q (w 0x32ec5f6c97900a2 0x222446d8bd317ae 0x126c02883f9017a 0x22245f048db893a) (w 0x127424d8051017a 0x17142e1861e97c3 0x4c44858d6c99d3 0x33ce06e86ff026e)) (q (w 0x281429983771629 0x9dc0ae88090f9e 0x192c4bb80f104ea 0x1de258ac03909ce) (w 0x33a430f8ca90792 0xe0c1a282cd0f22 0x140c27881370262 0x2f406e86ff0e06))))) (q (q (q (q (w 0x239c6b6438380a2 0x4dc0988cf3162a 0x14405e80dd0dfe 0x222424e849b0706) (w 0x140c1c182771222 0x222446d896d17c2 0x236e24d849d07f2 0x2c5621e84450c1d)) (q (w 0x1a944758b911951 0xa4c31b86e519d2 0x192c19b82c115ce 0x122427380d31112) (w 0x133445f4ae78936 0x2b9c679c8ef1723 0x2f424d80510a06 0xabc1fc849d11b6))) (q (q (w 0x126c028897895cf 0x1bc2694c8891a13 0x2fc41cc4d2b817a 0x25b45e98bd70696) (w 0xbc05e86ff1a52 0x1444448ae70916 0xabc1fc849d0936 0x34ce12487409a53)) (q (w 0x2b8448f8ba7065a 0x342424e4d4995da 0x30241634d099112 0x192c42f81650dca) (w 0x1d026a6cbcb066e 0x5944d4426384c6 0x134c03887e69b03 0x56c0b6811d0326)))) (q (q (q (w 0xa9415e8c091b02 0xe432583370582 0x4740b288e49b07 0x92c03481a50b3a) (w 0xa440ed81d504a2 0x360c12f822716c2 0x5ec318863b0546 0x353460482bd0582)) (q (w 0x121c332864b066e 0xabc1fc80d3092e 0x126c1e3849d01e2 0x34ca6c6c0391a52) (w 0x2b8448f8ba7178a 0x34ce6a488ee978b 0x14437c8bc5117d 0x241a5e2c49d0936))) (q (q (w 0x247a6a4c5bf146e 0x2f1445f81d905a2 0x59408e84cd00d2 0x34cc6a4849d01e2) (w 0x34a46c68d091a92 0x126c01780510df2 0x222424e80bd0916 0x2b9c15783f901a6)) (q (w 0x5f418d82b895cf 0x76c1be8a7a978b 0xa401882b70572 0x34ce0708dba9a53) (w 0x34a41bc4d499112 0xde62478bc5083a 0x2f4028888917d9 0xbc2f44bed97ae))))))) (q (q (q (q (q (q (w 0x1adc24584451a53 0x2fb41a58a931976 0xfe44248839017a 0x126c0288ae71112) (w 0x86415c4bed893a 0x19d41ff4cbb82fa 0x363635b86b5088a 0x28c26c7c88912f1)) (q (w 0x366e1e485e71a8a 0x177440f837117ed 0x366c43d85610ae6 0x1f9442a86471102) (w 0x5ec6488039076a 0x22246848299056e 0x2f4c24e849b01e2 0x2fde246848f083a))) (q (q (w 0x126c02880f30de1 0x1234247841d093a 0x2fde4448bf71b3f 0x220439a8ac11095) (w 0xa5c10c823f0e82 0xae40ed81d70c36 0xa41bc8981056e 0x123c5fb800302fe)) (q (w 0x126c0288889091a 0x2fb21bccbd3093a 0xde65f6837901be 0x367a573cae71059) (w 0x32725f6c98102fe 0x1a84433862b0c6e 0x1b9435186470bba 0x367e1b0839e97ef)))) (q (q (q (w 0x1ad43ba82ed0e81 0x1a84336861f06da 0xc345fb8d9b0c8e 0xa6415b82b502fa) (w 0x127407888891a12 0x107427386e50936 0xdb65e9848d091e 0x2fdc3998ac10361)) (q (w 0xc3410c823f0e7a 0x76c0eb861b052e 0x5fc01482b70572 0x1440788bd306da) (w 0x139c247849d0936 0x6c64448bed091a 0xdb602880e112f1 0x76c399c0ad1abd))) (q (q (w 0x2fde1a78bd48e7b 0x368e14a817d0d4d 0x2b9c1bc80df0361 0x207c2ee85728363) (w 0x23ac6cd88e50ac2 0x22240bd817f06c2 0xed424d849d01e2 0x217c246848f083a)) (q (w 0x366e01c88e70c8e 0x289c0eb8b1f14f5 0x217c6cd82b70532 0x126c02880f11112) (w 0x1234247841d093a 0x3422513c88917da 0x289a53dc0d901c2 0xde457381b101be))))) (q (q (q (q (w 0x13bc18b8b9c8363 0xa6415a8b9106f3 0x1234247841d0936 0x17045708906944f) (w 0x212c2788c0e963f 0x8fc65d87410e6a 0x75c0ed82970e6b 0x1440bf8029056e)) (q (w 0x123c20e849d0936 0xde44774b9d891a 0xadc15a817d144e 0x10745ce8d090532) (w 0x126c444848d091e 0x1444448d33163e 0x19a1bcc49d0936 0x37c5f64a27812a))) (q (q (w 0x22240d88ae706f2 0xde65cb85488363 0x14444484f70916 0x2b9e24e80bd0936) (w 0x1dcc13787a30be9 0x363422286770e8e 0x69427986b70d6a 0x122c5bc8bad05a2)) (q (w 0xbc0168cad03ae 0xfe45f08ae7004a 0x2f4c24d849d1112 0xbb435a40258362) (w 0x28f40124ae78cee 0x197462540258362 0x22240bf86f08363 0x10743784b1f883a)))) (q (q (q (w 0x1445cec48d091e 0x76a5d6c49d0936 0x2eb401481d70e6a 0x222458f82b7052e) (w 0x144246848f083a 0x23aa39ac49d0936 0x2eb64898b1f8dae 0x19ec5f6c77d0c3d)) (q (w 0x28c43af87630792 0x2ad42788315076e 0x1cd40018299056a 0x1234247841d1112) (w 0x1cfc43e467b8936 0x33a432e82931896 0x3c433d88631216 0x19ee01283f9093a))) (q (q (w 0x2a3c61b83630fc9 0x26d239ac0390cba 0x303e01c83630fca 0x30de13782650e81) (w 0x32ee27f84ef0eed 0x253a131c26d04c5 0x357c0eb494f8c8e 0x1be43a08263047e)) (q (w 0xc5c1e5423f9112 0x236e46d884c8797 0xa8458ccb190581 0xdb605e836c9a13) (w 0x1ccc0ec4d339112 0x363e05e8d8e8e67 0x19ea6cdc49b00a2 0x2224399467b97c2)))))) (q (q (q (q (q (w 0x191c34d85728e67 0x3840bf89809b4f 0x1cf26d5cb9d1b53 0x107c34a473d9112) (w 0x1be465d8c150916 0x222406f8daa9b77 0x21f26d5c0f501e6 0x36f647388490a2a)) (q (w 0x4846af814f0275 0x1bc41f983f51342 0x1be438e83830916 0x1c7644480f501e6) (w 0x105c399814d0239 0x694034848b0de2 0x17a44d080931952 0x1c44069849b01e2))) (q (q (w 0x127407a80f30df2 0x196469647119112 0x370e42288471b83 0x23c4422895111dd) (w 0xb4c17b861e9b8b 0x21146c188ee9b8f 0x55c09d4d8390f2 0x108410e871c9b93)) (q (w 0x1bc40ea8ce90e82 0xb441668349068a 0x1be41c183990916 0xe0e44480f501e6) (w 0x1c440d281f31705 0xfcc1fb84210bd2 0x1bfc396849b0de2 0x127407a888901e6)))) (q (q (q (w 0x1c465ec884883e7 0x61430f81f50f19 0x1ccc39e877d059e 0x32a421e84470792) (w 0x4d427881310e22 0xe0c0f9848b09ce 0x1bfc39687030936 0x127407a888901e6)) (q (w 0x122c1f986f0826b 0x9dc6af88db1342 0x3cc444837b04ea 0x36ac1fc813501ea) (w 0x9433d849d0936 0xb4c17a813a83e7 0x29c131829b1732 0x17a44d081a51abe))) (q (q (w 0x122437883f30842 0x3702053c8890df2 0x211c428867d0dbe 0x32a428a83c910a6) (w 0x360c053848b12da 0x4d412f81f31b7a 0x222424b84870cca 0x34c07a80f301e2)) (q (w 0x127424d8dab07f2 0x2e0a012c67b004a 0x73c6dd81a5065a 0x2e8437880a707e6) (w 0xfe401285030916 0x1c0c3b8849b1b56 0x222407986ff0e5a 0x9633d849d01ea))))) (q (q (q (q (w 0x92053c61b0d19 0x12746d583f901ba 0x4d651e80258cf6 0x363a0f9c4f70049) (w 0x357a17ac051005e 0x105c4d0854b02a2 0xbd444486f107e6 0x122c24d802f00a2)) (q (w 0xfe4012849d017a 0xaf2012c1f3026a 0x26d45af4135959e 0x202443385dd0cba) (w 0xe4323867d0d3a 0x146417acb1f03e7 0x2fc21c1c91109ce 0xe0c24643f9852e))) (q (q (w 0x9406f8913147a 0x111e5c3885e8707 0x75a28ac04d10fd 0x145424f804f0096) (w 0x32441fc83848a2b 0xfe63b98dbf063a 0x123c5e2841d11fe 0x149429380df091a)) (q (w 0xe0e4448383004a 0x7ce48881f31225 0x2f6c28c848d09ce 0x30e4433454b81be) (w 0xe440488eb1102 0x1c7668e81488cf7 0x152c290867b1221 0x14a21c1c0250706)))) (q (q (q (w 0x185c3c2854107f2 0x2f1420e8a870ea6 0x1c24246848f18de 0x185a1fcc277041a) (w 0x28c42a5c417083e 0x111e22388f08cf7 0x9444480df07f1 0xd8c5c743838706)) (q (w 0x27f42c143f98cba 0x5f430e8299052e 0xae415a886102fe 0xc3432e86590bca) (w 0x1cce4a78b8f0d9e 0x40c21d8adb0e39 0x205443688ab02b6 0x1f342238b7f0e66))) (q (q (w 0x111e01c85191112 0x40c69686371895 0x221443588ef0cba 0x107427384471232) (w 0x218c0b2883c888f 0x239c485887d120e 0x23c238ec0391006 0x1f3436c87338dca)) (q (w 0x221436f88ee8f9b 0x31bc22387cd1232 0x111e38e848d091e 0x1c7636c86d710f1) (w 0x1cce38e8733110d 0x2152223c0df088d 0x1a40ec47cd970e 0x9451e844690ff)))))))) (q (q (q (q (q (q (q (w 0x14844b644478706 0xb7c0ba8b3e91b7 0xd84081839f1656 0x339a4a7c03902b6) (w 0x1704473860f02b6 0x133442c49a18b7e 0x253c56dc85f13fb 0xae24a7c52111b6)) (q (w 0x2d9a5c1c17d064e 0x207c1718b678bba 0x9540e48b3f0cc2 0x40c16f814900ba) (w 0x1fec0ad864706c2 0x253c46d86e510be 0xe0c28c848d09ce 0xe422380250a42))) (q (q (w 0x268637289a0929f 0xe6a4a7c0df129d 0xed41868573045a 0x7625e2c48f056a) (w 0x47403480751666 0x1ea40cb8bc501a6 0xb8c14986290552 0x7242b08661103e)) (q (w 0x5240ce805d04aa 0x40c499836105be 0x14844a7888510d6 0x9428c8383088e) (w 0x3cc06143838072 0x36a40968b9d0187 0x123414a82b51a4e 0xb5c0d285e8888f)))) (q (q (q (w 0x6943568b46929f 0x253a599c2d705aa 0x37c223494f8932 0x1bc21c1c3831112) (w 0xd8c3664447883e 0x2ad41c14b478cba 0x14a4484849e8707 0x1d4c3c2871301ee)) (q (w 0x22243b987391096 0x34dc13f490983ae 0x127c1c380a90afe 0x1c6c2a08543000e) (w 0x7d40fc82ef1212 0x20140eb81db1096 0xc4014802b053e 0x1d343af83b70006))) (q (q (w 0x22243b987510e72 0x1234247841d18de 0xa439b884a800f 0x3dc4bc87170062) (w 0x112424f85810182 0x187444480070886 0x1cb445c4007891e 0x2400085150e62)) (q (w 0x1234247841d000e 0x2a608387e6800f 0x1e1c180070049 0x23fc38489a110f9) (w 0x123427384f711ce 0x1c01289070a32 0x30620e8be8800f 0x2f4466b8bad03e5))))) (q (q (q (q (w 0x2224060843f0892 0x9c2060c4e70a32 0x2f920f9c275029e 0x9ac5f8857f1b7e) (w 0x212c0ed81d7093e 0xc018802901ee 0x179c5f641f98e72 0x7e451842718d56)) (q (w 0x149c3b987530e26 0x33a41c188890182 0x10740128c6f000e 0x27d2060c48d091e) (w 0x127c025804f0f26 0x28c40fcc0010886 0x1074518429f8002 0x31bc246888919d2))) (q (q (w 0x56c47a46ab891e 0x1cec440884d10ce 0x3dc0ed849f04be 0x1aac00180310052) (w 0xa7c3a987810e26 0x12344448ce9083a 0x312207bc48f18de 0x240417386ab80ba)) (q (w 0x24cc1b081030292 0x3dc428886b110a 0x107414f80c10a32 0x33a42478c6f091a) (w 0x22240128383000e 0x161c0ce84d881ef 0x2f44078875d10ca 0x1124293849f16c6)))) (q (q (q (w 0xa7c06080f70886 0x123c63784e7083a 0x944448ce9091a 0x1e53e80070706) (w 0xe2a060c2f51225 0x9dc07bc1370262 0x30627385190182 0x2cb407e81070f51)) (q (w 0x33dc2c68a7502e6 0x21ac48c864f0542 0x2c6217ac03910a2 0x2c7c32582a11012) (w 0xbd45b188670072 0x1bc226cc91301a6 0x2b5432c886108ca 0xe3406b83990686))) (q (q (w 0x222433e8b9f0dae 0x2e0408e4465805e 0x23c40ae810319ee 0x152c232458790da) (w 0x2d8c26c82770b0e 0x34c17a80c10916 0x20e433e8b468183 0x221a232c853106e)) (q (w 0x353442a87e51a12 0x30439984650c96 0xe4069851905ea 0x32b4444867a8183) (w 0xbd407b848a85eb 0x212442680f784ee 0x136606085270a4a 0xbc2a5c8891461)))))) (q (q (q (q (q (w 0x33dc0bd85148b0f 0x7f467480bf1772 0x76a33dc0d31112 0x1ac1e884c1121a) (w 0x1c1c3b481f3093e 0x1bcc37a86ff12f2 0xb0c06b817b0a2a 0xa8429380d31112)) (q (w 0x219c017864b0cf6 0x7ce06b8ca880d7 0x34c161817b0a2a 0x122c44482a10c96) (w 0x149c035886711fe 0x3da035c4d90182 0x149c292806b0e12 0x35344b6406b8182))) (q (q (w 0x33cc03580d3105a 0x1ae0038383004a 0x9dc2a082f50915 0x20e42f2884d19ae) (w 0x19741ba8b8f0da6 0x214c42488370cfa 0x146c290851f0a32 0x105c0a985508183)) (q (w 0x147c33d80f78b0e 0xbd601784890a36 0x122417a886301ed 0x122a17ac51b0a3e) (w 0x30417a84c189ee 0x13665a8888685eb 0x1b641cf47079796 0x21b45bf833702b6)))) (q (q (q (w 0x30417a870710aa 0x1192060c52101a6 0xbd642988390db2 0x1ac29080c117a1) (w 0x1e1c18025000e 0x1ae32c85fd16e1 0x202447b80c1940a 0xe4325867d0d42)) (q (w 0x244c232cb1f11d6 0x1c1c13b820c8e0f 0x110c383c44915ba 0x1cfc5f447178a32) (w 0x3cc5b947178e2e 0x9dc2e48bf08e5b 0xc401481db04d6 0x1dcc1ff87a30e06))) (q (q (w 0x2ebc2e4c527053e 0x1c5c1a58a930e5a 0x1f94060887a8e2f 0xe4325895112ee) (w 0x13342ed84768183 0xcdc2ad86a315d2 0x30440a888702ba 0x254443c40c18072)) (q (w 0x112456e80c111e2 0x1ccc5f4843b0886 0x30628c88890e22 0x11de14e8d3f0e59) (w 0x75c1e882cf093d 0x187c38180310052 0x1cc6293877d08ee 0x1c0c018802903ad))))) (q (q (q (q (w 0x3604440473798ae 0x97c137873b91d6 0x352c018802903b6 0x1cc423b86770e06) (w 0x1cdc0cf81a50efa 0x1dcc3a983ff0ed2 0x1d362938889053e 0x21f4149815d1015)) (q (w 0x3043a68ce911ce 0x31bc416864b0e2e 0x1234247841d09ce 0x2b3a060c0391112) (w 0xda44ce839f049e 0x335c44286df1382 0x112424f80f11222 0x24645f48443087e))) (q (q (w 0x1c5e477815d120e 0x86413681570271 0xc4014802b03b6 0xbe42e487031a96) (w 0x1df439884770cee 0x1c7c39b819f034a 0x1d541ff87230ed2 0x1c5c29387730ea6)) (q (w 0x3044838851053e 0x123c63784e7083a 0xe62014c889091a 0x594163402b84ee) (w 0x1ccc40a88f1110e 0x594564839e8183 0x1344fa41398072 0x127a136c1a3009b)))) (q (q (q (w 0x1bd407a81a3009a 0x17740cd404d8e4e 0x1cc61c1882c8b93 0x1d9c3a6c1a507a1) (w 0x1cbc3af826d0e6e 0xfd41fe8411076e 0x1d7601788890823 0x179430e8a0f0d9d)) (q (w 0x1d9e0d28add0b0a 0x127c05e80f50de1 0x9444483f50eba 0x127a3aec02f0706) (w 0x240798c570e9a 0x1e143c3804d0eda 0x94444875d0a52 0x127a3a6c02f0706))) (q (q (w 0xfcc22181f91a56 0x2224017874d0ebb 0x941c180070052 0x1c242808be88e9b) (w 0xd242ba478189ae 0x69416b82d90c3a 0x119428088aa8aeb 0x1e1c3ca87810aea)) (q (w 0x146422184990a52 0x132232c4d709ce 0x135c294878501ba 0x122c232849f017a) (w 0x119438380291112 0x22243a6848b09ce 0x941c180070a32 0x1cb449844658e62))))))) (q (q (q (q (q (q (w 0x171435945758696 0x98413585f50b9a 0xac37c86ff0732 0x1343ce857501ea) (w 0x1cb42938889005e 0xe1a2baca930696 0x15d424581370262 0x14a209bc0290696)) (q (w 0x1343c285cd8822 0x16642d588be8beb 0x15842fa8c57033a 0x1c1e1e389190cb2) (w 0xf3462b84111519 0x126438388fb034a 0x14a41fa83b68e0f 0x13438187850eca))) (q (q (w 0x1cc624f80bd01ea 0x4dc23288890e0e 0xe0c0038029005e 0x335c4884707804a) (w 0x1194383843f0892 0x941c18007026e 0xfcc3c089108e0f 0x122c27384d70e2e)) (q (w 0x4dc23288510e0e 0x941c180071112 0x119644485f4826f 0x1192060c0c110a5) (w 0x2224398802f01ae 0xbc444875d005e 0xd7601c835c88cb 0xd6a109c0390425)))) (q (q (q (w 0xe44cf435b8072 0x1c1e01c8a168beb 0x277a398c039103d 0xe4382474d8072) (w 0x1d7601c89fe8e0b 0x21c23c0c03914dd 0xe450347958072 0x202e01c89ac900b)) (q (w 0x2ba240fc0391369 0xe459c484b8072 0x21c601c8b3e90cb 0x2d5a455c0391409) (w 0xe459648b98072 0x240601c8ab691eb 0x52484c0391571 0xe455d40158072))) (q (q (w 0x24c601c89a2921b 0x6a4bcc03916c1 0xe400f401b8072 0x267601c8ac8803f) (w 0x20f212ec03904b9 0xe4512483d8072 0x268601c8d16933f 0x5b24bec03912f9)) (q (w 0xe4530416d8072 0xe601c8a349347 0x239c43e815d1869 0x85c3a449ad9006) (w 0xa6c3948bbf04c6 0x349c28a826d039e 0xbc02687691a52 0x26d63b783d08e93))))) (q (q (q (q (w 0x270600484770efa 0x222442689ad0e92 0x277e24c852701a6 0x73c14d8729186d) (w 0x27fe3b48d2704da 0x2816017804d1a52 0x281e293884901ae 0x30dc3b985d50c21)) (q (w 0xd3c3be87750e82 0x1cb423b819f0d5e 0x281c4d68a0518ae 0x1494069888913be) (w 0x175601484650a4e 0x1ccc4b689511b85 0x139c06980c10cfa 0xa409b84650916))) (q (q (w 0x1a2400380250706 0x110c65449df839a 0x6943b38c571b22 0x122c273871113be) (w 0x222439980c108ca 0xa406981370a32 0x941c18689000e 0x26b46544465839a)) (q (w 0x127c05e80f5105a 0xa406981371112 0x9423285270706 0x73434480070916) (w 0xeac33b8ba28ecf 0x9bc3b4876f0e8a 0x465683d1177e 0x1344ff85e893bf)))) (q (q (q (w 0x97c39d49df93be 0x85c3a0473b995a 0x73c14d8729177e 0x1da4693851504da) (w 0x277c39d804d0bd2 0x126423285271112 0x34c09b89ad0ece 0xe0c34480070052)) (q (w 0x149c4e081cd004a 0x1d9c344800708ca 0xe0c41681cd004a 0xa6c61b426d839a) (w 0x1cee307861704e2 0x357c0e98bb704c5 0x37220e9c8890df2 0xbe411f82630432))) (q (q (w 0x27d4167861f0cee 0x1c7c37c8c7103a6 0x22243798725001a 0x1cf40978224847f) (w 0x67c0e880930e8a 0x187c33b86ad05a6 0x22020e8c8890dfe 0xb3c0ea817b1792)) (q (w 0x55a112c64b0526 0x874049813b0156 0x76c0ec86a7033e 0x187c0e8867705f2) (w 0x108439d823f044a 0x26b41ff8417083e 0x1be4381848901a6 0x2f4006871f0dfe)))))) (q (q (q (q (q (w 0x1cea055c889005e 0x21341ff8417083e 0x1de405581579092 0x1be437f870f0e46) (w 0x2f407a804d0e06 0x9b401785d5093e 0xe0c00380291112 0x149c2928689026e)) (q (w 0x2ae0e6802508ca 0x253c16986af15b9 0x220419b82c50526 0x74c39d81d502f6) (w 0x26b41ff8417083e 0x149406981370c96 0x1be439b84650a4e 0x1bcc39289f50dfe))) (q (q (w 0x69462b88891b22 0xe0c014802f0156 0x7343448007004a 0x1cdc37c86ff02ae) (w 0xe0c0148889005e 0x9423285270a4a 0x2ac0d28d9118ae 0x55e0e68689000e)) (q (w 0x122c0f989ad1091 0x149c0558d9102ae 0xa409b80d308ca 0x1c4448383004a) (w 0x371a055c1cd0d12 0x89430f41578536 0x357c0ab878d04c6 0x1be4381868913ea)))) (q (q (q (w 0x55e44486f30e4a 0x5446af827f03b5 0x7d417881850276 0xb3c30f878d05f2) (w 0x1c0c3448157033e 0x1bcc392800d0e3e 0x90c2fc41579112 0x10840ab860f0c2e)) (q (w 0xffc24f8417083e 0x147c3818d290ef2 0x94055851b0a42 0x1e743a5848901a6) (w 0x1a24003802f009a 0x55e0e688890706 0x3d424f8a050e91 0x1c444838302ae))) (q (q (w 0x94055851f0d12 0x56c3ca4157839a 0x55c401890b10fa 0x73401280ab0a42) (w 0x214c44e884682af 0x2f3430f41d19072 0x1dc41d5875b03a7 0x127c0cf83d10ed2)) (q (w 0x3cc05f8c570e5a 0xe0c0e881570012 0x147c34480070a32 0x73401280ab0a42) (w 0x187412482d282af 0x69456e85850bee 0x105c6d88d5e83eb 0x2ac28d851f07fe))))) (q (q (q (q (w 0x27d439b8489004a 0x315c6c886f30e4a 0xbc0d283831112 0x8960e68689000e) (w 0x364411283f71411 0x22240ab81a518ae 0x13040e68689000e 0x55e0558a7d0156)) (q (w 0x1c0c0a9890507fd 0x73a112c02f1112 0xb6420b85510702 0x3d40d1829f093e) (w 0xe0c0268769044a 0x147c34480071112 0x55c0e680250a36 0x8fe01784890156))) (q (q (w 0x1f7c1d5878f0c3d 0x2fc396849f068a 0x1c11f800901e6 0x146c290851f0d12) (w 0x55c0e680250156 0xe24165861e847f 0x98e6458bf10f22 0x55c39f823f0981)) (q (w 0x98c39b423f8156 0x1dcc14f877d1ada 0x123c2a184f3157e 0xe0c39f823f091a) (w 0x147c34480071112 0x734012851b0a42 0x154211fc0ab02ae 0x13dc0a9848b172e)))) (q (q (q (w 0x2822131c8891682 0x98c246848f09e6 0x8fc0d28c571b22 0x1a2400380ab02ae) (w 0x1d72055c1cd1112 0xed420a88bf0b56 0x1cb20abc5610c9e 0x1c0c0cf80bf03a6)) (q (w 0x74e3ad802f0e6e 0xffc6bd8775053e 0x8fe28d85210a3e 0x55e428815711f5) (w 0x98e34a812f0aa1 0xe0c20b841f02ae 0x55e24481cd0156 0x8fa136cba1120d))) (q (q (w 0x22241c1802502ae 0x2ac244826d039a 0x105c20f826282af 0x55c0038587047f) (w 0x146c28f80ab04da 0x55e24481cd004a 0x13020c2c21f0309 0x3f4054415782ae)) (q (w 0x187c17787428153 0x614392872b0abe 0x161c26d8a590d16 0xbc24480071742) (w 0xe0c0fc85150012 0x187a004c1cd004a 0xedc05f875f0abe 0x942c384db182a))))))))) (q (q (q (q (q (q (q (q (w 0xbc0e680071112 0x19ec43140bf8012 0x363c1f242639092 0x98c0128009017e) (w 0x260e68383005e 0x13c05fc04b13e9 0x145463881cf093e 0x363c1e8849e839f)) (q (w 0x1e1c393876d039e 0x107c51b85290f0a 0x9400483f307ea 0x12240e680070706) (w 0x122a004c157005e 0x1c004826d8a06 0x104424f4009839a 0xe0c01280f5053e))) (q (q (w 0x222437881cd1112 0x9fc0fc86f084ff 0x94444838301ae 0x2e840178009039a) (w 0x17f4567427f8912 0x1b7c1b486cf073e 0x1c0c3ba8476858b 0x149c14f83ff0eee)) (q (w 0x24cc16289190a4a 0x214444288fb11de 0x22241c1827f120e 0x2ac0e680250a32) (w 0x9fe017800902ae 0xeac3b681cf03a5 0x1e143c3878b0e4e 0x1ea20e9c02f0a52)))) (q (q (q (w 0x28dc67942c581f6 0xfcc1fa841f03a6 0x22241c1802504fe 0x240ab80ab039a) (w 0x9443c040098912 0x1b7c0b281390746 0xa4c3278a2283a7 0x17144248ce90d26)) (q (w 0x73c0f9427f8b7e 0x1ddc397876b01ba 0x135c444838307fe 0x14040e680250916) (w 0x9b20e7c0090916 0x1c5c42841f38012 0x73c1f9852703e6 0x55c05588890706))) (q (q (w 0x2424584d709ce 0x2e8a0abc1cd004a 0x140c48341cf8ce6 0x2ac004848b02ae) (w 0x55e09786948013 0x147c444823f1461 0x13d40e680250a36 0x7520f9ccdf005e)) (q (w 0xaf41cd817b04be 0x13d413f81f2847f 0x7ce0e680d30706 0x24440a882790159) (w 0x105c21080931abe 0x122c1ff823d13ea 0x1c0c567870f0e4a 0x8fc02686f31952))))) (q (q (q (q (w 0xda462b8d911682 0x221448c81a502b6 0x7cc003890710a2 0x9428f85210a36) (w 0x2ac0e688890706 0x2152049c00901a6 0xc3434540ad89b2 0x8fe0ad8b7f047e)) (q (w 0x2fa411f81a70de1 0x34c0e68889004a 0x140c24580dd01ae 0x69c05f849e847f) (w 0x2fe39386f5079a 0x9429483f5047d 0x35c06e80bf0f0a 0x2fe0e683831112))) (q (q (w 0x110c0fc8d8f093d 0x2fc05641a787e6 0x122c0d380930012 0x941c180dd0a06) (w 0x34940a440ad839a 0xdd436f80bf8d9e 0x20e44dc88530206 0xe0c0568845106e)) (q (w 0x15dc0e680250a32 0x59a056c0930012 0xa8432e8363161a 0x19bc52b858682cf) (w 0x122c05685250a4e 0x2b60e680250a06 0x26740d3c1d30d9d 0xb4c2f5835483a7)))) (q (q (q (w 0x112430e81f5174e 0x7d60d28add0b0a 0x24c0fa84430b99 0x1343ce87850eae) (w 0x122c0128703177a 0xe0c4448b410a06 0x69462b8d91039a 0x9fa004c0ad0012)) (q (w 0x7341c180090a06 0x2ac0498cf301a6 0x2112049cab30013 0x543f540ad97de) (w 0x1c53e802883eb 0x7341c180250126 0x1aac0a440078012 0x40c1b082df05c6))) (q (q (w 0x147c07b40098542 0xa7c37840298a36 0x122c3458695083e 0x374281832504c6) (w 0x22241c1802501ae 0x752049c007039a 0x2fc40c2839905a2 0x1bcc37f849f0e4a)) (q (w 0x186c2948d270886 0x1a2c34886950f0a 0x140c5d38325009a 0xe0c01280d701ba) (w 0x7cc00381cd1112 0x140c5d0404d8126 0x9b2026c04d01ef 0x9402680930aea)))))) (q (q (q (q (q (w 0x13600381cd0706 0x2aca049c3490e89 0xa7c112404d809a 0x1234245841701ae) (w 0xe0c0a984f70aa2 0x146c28f89071112 0x7340268137004a 0x1ec2003c0ab000e)) (q (w 0x371443c402595e6 0x2ae17a8850809b 0x4de00a801f0f61 0x25f20c2c781073d) (w 0x1b7c1d1839f065e 0x1b7c0d341f386d2 0x69e3ec8827133a 0x34540fcc2951a4d))) (q (q (w 0x59455681a6844b 0xd720d3c007104e 0xe8c1d2823f866a 0x1e041ae839e84c7) (w 0x98e1318281050e 0x9b61d387e31461 0x55e017885702ad 0xc341618af50d29)) (q (w 0x9e6643818f0c9e 0x1e0213fc64f188d 0x6c0fa429f8366 0xa1c1ae41f5803e) (w 0x9b2165c39f074a 0x147c28d882f02ae 0x122c0178519034e 0x205a0d3c007091a)))) (q (q (q (w 0x12340d382ef81be 0x69e00388351066 0x79c08080770f59 0x1b7c1cb82570fae) (w 0x18dc1ae86cd0da6 0xb0c19a87810c62 0x63c3278c8712fa 0x125c4048a7302e2)) (q (w 0x5cc67a42f18a32 0x173c4c142f582ee 0x15cc1c786310c6e 0x193c6438b070586) (w 0x5342a28263031e 0x122c1da802f04da 0xbd428c851f0a36 0x5940e942f981a6))) (q (q (w 0xed444741d38dbe 0x321c583830d0916 0xbe4477818f0c9e 0x146406982f503a6) (w 0x34c332848705e2 0xbc606f884c83a7 0xbc217ccd231aed 0x2142178c1a703a6)) (q (w 0xbc13680df02ae 0x74c28f851b0916 0x20b20abc2f1034e 0x69c0e9815701be) (w 0x74e06f885282af 0x25f4136c3650745 0xbc60b88c870f02 0x122c1da827903a5))))) (q (q (q (q (w 0x69c06981571232 0x640ba802482af 0x9600e81770026 0xe20abc1570919) (w 0x69e081803986ea 0x9e41c0c0df1071 0x259c31b86cc8707 0xe3e32e810306ea)) (q (w 0x259c65186d10291 0x19740ef810306ea 0x122c1da838283bf 0x1c40d888501a6) (w 0xfd4294415782ae 0x55c246438387e6 0x17d4151897c82af 0xcdc60482bd0582))) (q (q (w 0xcc44be43998c96 0x56c165c9950596 0x1e5a1d5c6d90fba 0xe8a1f2c015003e) (w 0x1b6416543f392fa 0x34c16382ee8597 0x1c3ec815b091a 0x2ab41cc42ef8db2)) (q (w 0xe6451d83aa8733 0xe72177c15705de 0x30243bd897d06ba 0x1b64325833702e2) (w 0x4040c687aa873b 0xb043eb82bd054a 0x121c3258337155a 0x1c41a8665092e)))) (q (q (q (w 0x7c21d5c15b0a7e 0x74a208c16d0316 0x3020e9c48d0756 0x25f2060c0d301be) (w 0x25f21d5c9a902e2 0x10861d2839f06b2 0xcc4438897d16b9 0x30424644658842)) (q (w 0x3060ab82ef03a6 0x5643df8aa11101 0x2eec0f341d3829a 0x18c41bb8c6904a2) (w 0x63415e82c31156 0x3ec08087a700ee 0x192c0e987d701e2 0x19f43f28665092e))) (q (q (w 0x34c1c0853f110e 0x1234003881b090e 0xbbe1bb821283a7 0x74e06081d302ad) (w 0x192c1bb8cb916bd 0x206c28c8c871156 0x11de06987e5000e 0x130632e8c0f0d99)) (q (w 0x5221c0c4770701 0x27e080809f0286 0x12320a1c5dd12e1 0x55c39988870702) (w 0x25ea060c0c103a6 0x31b43a241578c42 0x36414a82f883a7 0x74a17cc31f03f2))))))) (q (q (q (q (q (q (w 0x23a42b741d38626 0xe0634885cf0c36 0x74c1c58241070d 0x6ec615884683a7) (w 0xdd44b28325033a 0x11de32e88510206 0x21ac26cc31f0d29 0xa424544db906e)) (q (w 0x21aa014c0c1091a 0x16dc13f427984f2 0x145645f827f831e 0x20622afc61b0565) (w 0x1234069800704f2 0x208213cc48b076a 0x16164138575899a 0x1f43e145cd800e))) (q (q (w 0x5343eb811d099a 0x1bfc0e9814f0b9a 0x3c405e80f5064a 0x125c2438443093e) (w 0x122c01780d30cca 0x1d1c3bc41d3891a 0x2fa4192868a8bab 0xa4060827903a6)) (q (w 0xa8c63a41d39112 0x193c58382c30ae6 0x74c419818f190e 0x34c060837b000e) (w 0x74e246848b076a 0x122c20f83250d29 0xed4069851504f3 0x9e441945158916)))) (q (q (q (w 0x30400381d30a2a 0x16b466541d3891a 0x16042d688608a2b 0x2fa422184490ade) (w 0x186c30c82b302f6 0xc7c2e786910d16 0x1c40c883709b6 0x122c1da88890052)) (q (w 0x123226dc0c103a6 0x1c26d882d05f2 0x3040e988890052 0xe1213cc0c104f2) (w 0xbe61598d77042e 0x214226dc57d035d 0x74c246827901be 0x6545a6890883a7))) (q (q (w 0x1f6441a8cf70b1a 0xa8424680d3000e 0x12340698cf903a6 0x157c348427983a6) (w 0x20a42d588208abf 0x11240bd85810ade 0x18645f482b30886 0x107c348868b0c36)) (q (w 0x205c26c831f0b9e 0x122c13c83b51756 0x160600380c10052 0x9e428c847710a5) (w 0x74e0e985810182 0x348c15987930305 0xc7c20f86910c36 0x122c01781d309b2))))) (q (q (q (q (w 0x3060608007091a 0x30413c8a3b10a1 0x83413d87c88183 0xb0a0e9c8eb1946) (w 0x2d7a13cc17702e6 0xb0c455863106ee 0x63c3258279190e 0x19641b780be88ef)) (q (w 0x31fa05fc8b90426 0x30f405f458186ee 0x192c0ae85811156 0x1b3a2fac6d70cfa) (w 0x1a642b945f786ee 0x63c6438477160e 0x16dc46044778c96 0x11dc0c78b070ae2))) (q (q (w 0x34c32585190b9a 0xa4246848b076a 0xddc4e145cd8182 0x37c41b461d8cb2) (w 0x1e2233bc5cd091a 0x35e422f85cf1342 0x19f44bb855b0d3a 0x160405f467b8dae)) (q (w 0xa42e6882c817f 0x1e2c1c186f08d27 0x1a4c11281f901b2 0xbc44480290cee) (w 0x2132014c48d0916 0x2a843dd42259476 0x205c0ef8159029a 0x1234069822501be)))) (q (q (q (w 0xa45a28519000e 0x123406f80c10b9a 0xa451d88528053 0x63c52e40298b9a) (w 0x89627b80288183 0x22aa1c1c7d7104d 0x1f9c0ac80951942 0x38c07487c90d4a)) (q (w 0x183c0e9827b0b9e 0x23ac24f80f1041a 0x23bc026867d0c96 0x146400388270ff6) (w 0x136224843f0886 0x9e40e9c5811155 0x19f432586d70d42 0x1b5c4a980be841b))) (q (q (w 0x2e422e6c7d91066 0x110c24f80f1041a 0x184c404420d8a32 0x173c0ba81e704be) (w 0x1a8415d811b03a6 0x19f432586d70d3a 0x3c42e6820d1722 0x1124026815d093e)) (q (w 0x14045f48443087e 0x139c28c80070a06 0x2224112802909ae 0x193c0c78514809b) (w 0x254440881f2841b 0x63405488f48a03 0x127a2e6c7fb030e 0x13dc422461381e2)))))) (q (q (q (q (q (w 0x13459e804d0052 0xdcc32389a0809b 0x19de083899886e7 0x34da349c5030051) (w 0x9441e46a78bca 0x180c2058a128d57 0x8140dd82a91a4a 0x25944b386d30402)) (q (w 0x1fec0818375034e 0x69e42f865d0cfa 0x23bc00388270a32 0xb2a357c693044a) (w 0xa54648887902b6 0x209c3fd88ef0d5e 0x1340038693044a 0x1abe39281828d27))) (q (q (w 0xe8c5a182871491 0x1b7c1b18421168e 0x259c0698a988da3 0x1a4a0efc10303be) (w 0xe3440c470f82ba 0xb2c43547179066 0x206a391c7e110aa 0x1c96419881907f2)) (q (w 0x1b4640886d11109 0xfe45af87e506e5 0x1974368867d0dae 0x146400387250e46) (w 0x13434982af09ce 0xdce38780290a06 0x19ea368c0070e2d 0x1f8443588670c8e)))) (q (q (q (w 0xc7436881df06f6 0x1464281870f06e6 0x134157802909ce 0x136c30f41df8d26) (w 0xc9c0618d6086e7 0xad42478031025a 0xa5444480df1302 0x1c02681df03f2)) (q (w 0x193c06040298052 0xdc41b58212809b 0x77e0b284648183 0xa6112802912dd) (w 0x89627b8be10919 0x34c2a6814d0fad 0x199424b8487091a 0xbc1bc436b8a7e))) (q (q (w 0x13dc444848d0916 0x89424e80f301ea 0xdaa1bcc029044b 0x2e721b5c49d01e2) (w 0x13dc1b544658062 0x14dc29d8b8889b7 0x6d404e80668cf7 0x1c3e29d8c328d27)) (q (w 0x61238bccf91089 0x3c429983690b02 0x205c24e81650dbe 0x1c3ec88271036) (w 0x1f5c17a81f2830b 0x125c243848d01a6 0x3c44b6815b0cca 0x140c28041f3893a))))) (q (q (q (q (w 0x23ba280c4e702ca 0x139c4a885010a06 0xde40c281f312da 0x6161bc882d0052) (w 0x5dc0ba89c50fc1 0xc94223869483e7 0x123424580bd01ba 0x127424d80511112)) (q (w 0xcec15f44478a06 0x1fec15088f50b9a 0x2e143a045018c96 0x9ec55e8349068a) (w 0x1be40a687c911d6 0x34c01783831946 0x3cc07a848d0916 0x1274078850110be))) (q (q (w 0x125c243882711de 0x140644480070cca 0x20cc2c0c5330be9 0x74c64345cd8fb2) (w 0x9e436b853302ba 0x133445f81d38c96 0x3c424680d30b9a 0x111c0038501093a)) (q (w 0x20b40148379030a 0x172c1c5450186f2 0x23ac0a687c904f6 0x125c24383831946) (w 0xe0e00388270cca 0x22ac0c785b719c1 0xed403786931166 0x38c074848f0fce)))) (q (q (q (w 0x126c1e3838301a6 0x23bc325849d01e2 0xe0e00388270ff6 0x254c299815d017d) (w 0x172e3ec88330dae 0x1eb4455806f0d25 0x79a2e6c0f11012 0x117c0ba861704be)) (q (w 0x5742ad80bf0236 0x3a415d85cd0a66 0x25dc2e781d301c6 0x192c36b89530d3a) (w 0xf1c2e58cf30cfa 0xe0c24e80f10936 0xde40c28447000e 0x20b428084e70052))) (q (q (w 0x2ad4477418586f2 0x209c43c815b0596 0x1a920e9c7fb000e 0xc343148d690bc2) (w 0x1bdc4b385370a76 0xe433e8895034e 0x139c42f80f10ff6 0x123c23282b6834f)) (q (w 0x12340d3848e8707 0x14455a88ef1a92 0x127400388270936 0x324c014818506f2) (w 0x69e0c2837903a6 0x6120e9c41f076d 0xaa4677444781be 0xd8c14383a288cb)))))))) (q (q (q (q (q (q (w 0x111c55945018dbe 0x20cc0b286aa8ab7 0x353a2e5c81b1032 0x173624684e70c8e) (w 0x19f438e89f30072 0x5943f28855110a 0x17322f0c0070b96 0x1404442867d0e3a)) (q (w 0x127407881f30072 0x1c2e585e10e46 0xc410e8d608a03 0x3cc4c082b5091e) (w 0x140414a81f9093a 0xa400384470ab6 0x22240d3818506f2 0xf9600d83e486f3))) (q (q (w 0x6140d38ab50da1 0x4de00d81368a03 0x21641e48cef1169 0xc437c84cd0eee) (w 0x13c414982990572 0x22242808c91063a 0x127424d805101e2 0x123420e81a70052)) (q (w 0x6141bc8447091e 0xc418d8d60834f 0xa540798981056a 0x144223848f034e) (w 0x22241bc849d0936 0x6160148007030a 0x21c20d3c3590425 0x25ba14cc4211656)))) (q (q (q (w 0xa60c28029044a 0x6161a482690711 0x16c4677863b1151 0xd660798382844b) (w 0x145a1bcc1511501 0xa941bc88330c96 0x1ee403c80710f2e 0x3c40ad8d1f023a)) (q (w 0x121c29f8521093a 0x1c40b8665092e 0x1334413407981a6 0x1e6003807906f3) (w 0x1c03c8a7d06f1 0xa4003881b1042 0x1ecc2d888a880f3 0x1ab41a883728843))) (q (q (w 0x5221b9c2d505ae 0x15ec3be44478686 0x19bc35882f30c3e 0x187c2bd8d9285e7) (w 0x11141d38a8889e3 0x13c2280c49b0d62 0x1dcc1798501059a 0x1ac41d38051088a)) (q (w 0x13fc277848f0936 0x19bc48f848d093a 0x1b940ef42cd8052 0x13c61868aec83bf) (w 0x33ca280c029190e 0x156e6438517866e 0xa429080d30a02 0x14842ad45019566))))) (q (q (q (q (w 0x7c22adc5010052 0x63c0b885b712fa 0x1f9c03784d30af7 0x172e3328497090e) (w 0x3a407180290a42 0xeac5c8455b8ab6 0x156e2ad850102b6 0x2044567864b1811)) (q (w 0x1e4280855b0412 0x14060378cc28413 0xa22adc4cd10e5 0x20b2104c20911b6) (w 0x178601485cd8a42 0xa1c1ad42098412 0x21922facc9f074a 0x17d419c833112fa))) (q (q (w 0xd7c0d346d18dca 0xaf40f1839a834f 0x3c408e84f103c7 0xa448f849d0686) (w 0x13c603c820902b6 0x3c408e835b03c5 0x127415e818702e6 0x56c26d84f10a2e)) (q (w 0x172a0f1c0790412 0xeaa278c4db0ff6 0x13c45c8864b1812 0x6d403781e68757) (w 0x20443d4897d09e3 0xcdc1978acf0576 0x38c07482cd0756 0x1e40ad81e301a6)))) (q (q (q (w 0x136c43c41e38412 0x1e410481e30ab6 0xeae26d89b883c7 0x125c24389f30fad) (w 0x8241d58b3d0cca 0x211228bc1e300f2 0x78c104807909b6 0x34c16688510da2)) (q (w 0x1f7441c83ab0a2e 0x1e603c820903c6 0x6be0d789b50e71 0xb642bf824700a6) (w 0x1e20f1c49f124e 0x6ba104c02918fa 0x2d6c222857f048e 0x144003834b0d6e))) (q (q (w 0x6be014849d0936 0x82600382090b09 0xb361d984210f3d 0xd2c293800703c5) (w 0x17bc35941e38052 0x148467c8ada8757 0x1e7a210c0290412 0x1f5c266811d00ee)) (q (w 0x29740c380c089b7 0x79a28bc8ab0cee 0x7b22adc8ab049a 0x145a2bfc1bd0b5a) (w 0x1f9a28bc64b0032 0x145a2c2c79f099a 0x33cc2c2867706e2 0x3a4559851795b6)))))) (q (w 0x148421080d301c6 0x136a210c2090052 0xc341c3814d0a02 0x125c2438a73190e) (w 0xd2c10480f10cca 0xa4210807903c6 0x9b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,544992735355641897),(4,8191223664072585445536),(5,1076477972109123718),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,140200685887542),(20,4649124500410815144021),(21,508942496181854229),(25,7674638256168252850309),(27,103366240837765),(28,9408663730893022838934),(29,66800826099900788803485832),(32,1098981675319574661),(34,19647332235249081842548777),(38,103366375415977),(53,9408979015306290380975),(60,36573917221508354666922036),(73,122105418783589787358388268),(79,8191336267255999774855),(81,212945636320753039272520499204),(82,2150158270771006131757025436540948),(83,68726725247027),(84,1008906931979452512),(85,67102024384000181699788852),(86,1008875592206434356),(87,563017030140862524),(95,77380661294707545201705110),(96,105015642783906),(97,3209981194294503047187),(101,981902380739747991),(102,100067639189659),(104,7748447747163028619411),(115,1098995419684708499),(119,116560313360519),(123,8389484629),(124,10256777048639016419346),(139,1121523314164293729),(154,7121258459652959666300),(155,981897982156128310),(156,633902377437019264621860896916),(161,9445881522748866920621),(163,69827377856572),(170,68725986828350),(171,135802303979668),(179,633902377621486702610177392800),(180,4990047236500344315685013342699654),(181,1153058410180567209),(182,869298093988085922),(183,14832672853),(184,106115422920873),(193,1315075283132653572),(194,508942495712141344),(205,810742502202318980),(211,869299743725289634),(212,106115624304816),(214,262460819745340580137078677510),(215,299613529878627967729737932855),(216,1148524020133937302),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(231,68726053888055),(232,76472749255711231345950772),(233,178128199131140),(238,1035941177416278159),(239,9335065917328345866402),(240,508942496182009897),(241,2454434036765757205130160565051414),(249,140198672515126),(250,981897982156111924),(251,1153061705090981983),(252,47832447229959),(255,1806001728584532012),(259,7674750854956036792462),(260,50779349013319003994234932),(262,127006747828393),(264,563003284902903825),(265,102266259734690),(274,8523301094442847772822),(279,138551351550127),(287,9408708777335999340706),(302,1153027619626958993),(305,77380661164108104280064160),(310,1153027619291521184),(312,14905541230839850590258),(316,134152566628500),(319,905331289389080724),(332,633901771793472790146952986774),(335,58337644489923968843964578),(342,837769598330101906),(350,103366241058964),(354,1134990128218931324),(355,77380587377131808972079252),(357,9408978994411810865312),(358,59848580340443732211957862),(367,104465886920854),(371,1107989974220185750),(375,1148522920823586978),(376,77378373713793171227672724),(377,122106193817073904104497211),(378,12148039828),(380,1338799984786681399450123550998534),(382,119859452272786),(383,130300517253180),(384,32038674249289998237212676),(385,563017029805056045),(386,53332622934033),(387,1153058409375260853),(393,68725651284027),(427,38085074311363111413989420),(428,1764780105273679245737902731329542),(429,106115691282594),(430,1148524020670759074),(437,51081580427684767418998869),(438,25692293401736602496196629),(441,5963342888958177492461695891849222),(444,110512193667112),(448,70124929224335269256724533),(449,25692108875746869006974982),(454,140204712927415),(455,140754602934455),(460,77078355922228152147607637),(462,1148557006153883817),(469,572024230469156911),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(475,178125984538628),(482,954875284611965060),(485,68723436593188),(487,1468220762757849094),(488,1468229558850871302),(494,1035945575865450695),(495,963883583378350214),(496,69826370871355),(497,17613609726801645310645872814238875652),(498,981897982156013608),(501,30830597092504843537399812),(505,77378373754334914192621728),(508,1148557008100139191),(511,15053020595190753755202),(513,923326993851793540),(515,123615875086332472095555588),(516,932334193106534532),(518,468430992672546863),(519,986377388634980484),(520,70124818827634442331504776),(521,119860593524899),(524,4612235519711716900941),(528,3671415751790830979205781847982132),(539,76171071275208273185276037),(547,999887088273965119),(549,38387453479846891496267846),(562,1040432130579153043),(565,277330608654923736974124138512),(571,77078356052840788484497556),(572,123159329702032),(573,1071984270166769830),(575,75566940623001156706558099),(578,981902380739747986),(585,20771479616327491572077834781940203566),(599,139654687866976),(605,9445881521099197178046),(608,77380661420835823968157760),(620,563009333223759925),(621,3671482605086498040808575471362100),(622,7084351447509968093238),(632,792729753027379335),(640,92919471177863),(648,138553499295956),(649,1008923427472842921),(650,1099005315826131108),(651,54710128994657005669711926),(654,119688342092277903713206338),(677,3911115110478942609412),(685,5131922579947303091869184901267592),(687,563000534983155748),(689,76473782561665268489617573),(692,633901773675207343042540773524),(695,129757942939812),(698,15100870696),(701,7416460411876467294344),(703,1040424433662099591),(704,9408979012004802216086),(706,80273342496864),(707,3911115110478942609429),(708,1076488417469587590),(709,73753035303663852841246740),(710,99517748904069),(711,131404995559591),(712,81917978779698),(715,9408979025203169960124),(717,9445881510650816422063),(733,463901001746030614),(734,69827377684559),(739,12027736554903505084422),(740,9335119953376042066052),(742,810717758291107892),(746,3911169165218134999084),(747,1639371844329504812),(748,1639378441399271468),(752,445694988059958411716532543540),(753,138554371571884),(756,30830486412040401280090116),(761,314470321470415540720478142508),(762,9445602263832808669344),(763,1153061708313116847),(764,13503584176538181550126),(769,131407076245678),(770,139654017433774),(777,10134151238),(782,1148555359436914863),(827,104465886945415),(829,1148540514217754688),(835,1144052860663316666),(837,68725584339004),(841,7305698876042572267655),(843,7637848367305944383630),(849,1153060608667254972),(851,4847802938558483737880125975920706),(853,9408978994412750372918),(855,1747420847360221188),(861,9003056067342384013476),(862,77682892848727232232439986),(868,77380661420849021262217422),(871,1153061708313116862),(883,980480551227332701892322541600),(888,2804215883863232135172),(889,1751936540138848260),(890,1769950938648330244),(891,230282539526695494737429979142),(892,1787965337157812228),(893,136905037242564),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,9298280533713791295624),(899,9298203972522273767557),(900,508965588744806441),(902,3350797),(903,633902378359595182180152098990),(904,8117134914162153488436),(906,1787958740423688198),(907,8264965596672353370164),(908,1143996227424780340),(909,2150175606465360032563105712234502),(912,3350811),(914,77077212111474248343011368),(916,3252517),(918,47832917008403),(920,1040435979809554582),(921,1157564200911634496),(922,77380661434355418943291456),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,74357940741665912989597844),(935,3350833),(936,14352044320389790793794),(937,14499618272979467206722),(938,14794766178158820032578),(942,9298258019017209512132),(944,3252549),(945,3318085),(949,3252551),(951,3318087),(953,14942340130748496445506),(954,26643054691),(955,14610298737421724516418),(957,140204712665261),(960,869298644079460514),(961,3187039),(970,9408978994412616171680),(971,756685010740740136),(972,4132561606656395673604),(975,109960961769604),(976,954843394345042004),(978,69823362217059870284521639),(979,864771401797632064),(980,1134987379439861884),(982,80273342496880),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1067469673342738564),(987,1153060604975915181),(992,1121499673590669445),(998,77380661434346623453364278),(1003,614085967227608355171910992020),(1005,1153058410180968631),(1009,508960089911697440),(1011,1008886589873487968),(1013,810728206269186100),(1014,7674633757517434462344),(1016,572010484829134927),(1018,1071984270166646959),(1020,109957673000977),(1022,99515802632276),(1024,1148554809747972277),(1026,76471236595698683505442950),(1027,9187550532977523703905),(1029,105015844151461),(1031,1107991623487627414),(1033,103366643851433),(1039,1148522920622260386),(1061,1153027620096721041),(1074,9445746381770133438626),(1080,1139516821281816738),(1087,617050326775963686),(1092,67),(1093,7084373982552213594176),(1097,2150098844208105591415721020260358),(1099,1117012568181407864),(1100,887309742778802308),(1103,1116993323036344440),(1105,8560329705973257527462),(1107,1116972980930379896),(1108,8560329705973257527465),(1109,1139514621721690274),(1110,77380587633871627382128813),(1116,77380661402821424854696098),(1125,1148518522441482390),(1146,9408663735841026490518),(1152,77378373754332164943773841),(1156,9408663734191759048854),(1158,77380661164111952100982929),(1165,1049461872507076812),(1166,1035927977974374454),(1167,69827377741886),(1168,113260906021007),(1169,1071984270166614182),(1170,4685981958661636407358),(1172,34088551882774),(1173,9445881522748330311893),(1174,9187586565073144701154),(1175,116558367064148),(1176,633901773675207329297907171490),(1178,626473226744648405331644784657),(1179,16711843924),(1180,2039892),(1181,983124),(1182,2039904),(1183,16644841592),(1184,983136),(1185,12080283700),(1186,9408979022452780179644),(1187,1121499673590669476),(1188,2271904730338006202848682145497134),(1189,1148524018187550862),(1190,92365419872296),(1192,1148557007965921461),(1194,123158791979092),(1195,15033172052),(1196,1843284),(1197,786516),(1198,4464621033075656753200),(1199,786518),(1200,1843286),(1201,1157494381789249600),(1202,140200014823574),(1203,140200014921878),(1204,12885590080),(1205,74357498236005668642955430),(1206,12885688384),(1208,9445881522748867313852),(1209,12214501430),(1210,572024229194113079),(1212,869296994543485073),(1214,869296994543542434),(1215,12080578612),(1216,30240126828564),(1218,109961162686516),(1219,136905640345652),(1220,1116974629257904180),(1221,81921133150260),(1222,262470492037476332793191841836),(1223,139104663568436),(1224,1098984424098644141),(1225,1148555906575147156),(1226,140754602696880),(1227,1148522370866495638),(1229,106115154387079),(1231,7121298999747663904913),(1232,633901773896676362166604251298),(1233,1040433780048076967),(1234,105007722922016),(1235,1108020210789826710),(1236,9335065917328211706016),(1237,1842001935952134150),(1239,13489864790),(1240,983126),(1241,855784546259771542),(1243,1148557009912496360),(1245,127554691555464),(1246,9408852891972372971662),(1247,69825498669118),(1251,8560158541147924643976),(1252,10134519894),(1253,968374537145335958),(1254,14429905059),(1255,508960090515800081),(1256,68727664812085),(1257,9482747967847440818229),(1258,88515048603696),(1259,69827377725500),(1260,571992890495352870),(1261,572025878327337013),(1262,32989040255012),(1264,9371954918370892693659),(1265,628941247698974383220416757902),(1266,1044959372659728548),(1267,81917643235364),(1268,68723033915428),(1269,563000534983155732),(1270,69825498636358),(1271,130857387614409),(1272,68723839205408),(1273,10134208599),(1275,35737685065760),(1276,34088551882790),(1277,9445881522749001547998),(1278,15100985398),(1280,9298226493818341236872),(1281,9076897086833086128283),(1285,515044718053547153251739172996),(1286,436899746759057425),(1288,68725986951200),(1289,67103426624814250410000526),(1290,91812912316438),(1292,1121496924677243028),(1293,13221199957),(1294,9335151507164628623556),(1295,1139538264241840292),(1296,76473634987712128386293907),(1299,7305658333200229924999),(1300,628940642424331266672850813070),(1301,75566866777478066511241399),(1302,1107991623487602838),(1303,53332622876704),(1304,32039854985043497856811012),(1305,138001528119390),(1307,69827377856604),(1308,571992890495377446),(1309,6174711861),(1310,6510256181),(1311,69822679752751),(1312,508942496047636512),(1313,97311141625888),(1314,17181909223),(1315,562985691106377760),(1316,1148555905367113890),(1317,30240126844950),(1318,563017031214440493),(1319,16710811732),(1320,508960090515308561),(1321,1153058410315186357),(1322,9003056067339631689813),(1323,68727664713805),(1325,68725181653069),(1326,1098981675453816996),(1327,4685981958661636603942),(1329,62871669684270893737582734),(1330,1098981675453817005),(1331,7674764365755724210318),(1332,67623992074260),(1333,32989040254996),(1334,562985691240636436),(1336,68727664713788),(1337,12148088979),(1338,1098977826827509908),(1339,900799097895395409),(1340,1139538264241578148),(1341,3468379745757845430293),(1342,6510256148),(1343,9445881518350417797303),(1345,9408965512754617868478),(1346,75566940623001157109170323),(1347,37480722203628425615786028),(1349,16711581748),(1351,9445881522749001547966),(1352,46733271146546),(1353,38387232159450402621153321),(1354,572010485164728352),(1355,1148555359906676919),(1357,83016819294246),(1358,105561505751093),(1359,68723168157716),(1360,508960090381090833),(1361,69827377766453),(1362,68725181423666),(1363,9003002017000365522965),(1364,9371909852130196578344),(1365,69827377668149),(1366,9999974485),(1367,8191336257911895883918),(1368,76171329511625752231428244),(1369,8389304340),(1370,8389304373),(1375,123314344747336099095494722),(1376,572024230469492830),(1377,136904701427878),(1378,9408915964908889538722),(1379,77380070868302693309612176),(1381,9372062950879570657340),(1382,77681785814336549386158140),(1384,1098981675319574549),(1385,140754200461543),(1387,1107994922022486151),(1388,139654017376430),(1389,12214599734),(1390,4058752127206894788649),(1391,554003234286264390),(1392,69827377872990),(1393,9076870067985174544455),(1394,9445602264932722991264),(1395,69825297096763),(1397,1040435979809603759),(1399,4990022472863264745527480802885670),(1400,563012080190726176),(1401,1148524020133937318),(1403,1035944471051493460),(1404,10000244821),(1405,9076843046387410083975),(1406,572025879736934494),(1407,636364051456599911014700556424),(1408,124807187701924),(1409,9408884439712504553607),(1410,1148554810553598177),(1411,124806717800596),(1412,130303671771268),(1413,1148548762434330790),(1415,1040432131183132807),(1416,1143993478645424169),(1417,103366240927877),(1418,508966138500735047),(1419,1108016912255041711),(1421,1107986125795221654),(1422,1040435979809628310),(1424,4685981960860727042096),(1425,9408965512753543889007),(1426,79169199677481),(1427,12148162693),(1428,999899734335553686),(1429,9445602261084432236694),(1431,42041784819391696973237508598538043471),(1432,1148524020133961878),(1433,123315119501559102571880470),(1434,954842291477291049),(1435,109960826855465),(1437,1121500773102297223),(1438,15100969012),(1443,9445881521098123124919),(1444,106115154362518),(1445,69827377872958),(1447,109959283810345),(1448,17114259637),(1449,1130537662727880868),(1450,9445872506202152796324),(1452,1121500773102297238),(1453,572008833883758630),(1455,9445881522749001416894),(1458,123314603042287727034376258),(1459,9335151500565008507053),(1460,62129588469808),(1461,4686036006804967399511),(1462,9150454357554480742416),(1463,7121280982050014674960),(1464,9408979023553500029150),(1466,1108003718786638002),(1467,118210453495989),(1468,53332421550148),(1469,69825498669088),(1470,140204712845505),(1471,106115690905654),(1473,29140078370836),(1475,1153061709319749815),(1476,981897982156210240),(1477,247725470047715335),(1478,1144034165945630846),(1479,9408979023552426025150),(1480,16913277052),(1481,9445881489759759892640),(1482,123617351082568498106777646),(1484,33539064520742),(1485,16912310332),(1488,8389484636),(1490,68725651243067),(1491,8389361723),(1492,69827176046639),(1496,633902074024950215651345022992),(1497,118208238616712),(1498,4132476041012858945552),(1501,1139542110049312935),(1503,30239858483222),(1504,247725470584791078),(1505,77078356151936474907336882),(1507,468430992672219143),(1509,1139516820879220884),(1511,1139516820879220900),(1513,8523702366),(1514,69825297104955),(1515,69825297129531),(1517,1157494381789184064),(1518,1153061709319823535),(1519,572025879535558743),(1521,1044935730206638215),(1522,69826370846779),(1523,698225990771489792647470661644),(1525,15053047628335000698926),(1529,571992890025566240),(1530,981902380337037398),(1531,69825297080375),(1532,1153061708313116865),(1533,68725987065888),(1534,68727664812097),(1535,122609976541310),(1536,1843312),(1537,140202162446514),(1538,5704810549),(1539,77078245480477032680317118),(1540,134153036538019),(1541,1130537659036631188),(1542,549493034837270551),(1544,9445687834975312445456),(1545,119860593524848),(1547,609136625549358428175966994566),(1548,122602056712224),(1549,140201155797046),(1550,77380661420850670529659086),(1551,73753182904654541010337960),(1552,33853944753795585637130301),(1553,463906499438460975),(1554,463901001544548359),(1555,118210252169382),(1556,9076653868811560542377),(1558,9408961004756541432034),(1559,563017030878896181),(1560,53332622876737),(1563,14610330271413866733609),(1565,127556503502957),(1567,9408979019154983493822),(1568,4169450606599229276177),(1569,572019281996005438),(1570,1076457629264707728),(1574,21103786607842453527173193406737793068),(1575,103366241132692),(1576,515044717905919157466534314116),(1577,1153058410180968679),(1578,77380587633871627113431205),(1579,47832447107091),(1580,1121523314097315975),(1581,131407076384942),(1582,55313890842610679671480414),(1583,104465886789671),(1584,797199263834407016),(1585,136905171460193),(1586,572024230469419087),(1587,633902378470266619079974944941),(1588,77078245480485827631570966),(1589,563003285842878496),(1590,563000535318634528),(1591,52232909922324),(1593,1126036811544150194),(1595,463901001544704022),(1596,67076786413621),(1597,9187518950046777983038),(1598,572010484829167681),(1600,5704802357),(1601,9002857884217955745925),(1602,9408884439714182586569),(1603,103366241099924),(1604,69825498636355),(1606,74357498236005667501957255),(1607,35737685082132),(1608,46733606690866),(1609,46733606707253),(1610,99517144924307),(1611,1153061708313141438),(1612,1153061708312993982),(1613,69827377766460),(1614,9076667379610442629270),(1615,140750441922748),(1617,92918800089233),(1618,571992890830938144),(1619,1121499673456427156),(1621,626471412913706091757287276676),(1623,8744680027829260558468),(1624,9408970018003512787175),(1625,1121516168345706642),(1626,6308945987),(1627,8818336396986193051784),(1629,119688268305299409180672066),(1630,4686035998007800373303),(1631,81917643235378),(1632,6494042136800291520647),(1634,572025879736934462),(1635,35738154827793),(1636,1008889338652557408),(1637,1099005867930976420),(1638,571992890830938160),(1639,1153061706366836926),(1640,571992890495377430),(1641,138554371571901),(1642,1139538264241610925),(1644,562985691106394148),(1645,53330676457520),(1646,53330676531260),(1647,68725986992196),(1649,508960088569397265),(1650,752158319288533062),(1652,876594),(1653,7932955736241568268438),(1654,1148524020133838998),(1655,1040432131183288470),(1656,117110136520868),(1657,16912449632),(1659,100617461989524),(1660,100617462030484),(1661,981901280825409620),(1662,631419243840446821342454792354),(1663,139654017433777),(1664,51682885427219),(1665,572013784035156047),(1666,1040435979809603750),(1667,9408911461862038323398),(1669,563003286044188752),(1670,2576128490155799620174094440783916),(1671,562985691710398512),(1672,1098977826827477013),(1673,127006882062505),(1674,15089819494550180372486),(1676,170161456337575601869779096912309474443270),(1677,12752183462),(1679,614085967227608350223437562001),(1680,1044935730676441223),(1681,563000534513369133),(1682,16040902799),(1683,47832447205383),(1687,69825498636310),(1688,121502545199184),(1689,3136266277794537988117),(1690,9408879915220948369577),(1692,6973648475517619568776),(1693,9076667379610442653865),(1694,9187271275161513533573),(1696,68725986992148),(1697,1098994319703179412),(1698,69826371084375),(1699,62128917299217),(1700,3136189716049103593478),(1701,2576128491667288936085707345477676),(1704,53332622811168),(1705,1139538264241643693),(1706,262463237744553761983627837444),(1707,152464114477142015958780054190553332850734),(1708,74357719601440899416244374),(1709,16711991398),(1710,1108016365720494249),(1711,2435051291319650533380),(1713,9445854496202494558262),(1714,572017631654699070),(1715,136905774579814),(1717,262470492037476332790507159556),(1718,122105418783588137889505312),(1719,68725987065921),(1720,4058752127205888016406),(1721,77380661434355422500454590),(1722,118211661512887),(1723,163426221028544491710826299398),(1724,105565801316527),(1725,119687567288493311217205314),(1726,17114259622),(1727,62128917159968),(1728,1139534413736353968),(1730,130857387352233),(1731,1108020211259728038),(1732,8191336262859966857351),(1733,963883583378350217),(1734,1010197459362776192571587182654),(1736,56630687752199),(1737,262474119257666047147430658054),(1738,32040297801484556246286402),(1739,8191336257911895941255),(1740,1108003718115508390),(1741,3468379728713334562820),(1742,100617462030357),(1743,1153027620096893088),(1744,463904850171043881),(1745,172881056005563541084963187352185109266436),(1746,97311141642272),(1747,9335070436322008604836),(1748,382836208453361669),(1750,68726725238869),(1751,53332018855953),(1753,262474118076930293647676858374),(1754,105007723020320),(1755,88515048620080),(1756,135802303979684),(1759,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc45d89251169 0x157467245cb831e 0x15fc2b881ed11ca 0x1334327818f0b6e) (w 0xed42c2806f0b96 0x34c07180e9091e 0xd2c0f1849909b6 0xa403c85210842)) (q (w 0x1c5c42f41e38412 0x108467c89fc8843 0x1b9a26dc2090843 0x14fc3eb814d0e2a) (w 0x125c24380bd09b6 0x1441d480f10cca 0x8240f1849d0936 0x153c21e871a89b7))) (q (q (w 0x108429f87d7029a 0x121c26d848d091e 0x1440788665092e 0x8240f1849d0936) (w 0x31f428185168843 0x34c07180e9091a 0xa403c82090842 0x10860c78cca8413)) (q (w 0x1e40f181af0411 0x3572104c5e103c7 0x136e3308d1315b2 0x211468189ab157d) (w 0x20fc11284cd108e 0x20dc00388171076 0x126c02883c701e2 0x122c24e848f017a)))) (q (q (q (w 0x145e0f182090052 0x1224266836b1089 0x21121b5c007102e 0xdac24684cd0e36) (w 0x3c411288470792 0x20fc24e8051078e 0x1c40b88370936 0x826104851703c6)) (q (w 0x78c10485cd035d 0x2d2203cc02900f2 0x25b40ef81af82ea 0x78e602807883bf) (w 0x292104c21f0565 0x122403c80a5863a 0x77c1d3836b883a 0x1484081850319e6))) (q (q (w 0xa429281e30a4e 0x145e5d4838483bf 0x77e0ef8a3b00f1 0x2922c2cab500f1) (w 0x8c1db40a5874e 0xd840a280c70fce 0x1d443af80a510f2 0x40c3eb80ef074e)) (q (w 0xabc24384970cca 0x29443c40ef80f2 0x122420e80ef02b6 0x149c292851900f2) (w 0x77c51d80290a42 0x148456d81e300f2 0xc40c140a58052 0xc7c34782b9043e))))) (q (q (q (q (w 0x60e2f7861081df 0xa4292852706d5 0x21c41cf41df874e 0x206c59483610dca) (w 0x2064081815d0fb2 0xae40ef8a3a8573 0x29441385851066 0x1c28c852103c6)) (q (w 0x32ea052c0790052 0x122c06c80e10df2 0x3bc1a941df891e 0x1dcc394875705e6) (w 0x12242778cbb0ea6 0x77c124866f14ae 0x126c0288ae1088a 0x3846aa40ef9902))) (q (q (w 0x12341818ae701b2 0x14412480ef13ae 0x320424e849b15c2 0xa4003866f123e) (w 0x1ffa077c0a500f2 0xa620efc17719de 0x13345c8896d0fde 0xdb424d41e38a7e)) (q (w 0x1e4640849d091e 0xc7437b4299814a 0xae624d8051074e 0x2e440f186e512d9) (w 0x5944b641e38a7e 0x127407882b903c6 0xa6407780a500f2 0x9145ca40ef8a7e)))) (q (q (q (w 0xa6651e88ea83c7 0x239215cc06f0f3d 0x317451e88b3044a 0x3c424d83c70532) (w 0x29403c8029093a 0x13dc42f40ef81de 0x89407789fc844b 0x29453d40ef81de)) (q (w 0x29603c80ef091a 0x209a077c0070aea 0x29403c80ef147a 0x15f41e840a5800e) (w 0x1ce4356876f0c3e 0x12641b982d705aa 0xc46b540ef8a4e 0x37c24782b7083a))) (q (q (w 0x149c077849f01e6 0x7e414a80070a4a 0x29403c80291112 0x1d041a88d8c81df) (w 0xc410e87030df2 0x107437b82b715ce 0x12740798c050912 0x7e414a80ef0936)) (q (w 0x29403c80291112 0x239a014c0791476 0x1ac42908079899a 0xa445b85c10b8a) (w 0x6ec2c188f2814b 0x3be2e185c1033a 0x3bc112c37505c1 0x242c32e80071056)))))) (q (q (q (q (q (w 0x212443182a1014a 0x3bc17242f38052 0xa4415849d01e2 0x3dc0144303800e) (w 0xdb6688848e86d7 0x1dfa1b9c02f0de1 0x150423485290f06 0x23fc5b4860f04f6)) (q (w 0xff41fb83fb0b7e 0xdcc24683d18b82 0xdac483864b06da 0x1c415889b07ee) (w 0xa7414980a51092 0xa42e185c50c3e 0x193c1b6429d85e6 0xdf45b488fe86d7))) (q (q (w 0xa42e285bf0d1e 0x12344558ad086db 0x19f432583d10c3a 0x23cc16c836d120e) (w 0x3d424f83cd00a6 0x2944858803053a 0x187c149851905e6 0xa442485c30b8a)) (q (w 0x241c2738398853b 0xa7443e80f70e22 0x242c42480071056 0x1082052c029014a) (w 0x16c407b89070c96 0x160c1da88f3116e 0x187c14982cf06d6 0x170c2e085c5093a)))) (q (q (q (w 0x20ac42482f3014a 0x892052c0070052 0x1e4290890b0cba 0x218c003882b01de) (w 0x171430f8293052a 0xa445b80a50b86 0xc0c32e890a800f 0xa4c2e080070d62)) (q (w 0x171430f829510c6 0x1e01480a50b86 0x2032014c29519d1 0x1e60b987dd1432) (w 0x2962d781690b31 0x5aa077cad90b29 0x3de42889870dc2 0x5a632185b51609))) (q (q (w 0x2b62112c4370add 0x36744bf429d84b2 0x227c47a42cf800e 0xbce18287ba85b3) (w 0x36e2181cd3b0f01 0x156a182c1871a72 0xc14060436b8576 0x1bc33b81b905ca)) (q (w 0x40c07480e3114e 0x33e4003880d0542 0xdb628c8b22860b 0x2a521b9cab31229) (w 0x29f4477437d89ea 0xf3608a8cf88733 0xf4616088ab1561 0x5d41d983ad0ae5))))) (q (q (q (q (w 0x38c69e82e50372 0xbec1098229046e 0xb940ba83d10576 0x19145ac86571636) (w 0xf3402682a106f6 0x2f2c1b94305860a 0x41c07488a6879b 0x1c44183cd018a)) (q (w 0x1e040d389b287ef 0x188440743fb866a 0xc2c06388a6883b 0x26cc16f82130372) (w 0x61c64e81a70c56 0xfec20e804114ba 0x203444183cd07ee 0x22121e6c2a1000e))) (q (q (w 0xfee45583f79566 0x30a220ec88b19f1 0x329c53a8781034e 0x108632286570542) (w 0x1082181c2a10605 0x10761e6841d022a 0x191420e811504f1 0xfec026441d879a)) (q (w 0x195c17281751636 0x251a1fdc2a1079a 0xfec1818c9d030e 0x195c20e82e502ea) (w 0xb3c1508305079a 0x5a60b488448607 0x16bc491829d1151 0x195c172863b05be)))) (q (q (q (w 0x2acc07b8844853b 0x13dc0b440f798fa 0x213c07b8853091a 0x3de1678303000e) (w 0x2acc42886e302d5 0x213c3218007109e 0x5aa0b4c839000e 0x3dc0b4416b8c86)) (q (w 0x314a07bc2cf0606 0x62c53c41698b5e 0x3ec08088a6859f 0xc1629f89408607) (w 0xe6c05c80970f01 0x117c23387d1051a 0x330445343cd901a 0x47407180e90576))) (q (q (w 0x3a404f88a687f7 0x1bc453441d81c6 0x1f5c1fd80e301d2 0x108629b889687f7) (w 0x245a234c537024d 0x14a624e8521073a 0x1dc12b825103cd 0x14041bb88a70da6)) (q (w 0x7c42d681ca8ab7 0xcfc03b822903ce 0x18c415188a70ab6 0x193c16189930a02) (w 0x14cc5568a73031e 0x286c2b9457d82ba 0x2c1c151833f046e 0x1a240c7864f0586))))))) (q (q (q (q (q (q (w 0x275c2be89168b0b 0x15f61bd8689061a 0x140c2be8af9190d 0x229a2bec00711da) (w 0x170e280811d00ee 0xaf22e2ca7315f2 0xdec57c818f0b0a 0x2a843e8458589ea)) (q (w 0x16142be45cb921e 0xc3456640f781ee 0x2be42818c8705e2 0x342a178c80d02ca) (w 0xc0c28c8077079a 0x56c3eb855b121e 0xd9c4768497090e 0x3a42c686310c6e))) (q (q (w 0xe6c3c083fb0606 0x34bc48b815b06d2 0x121c53982f111da 0x5c44be818f092e) (w 0x1c07b8883101a 0x3c40ad85c485e3 0x1c07b888305e2 0xbc6003893e81ef)) (q (w 0x11da1e6c5e715bd 0x148448b84f71436 0x220c0a9854d0a32 0x23b427b8aad0a52) (w 0xbc6003891505e2 0x1a4c1b5869707b9 0xdae45581b5013a 0x2740f3824d0291)))) (q (q (q (w 0x17742ab8213036a 0x225a1fdc6a50d42 0x14142858553083a 0x204c15f863707f6) (w 0x229c037857f06d6 0x13340ae85c301d2 0x63c539864f101a 0x13dc65185ca86d7)) (q (w 0x29e410943fb82a6 0x13dc55683fa883b 0x125c078836b11da 0x10b41e2436b800e) (w 0x17742db86a50ae6 0x5b4074863714f2 0x25f415e8b01057e 0xdac441833702e2))) (q (q (w 0x63c07b891505e2 0x1c40684870c9e 0x204c580841c81ef 0x7b40f8824b1156) (w 0x63c04185b705e3 0xfee07d87b086d7 0x8dc20ec42f0bc5 0x321c58385710ada)) (q (w 0x10b60c785b50c8a 0x10b223bc7b50ad9 0xe62294c0f715f2 0x14a421680d3099e) (w 0x33fc2c9442d81ee 0x2c1c34c856c8a53 0x26ec1784553857a 0xecc65542f1831e))))) (q (q (q (q (w 0x29cc178807700de 0x191424385b5031e 0xbc22adc42d01ee 0x156c2dc857d8106) (w 0xae207bc0f7085a 0x14c2f442b980ee 0x156e10b8610885b 0x15c42b680430f69)) (q (w 0x18b431882c30087 0xa8c0c382128b0b 0x1c122dcc2c1057a 0x174424945c387da) (w 0x171607d87ea8927 0x3de07b800712fd 0x310a2e5c641136d 0x91c35945cd8696))) (q (q (w 0x17be30086d28bc3 0x23aa349c3c50eb9 0x16145294697899e 0x16522c2c5b5031e) (w 0x19645b846998f4a 0xa8c10946ad8bf6 0x108629d84208da3 0x1612373c4e10a1d)) (q (w 0x17741ad45858c8a 0x145a37bc69f073e 0x4041624517869a 0x1c162f2847a858b) (w 0xf4e0f783d319fd 0x2454388cab501ed 0x17ec1ef4715800e 0x52469286d28e2f)))) (q (q (q (w 0x6441de856e8e37 0x6441de84370b6e 0x1c760dd80a4886f 0xfea38ac4cf0e29) (w 0x110c21643fb8202 0x10b624f849d05ae 0x248a391c4f513b5 0x6ec67782df0d82)) (q (w 0x1dc50047278b5e 0x92c0e54729885e 0x1c5451e88ee8e57 0x10da388c71101ee) (w 0x28f407b443780f6 0x1cbe27a8a3a8e2b 0x230239bc4d110e5 0x134445f473989a2))) (q (q (w 0x171e2e385488e77 0x1c7608786570e39 0x316a39ec64302d1 0x2bcc5a38a7f0366) (w 0x29239fc6290c46 0xf9c0f740a58caa 0x1cfa3a1c1bb1152 0x1cfe3ed86291a6a)) (q (w 0x190c3358653095d 0x6ac6aa44af8b6a 0x1c161e387048357 0x22f23a4ca3d11d9) (w 0x19d4560474b800e 0x19dc1c88d208ea3 0x3dc26687488eaf 0x2b14491475b800e)))))) (q (q (q (q (q (w 0x2c0a3afcd05054e 0x13cc51847678b6e 0x123c24680030edb 0x1d6c3a540038706) (w 0xd6607a83588e97 0x84a000c0010ed9 0x23b2141c2890506 0x220c4b186e50a42)) (q (w 0xf7c2ce475b8d12 0x24e1a280928b3b 0xce4198835b07e5 0x22ca1f9c15b0bea) (w 0x2040f845f589a2 0x1c4437085f48edb 0x14424d47118e96 0x1c4638a87108edf))) (q (q (w 0x1c5607d81010f4d 0x21623bcc0df01ed 0x1d2c0b5877d89a2 0xd64668416b8e22) (w 0x222407b82950ef2 0x14ec09b416b82d6 0x28f425743598a6e 0x3dc3a5871102d6)) (q (w 0x12be3f783f282d7 0x21e2388c35b073d 0x5fc6d14779899e 0x1e0e56988e48eff) (w 0x17fc22b845b1451 0x96c4f18ac28f0b 0x1e1e302825704b2 0x1e2624e80f118b9)))) (q (q (q (w 0xd723c5ca3d1279 0x138460e478d8ef6 0x2d7a287c50f0816 0x1e3e33e86cb08ae) (w 0xaf4653863718a9 0x1994335897f066e 0x329c4bf466b8c82 0x1edc1ad47918cca)) (q (w 0x1e761cf83a50f27 0x25fc08c87ef066e 0x19ae332866b09a2 0x13443f781190ded) (w 0x18c43c8862b0c82 0xcdc545462b8cd6 0xe7a315c78b0c56 0x1a82335c9a90f26))) (q (q (w 0x19f432085970a1e 0x18ac39b450f8b52 0x18ae3c287868b2f 0x1cda005c00b182d) (w 0x22e22cbc5970dc6 0x2d7c1bb88ab0286 0x1e1e0b087108287 0x22ea3c5c4d11041)) (q (w 0x20241f9479189a2 0x1e960ad8d9e8f27 0x56c19b880d0f39 0x165c51e884f0f3b) (w 0x5bc2b947ab800e 0x5be2ee82271262 0xe7c1d28787049a 0x2a423dac647101a))))) (q (q (q (q (w 0x1c14a87b5061a 0x9340b781a68f6b 0x5be323839f074a 0x21c43efc1031655) (w 0x20343da886902de 0x5be0b280070ac2 0xcdc6c087b70f0d 0x1eac476816f109e)) (q (w 0x165c00388f9101a 0x1d26372874882df 0x1e1e003859702de 0x31423d5c0710239) (w 0x52429e844d0802 0x31c18188a7012a 0xc2c09280410582 0x1fc145867f0546))) (q (q (w 0x125c4e787d116da 0x1b94476890f0db2 0xd6a020c391066e 0x1041cd40c7901a) (w 0x1c063815b066e 0x13dc2b085ab1aa6 0x22f43c3898f109e 0x1b94476875b11f2)) (q (w 0x106003859702de 0x191c2b585c90ae1 0x5be1f6811c818f 0x229a1f6ca3d1281) (w 0x4740cc82a500e2 0x22f455682bd0582 0xef40cc85708b93 0x1e1c18185c88f0f)))) (q (q (q (w 0x167c45e88f90ac2 0x1842cc45c9866e 0x23b427b85c88f6b 0x1043ce815b0dca) (w 0x165c1f6884f131e 0x171c68a87708b93 0x18942944771891a 0x53435083a10c42)) (q (w 0x1ac42a783430cda 0x10ec222843d1aca 0x139c27984e91b26 0x12741e380510ee2) (w 0x10ee354852113da 0xde2294c4cd11d5 0x20821bcc5290b4e 0x10ec1bc479d969e))) (q (q (w 0x17243ce859f1112 0xed42c5443b8082 0xc3406f858b891e 0x167c32385610876) (w 0x26ec1f9443b8082 0x10ec257859f0106 0x25f40f7443b8082 0x169c47b44af9376)) (q (w 0xfcc416c829101f 0x10421d883d8ffe 0x169c489443b8b92 0x169c4044857906a) (w 0xeb406348638fb2 0x138400d801f002a 0x218c3c68b5f0f1e 0x19644a289710866)))))))) (q (q (q (q (q (q (q (w 0x167c323856110ae 0x21c42fe8c3e8867 0x215c43184e18f1a 0x20c4dd44338866) (w 0x17f42ca488b8fde 0x226e44583f2911f 0x20f4157859f0866 0x10ce2e480410876)) (q (w 0x10ee42685a7102d 0x56c2b08d530e21 0x191c21d8c090b3e 0x1c4621985c90082) (w 0x10438883370875 0x7a2388c4330b92 0x63c167897d1346 0x1c4241ec56102e2))) (q (q (w 0x1c46020859f1136 0x211c407836b1051 0x10438887ff116a 0x1cc2219c4330b92) (w 0xa62388c1a701fa 0x1441f542998dca 0x12742a480bd01ba 0x13dc290848d13da)) (q (w 0x215c37288eb017b 0x2f441343eb8db2 0x2f42d383ea817b 0x222436c88570dca) (w 0x2f621985c90082 0xfae1de81910a29 0xe0c15a812d0185 0x349c14a80df091a)))) (q (q (q (w 0x1c443f340c3852a 0x30c51e885f0eae 0xb3c32386e507d6 0x22ca096c59f0ac2) (w 0x1b940968383947a 0x104414682f2825b 0x20c290884509ee 0x167c096883f108a)) (q (w 0x28f4429412d8dca 0x4b636c812d0e66 0x4b2179c9a3095d 0x222c2198889107a) (w 0x4b6020859f017a 0x20c2bd8a3d108d 0x167c44588b511ca 0x22cc51e883e8a2b))) (q (q (w 0xcdc4d181ef0106 0x4b419c83950662 0x1042cf80bd0a2a 0x23fa020c4330dca) (w 0xfcc41540bd8b4e 0x240c0038803017a 0x2f4a096c0410b2e 0x1b64473890b0a42)) (q (w 0x106020812d0dca 0x20aa096c08305e5 0x148451940bd817a 0x56c4a0839f0dee) (w 0x327a179c647101a 0x203417989170f1a 0x1e2443442f38b2e 0x14560d28a5e8867))))) (q (q (q (q (w 0x243c219874b1062 0xdac3a4884e8867 0x243c21985a31062 0x22f417989630eb6) (w 0x1042cb8689101a 0x167c44d882e85e7 0x21322e4c0070867 0x20241b582998532)) (q (w 0x16842e488bb105e 0x10417980070b4a 0x17260ad87de85e7 0xc3406f8a6b10d2) (w 0xcdc427880d10e2 0x213c3a4859705e6 0x1bde17983370b2e 0x10ca388c88b0fb1))) (q (q (w 0x1bdc00385a10b4a 0x1c2d082990082 0x10417983370dee 0xa6612887f48083) (w 0x25c2077c0ef0b31 0x6c3cf42f38bb6 0x2202219c01f002a 0x21bc06146f78b4e)) (q (w 0x2202061c0411072 0xf4c6c247338082 0x168443d81bb1a26 0x20c06188550e66) (w 0x1c37b881b0b3e 0x21cc35485971106 0x268c44740c38082 0x28721e9c6590426)))) (q (q (q (w 0x120c5c487338772 0x32141e982ab0c7e 0x15841f587a7059e 0x21ec32387670cb2) (w 0x221c33e88810b42 0x1bdc40d88730186 0x220c003859f0fca 0xdaa061c5970082)) (q (w 0x169c439881b0fca 0x220c00380c31102 0x3562020c5970082 0x30462f40c38cc2) (w 0x165e63e89168907 0xbba37bc19d0e09 0x54c1c542ef86de 0x180e3018a8e8e0b))) (q (q (w 0x304a3a4c0c10e61 0x1d5e5c385370a76 0xc2468001091d 0x14dc29d84328003) (w 0x1d6e2d18b208007 0x318a3efc77f0565 0x31f4020462b8c56 0xfb61f6897e901f)) (q (w 0x180a41ec3431b41 0x190456946038f1e 0x223e0be82b290df 0x121244dc80f1281) (w 0x1672067c0cf09ca 0x286050809d04b6 0xfea12dc2a1164d 0x169c38443fb8206)))))) (q (q (q (q (q (w 0x1676327878689cb 0x1bc2384c5a11641 0x22246af43a7874e 0x17a61d485e88de3) (w 0x1cfa355c2c90d55 0x16c4096473f8dba 0x16e660485b8825b 0x364a3a6c2790e99)) (q (w 0x1b7c09c43a98752 0x27e00b809e8273 0x1d0a3c2c5fb0f09 0x16fc24947438b62) (w 0x28612a80a08927 0x10b212ac27907a1 0x102c04f43d19112 0x260ad8008813f))) (q (q (w 0x1ae5af806b1341 0x10b62678a7d11e1 0xc343c3c2770e09 0x13443c5850f1176) (w 0x121c26785cb1282 0x10b621686d50082 0x1022287c5330285 0x1f0433f8a2b0192)) (q (w 0x5d44028bbb0426 0x2b643028c591586 0x15846318d53162e 0x195c35486410b52) (w 0x2a43a440c98542 0x1b8445987fb0b3a 0x16a42b083071aa6 0x2a61f6842d0192)))) (q (q (q (w 0x134445d85a30f11 0x2a44a085211ab6 0x148462140a9885a 0x21bc45a89410193) (w 0x1df402088bb0696 0x2016268842d0152 0x1aa41bd84970c55 0x1f0c0ac8d2f01e2)) (q (w 0x1b84459834b19c6 0x22d2437c0411176 0x1b84459886f0192 0xd2c26888bb100a) (w 0x10b402080a90efa 0x167c0b540a98f16 0x132c51e88f08193 0x3242e588531182))) (q (q (w 0x5ae44d80410152 0x10b602080c90af9 0x10b41788a730571 0x5ac15cc0410192) (w 0x46c2a940a98152 0x1904178818f0b0a 0x104054859682d7 0x1842216c0a911da)) (q (w 0x133421642218442 0x1bc2216c0a9117a 0x9e0ec81d5004e 0xa8c092c1250615) (w 0x22ac109889706de 0x18746428d530e66 0x192c40685ab0ac2 0x2c9c181430b8cfa))))) (q (q (q (q (w 0x203428785810c62 0x29f447686d70c96 0x2a621683ed0152 0x1d32216c1531949) (w 0x34c32086570206 0x22d2287c0a907da 0x1f0c0ac862b1886 0xd2c1bd88bb19c6)) (q (w 0x125c42c849d01e2 0x154e46080410a42 0x217c1a5802b11d5 0x143c2a9882711e2) (w 0xae05484d10082 0xac476880f122d 0x194c32581428057 0x30c4020450f8daa))) (q (q (w 0x34c13c850f0a32 0xac1f6864b0152 0x14ec1bb85ee8a1f 0x1be46bd854c8aa7) (w 0x29d416c457d82a6 0xb6640682a104b6 0xc2c2d587330841 0xc2e45e85610c96)) (q (w 0x35c06e87e30af9 0x23e46c884f702a6 0x243c16c88690616 0x192c2878903114a) (w 0x2a4069804107da 0x17ec616402b8056 0x2502185c5610b52 0x37c41f402b8056)))) (q (q (q (w 0x143e06f88468843 0x1b3a015c3050055 0x14ec0fa457d849a 0x2a426884208b03) (w 0xef403983ac8843 0x9fe13f8c9505e2 0x5ac320827906d5 0x34c01584870192)) (q (w 0x32602084210152 0x203405480d304fd 0x22f4015874b0b3e 0x16e2015c3ed0192) (w 0x169447240a99156 0x169441740c9904e 0x169c475416b8b42 0x23f21b5c82704ff))) (q (q (w 0x29a21f6c8350b4a 0x1ac435b8d4906fe 0x14421e84450a9e 0xdfe290849d13da) (w 0x1dc427984e90751 0x27b41bf849d00a2 0x1bdc35b44218a42 0x111629089ed16b6)) (q (w 0x1ac430d8d490001 0x127402885791a8a 0x1c29089ed06fe 0x14845e984208003) (w 0x37c18e858a86ff 0x152a210c0070b3e 0xbc21f84170a36 0x122c2468551145e))))))) (q (q (q (q (q (q (w 0x2f402084f702a6 0x13a61a58444817b 0x13ce316863b05c5 0x9641e386130e61) (w 0x19840df87f50b32 0x162e2b080070b3e 0xde401580bd000d 0x2f601580070f3a)) (q (w 0x179417483430d6d 0x3c42cc847b0c76 0x19844f6849d078e 0x13a442242e98a42) (w 0x15e424d4379906e 0x2a632580a888f7 0x341431d82a707a5 0x136a274c1bb103e))) (q (q (w 0xdfc47e457984b2 0x23fc000891286ff 0x6003837f0b42 0xdfe42685a1108d) (w 0x136c07881df09d1 0x1c2cf858b093e 0xb3c68983c70aee 0xac003859f0ac2)) (q (w 0xd0c6d241df817a 0x62c0a684f303e2 0x199401c87d7059e 0x125c45d80830206) (w 0x167c4458041090e 0xe605e802b000e 0x401c85a10a1d 0x22241648a7d01a6)))) (q (q (q (w 0x10400381df06fe 0x168447540018056 0x426dc8e50073 0x6015800703be) (w 0x1fac1558a85003d 0xfac3998c850ece 0x20fc33e865907a6 0x191c3ee837910a6)) (q (w 0x158416780410002 0xac003859f017a 0x10432385610842 0x28f426d40018056) (w 0xac003800106fe 0x22d2155cc010003 0x415585a1099a 0x77e015800703be))) (q (q (w 0x1042b086470841 0x4042e242ab8056 0x41558b3c86f3 0xdfc649891c8003) (w 0x1040ef80070002 0x168445a40018056 0xae405e402b9176 0x36fc1c440018002)) (q (w 0x141c28683e48083 0x77e1b1878e817b 0x74628c852103a1 0x24c2155c4e11289) (w 0x24aa15cc3a1050a 0xdfe324867d115a 0xf4e0bb817505c9 0x2fca1f5c7f10a9d))))) (q (q (q (q (w 0xf4c3a4442184c2 0x2640a443d38cc2 0x15842d589e489b7 0x52422680b88a1f) (w 0x1c9c14e458b8132 0x934109429d8376 0x16e637181688b2f 0x22a22e2c2731b7d)) (q (w 0x36122f7c3b3075e 0xc843a245798af2 0x17141c546138622 0x19d426f45c5870e) (w 0xc9c3a2462b8a4a 0x14341ac4315862a 0x2dfc32c82ab171e 0x14cc03542ab90da))) (q (q (w 0x1ae33e86590dae 0xaae32487e10555 0x126a14bc2970569 0xc9e35b85e515c6) (w 0x3d416b80530941 0x6c00f83ac86b3 0x104e1e183bf0826 0x12250c06305bd)) (q (w 0xa743ed453382fa 0xc84020429d8b5e 0x14ca020c5c504ee 0x336a299c889052a) (w 0x67c4fc45c584ee 0x13ec4c6462d86a2 0x9dc13d87b88ceb 0x119607e84648dc3)))) (q (q (q (w 0x1d1a37bc00112b5 0x1cb46808b33048a 0xa543bf80f318ae 0x3ce4c08a6b043a) (w 0x3cc07ac0f51715 0x1bfc13840f3852a 0x2f94573872d0346 0x5fc079834f1732)) (q (w 0x2faa079c2951302 0x36c37f41a38e8e 0x155c0a4421d81aa 0x1d2610e831484e3) (w 0x14f20efc65d03bd 0x11660a2814108b2 0x1d9e317863d05c1 0x5223b8c4c71175))) (q (q (w 0x25c2c5814113c2 0x3c40ad80be8b17 0x20bc0b581a51ae2 0x23dc3bd821302e2) (w 0x1b3c32c85e50c02 0x1d5c29d878f10ce 0x2544283850d1826 0x1d5e1b4884d1012)) (q (w 0x56c163c0ed058d 0x260407a87488fb7 0xb023fac2950c5a 0x179464c480581da) (w 0x20de12f887e901f 0x1ab2423c30d197d 0x10041e246ad8a5e 0x22243fa486f818e)))))) (q (q (q (q (q (w 0x21fe11e86128feb 0xe2244dc6131ad9 0x226e44d834904c2 0x3d4680834f0fbd) (w 0x2f543bf47df852a 0x34043ef82b301ea 0x298a3efcbd3052a 0x17da44ec0b7046a)) (q (w 0x180464c48ad8a32 0x26c531436786ce 0x117c3dc809b92f2 0x15342a4814d02a2) (w 0xce443883671552 0x1f6440d80bd0662 0x22e628684e7092e 0x21c41ae86010d9d))) (q (q (w 0x26c43848db8672 0x17da04dc3390662 0x2e4a2fbc6010cf6 0x58c15c48e9829a) (w 0xda40ad83a08573 0x23d6124861091e7 0x1dca482ca87131a 0x1066a8804116f6)) (q (w 0x20643178aa714d5 0x24763248735151e 0x11f410b89e70929 0x180430883e504fa) (w 0xeec3a7891d0bca 0x13b4233882116ca 0x2074324854d0a9e 0x206c3ec878d1056)))) (q (q (q (w 0x24ac2ed85cf047a 0x3542ad8d7684fb 0x29ac6c885e50566 0x146439286cf052a) (w 0x22e449585cf04fa 0x138440b882902d6 0x21c419c83370f1a 0x1f64417881b106a)) (q (w 0x9f61868689103a 0x29ac07a80db0e05 0x21621f2cd01052a 0x2d941f2847d898e) (w 0x2da42f287351112 0xdfc2a7830d0c22 0x1534276892b0b9e 0xa45b244958b4e))) (q (q (w 0x2652014c88907ca 0xbac4c643e584be 0xf94175c87d067a 0x1254132826f06fe) (w 0x32d42a784611aa2 0x250a19ec54d09da 0x57c44e43e58002 0xcf619e83e4892b)) (q (w 0xf9642a867b0981 0xcdc2adc4c710e5 0x131c460433d867a 0xbaa19ec33d0c03) (w 0x1794121826f17f2 0x1544307861709f6 0x2f9a137c8890b4e 0x1c7c5b2808903fa))))) (q (q (q (q (w 0x1bcc00687030e16 0x3d406d80d502fa 0x118c14a8a6b0566 0x25e424a400d88ce) (w 0xcc43678d2503fb 0x2dfc15587e10f7a 0x1504233800d10aa 0x147c186826f08be)) (q (w 0x19f426088890a36 0x12646b8426f8a32 0x1b3c2f282ab95ba 0x744055878d034a) (w 0x1a2413788390fba 0xaaa055c5190b4e 0x22b443d85e5034a 0x1f943e6821317ba))) (q (q (w 0x176c05583370666 0x169c1bf892b0b9e 0x1dc419e86010a32 0x222400640ab84fa) (w 0x153428d8551061a 0x1f8446d8136801b 0x7d209bc7cd07f2 0x74619b87dd11b6)) (q (w 0x20e45c485f71155 0x340e881f58fca 0x362a68519026e 0x1f54198809903f9) (w 0x344438815171a 0x14342a8845f08ce 0x1dc405584e70a0e 0x11d444e400d84fa)))) (q (q (q (w 0x24ac2ed84c706ce 0x1ee44bc80971172 0x20d4198887102a2 0x340a687d91036) (w 0x368420687448157 0x137c2e386190cf2 0x4c42a4802907fa 0x1bfc0be8a6b0252)) (q (w 0x222468086f50ed2 0xa5407a82b302fe 0x20f436740298b4e 0x185c2f282430bf2) (w 0x147c2a287a30c1e 0x35401486ff0a32 0x5fc07a8a6b1112 0xc342d382950566))) (q (q (w 0x224a014c92b0b9e 0x1704121849d0ede 0x4c430786171706 0x11f2094ccb50a8e) (w 0xa41f2814d0d56 0x24ac2ed837f0cfa 0x333c26384748053 0x21c44bc809714c6)) (q (w 0xcdc3ee87bb0f1a 0x24ac2ed837f0662 0x53401481510ab6 0x25e41ad83a28053) (w 0xcc419c81510faa 0x5340148887102a 0x7c1d98da68053 0x141c00d80150826))))))))) (q (q (q (q (q (q (q (q (w 0xeec2b9417d8a1a 0x14ec46d81790fde 0x5f60be869b0c92 0xc3414a82b302f6) (w 0x14ec00a819a83fb 0x1434283813702fa 0x5f615781fd0672 0x21ea0fec229051d)) (q (w 0xd0c4fd8da10cb2 0x7f444e8ccf089e 0x1efc33d8099026e 0x5f46bc8b8902a2) (w 0x1434283814d055e 0xcdc2c081d0826f 0x1434283813703ea 0xd942268aae826f))) (q (q (w 0x5443ea80970136 0x20545c6833110e2 0x141c2868137110e 0x1dc4006814d0052) (w 0x31841d0400d8156 0x1ee4367815f0bca 0x15442a684670a32 0x97c40786108053)) (q (w 0x20a40b5802911d2 0x139c05e878f0cb2 0x1e344b889450b9e 0x1f64417881b106a) (w 0x3c46b840298c92 0x56c0a4816b034a 0x19642f2845b11ee 0x219c3c6878f0d9e)))) (q (q (q (w 0x26e40488811826 0x1794308825f11e5 0x1464055c3690d9e 0x5f62d381378a9a) (w 0x17dc04c828f14cd 0x119c0be8b890f7e 0x146422f84c10136 0x26e33e854d0aa2)) (q (w 0xa5447b80f118ed 0x219c32c853b017e 0x304c3c681df0f1e 0x5f60a688091102) (w 0x173c05584c70005 0xe32489710bb6 0x264531836f199d 0x17dc3df828f0426))) (q (q (w 0xc3f28b8902a2 0x26c0a6817d0b4e 0x176c2ee85cf0052 0x1a8428384e712e2) (w 0x26e00686490cfa 0x2ae04d87571101 0x139c4b885cf026d 0x169c324867d0d42)) (q (w 0x156c00680290156 0x2ac2d38002826f 0x1c52001c00d0052 0x50c05f86311906) (w 0x1f9441c80ed0cf6 0x26c09b814d0006 0x19244b885dd0bb6 0x31043ea4003801a))))) (q (q (q (q (w 0xd6c15c89131622 0x205435185cf0bba 0x2ae1e3849e8137 0x173c30885e508ba) (w 0x25e4078867f0d3e 0xd6c5d8814904be 0x1f5404c815f102a 0x18cc1188572826f)) (q (w 0x1774145869f016e 0xeec0af8099026e 0x119c28c88c10faa 0x15442a68b8d08be) (w 0x26c27385070a1a 0xa448988570c92 0x212c3ea4029910e 0x221c014881502a2))) (q (q (w 0x2d52001c00d0006 0x227401985db0336 0x36142809702be 0x208422f87b90776) (w 0x21c4290854f14a2 0xcdc45c83390fb2 0x131c41040299036 0x2de142826c8137)) (q (w 0xa40a681510f72 0x1f64417881b10e2 0x219c2e488708053 0xc343ef81379012) (w 0x11f20a1c5211912 0xbdc1a9415f8b92 0x57a0becc431582 0xc342908c890fbe)))) (q (q (q (w 0x297c0f18ac082bf 0x2dec3ff83ff1886 0x21c40b987ef0a1e 0x1fc40a185a702be) (w 0x2f4c3ef854f1aa2 0x50e18685211912 0x139c22f800d0f75 0xeec2a6854f14a2)) (q (w 0x21343ee8871107e 0xce401485210286 0x186c632400d866e 0x13b45c182b5150e) (w 0x148427d81310252 0x117c10341299912 0x25c094854910b2 0x14840a887bd16de))) (q (q (w 0xc3434485c9029a 0x50e09b88710662 0x1f840afc1031691 0x4dc2d3814302ea) (w 0xc342908c890fbe 0x21c405b87ba826f 0xa409b87dd02a2 0xc006814d066e)) (q (w 0xa60008968801b 0x131c3fc400d801a 0x1ad41a182b90f9e 0x153c27386a10cda) (w 0x148440486490a9a 0x1fd205bc003001a 0x32243ef80f30562 0x1f0a079c52117a6)))))) (q (q (q (q (q (w 0x192426387ef0572 0x1a8433686b50686 0x2dc2a68a5109ce 0x3400185210c92) (w 0x2b9c3bf87f4816f 0x1f7c14a83591a02 0x20bc47f88a10a42 0x4dc3ed884c826f)) (q (w 0x4de40487a510ce 0x3cc3d2800112e5 0xb1c4a140f38136 0x1f720a1c14d0002) (w 0x3cc0a18177100a 0x3400181370c92 0x30243ee4003816e 0xe0018028801b))) (q (q (w 0xc340018a410135 0x2de00181530ee2 0x299c14782510af9 0x14ec04c855108be) (w 0x139c05e87b902a6 0x1a8449a85dd0bb6 0x192441a867d12e2 0x7dc2a6409986f6)) (q (w 0x1a842e784e70c22 0x15a2079c67d12e2 0x118c48241378c92 0x15342a8851f0a36) (w 0x214c38c813709ce 0x434485c50642 0xd0c07982ed09ca 0x2904444864904ee)))) (q (q (q (w 0x2640a982770712 0x2663b880b70006 0x1a842b08c850179 0x5ac3ce867d105a) (w 0x2642cf85a710ae 0x2663b880b70c92 0x32242a784610081 0x26c0a9852117a6)) (q (w 0xe00187710132 0x1bda020c4c71165 0x9cc04940038006 0x472049c38b070e) (w 0x3404203409980da 0x2f624e80b7996a 0x3ce23184fb0a91 0x242a09bc461165d))) (q (q (w 0x139447f414397a6 0x77e29083ea83a3 0x78e190826b0715 0x297c621824502f9) (w 0x11843aa87590a2a 0x5f62a684ed0a9e 0x126c24e80510751 0x50c300817d00a3)) (q (w 0x1dc423080290db2 0x22242a6854f09da 0x7d636c860082fb 0x44b481f78a42) (w 0x7d4014417d82fa 0xc0be809a83fb 0x35fc5ed417d8a7e 0x1a240be8d510a42))))) (q (q (q (q (w 0x1e720bec53f0006 0x5f60be8207898e 0x2162094c1330251 0x4da135c5150f12) (w 0x13b441f8051066e 0x4a607986890252 0x18ac1a1811f08b1 0x118402884d5137e)) (q (w 0x50c29f84970a92 0x4a208fc49d01e2 0x1924135811f09ce 0x3cc36c8143029a) (w 0x26c3b881f5098e 0x7dc0be853f0006 0x81c014853f0006 0x146c276854c8007))) (q (q (w 0x1d1c54388f4823f 0x11841c483210622 0x153c13b8a4116ca 0x47c34488bb1aa2) (w 0x226c60d4129916e 0x35fc2e28773107e 0x148428f88c11176 0x222441088b70252)) (q (w 0x4a62638003023e 0x81c09481530005 0x4a64df8c4c8007 0x544010828d1329) (w 0x740098019102a 0xa340f3413787e6 0x1fbc23380830042 0x640b981751012)))) (q (q (q (w 0x29aa0a1c01d0026 0x2d92099c1330262 0x5f62a7854d09da 0xc545438a3f0305) (w 0x36c4c08a6b0302 0x2dec0be8773017a 0x6066a883eb17a6 0x1f42c588710735)) (q (w 0x21fc0494183851a 0x1fb405441f58152 0x1fbc3e1883f00fa 0x61430941f7898e) (w 0x21240c2c7730126 0x118423381f701da 0x7de22f88890ee2 0x3b43b9827903e9))) (q (q (w 0x118423387bb0f96 0x47c0fb81590ee2 0x153c44480030c92 0x40c65141f59aa2) (w 0x131c0fbc8590f86 0x9ae0a98968840f 0x9b618e80db14d5 0x10440f781b710e1)) (q (w 0xfcc0c081fc84df 0x1dc44448689107e 0xa40a1853f0a26 0xa626380030a9e) (w 0x7d40be826d0179 0x131c45b80290ee2 0x4cc4a140299112 0xd0c10a8128817b))))))) (q (q (q (q (q (q (w 0x1fb4438839b02da 0x3cc460807d051a 0x1dc416588b70f86 0x152422f8143098e) (w 0x5441358513017a 0x14fc0008029029a 0x4da014c8890006 0x27cc08e40bd8db2)) (q (w 0x79c0c581a681e7 0x3943cf81b90cee 0x58c14680f301d6 0x21cc3fc87c300fa) (w 0x19da079c4c70fde 0x26143cf831d1b6a 0x7da094c0eb01ca 0x3cc00081290ff2))) (q (q (w 0x153c01484c710b2 0x60c01040f38006 0x266c07580e5035e 0x125c10383610206) (w 0x25cc00089690d56 0x40a6853f02a2 0xc01480f302a6 0x1f4146826e8043)) (q (w 0x2f6c3c940298b5a 0x184c04940f38d12 0x2202099c7730127 0x1b645fc40f381e6) (w 0x1b6401283f2826f 0x56c0a182ca804b 0x50c6bf86a68287 0x25a44448689026e)))) (q (q (q (w 0x146c28f85190002 0xc010852101e6 0x3cc05e896881e7 0x8429080030002) (w 0x85c45b8004817b 0x131c06a8349068a 0xc7453583870566 0x2f444489f704da)) (q (w 0x1605e8153052a 0x2a411e8d7f0265 0x1fbc45d883f130a 0x2a64448001116e) (w 0x2a2079cd7f0309 0x146c28f8003098e 0x54c00280bd0042 0x842908601017a))) (q (q (w 0x960128968800b 0x22ec094893503ed 0x9433e864910b2 0x131c0008003000a) (w 0xc000802502a6 0x842908601000a 0x222408f80f2800b 0x962db82f08043)) (q (w 0x222c36c83f30005 0x2a6002859f0006 0x1f0a05ec4c70055 0xc263802914a2) (w 0xc3b8888b017a 0x1802079c0050b3e 0x156c05480f30a42 0x2f605e80048153))))) (q (q (q (q (w 0x1184010c8b70041 0x2a42a784c70ee2 0x2162079c4c710b2 0x147c26387710042) (w 0x20fa010c0a901e6 0xa43e140a9898e 0x131c2ad81510fde 0x54c0108003017a)) (q (w 0x168443d40218042 0x207c2bc40299102 0x131c1ef80190cee 0x344c2b08453059e) (w 0x167c01080bd1b0a 0x22cc24b8003000a 0x1c22001c4c70986 0x16139831b0412))) (q (q (w 0x1f9a010c34d0709 0xd2c40c40bd80de 0x269c6b140f3906a 0x4a60dd85af0e4e) (w 0x18a416f86c118a5 0x12f445b41339246 0x67c1f1414391b2 0x60633989f902fb)) (q (w 0x712044c4250111 0x1962ca859300ca 0x210a0c1c25315c9 0x361a0d7c8410002) (w 0x43d041c58c42 0x27343fb41f58006 0x2fd40008cfa83ef 0x17ec1ec8d0683fb)))) (q (q (q (w 0x8262e98d76840f 0x9ae102820b0521 0x2fea136c329111d 0x303424e426f82a2) (w 0x2fdc12487410eea 0x19bc570891f1582 0x73c3a242738ba6 0x1dcc1d58cc50eea)) (q (w 0x149c26b8d0d0eee 0x174c211866f04e6 0x99c134846a839f 0x2174000885a84cf) (w 0x9f6003887684e7 0xa163a3879b0bb1 0x2c72145c6d502d1 0x16a42b8428f8206))) (q (q (w 0x1cc412c80c28557 0x234a15cc201037e 0x19c424942c79546 0xb3e27e8ba70d22) (w 0x7b45f180770bdd 0x2f2175c4650376 0xc46240bd80ee 0x5e42cc42ed8002)) (q (w 0x1fdc32f83d502ea 0x210c00181ae85ef 0xc461dc85e2835f 0x7440684d10f3d) (w 0x1e7a18ac0190026 0xc8600e80190026 0x1e82199c4c30ff5 0x6400e8013096a)))))) (q (q (q (q (q (w 0x1c28787a0867b 0x4c00e85ab05ee 0x218a17bc1730032 0x1ffc17b859f1116) (w 0x131c3d043218642 0x742cf8353800e 0x27921b3c0190026 0xdbe1b3817902e6)) (q (w 0x1c1bfc5a50e21 0xd9c190836f0fe6 0xd9e1df85e28643 0x7418a83210f3d) (w 0x33c2190c0190026 0x1fba1b7c17302ee 0x5e40b9859f13ca 0x7419e87ae82f3))) (q (q (w 0x1eb219ec0190026 0x12e43fd81531482 0x7400c80130f4e 0x9e43ee43a1861a) (w 0x1ebc1d0800c84f3 0xe8600e80190026 0x1fec0f381531485 0x5d40b984b90236)) (q (w 0x4c00e87a70f5e 0x1f64006830d0032 0x167c1bf43a18742 0x1f7432783a086ff) (w 0xe8432782788743 0x28a13cc7dd0642 0x28e14a80d901c2 0x1ec414a8c910679)))) (q (q (q (w 0x1e9c190827903ee 0x7de00c8013003a 0x1e7a13cc0d90919 0x4c00e8321897a) (w 0x7400987af0032 0x10340c0433d8032 0x1a446bb87450c32 0x200c27e8d23174e)) (q (w 0x35406d86ff052a 0xccc3f4832b14d6 0xc6c8881102f2 0x5e4264880c82f3) (w 0xdfc0034179867a 0x5e43f983150303 0xfec16f4179867a 0x740bc87b106c2))) (q (q (w 0x7dc0ba80190026 0x13d455682f482eb 0x33c43f984b90ff6 0x20440bb81730fba) (w 0x33c43f981810f5e 0x5dc0b981750fba 0x5e600c801d0026 0x1f7419b864b0019)) (q (w 0x33c455987f2801b 0x5dc16180d31022 0x5e4406864502e6 0x7dc0ba87dd001a) (w 0x5de0888cea82eb 0x2f920bcc1750f65 0x169c17b4181869e 0x5d43ff812d0f2e))))) (q (q (q (q (w 0x1fbc107820303ee 0x6400e8013114e 0x5e2101c7ef09a2 0x6600e80190026) (w 0xf1421884270175 0x5e62cf875c803b 0x83e150864b1785 0x16642c982570c09)) (q (w 0xbde2d1851485eb 0xc561cf880b0749 0x1d720bcc64f02f1 0x225c199c5b30c86) (w 0x13140fe8332867b 0xecc344833286ff 0xe8610183ad0806 0xe843d485b3018d))) (q (q (w 0x73415783ad0766 0x169c1a940c78406 0xc845fa80c7114e 0x80c20784030812) (w 0x100c204840f0866 0x16dc3ae40c78406 0x193426288a703ea 0xc845fa83ad0766)) (q (w 0x100c204840f0866 0xe8606387970406 0x1ec41d4c2951549 0x229c3a585a1059a) (w 0xebc1d683b30666 0x1e8406387970866 0xe840fe87a917ea 0x1024201840f0642)))) (q (q (q (w 0xecc1bf40c78406 0x103c2198321075a 0xb3610184030812 0x3dc3d086510eb9) (w 0xeb406387eb02f2 0xc845fa81f50766 0x102420782cd114e 0x10cc2db82030806)) (q (w 0x80c20784030812 0xc841a98bf481ef 0x100c204840f0866 0xeb41d9833d0406) (w 0x100c204840f0866 0x225a0bcc6890406 0x1ea40fa81fd098a 0x10cc1908bf502f2))) (q (q (w 0x80c2018409081e 0x305c10782f482f3 0x225c3d983330caa 0x5e42cf85a70b46) (w 0x31c3f580f70f2e 0xeb420783b30866 0xec42018409075e 0x57404f40c78406)) (q (w 0x6e40f340f78a62 0x124c196868e82f3 0x18457941f58e8e 0x1eba030c2a11662) (w 0x1eba107c0e301d2 0x1eba166c0fd020e 0x1eba199c07500da 0x246219ec06f00ee)))))))) (q (q (q (q (q (q (q (w 0x234a1a9c001156a 0x13d448c437f8c02 0xcac2af43a18002 0xeb618f89dc8757) (w 0x228a1d7c7b5182d 0x1a1409243b18ac2 0xece18b817c824b 0xeee19685d30d29)) (q (w 0xaaa1dfc325198d 0x334a155c6430ac2 0x359c49643c7866e 0x296c2a843d58ac2) (w 0x362c4e343e389ea 0xbd43758605022e 0x45e22b86550d7e 0x1d421f2cac70d95))) (q (q (w 0x1da43b587530a3a 0xae456c80c287d7 0x150c1c440c3895a 0x1ca42b843f38d6e) (w 0x2dd21fdc1910ada 0x179457043fd8cae 0x101e61d86948807 0x210a206c4fd1089)) (q (w 0x20fc003840f897a 0x10965e38c248823 0x109e31e82dd0961 0xb9211ac2350121) (w 0x43633182a9021a 0x1b344d0825913f5 0x12ac36944338cfa 0x9643024459894a)))) (q (q (q (w 0x11960ad87d688bb 0xfe01f84310789 0x31401a80570f41 0x18642128208806b) (w 0x29ac06a86910d2a 0x31619582950b42 0x82608380fd0f41 0xbee17d82290b2d)) (q (w 0x10961ef8451180d 0x10c633083d71919 0x2022228c32510e9 0x31c3d642038406) (w 0x19841ed8c8c88d7 0x1a1c205860487b7 0x69c3c08a648927 0x41c58744958c9e))) (q (q (w 0x11aa252c2a10933 0x1d32252c4a504b6 0x1294327866101fa 0x12ac07184a48957) (w 0x12ae01f8572894b 0x130641180011049 0x238226ac4130ad5 0x137e4618843154a)) (q (w 0x13964578aa5117d 0x19842d4813315ad 0x22f2099c0630386 0x193426a44fb8f3a) (w 0x233c00088de89ab 0x135465782aa8a0f 0x104e2d485610826 0x182c22484d71291))))) (q (q (q (q (w 0xe1435a86b30486 0x30bc21186891736 0x90e18f89d70cde 0x2632211c2a71015) (w 0xe1c34a82410836 0xc4e63683130716 0x58419b86e50cd5 0x1004202853c82c3)) (q (w 0xf562d483d48893 0x31a04cc1010131 0x193c0cc82c1054a 0x86c347450d857a) (w 0x20b210dc323070a 0x19042dc416b82d6 0x22611180888647 0xf52111c10b0599))) (q (q (w 0x194407342cd8aee 0xf56323873281cf 0xa2a280c15b0a01 0x195c516428b8c82) (w 0x12561af84948a1f 0x68a142c5bf0509 0x80c05f41a38b82 0xb6632782d8817f)) (q (w 0x99a094c6550251 0x28a0fdcd5703f6 0x2e8418940a39112 0x2174666887684cf) (w 0x169c488431391c6 0x20c2bd45159066 0x14c620f83a68a3b 0xed4244838109b1)))) (q (q (q (w 0x2e842c34381863e 0x122a244c48b091a 0x13bc3458dad1842 0x11ec57043f587ea) (w 0xda40fb881e88f7 0x150652b848889df 0x18cc524824b0b29 0x286c10645438cb2)) (q (w 0x199427d8ab5107e 0x445f85030056 0x11aa2a3c007099a 0x365430f455b802a) (w 0x63c23b456999d2 0x11de2b0864f041a 0xca40a3821f13b9 0xffc33781f4843f))) (q (q (w 0x19c426b869083eb 0x15f60d382e089af 0x220c43a854710ed 0x161e5e081d48b03) (w 0x92430484410345 0x247c57085490be6 0x16ac1de85708347 0x15842d5896a8b17)) (q (w 0x3a415e45978cbe 0x400188c68b73 0x110421f8ae08b7f 0x63c146876c8883) (w 0x2ea2e0c59f02d6 0xf7c17a4435886a 0x5c44be81e88b8b 0x109467e45c7831e)))))) (q (q (q (q (q (w 0x1d0c0618d8a8b93 0x22a44be84af08a6 0x1cfc31d82a71246 0x151c48a44af8376) (w 0x34c1cc85d9899e 0x176461888ee8733 0x105c2a545ef910a 0x29f42458a0d01ba)) (q (w 0x241c65187d309ee 0x17bc28f851b0732 0x105e44285d911de 0xb161628437117d) (w 0xb1220bc399082e 0xe6420b84650732 0x14542ec8487092e 0xb1639d8915000e))) (q (q (w 0x9641ef806313c5 0x28656c84530142 0x10041ccc00f0d25 0x105e2b082f5182e) (w 0x297a28ac3df182d 0x56c05045d98a42 0x131c45f4417882e 0x17ce22481488bdf)) (q (w 0x17de4ee87491301 0xb1447084bd117d 0x2622fcc5ef11a2 0x188c605460982b2) (w 0x18463138d428c17 0x2342309c2a11395 0xce4633461789ee 0x187e12682908673)))) (q (q (q (w 0x275a22cc58f08b1 0x13ac315854d0256 0xdb430a412b8a42 0x9ec1df436d8a92) (w 0x17ac0d08582877f 0x13ae0a98a108343 0x160e6c58afb182d 0x33606780cd0c7d)) (q (w 0xb2409484ad1a25 0x62c17540cf8d52 0x4a62d684e90b5a 0xbae1098a491455) (w 0x1542256c67d0ddd 0x13f4192826784ce 0x152420d868c89d3 0x18dc22c45eb89f2))) (q (q (w 0x35d40d88ced0962 0x11661b186630216 0xeda315c3490df9 0x10444274633805e) (w 0x213c21d88411516 0x1522054c0a91516 0x2134208c4610a3e 0x6bc42884fd108a)) (q (w 0x2114545884f092e 0x6bc20688508877 0x1036545884f092e 0x54c6b7851b09d1) (w 0x125c0d788511076 0x10ec4228a8b109e 0x146e0a984e88877 0x131c08e8aad1081))))) (q (q (q (q (w 0x19260548083081a 0x210424680d3086d 0x213c24b81af0152 0xde4263840d1516) (w 0x10ec41c815b0c92 0x2a641f840f107e 0x2a20d7c2391611 0x11540ee40a9967a)) (q (w 0x347c07187ae83bb 0x2ec09f80950116 0x9741c8835b0172 0x2bfc3c0408b8fee) (w 0x347c4e48b130177 0x121c332807f155a 0x134c3fb825d08be 0x21dc0a681510f8e))) (q (q (w 0x1994618854d0a92 0x4fe46a84f7090e 0x4964cf82a30249 0x2c4048803d0add) (w 0xcd41ca83c7012e 0x1fdc12e815b0f02 0x4d40c989c8807b 0x1ba43448aad1a3e)) (q (w 0x4941b4835b06ca 0x1fc3fb825d007a 0x56c26388c30cca 0x3a4007850c826b) (w 0x11c41f7803c86f3 0x1fdc12e80bb07d2 0x23741bc815b00fe 0x52428c813e807b)))) (q (q (q (w 0xfbc09a81fc8177 0x2c4046846d07d2 0xe441ad808b0dd2 0x13dc04a80bb06d2) (w 0x272468f80e30f5e 0x199426688d5007a 0x1fc26388c3135e 0xf63fb825d02b6)) (q (w 0x10ac23a844d013d 0x25403680b90162 0xf601e88b08117 0x2a2046c19f0b0d) (w 0x5c4054409f8f02 0x14142858bf48177 0x5c619b80a8826b 0xcde295852f17e9))) (q (q (w 0xd941ad8781189d 0x189c317874c86cb 0x3414094857886f3 0x129405441298376) (w 0xf361e68ac087d3 0xfbe29085bd00a1 0x234207dc0fb08d5 0xb12206c8e1058a)) (q (w 0x2332207c0011a82 0x2e9221dc0030002 0x107c3cc444d862e 0x122c6918695083f) (w 0xa5427a89eb01c2 0x117e26388cc88ab 0xcac48888bb08aa 0x9140d544559222))))))) (q (q (q (w 0x6ae14a892905ae 0x115421d84bd11b9 0x14a445d8791121e 0x5445da44559176) (w 0x153424d8a5b087a 0x244427a83f50a92 0x5443e7443d8876 0x34c47580f11a3e)) (q (w 0x186c2bb83d08937 0x4bc3e780af0b82 0x2a445d815101ae 0x3504017800708aa) (w 0x10ec48884f50916 0x1e444878c0111d6 0x56c6a084870936 0x23ac46e843b1222))) (q (w 0x4be3c8890f1802 0x147c09783e30911 0x23ac27a83f5087a 0x243c21d89111802) (w 0x97c8dd0f22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,139102516093015),(2,314473344153957999514575323181),(3,66527433515093),(4,999905232430735528),(5,40878608940755437874414784485063458950),(6,139101174259764),(10,119860593524869),(12,1884323),(13,119860593524871),(14,524947030216791854562606645380),(15,119860593524883),(16,571992890830880815),(18,1139521218791415944),(19,31433842382079911310524422),(20,1035933475532513344),(21,126457259958377),(25,7674638256168252850309),(26,954846144130785364),(27,103366240837765),(28,1008872844031746144),(29,66800826099900788803485832),(30,963876435277258838),(31,116561655931021),(32,15034130528),(33,73753035303672658330419349),(34,19647332235249081842548777),(38,103366375415977),(40,32040297778966558713430092),(48,1148524020133961863),(50,609138438975003871658447847592),(53,77078356151939224693342370),(60,824248351939559476),(68,1207024624592855044),(69,8265042161715115073671),(70,3837170492802037260324),(73,122105677222655503324528672),(76,87970863521927),(77,14295564328),(79,869298643609600052),(80,42207978930738739859051926718753857696),(81,25995041347460474903633926),(82,616563963369094323334083297414),(83,68726725247027),(84,1474612),(85,13355376662),(86,1008875592206434356),(87,563017030140862524),(91,15089860038491833032708),(93,106115422822452),(94,1008899235062554720),(95,9445881505701604622486),(96,105015642783906),(97,76775349875228878604525734),(98,2535600816101920712779843645120552),(99,80273342496881),(100,8486511172590022500448),(101,981902380739747991),(102,5071211541165059901782640270147739),(103,9408961000907109490857),(104,7748447747163028619411),(115,117110606307475),(119,76775866388575340004229286),(121,9371765736939972976680),(122,391843407506776071),(123,15101190279),(124,10256777048639016419346),(125,10134536324),(134,118209782268051),(139,23478180282483595827882329755143097969454198628449),(143,53332421566496),(146,66195809922900694643523729),(148,1040432131183288482),(149,572025878663094359),(150,8523301091694270054569),(151,963876430646255671),(153,9408961000906035748999),(154,9335065932723589333078),(155,1148557009174118593),(156,77077322904563873509294228),(159,67707741920100840788115541),(161,876630),(163,69827377856572),(170,68725986828350),(171,135802303979668),(175,12953510054),(176,1139534413736353954),(179,633902377621486702610177392800),(180,1153058410180960425),(181,126455112474729),(182,869298093988085922),(183,905331837735452820),(184,139101174472756),(186,1335399),(187,968378385771675814),(188,6752301057431852613767),(190,2150098843603716459575852614696964),(192,69826370822199),(193,1153027619224346784),(194,2292174755704676234238833056997408),(205,810742502202318980),(208,4169432591651031081001),(209,172884213794293714328713229763336450031660),(211,869299743725289634),(212,106115624304816),(213,17614360195764928077464281604348329988),(214,262460819745340580137078677510),(215,15905955972),(216,1148524020133937302),(226,134702926586022),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(231,2576175538829759760664062193057847),(232,66527634661417),(233,178128199131140),(238,126457260597391),(239,572010484829118496),(240,508942496182009897),(241,35737148137504),(249,140198672515126),(250,21104030014092484674631916113218715694),(251,1573027),(252,47832447229959),(253,18611342099260499994968268333807779889),(254,9335034403677772824780),(255,1806001728584532012),(257,163),(259,9408884439714182652111),(260,954863736451006548),(262,127006747828393),(263,963869836059918422),(264,563003284902903825),(265,102266259734690),(269,563017027993190445),(270,1823994136525709318),(271,572025875844210733),(272,4169459613796068098093),(273,100615448461398),(274,76170886807767536089759877),(279,138551351550127),(282,112162870763652),(287,9408708777335999340706),(289,38388006918186353922916405),(298,73751559406503730701779092),(301,12282404997),(302,1153027619626958993),(305,77380661164108104280064160),(307,2535541388632694783153534759567392),(309,102816216842384),(310,562979093835259945),(311,68725987065873),(312,9482639868267211178126),(313,1139528367697477686),(316,50583239565331),(318,7896071221203576725568),(319,1008872844031688745),(321,837766848812695697),(322,4575283464424686731308),(325,1148557009912389801),(327,127006345191605),(331,32989308690452),(332,1044962119425335471),(334,9187577554022310420630),(335,58337644489923968843964578),(341,136904701411492),(342,837769598330101906),(348,1044962119425319062),(350,103366241058964),(354,138546787311701),(355,9371900821291441750069),(357,9408978994411810865312),(358,136905171460222),(359,309519165997576282116886855726),(364,9408956470916921065592),(367,104465886920854),(371,1107989974220185750),(372,70126220757660545743331415),(373,5172618633494152180603390147264674),(374,1139533859148005463),(375,140200551743650),(376,1139538261221646472),(377,9445881522748867059900),(378,76775866388575340004491462),(379,4685981958111276490793),(380,1338799984786681399450123550998534),(381,105016045478050),(382,119859452272786),(383,130300517253180),(384,32038674249289998237212676),(385,136349576364152),(386,1843320),(387,1153058409375260853),(389,140204444541135),(392,1135037411715752108),(393,76774685616783690067050544),(394,9445602263833949544608),(400,118207298977924),(401,1139547610426122409),(403,609136323133165828765366542398),(409,963850594338021462),(411,9408852910117939150934),(412,77380661434358718149410989),(414,963863238788849750),(425,1143983580423823413),(427,38085074311363111413989420),(428,423386197420032007),(429,106115691282594),(430,1148524020670759074),(434,869299743590989972),(435,1135037412521058476),(437,1008898683628757088),(438,42374213577169033840686215347518963760),(439,14295670947),(441,1135043453592969236),(444,950360138837049492),(446,4686035998007800537120),(447,17046683732),(448,70122309606510825361022997),(449,123158724780085),(454,140204712927415),(455,140754602934455),(460,623995532835135331207757758599),(462,1148557006153883817),(464,9371513496330056687701),(467,342311506039324676),(468,68725181440053),(469,68725651185700),(470,562985691240636452),(471,609136625549358428175966994583),(472,1044962120432017574),(473,170158797070203461017491916287379673071620),(475,178125984538628),(477,68727060791341),(479,68727060570129),(482,954875284611965060),(483,1067465274826399925),(485,68723436593188),(486,4685981958661636603974),(487,1468220762757849094),(489,127005875339414),(490,1139538264241840329),(493,8560329705974398378119),(494,1035945575865450695),(495,963883583378350214),(496,69826370871355),(498,5192928283521803565768476363849872),(500,15503646772),(501,6632662411320140293001569326694466),(502,9371981909726180876393),(503,314474552821518711106858311756),(505,38387453493360987906490416),(506,68726993674325),(507,1135012664918409236),(508,1148557008100139191),(509,9298258019017209225349),(510,1121514517668749490),(511,15053020595190753755202),(513,131400163369054),(515,8560172045896539406396),(516,932334193106534532),(518,138552828133500),(519,53332153114644),(520,508960090381541455),(521,5050891985501732191076794517225604),(523,1557204060780306752735547069312660857234336243947239030952),(524,4612235519711716900941),(526,138554371514540),(527,504463086280081412),(528,571992889958408224),(529,860288146155643045),(530,631424986976031819071848169606),(531,74357129229051205103542439),(534,572010483352567863),(536,8560329705973458854023),(537,633902378470275654318923940002),(538,66800826302577616448790664),(539,1135017618358567045),(541,139096342003799),(544,69827377635407),(546,70126220505421030774784055),(547,999887088273965119),(548,1144037465621446861),(549,38387453479846891496267846),(550,68725651234869),(552,954868682508107837),(556,9408839394919601070248),(558,139654017433791),(559,13489799252),(562,614085967227608368366654505108),(564,1148540513009492114),(565,9798992004),(571,70126220888283630259216516),(572,123159329702032),(573,4686036002406920863831),(574,14295679030),(575,75566940623001156706558099),(577,824253300681654311),(578,981902380739747986),(585,9372081034555299414190),(586,869299743725363362),(588,127005875388551),(592,896320791733649543),(594,15503646901),(597,73753182877625248006832269),(598,9482775009797043126464),(599,616564265784922082791119986850),(605,9445881521099197178046),(608,1139528367697362984),(618,8707908162163903733966),(619,68725852823612),(620,563009333223759925),(621,8191286718314249896081),(622,7084351447509968093238),(623,9298122900030184144946),(624,9408979015304142626978),(626,1135023667752116274),(628,37782510936674313209126944),(629,68725986951233),(631,140200551833772),(632,792729753027379335),(633,124807321936022),(637,136352864993385),(640,106114214690951),(643,1139547059529613432),(646,846776245681176689),(647,1121502422369714326),(648,138553499295956),(649,1008923427472842921),(650,40878466961410820634118651451989622918),(651,572024227247915055),(653,4612122917074501124161),(654,905329640121639074),(664,490930293742551044),(665,17614035657403322253988199937570127876),(672,4612235508165502476366),(673,631425288912419899384035377314),(675,123703179010133),(677,3911115110478942609412),(681,1148555360443424943),(685,981897982155833478),(687,563000534983155748),(689,76473782561665268489617573),(692,36876001039404079094710322),(695,129757942939812),(698,15100870696),(701,7416460411876467294344),(702,74356059173768746019111074),(703,1040424433662099591),(704,9150598488138068787264),(705,40878466961410820634118651451989622921),(706,9445854478608161480873),(708,1076488417469587590),(709,9003051563742487937157),(710,99517748904069),(711,131404995559591),(712,81917978779698),(715,127008023060646),(717,9445881510650816422063),(718,1044959371854258309),(732,103366241058949),(733,463901001746030614),(734,69827377684559),(735,1139537157682937943),(737,76171514132194375289446569),(738,5152341175953073646119575497539718),(739,8560158544446459527330),(740,23295470272987316679700125695383792625984000508038),(741,140204713124072),(742,4685981958111276572727),(746,3911169165218134999084),(747,1639371844329504812),(748,38387564205356127261220902),(752,572024227046481959),(753,138554371571884),(756,3763487110841554223108),(757,563017030140936269),(759,16913178748),(761,628941247699001404818180980878),(762,16711942240),(763,32038969437732522441342982),(764,2064508),(768,17047396478),(769,77380661434359820144066734),(770,139654017433774),(772,9933299847),(773,138000857333908),(776,116010624778388),(777,968374537346662550),(779,1135023662652203101),(782,1148555359436914863),(783,860284847150923920),(789,117571946960034927953240108),(790,571987392802971689),(793,178125984538645),(826,2150175606465544500002193808932908),(827,104465886945415),(835,1144052860663316666),(841,623995532835135331207757758596),(843,16711024736),(844,40878588658345834222744363837555269801),(853,1148557006153900192),(854,1148557008704381135),(855,1747420847360221188),(861,9003056067342384013476),(862,77682892848727232232439986),(868,77380661420849021262217422),(871,1153061708313116862),(872,815249950523097250),(880,756683909819277361),(883,1008928926910283980),(888,81073589989720068),(890,1769950938648330244),(892,1787965337157812228),(893,136905037242564),(896,3318039),(897,1842008532686258180),(898,53330676514864),(899,9298203972522273767557),(902,3350797),(903,633902378359595182180152098990),(907,77077839584549018143350918),(909,631424986976103888759909777558),(910,616563963369094323335022846103),(912,3350811),(913,4686035998007666155573),(917,1035927981732978822),(918,47832917008403),(919,68725986992181),(923,16711680064),(924,17047691390),(925,16913473660),(926,140754200354985),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(932,32038969464754120205443078),(934,9076897063191639670932),(941,4685981960860659482665),(942,9298258019017209512132),(943,631419546256333135290557579426),(944,3252549),(945,3318085),(947,116011228913830),(956,136902083346496),(957,140204712665261),(958,16711598134),(960,869298644079460514),(961,9445854496201957490784),(962,72241841050086835198623894),(963,508960088569380905),(964,55313042229327946379411543),(965,16711483432),(966,1148557006153965730),(968,2039920),(970,9408978994412616171680),(981,905311496099233927),(983,963850593599782998),(987,1153060604975915181),(992,1121499673590669445),(1009,508960089911697440),(1011,1008886589873487968),(1020,109957673000977),(1022,99515802632276),(1024,1148554809747972277),(1027,9187550532977523703905),(1033,103366643851433),(1039,1148522920622260386),(1051,797212457570738214),(1059,103913848479794),(1061,1153027620096721041),(1074,9445746381770133438626),(1079,5132024102214232193775095099228292),(1080,1139516821281816738),(1092,67),(1100,887309742778802308),(1101,14905446628855638204448),(1103,1116993323036344440),(1107,1116972980930379896),(1109,1139514621721690274),(1125,1148518522441482390),(1152,77378373754332164943773841),(1156,9408663734191759048854),(1158,77380661164111952100982929),(1165,1049461872507076812),(1168,113260906021007),(1172,34088551882774),(1175,116558367064148),(1178,626473226744648405331644784657),(1179,16711843924),(1180,2039892),(1181,983124),(1189,1148524018187550862),(1190,92365419872296),(1194,123158791979092),(1195,15033172052),(1196,1843284),(1197,786516),(1198,4464621033075656753200),(1199,786518),(1200,1843286),(1202,140200014823574),(1203,140200014921878),(1204,12885590080),(1210,572024229194113079),(1212,869296994543485073),(1214,869296994543542434),(1216,30240126828564),(1218,109961162686516),(1220,1116974629257904180),(1221,81921133150260),(1222,262470492037476332793191841836),(1224,1098984424098644141),(1226,140754602696880),(1227,1148522370866495638),(1231,7121298999747663904913),(1234,105007722922016),(1240,983126),(1246,9408852891972372971662),(1247,69825498669118),(1252,10134519894),(1256,68727664812085),(1257,9482747967847440818229),(1258,88515048603696),(1259,69827377725500),(1260,571992890495352870),(1262,32989040255012),(1268,68723033915428),(1269,563000534983155732),(1270,69825498636358),(1271,130857387614409),(1272,68723839205408),(1273,10134208599),(1276,34088551882790),(1281,9076897086833086128283),(1285,515044718053547153251739172996),(1289,67103426624814250410000526),(1290,91812912316438),(1295,1139538264241840292),(1296,76473634987712128386293907),(1299,7305658333200229924999),(1300,628940642424331266672850813070),(1307,69827377856604),(1308,571992890495377446),(1310,6510256181),(1312,508942496047636512),(1314,17181909223),(1315,562985691106377760),(1317,30240126844950),(1318,563017031214440493),(1319,16710811732),(1321,1153058410315186357),(1322,9003056067339631689813),(1323,68727664713805),(1326,1098981675453816996),(1327,4685981958661636603942),(1333,32989040254996),(1334,562985691240636436),(1336,68727664713788),(1337,12148088979),(1338,1098977826827509908),(1339,900799097895395409),(1340,1139538264241578148),(1342,6510256148),(1345,9408965512754617868478),(1353,38387232159450402621153321),(1354,572010485164728352),(1355,1148555359906676919),(1357,83016819294246),(1358,105561505751093),(1359,68723168157716),(1360,508960090381090833),(1361,69827377766453),(1365,69827377668149),(1366,9999974485),(1369,8389304340),(1370,8389304373),(1376,572024230469492830),(1377,136904701427878),(1381,9372062950879570657340),(1382,77681785814336549386158140),(1388,139654017376430),(1392,69827377872990),(1397,1040435979809603759),(1399,4990022472863264745527480802885670),(1400,563012080190726176),(1401,1148524020133937318),(1403,1035944471051493460),(1404,10000244821),(1405,9076843046387410083975),(1406,572025879736934494),(1408,124807187701924),(1411,124806717800596),(1413,1148548762434330790),(1418,508966138500735047),(1419,1108016912255041711),(1421,1107986125795221654),(1426,79169199677481),(1429,9445602261084432236694),(1432,1148524020133961878),(1434,954842291477291049),(1435,109960826855465),(1437,1121500773102297223),(1444,106115154362518),(1445,69827377872958),(1447,109959283810345),(1448,17114259637),(1449,1130537662727880868),(1450,9445872506202152796324),(1452,1121500773102297238),(1453,572008833883758630),(1459,9335151500565008507053),(1461,4686036006804967399511),(1467,118210453495989),(1468,53332421550148),(1469,69825498669088),(1470,140204712845505),(1479,9408979023552426025150),(1485,16912310332),(1491,8389361723),(1497,118208238616712),(1503,30239858483222),(1511,1139516820879220900),(1513,8523702366),(1515,69825297129531),(1519,572025879535558743),(1531,69825297080375),(1534,68727664812097),(1535,122609976541310),(1537,140202162446514),(1544,9445687834975312445456),(1547,609136625549358428175966994566),(1548,122602056712224),(1551,73753182904654541010337960),(1553,463906499438460975),(1555,118210252169382),(1559,563017030878896181),(1560,53332622876737),(1563,14610330271413866733609),(1568,4169450606599229276177),(1569,572019281996005438),(1570,1076457629264707728),(1579,47832447107091),(1580,1121523314097315975),(1585,136905171460193),(1588,77078245480485827631570966),(1589,563003285842878496),(1591,52232909922324),(1593,1126036811544150194),(1595,463901001544704022),(1596,67076786413621),(1597,9187518950046777983038),(1600,5704802357),(1602,9408884439714182586569),(1607,35737685082132),(1609,46733606707253),(1610,99517144924307),(1611,1153061708313141438),(1613,69827377766460),(1615,140750441922748),(1617,92918800089233),(1624,9408970018003512787175),(1625,1121516168345706642),(1627,8818336396986193051784),(1630,4686035998007800373303),(1634,572025879736934462),(1635,35738154827793),(1636,1008889338652557408),(1638,571992890830938160),(1640,571992890495377430),(1641,138554371571901),(1642,1139538264241610925),(1644,562985691106394148),(1646,53330676531260),(1647,68725986992196),(1654,1148524020133838998),(1659,100617461989524),(1660,100617462030484),(1661,981901280825409620),(1662,631419243840446821342454792354),(1663,139654017433777),(1664,51682885427219),(1671,562985691710398512),(1673,127006882062505),(1676,170161456337575601869779096912309474443270),(1677,12752183462),(1679,614085967227608350223437562001),(1681,563000534513369133),(1683,47832447205383),(1687,69825498636310),(1688,121502545199184),(1689,3136266277794537988117),(1696,68725986992148),(1698,69826371084375),(1699,62128917299217),(1701,2576128491667288936085707345477676),(1704,53332622811168),(1705,1139538264241643693),(1717,262470492037476332790507159556),(1719,68725987065921),(1721,77380661434355422500454590),(1723,163426221028544491710826299398),(1726,17114259622),(1727,62128917159968),(1730,130857387352233),(1732,8191336262859966857351),(1733,963883583378350217),(1736,56630687752199),(1739,8191336257911895941255),(1740,1108003718115508390),(1741,3468379728713334562820),(1748,382836208453361669),(1751,53332018855953),(1753,262474118076930293647676858374),(1754,105007723020320),(1755,88515048620080),(1756,135802303979684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf46232850101f5 0x117a1f1c2bd031a 0x1542097c8bb025e 0x12f445d443d887e) (w 0x171a097c12f08ab 0xaa4235429f853e 0x1e0424a839e8913 0x237421d86e91656)) (q (w 0x2cc44878203097a 0x131c55a88cc892b 0x125421d80a91222 0x56c25e810311ba) (w 0x5ac0034495921e 0x1e4424a886682d7 0x11aa097c12f1176 0x151c22f449581fa))) (q (q (w 0x22ec09784bd11ba 0xb7a22fc791121e 0x2a202bc05900ae 0xa7c026449b96ee) (w 0x28dc2f581a2853f 0x275c19683190256 0x16e2095c4fd0cde 0x16fc46b41938326)) (q (w 0xbb617688d48347 0x15b218cc6dd0c09 0x158432182ab06ce 0x307a196c19b0b52) (w 0x178c1e2856d0332 0x7041ef84010eba 0x1942ca85930402 0x170c23b40658ac2)))) (q (q (q (w 0x8362d48561041a 0xd9e0e184a118b1 0x29121c0c3810915 0x14fc62c81330dd6) (w 0x1b04375413386f6 0x195407e8a4505c6 0x16a42b088070a7e 0xdec099846b0552)) (q (w 0xa7638e829c8267 0x1a041858413003d 0x190c32a847f0926 0xcb410282010ac2) (w 0x178c60f432d894a 0xbd465982ea878b 0xf0437d85df0c86 0x10041ef8599037e))) (q (q (w 0x15842d48655001e 0x4425f84050406 0x113c23a41338266 0x1cec66f89388827) (w 0x190c099875d076a 0x4ce26885a90ac2 0x344c14e80cf0185 0x16a42b086430376)) (q (w 0x30e2c780c2819f 0x29e4302819710dd 0x33c08183d30572 0x201c25284d10b96) (w 0x1df409985a90ac2 0x1022067c7370992 0x100462c8707065a 0x16a42b0831915b2))))) (q (q (q (q (w 0x291436e86e30406 0x2b0c1b383de8267 0x4cc0df85ff04b2 0x4a2099c4b3098a) (w 0x4a610185a9095e 0x18fc1fe80cb0a1d 0x102c1e282050926 0x195458b83190802)) (q (w 0x4a409986dd094a 0x29143718561100e 0x1712065c6430b52 0x8cc0cd8401001e) (w 0x195437d82ab0eba 0x9662d485610c86 0x166416e82db1425 0x2b64205845708b6))) (q (q (w 0xf041e282010632 0x201c25286430caa 0x1b7437185a90ac2 0xa9c1548129148a) (w 0x100415c8604853b 0x96414e86931132 0x1b7410184a509a2 0x158440381290266)) (q (w 0x190c2d48a450dc6 0x115c21341338196 0x4cc061859905ea 0x291436e81290196) (w 0x158432a8807019e 0x30ba061c77d0b52 0x133c47740cb8c36 0x33c55a8938819f)))) (q (q (q (w 0x1df406184a50152 0x4ce00088d48253 0x12fc09484cf1272 0x1b740b440c38186) (w 0x9661af8aea8253 0x350214ec3630671 0xd4c47142b981a6 0xb7626b84e885b7)) (q (w 0xc6619584fd0d29 0x17ec29d8cb10da5 0x190c094432d8caa 0x15841fd820c8253) (w 0x1a52106c6670b5e 0x1baa19cc4f90ba2 0x1aa4344837b099e 0x5644904353948a))) (q (q (w 0x24bc066814b028a 0xc2c08b86c10d72 0xb242b08c6307f6 0x134425f8667055e) (w 0x1cf436d88c50d12 0x132406183530e72 0x52a0a2c5af0caa 0x1ae4497805f019a)) (q (w 0x2b0c05281170d82 0xb242b08c6307f6 0x199c36d88c50186 0x195426484d1097e) (w 0x1a2415781450b5e 0x2961a987390e7a 0x195452986890419 0x132405280a90b5e)))))) (q (q (q (q (q (w 0x30c1a58c7a814b 0x1ce44628a4f0a42 0x1324468828b099e 0x83452940a5814a) (w 0x3362d783230caa 0x1ce40668aa30151 0x231419188d10252 0x13240528875099e)) (q (w 0xbd40508698814b 0x1344349815b0802 0x133c321856107f6 0x29424383230caa) (w 0x2a2066c1290b5e 0x121c061820d0752 0x45e344873d014a 0x33c00084cf11a9))) (q (q (w 0x27aa08bc0a5022e 0x4a627a831f0702 0x8320a2c0a50b5e 0x294c0528689090e) (w 0x195408b81450152 0x134406688730b5e 0xbc4539833c819b 0x274c15a41178002)) (q (w 0x13c051414581be 0x334451c82b70147 0x5120a5c2950696 0x16bc08b80a9052a) (w 0x432081690186 0x29424380cd081a 0xb5405182d2814b 0x12fc05240a3852a)))) (q (q (q (w 0x19436e8416814b 0x190c2b085a9148a 0x30c164865509a2 0x12fc2438689014a) (w 0x132446240cd899e 0x33606684cf022f 0x12fc099c1331189 0x33406784c9099e)) (q (w 0x1ce41a58778819b 0x365c56141458186 0x1af415181699b12 0x3c3498405090a) (w 0x19428a86bf002e 0x30c16486550ac2 0x2a2032c32d0daa 0x199c4628065156a))) (q (q (w 0x12fc26886690992 0x291436a80cf0686 0x2940668145099e 0x14542178398828b) (w 0x16a418582ab0ada 0xacc0bd86430ac2 0x235400082c90caa 0x8360618295118a)) (q (w 0x16a416686c100c9 0x83405486450f06 0x33c19286a90aee 0x132446a88c50002) (w 0x33443c84bf09a2 0x19143c14065814a 0x21e42bb831f0152 0x1a2403280cd0dd6))))) (q (q (q (q (w 0x294413814503c2 0x112032c0cd10f2 0x1944754045852a 0x336000811680cb) (w 0x33c06684bf11a9 0xc840fe406580ca 0x142400a801b003e 0x133c03240158a16)) (q (w 0x222419483b280cb 0x33e3718a44819b 0x51639b84c911a2 0x51424380cf0819) (w 0x105a067c737097e 0x15842d48c631002 0x30c16486550c8a 0x29426886890a7e))) (q (q (w 0x51603284c9097e 0x132425f868909bd 0x30c0a280a9052a 0x243411f8900828b) (w 0x1b745ef873883fb 0x5146318a450bca 0x33e067873700ca 0x3320a2c20b1b11)) (q (w 0x2a066c0d901c2 0x1324349420d89a2 0x16a42b086430d12 0x17f436886bc847f) (w 0x291426484850dd6 0x7dc29f80a50336 0x158432180cf06f6 0x66e202806518c6)))) (q (q (q (w 0x1a1c36386c502d1 0xab426a848518e6 0x66c10285df032a 0x16a42b080c30592) (w 0x100400b806518c6 0x1aec1554017880a 0x1954005823f002e 0x1a2405280c30592)) (q (w 0x318c2d485610c86 0x832005c4d100ca 0x16a4631800b001e 0x30c16486550ac2) (w 0x2e25f8065014a 0x16a426485cb0819 0x1e1200bc4bf0016 0x1b841c441699b6e))) (q (q (w 0xdec3c2814d02b2 0x33c00b87390696 0x30c1648561075e 0x2942d484530caa) (w 0x282c1188a788337 0x2d612f8b25016a 0x305c02c800f02d2 0x15842d48ac3075e)) (q (w 0x113c0cd8911105e 0xb2432a845b08a6 0xd2c00580a506f6 0x33c00b87390186) (w 0x5a60328c630802 0x181422e814505e9 0xb2432a853d0a2a 0x30c00b80a50a7e))))))) (q (q (q (q (q (q (w 0x318c2d4856102d2 0x51626884bf00ca 0x2d41c4814d0141 0x130417a841300be) (w 0x160c00784c9081a 0xb2432a84d10a2a 0xd2c00580a50a7e 0x33c06180170e72)) (q (w 0x15840a284050816 0x12fc0328c630b52 0x206c19288328017 0x17e1928876802f) (w 0x2e4059822b0121 0x7c00d855a80cb 0x21d400088768037 0x2863fc87ce803f))) (q (q (w 0xb12052c3450c55 0x30e00080b59566 0x29ac06a8d271aed 0x13f414a832b1a46) (w 0x29c69383a6819f 0x15ac3ae85cf082a 0x35c06e85610c9e 0x2a41da840f02d6)) (q (w 0xb142cf8ab50916 0x20c441284c1000e 0x29e27b84870f16 0x29c06ec4bd1041) (w 0x29c04d8822814f 0x209400184c0814f 0x5163c5883116fa 0x5a640c853908b1)))) (q (q (q (w 0x2a42638ab51045 0xfe441988210012 0x36c6cd849c8337 0x6c41958293056a) (w 0x2d4408188330152 0x20640cd8519028a 0x136a0a2c169104a 0x29c0a241698a76)) (q (w 0x12e441340a7906a 0x151c25c8824828b 0x29c413878b1062 0x66c053894c8337) (w 0x149c1a881f4814f 0x2b845a581810832 0x20920c0c66f1a8a 0x27aa0cdc823000e))) (q (q (w 0x2d6405441f5863e 0x81615280a883ef 0x2d4a106c7c10151 0xc464422b8c46) (w 0x61c0544231920e 0x8fe15f80a8830f 0x2a2145c2c30151 0xb0405442a585ce)) (q (w 0xab619780a88557 0x2a215fc3350151 0xaf405440ed81da 0xb0632780a8857b) (w 0x2a2071c0e30151 0x192c05440e981d2 0x6360c680a88587 0xd02150c2a10151))))) (q (q (q (q (w 0xa8c05442cd855e 0x63e0c780a88547 0x2a20cac1950151 0xaec05441998332) (w 0xb4e19d80a88577 0x2a2173ca5d0151 0xc1c05442f18e9a 0xc1e3ca80a885eb)) (q (w 0x2a2185cb310151 0x2d440544037806e 0xc8e3db80a88643 0x2a2194ca750151) (w 0x2c6c054432d9156 0xcd62c680a8865f 0x2a219dcb010151 0x32540544341960e))) (q (q (w 0xd9e5e780a886a7 0x2a21c0cc110151 0x2cec054425d84ba 0xe9e3fe80a88733) (w 0x2a2068c0d10151 0x33dc05443af99f2 0xf0640980a88767 0x2a21e2ca730151)) (q (w 0x200405443df8a26 0xfee6dc80a887f3 0x2a212dc25b0151 0x232c05441398272) (w 0x2600480a887fb 0x2a20b3c1670151 0x95405444058af6 0x13602680a884ab)))) (q (q (q (w 0x2a2131c2630151 0xe74054415782ae 0x10262c280a8873b 0x2a2205cd530151) (w 0x167405442d985b2 0x9601280a88827 0x2a2147c28f0151 0xf1c054436f86de)) (q (w 0x39e07380a8878f 0x2a2030c0610151 0xabc26f416182c2 0x105e28680a8855f) (w 0x2a2227c6130151 0x184405444578c16 0x116e2dc80a888b3 0x2a21f1c3e30151))) (q (q (w 0xa7c054413f827e 0x83e10780a8853f 0x2a201ec03d0151 0xde40544125824a) (w 0xd961b280a886f3 0x2a20c9c1930151 0x7f4054445d8a3a 0x2a64c880a883fb)) (q (w 0x11d6467800b118d 0x15bc160817b13d1 0x15842c544778ad6 0x121614a82ae88ff) (w 0xe6c249c0bb12f9 0x260406681d68943 0xe8c41b811c819b 0x12be4b088d4894b)))))) (q (q (q (q (q (w 0x196436984ad0d9d 0x33e44480ce895b 0x12ce23a800111ad 0x131634182a30c7d) (w 0x84a26ac3410ae1 0x96c44f44db8546 0x13a619589ea89bf 0x117227cc45f1101)) (q (w 0x27cc68f45098fe6 0x192285c8c30a7e 0x4942248cfb08da 0x6745ad83430292) (w 0x24bc1eb8095144e 0x1fc28580e9074e 0x14fc0ad86a90fe6 0x208c17b88c702e2))) (q (q (w 0x351c3e241258a12 0x12f446686e3024a 0xe7c191861e824b 0x1424092884b074a) (w 0x4960ad87f302e2 0x2c374826f0701 0x1aa44688ae115ee 0x14844ad81250a7e)) (q (w 0x4963f98161118a 0x49609284bd1185 0x22ca0b0c0010589 0x18c414542c5897a) (w 0x54410842f78c42 0xa7636c829c8423 0x12ba224c1050961 0x131c458446d89ea)))) (q (q (q (w 0x142626188d4895f 0x1aba26cc4f509b1 0x96c11140a5814a 0xa8463b885c8a17) (w 0xa2a286c8250526 0x2c43e3450f82f6 0x2372289c25f04ea 0x54455045159542)) (q (w 0x14a625788c28a3b 0xc3404f8a6b01be 0x9244fc452b8fee 0x131c2424249848e) (w 0xe6c4be83c11162 0x1fdc16583690a56 0x1fdc22e43c191c6 0x348c33981aa890b))) (q (q (w 0x11b405780d901c2 0x131c08e88c301e2 0x121414a8a6b01a6 0x2364096808311ae) (w 0x4b646a830d1122 0x1a4469186730601 0xb341ef84d28357 0xe8c1cd86df025a)) (q (w 0xf04100820b0502 0xb2c47089b10cca 0x4b647183690fee 0x169c13282490c29) (w 0xb2e1d485288493 0x34c52580f10949 0x138446b8a6b034a 0x238436c839f061a))))) (q (q (q (q (w 0x1fdc46e85a70596 0x4b441288e306d2 0xbdc1f242cb9362 0x16ac58542cd88ae) (w 0x7540d288b111ae 0x97c12882cd02f6 0xda41d181fd0306 0x26c441288dd0b4e)) (q (w 0x3e20c1c7f7013e 0x12bc46180d706aa 0x1d140ff87010eb2 0x1a441dd8ba70c36) (w 0x60c36f88d509fa 0x27c0b8823d11c2 0x23741bd88d9061a 0x4b447187f70596))) (q (q (w 0xa8c67e41fd81a6 0xb042b080630556 0x69408e88d7082e 0x76c0ea8069033a) (w 0xaf412f817b044e 0x34c0fe81ff8736 0xb2c46e85a706d2 0x4b441288e30fee)) (q (w 0xda40ff41fd9362 0x20943fb88dd0b4e 0x29f429441ff9362 0x60c36f830191aa) (w 0x29f446a418383fe 0x60c07688c312c2 0x4b447182cb03fa 0x60e13b88dc825b)))) (q (q (q (w 0x23820fec2050555 0xf1419e802500be 0x7fe49a895e804b 0x13340a48519027d) (w 0x7fc3e38159012a 0xb0433e88dd0b4e 0x27244d884af1186 0x17c470820f01d2)) (q (w 0x16940ea405f86f6 0xb7c46b817b033a 0xd2c42e828f05ce 0xb041a1805f11c6) (w 0x3a44e4830d1362 0xe240a9895e80bf 0x13dc28a405f80be 0x1f1c08e895f029a))) (q (q (w 0x27243d7860900e2 0xaf41558199040a 0x12bc46182c100be 0x6644e4405f861a) (w 0x22c40c1805e827f 0x209401288b080bf 0x2372012c37b00be 0x26f4189405f84f6)) (q (w 0x1f1c46a8677012a 0x5340a781530686 0x60e1bd838b070a 0x8ac51483fb0d91) (w 0x11cc2378235035e 0x22c00e85590aaa 0x16dc0ac80b90162 0x5e40f887c700ba)))))))) (q (q (q (q (q (q (q (w 0x97c02f84f103ce 0x83c4e4857f0306 0x941bd84af01d2 0x1761e2833d031e) (w 0x1f1c0ce8a9b1945 0xcf412f805f03ce 0xa4c1d9885d078a 0x63c160805d0516)) (q (w 0xa0c50a81e680bf 0x5e466387c682f3 0xcf401287f701e2 0xa4c1d9885d078a) (w 0xb0402e828b0546 0x4720bcc05f031e 0x17402f817913aa 0x1761e2833d004a))) (q (q (w 0x2aca02fc00f1391 0xb4c0be88e101ae 0xd2c47185c9042a 0x1fdc46c8343068a) (w 0x235c15188251122 0xa4c16b819d0a1a 0x143446b847f05aa 0x3c446187af0046)) (q (w 0xd0417b8457057a 0x17c107828b0526 0xb04257805d10ba 0x17c107828b040a) (w 0x8e285813f0582 0xccc0eb82050a1d 0x237202fc11d00d2 0x17441280251482)))) (q (q (q (w 0x5242aa80b881af 0x19c0e382530496 0x15ca09fc09507ba 0x10ac0d78091032a) (w 0xb0405880b9003a 0xc4c1a189bc803b 0x158400e825f070a 0x235426680f7027e)) (q (w 0x3c04a806d02a6 0x174012837b095e 0x22c200ec14d0046 0x8c0a6811d00fe) (w 0x24400e820e8123 0x1f1a00ec0d70592 0x7606b801d029e 0x17a048c275198d))) (q (q (w 0x1b410783290906 0x1f1c15082c10fee 0xfa446b85a50122 0x2094011801d10ba) (w 0x17e4d8802500ba 0x196200846f00c9 0x155446e844703c1 0x5ec27985728163)) (q (w 0x6bc1c281d50686 0x2e4059825f007e 0xf74033819d0162 0x235c2d284cd00ca) (w 0x21c289403f9362 0x54c27b838b027a 0x83c04a803f11aa 0xb0402f811d01a6))))) (q (q (q (q (w 0x2443e388c304b6 0x8c00e885d07d2 0x12bc012805d104a 0x209404887c702b2) (w 0x21da00ec02500ba 0x145200ec01d007a 0x230c46a84f702a2 0x743e384af12c2)) (q (w 0x15cc11c8046803b 0x147c16e4023832e 0x209441380170a9a 0x9627e84e8802f) (w 0x15aa01ec4ed0ce9 0x7ec1c5403f85fe 0x1762908788808f 0x54c40e80171065))) (q (q (w 0x20c200bc8271036 0x121c49d405f8f16 0x20cc27e801680cb 0x148409540678a7e) (w 0x146c21f8d6e810f 0x24634886710aa2 0x1cb417c40b189fa 0x118c1f583ce8167)) (q (w 0x16842f3860f162a 0x1a9451e81708173 0x12e441380b90b9e 0x2b041e6866d00a6) (w 0x1e2c41885a114be 0x26c411881d1056 0x1415040b9904a 0xd2c0298177035a)))) (q (q (q (w 0x91430d834301e6 0x2b0435b83cd033a 0x20ac2d08a5f17ae 0x20c2002c5e70d52) (w 0x5844128005097e 0xa5a002c09b1046 0x1440d4053861e 0x58441986470172)) (q (w 0x1604d882315fa 0x2e604d8c311045 0x206a002c005105d 0x1600280a70172) (w 0x133c41840b9828a 0x209c05c88250a8e 0x1604d8823000a 0x209a05cc21713b9))) (q (q (w 0x12f426040d79862 0x100c4f740f38136 0x3de0798833014e 0x13d451b86070d61) (w 0x20940cd8547104e 0x3cc419866f01ee 0x2c41880a7105e 0x209a079c09b1046)) (q (w 0x2094260854700ce 0x26c411800b1062 0x26c06b882280cf 0x20a441080f31036) (w 0x3cc03384b7000a 0x1600288291042 0x19e03681090239 0x35e0b886470555)))))) (q (q (q (q (q (w 0x5a079c19908b5 0x209c29084f5014e 0x58426080050a8e 0x26c41180dd104a) (w 0x13c494400580be 0x1a24288401793f2 0x1604d8575000a 0x140b080dd1049)) (q (w 0x582002c09b1046 0x141400a404f8a82 0x22bc0008960802b 0xaf202fc4c3099a) (w 0x564045409b831a 0xd442f089f8814f 0xf841a68d4a81bb 0x179c6628afd0832))) (q (q (w 0x112a07bc66f149a 0x4ae22085f10a4e 0x1209ecd850009 0xd2c121404d809a) (w 0x51627e8616827f 0x5de469800111c5 0x5e62ca87170b31 0x60e4698129110d)) (q (w 0x217c42d854710b9 0x1f1400087c68337 0x6be0c78004835b 0x1a720e3c6651361) (w 0xc020eac67d0dae 0x12bc46180df00be 0x7860f8800483af 0x8140fdc2c10555)))) (q (q (q (w 0x18ec15541ff81c6 0x275c46042158c4a 0xdc18684fd0457 0x1a5401781d2846b) (w 0x105c186848d19be 0x12d40718761115e 0x1b403a80c7186e 0x13f45d38b37025e)) (q (w 0x12f4002853f116e 0xa2a0e9c95f003a 0x5ec07182050582 0x14e430e871a8473) (w 0xafc04f835b046a 0x3a401b82f708ae 0x4e082815b0026 0x12c418685390455))) (q (q (w 0x41417b8459057a 0x21402d84fd0236 0x8e423540378026 0x12f4009803700da) (w 0x740e981db02f6 0x4e002806912be 0xde07182050515 0xdec00985a709f1)) (q (w 0xafc0c94013800a 0x1a625e801c80b7 0x13f40348aad115d 0x522034c95f01da) (w 0x21604a808b0722 0x2eca050ca770141 0x4c034811b82b6 0x36bc3e14013803a))))) (q (q (q (q (w 0x972034c95f0142 0x58c0424193801a 0x38c10280d6810b 0xec21486e681af) (w 0x14fc0828095010a 0x11ac033806d090e 0x58c06b817101e6 0x4c2fc80690326)) (q (w 0x8fa01dc01d12be 0xa8c1848a030ac6 0x25e40a084a3094e 0x22c04a80850722) (w 0x3cc23581090586 0x340b180d702e2 0x257c29f81930076 0x1a400e80130bf2))) (q (q (w 0x4e28c8d30801b 0x7400684b5115d 0x1b4a006c01d097a 0x12a404f8395196e) (w 0x1dc04d835d08ae 0x424235805b031a 0x80c131865b01fe 0x1dc1a9846a8077)) (q (w 0xee01d811d00de 0x13c202dc2030941 0x16c04f82bb072a 0x3a4071846b06d2) (w 0xee10182630076 0x101202dc0a10aa1 0x53402d40678406 0x19e041806680d3)))) (q (q (q (w 0x13f401d816300d2 0x344af839d0bf2 0x2d9c0b6403b803a 0x2ec0c7897d047e) (w 0x139c10181710586 0x1a629f83df028a 0x177419d84ab0475 0xb0c101816d030e)) (q (w 0xf7c25e849302e2 0x124a042c2030a7e 0x58c02d408b8406 0x8aa02dc3a5029a) (w 0x1a4045805b061a 0x17e4332853f0dd2 0xec101845d010a 0x364af801d001a))) (q (q (w 0x7401dc4bd1179 0x38c0fe400d801a 0x5c464d85f880b7 0x21648b8069861a) (w 0x32045c10b065d 0x229a006c01d097e 0xc0c04c8d1f01ce 0x262404c84168137)) (q (w 0x97448786e90002 0x340ad853f101a 0x351c4874099810a 0x1f4400689170a42) (w 0x1eaa04cc8ed0132 0xf7c1f140a18202 0x134a05dc00d092e 0xd941cf86e90006))))))) (q (q (q (q (q (q (w 0x5cc006849702b6 0x28423540d7857a 0x3cc0ff815b01ae 0x11a40a440998132) (w 0x105c02a805b1296 0x26c08e826b0582 0x2ec00684970606 0x26448783690736)) (q (w 0xaaa04dc0f302b6 0x26a06bc6230c6e 0x5cc09c83150dba 0x56c0fd82a3057a) (w 0x404079846a8137 0x2a0c10281271296 0xa4412780d702ae 0x199409c80bb044e))) (q (q (w 0xa8c15e8173133e 0xda40d4809b03f6 0x267c1138c4481af 0x4e405d83690352) (w 0xa8c33282bd02e6 0x26e06b809b03f6 0x84c080809d04e1 0x3cc0ca836508d6)) (q (w 0xa8c18a820502e6 0x2760ad82bd03f6 0x1541b285f30d25 0x3cc2358101023a) (w 0x1b8c26884c90cd2 0x81418a809d0132 0x56c0fd86290546 0x5cc10a800d092e)))) (q (q (q (w 0x2b2a02ac09b057a 0xd6c4328251192e 0x151c281880d013e 0x130c45782bf061a) (w 0x133402a81710bf2 0x275a04cc00d099e 0x233404dc147039e 0x276464885b11a6)) (q (w 0x2742a385031599 0xc3400688890986 0x1b7c02a81710bf2 0x125c26980998132) (w 0x6a04ec487001a 0x159404784390a76 0x1b3c0cc85670d02 0x94416683e508f2))) (q (q (w 0x1444156839312f2 0xfe43298171090e 0x265415f835d013e 0x27400580190132) (w 0x121c04e840900aa 0x17f42a184ba811f 0x169c2d188f9132a 0xafc1ae809f0b3e)) (q (w 0x2ee28e87d0813b 0x1c47684fd04ba 0x13e40338005013a 0x5c42fc837b0406) (w 0x154047800d09a2 0xdbc3f940678132 0x27627e851c811f 0x13f434a8411059d))))) (q (q (q (q (w 0x4bc444895b01af 0x5c42fc830d001a 0x23c04f823d0132 0x17e2033c06700aa) (w 0x1f5204ec171013a 0xc3427e809d13ae 0x217a04ec1710bf2 0x27447888e70136)) (q (w 0x17e4186800d1112 0x169c003409b82e2 0x264033809a813b 0x26e101825d00aa) (w 0x23aa042c08511d9 0x344448913010e 0x26402a81710bf2 0x152033c09b00ce))) (q (q (w 0x6340f8406980d2 0x26e36e8738810f 0x5c41e8843709a5 0x3424b83df00aa) (w 0x26e033809b0132 0x186c1da82ff08ed 0xfb4057848b0ac2 0x5c42fc830d010a)) (q (w 0xf9c08e40e78b3e 0x158460b84130606 0x169c2d188f90cb2 0x39c27d80a109f2) (w 0xe5c04c837b0b3e 0x26c002805500ce 0x5bc01f409b80d2 0x107426a403f89a6)))) (q (q (q (w 0xfc18181990ada 0x2ea01fc2c10bf2 0x18ec19a83031a3e 0xfe4878497007e) (w 0xcc26984711235 0x115c2a980bb012e 0x125c181819905ee 0xfc42694033921e)) (q (w 0x27c01f8033023a 0x26c0038085101a 0xe5404c82bf061a 0x3424b8067072e) (w 0x1540b885f909fa 0x8f406b88cc8067 0xcc01fc08f013e 0x17e4186800d1112))) (q (q (w 0x4ba019c05502e2 0x27c11e80d70132 0x5c42fc803306de 0x22240068055061a) (w 0x25e26388bc8067 0x244c04f823d01ad 0xcc00586dd0032 0xc34006888900d2)) (q (w 0x15403381710bf2 0x19bc53881168033 0x17e418686dd11e2 0x15400c806702e2) (w 0x6402040338132 0x2f404340698132 0x167c1ca801106d6 0x140466484648023)))))) (q (q (q (q (q (w 0x2314003801106d6 0x6401988ed00d2 0x3424b809900ce 0xa7c064401180aa) (w 0x663fd80070b3e 0xe6407e825b0fcd 0x96400c88ed03ee 0x1fec462809f034e)) (q (w 0xa8402a82bf001a 0xb6404240198022 0x1252019c0550022 0xcc0fb80678732) (w 0xafc03c81a704b6 0x42019c01100aa 0x222401f4069875e 0x5c42fc800d061a))) (q (q (w 0x27422f403f80aa 0xcc0348005007e 0x31a200cc00d0032 0xc2c32e80f1162e) (w 0x275c348837f0cda 0x121c18684fd0542 0x17e400682bf034e 0x641b7809f02e2)) (q (w 0x22019c01100aa 0x10400c403f8a32 0x98c0b340198066 0x137c59540338dbe) (w 0x59403c8055013e 0x1060088019099e 0x641d785570011 0x2b02004c0410022)))) (q (q (q (w 0x19bc00883af007e 0xfe02a81710bf2 0x234a020c4c30031 0x10446388cd007e) (w 0x23c04f82590066 0x640b280090a8e 0x3402a80110542 0x151c26689848013)) (q (w 0x256a008c009001a 0x2be44c440198a8e 0x3b400885070bf2 0x133c00684970012) (w 0x245c0b588d28023 0x1c15c88ec8067 0x13442d18011001a 0x97c013403f8012))) (q (q (w 0x138c17e839b004f 0x25462b894b0292 0x56c1b4851d0f8a 0x216c49784fd034a) (w 0x34076803f118a 0x18402485a30022 0x2407480e3018e 0x17e408c8306807f)) (q (w 0x140048175007e 0x4940c085f8807f 0x3444488c910b6 0x23b2020c00901da) (w 0x1560b080071a82 0x154462805d0081 0x134401f80330bce 0x2407680d30b46))))) (q (q (q (q (w 0x14008800d0aee 0xce2d280068023 0x461bd801109f1 0x4201fc5a1000d) (w 0x22008c17508ba 0x30a008c011130a 0x24006801101a6 0x58457c80088023)) (q (w 0x1bc0024041801a 0x176150849880ab 0x315c04f80270351 0x1ba40ce81c106d2) (w 0x14743e28381144e 0x216c024808f0b4e 0xe9c1eb807100ba 0x11d4344800d118e))) (q (q (w 0x3b446284fd0022 0x9e00481150082 0x23c013845d0009 0xc1c46940278082) (w 0x133401385f9024a 0x231c02e885b011e 0x3b402083a70022 0x261400481190012)) (q (w 0x1044c580090082 0x30c46340278012 0x3b400880270016 0x26006800901a6) (w 0x5844d8400d956a 0x24dc00680118cca 0x16d400240278992 0x1260f680048083)))) (q (q (q (w 0x1f1202ec41b0509 0x1863e387d10a8e 0x195c12a80ed029e 0x1641b882e50c42) (w 0x40c150806d00ae 0x7202cc37b0972 0x141c1b940698a8e 0x34c076898500d2)) (q (w 0x12e402c811d099e 0x166081814d099a 0x12e44538547041d 0x133c07480e3074e) (w 0x11aa036c103023a 0x1a2037c0e901c6 0xca419f40698972 0x34409182c100b6))) (q (q (w 0xdec03488a70a0e 0x1d426784b90986 0x12e40a78061115e 0xde426184cf099a) (w 0x40c02c806d00de 0x22ca02cc14d0542 0x53c3e4811d00fe 0x16e02c814d0206)) (q (w 0x231409980b511a9 0x1b624b895e80c3 0x16c06980ed00c2 0x239202cc15300b2) (w 0xc139405b87d2 0x584118406190ba 0x1c6296833680df 0x109a03ac1a30965))))))))) (q (q (q (q (q (q (q (q (w 0xdf40b040798c62 0x21e16080a8810b 0x15f2047ca5702c1 0x168c0d040958542) (w 0x26e1fa81608133 0x5e2054c00b0959 0x19bc28b40b58cb2 0x2f61e4812a8177)) (q (w 0x1e22063c17f0a65 0x7cc48440c98b42 0x12068c2a10592 0xa2400240e7850e) (w 0x3fe0c4800481e7 0x12080c1870009 0xa3400241098502 0x4662d68004822f))) (q (q (w 0x12091c5b70009 0x1f400241258b62 0x206040800480fb 0x12041c0830009) (w 0x1cc002407780ee 0x49e0c6800480e7 0x12095c1b30009 0x6dc002412f836a)) (q (w 0x4e60de80048267 0x120a0c1bb0009 0x64400241478316 0x1ee03d800482af) (w 0x120b2c1e50009 0x7a400241678372 0x5b60f3800482d7 0x120b7c1ef0009)))) (q (q (q (w 0x7340e4400583d6 0xb040d7857082e3 0x5d60a0859882e7 0x5d2065c0cb19b1) (w 0x135c13341758cc2 0x11aa0bcc551087e 0x1220c0c077021a 0x198c6cc41878106)) (q (w 0x62e0b3846a8313 0x2a61bb85fd0151 0x636095824d05bd 0x52431a81dd0891) (w 0x8920a4c5390e36 0x2bca0c7c157077a 0x227c16f41918282 0x18ec193419382ce))) (q (q (w 0x3c416f82e50686 0x6663308141093a 0x5b20d0c15702d5 0x44c16f40ff81fe) (w 0x5c417041a582ce 0x59c67641a7845e 0x49c15e4107820e 0x5040c0412781d2)) (q (w 0x78439580488303 0xb94211816e8353 0x4ac10941b385be 0x242440f82a705be) (w 0x6de0038956836b 0x256a0dcc5f511da 0x140c02741bb800e 0x1684337809b017a))))) (q (q (q (q (w 0x231424b82ed11de 0x23b40dc88b3098e 0x6bc1d9404f8bea 0x6f60a0815e817b) (w 0x706121836110f1 0xb7c17283430542 0x125c17688ef112a 0x16a0e4c8e50cc2)) (q (w 0x11fc459405b809e 0x18a415487e7032e 0x40c0e481c307a6 0x13c47285f511da) (w 0xb8c1a181c0832f 0x198444a8103032e 0xbb4477804f11ca 0x16c2fa88ed092e))) (q (q (w 0xc5c3968d1880b7 0xa543378bf7069e 0x1d1c19280ba832f 0x14942b483ff0536) (w 0x21e41a589750436 0x13c47388950012 0x255c2de866f011e 0xbb4477805b10be)) (q (w 0x2ee24b85f511da 0x7e463c81970ba9 0x16f405d821f01ba 0x13c33788e7112a) (w 0xbb4477805b10be 0x13e2fa88ed092e 0x47202dc2a103f5 0x1f2407880bb80fa)))) (q (q (q (w 0x5340a78bbf04c2 0xc9406ec387070a 0x23bc02d885f0692 0x125c2fa88ed05da) (w 0x3b406188c480b7 0xb2405640c381a6 0xd2406e40ad809e 0x16c18680ad10be)) (q (w 0x5c059405b8186 0x1161a48295008a 0x472056c26911d5 0xaa42c8846b00ee) (w 0xb7c4b381670526 0xe140a683430206 0x2b618f80ad148e 0x17d4476827f036d))) (q (q (w 0x11442f80ad0167 0x225443c805b063e 0x23b424b82ed11de 0x11602788f10bea) (w 0x125c176800d11dd 0x255c02285f511da 0x11604e8956801b 0x3fa02dc2a90361)) (q (w 0xbac23580e700ee 0x18a431d863d0552 0x2b60c881070282 0x37608e80d3153d) (w 0x3b647682ed11de 0x260207fc0831165 0x3b2018c031005e 0x125c00480f102b6)))))) (q (q (q (q (q (w 0x1662076c0ff0bea 0x196408c85610156 0x2ae076804f11e2 0x292c078815b01b9) (w 0x23bc07f80ab033a 0x23b4004849705da 0x23b447580450bea 0x110c24e40ab8bea)) (q (w 0x49421240dd893e 0x18dc31d8cfd0b2a 0x504100820b0bfa 0x19640568191020e) (w 0x217c05980ad86c6 0x23c424b87fb0156 0xe447640ab809e 0xe605588e50bea))) (q (q (w 0x22cc01c800712a9 0x16a01cc5f511da 0xdc235405b81fa 0x2ae02a807702ca) (w 0xf2c1d683571a1d 0xec2076c0cb0ba6 0x6e207fc1410232 0x239c06580ed0c1a)) (q (w 0x23bc475800d009e 0xe443c849705da 0x22ca065c5f511da 0x1f412f81e10246) (w 0x21e4475827b0f92 0x2cc065817b0072 0xb409881aa81db 0x34473829514da)))) (q (q (q (w 0x291c05980cb063e 0x23b417688ef01da 0xe443c84970bea 0x50438786cc801b) (w 0x265c16f82010c6e 0x217c32e8103036a 0x3b46878343001a 0x13c47887fb0166)) (q (w 0xbb437788ef10f2 0x17d401c849711da 0x5b430481ca801b 0xefc08c80ab0f92) (w 0x80411482370ada 0xaf41a083b30582 0x2ac0b540b3835e 0x1b2c128825702da))) (q (q (w 0x131405982ef0426 0x116417b84570682 0x13c47887fb035e 0xbb437788eb11de) (w 0x30c2fa849711da 0x34160803910f2 0x17d447688eb008a 0xe60d98048801b)) (q (w 0xafc04f812b0129 0x28f442d4045809a 0x674577404f90be 0x157427981890d86) (w 0x42c32d863b0c72 0x17740a3856c812b 0x1dc23540ab8c8e 0x8cc0f040b380aa))))) (q (q (q (q (w 0x162403c40c3845a 0x25946018a97034a 0x1bbc33e853906ea 0x254055810b0cca) (w 0x6d433286ef0056 0x13c45a82030216 0xb9a027c66509a6 0xcbc068832d0202)) (q (w 0x1e6161865b0216 0x25607e80e305e1 0xbc41fe80e90315 0x134a04ac65d012a) (w 0x80c027885900f2 0x113a027c6650dde 0xe3a03cc1670226 0x13e02788590a72))) (q (q (w 0x2352065c27d10e9 0x13c26940d1801a 0x1c42e404f8cca 0x28f445740ed90b6) (w 0x2314649887881fb 0x11aa027c04f01fa 0x3a407180f3014e 0x56438d811d05de)) (q (w 0x1f0c03e8bff020a 0x1aa433e82c3126a 0x22c432d88bb0406 0x5e2015c02b000e) (w 0x13d40a9854d064a 0x22bc444802b0bf2 0xae4598873009e 0xb0405e81150129)))) (q (q (q (w 0x13f42288090809f 0x1032048c153111a 0x14fc25c819b071a 0x160204acc930056) (w 0xac33280950972 0x1a40154095956a 0x10ca015c8af012a 0x4140a44069802a)) (q (w 0xac32d815b06d2 0x2565be88be8057 0x234444681450189 0x31633284d2814f) (w 0x151c457402b8056 0xae015896101c7 0x217a022c65d0089 0x12f401540e9947a))) (q (q (w 0x1c51e88d481e7 0x237409481608203 0x4a447d410591d6 0x4142d088e500ea) (w 0x40607981010b3e 0x404082c4cd0055 0x44e55a840c8203 0x4060798101003e)) (q (w 0x51c0ab82090369 0xc741c5825f03c2 0x48c041820302a6 0x87464741318056) (w 0x308c6c881530126 0x2334098885b052a 0x2314463888d1192 0x24604888748127))))))) (q (q (q (q (q (q (w 0x3cc43a80931185 0x72049c1050202 0x40604980f3000e 0x40d185a111b9) (w 0x122c1da84068263 0x4c42068503064a 0x4042cf8093035e 0x406080802901e6)) (q (w 0x8fc468840b09b5 0xe2c18683250676 0x1240d4825f025e 0x6bc160804f03c2) (w 0xac04187f30246 0x21d446281530126 0x54c08f404f8202 0x13e082804e8127))) (q (q (w 0x1b2c084825702dd 0x1b6433e878d0c06 0x13dc28e41018406 0x47e09681630f8e) (w 0xfc07980d101da 0x13c22f86a90b42 0x37c01288fa8263 0x48c041865b0202)) (q (w 0x63c07d414791ca 0x56c069811d0142 0x51c03a88d7081e 0x20c091813111ca) (w 0x2582050c04f0056 0x28605080fb8a8e 0x4c6472803f11a9 0x11ac20682b9031d)))) (q (q (q (w 0x20c02d81070202 0x117c09880a10cba 0xac09180f3009e 0x45407381b48143) (w 0x39e0ab818f03c2 0x782050c0fb0141 0x22040c1170102 0x782050c04f0142)) (q (w 0x21c44ee810902f6 0x1b640418c9f061a 0x80c42d80a70f1a 0x48c027845f118e) (w 0x28605088c50056 0x41c08080e708d5 0x48c101808300b6 0xac02780a10cba))) (q (q (w 0xae0278009020a 0x21ca027c5370035 0xe2050c0e91926 0xf6c0a0810b0302) (w 0x1964053c1190ac2 0xe2073c02b0142 0xec405a8afb00c6 0x50432c85610232)) (q (w 0xac05080e700c7 0x160205ac4b90143 0x28442c86651926 0x18c01540a1816a) (w 0x11fa050c0a1016a 0x1204510846b02ae 0x191c055801b0426 0x4e42b0812507aa))))) (q (q (q (q (w 0x28205ac5970266 0x28f406840e7897a 0x14c2073c0e701d3 0x1d7a06cc0d901c2) (w 0x61c0b7822709de 0x3ce0a081250106 0x14fc0798c930335 0xac05080e7096e)) (q (w 0x39c25b85810406 0x21aa050c6650142 0x309a073c0a116fa 0xac07383630282) (w 0x282073cab50142 0x1a242724095812a 0x12f40738295012a 0x18ec14e82ea812b))) (q (q (w 0x6442cd81c50ece 0x39e36c83630282 0x39c42e86a9023d 0x58420688d511ba) (w 0x254050802b0406 0x25439780d08143 0x2d204ac0fb0142 0x49432c8561190a)) (q (w 0x10bc66982bc8143 0xb042b685710086 0x2d62b08119035e 0x15840d782c114a9) (w 0x3ce151823e81cf 0x120426280a90425 0x81c50f801b0a6a 0x80c2b081af0156)))) (q (q (q (w 0x25408c82c30cb2 0x11aa00dc5f90056 0x612039c07300f6 0x222427b8c31087a) (w 0x46407340a98fc6 0x2aa073c4f50157 0x3ee04a802b0a06 0x58400e401b8036)) (q (w 0xac073801b012a 0x6e00d80d1012a 0x10c21783c70579 0x6bc160856d0ae2) (w 0x1ca021c5610232 0x178c04380c3040a 0xb042b68571085e 0x1ce0928561035e))) (q (q (w 0x6e04a80090035 0x1b5c16186ad00d1 0x2d2034c52d0cb2 0x25400d8069096e) (w 0x1c2034c2030056 0x4d40ea84330bb6 0x80c36b82c30d5a 0x151c04a802b0cb2)) (q (w 0x3ec206401b8036 0x22ba00dc0690036 0x234401582030142 0x6c46280910036) (w 0xac0a08d7c80d3 0x118428f854e80e3 0x54c0498d7f030a 0x2324038808790b6)))))) (q (q (q (q (q (w 0x1a446188cd111a 0x1a600d8875118a 0x119c0a88c19171d 0x265408b87c506d2) (w 0x231401586590db2 0x1c6034801b119a 0xd8c0a08c270159 0x34c03e811a8127)) (q (w 0x51428e80250f8a 0x1c446888cd118a 0x230a04ac01b00d2 0x24c42d8095019e) (w 0xac101807111a2 0x2564034801b118a 0xdec04840698036 0x6c03888d1118a))) (q (q (w 0x1cc0218874812b 0xac038809510ea 0x1aa00dc0690036 0x80c16186ad002a) (w 0x5600d80690056 0x5403480b50055 0xe0a00ac01b099a 0x12f4439401b897a)) (q (w 0xc5c33980ae8087 0x1be4226874080d3 0x6a035cc8104f2 0x2740eb801b8972) (w 0x1c600d8113002a 0x23ac2cf812909f1 0x23742a3800702c2 0x265a00dc01b00e2)))) (q (q (q (w 0xa8402c810b134a 0x1c425e885880e3 0x1c600d801504ee 0x2de463787630c65) (w 0x30c4054889b1afe 0x540e8801502a6 0x2402182c500e2 0x2402140718036)) (q (w 0x115425c80708087 0x6c04e801c80e3 0x1d92039c01500e2 0xedc28f80dd016e) (w 0x1d7401784150a96 0x26c24583b5081e 0xb042b083e910ce 0x167c2d284f511ee))) (q (q (w 0x1c0b0800111d6 0x1cc47f88dd0a8e 0x6e00a801b00e2 0x6c46687871189) (w 0x22ba017c31d002a 0x1e1a038c01b097a 0x17da039c37b08a2 0x1aaa04ac295011a)) (q (w 0x2344017887502b6 0x2332050c01b10b6 0x6c00a88c500e6 0x13f41b640738142) (w 0x169c3e28b3508ce 0x18dc00a88c5119a 0xdd432e81030362 0x211c4cf40ad8036))))) (q (q (q (q (w 0xa4c15380ad1a3e 0x1cc43a815b0362 0x19941ba81030142 0x6c42d80710406) (w 0x35cc009813680e7 0x18542e785e506d2 0x1f1459a84671882 0x5446288cd0b4e)) (q (w 0x10d2009c6d90036 0xee41988b5512f2 0x1b6423882f30bb6 0x13c05f40a18c8e) (w 0x11fc463404f82d2 0x13c078892f0b76 0x5ec323877b0142 0xda4457807f012a))) (q (q (w 0x21d436c801302c6 0x232410188d1005e 0x3d446685a7111a 0x230c00a8073052a) (w 0x1bc2009c0710036 0x1bc40ec402f82fe 0x17443388d6a809f 0x1044348802d01aa)) (q (w 0x13f401283190756 0x223446480130656 0xa5407a88c5119a 0x6c461801500e6) (w 0x21c190801380e2 0x2314461888d1192 0x1c4009800910ea 0x6c4ac801b119a)))) (q (q (q (w 0x5626688ae8027 0x6e691841f09b1 0xa92038c00910a9 0xa5413640738216) (w 0x21e25a801280ff 0x782050c3250161 0x1ee03d812302ae 0x21cc050c1530141)) (q (w 0x3ac23540ad9112 0x124401886f48163 0x5c07c80a30e26 0xc613c82951112) (w 0xb8a05ac1190ad9 0x80c0608213054e 0x21e427a8884816f 0x13d446340bf90ea))) (q (q (w 0x33fc0d040dd91f6 0x4342ca83d908d6 0x15840a0817507b6 0x84a073c1190cc6) (w 0x80c04f40eb8406 0x3c61018870813f 0x30207cc2030659 0x80c17d40c18406)) (q (w 0x116101804481f7 0x24a080c2030369 0x2ad446740938406 0xc742164105898e) (w 0xee25f803a8217 0x424575807b0911 0x158421880ef06be 0x1ee3308141024a)))))))) (q (q (q (q (q (q (w 0x173c2b0864d0169 0x3c41cf40b582f6 0x26540ad83690212 0x25c283410d8db2) (w 0x22f201dc03b122a 0x2c201dc03b020a 0x19cc5fe409781ca 0x6c24540b1931a)) (q (w 0x6e27a81f501c2 0x3961598749056d 0xec0e380011275 0x22fc55a893a820b) (w 0xb446214105820a 0x412089cd2f0bb2 0x21ca01dc03b09a2 0x352c5604027804e))) (q (q (w 0x36ca082c66f09fe 0x8641104017802e 0x17b429186b0822b 0x47e0d188fa8237) (w 0x21b202fc05f11a1 0x2382094c85d010e 0x21da098c919010e 0x23c209ac887010e)) (q (w 0x21aa09bc8d5010e 0x2e4666406180c2 0x17c46240b98636 0xd2c00b8a3880bf) (w 0x4e60b088ae802f 0x1bc46c41459162 0x22c404388c080df 0x51e00988d2810f)))) (q (q (q (w 0x21741a181411a35 0x235c444813f0486 0x15c41da848e8293 0x191c06f898102f6) (w 0x12d44628aab11de 0x197c2b080a710be 0x34409b88e50232 0x5ba053c03b12c2)) (q (w 0x3bc2298d8b0532 0x19840a0813d01fe 0x3be03185610232 0x5405384c30019) (w 0xec053800d0a8e 0x131c25a88b0801b 0x22240508060814f 0x3bc01d8577001a))) (q (q (w 0x29e26380a7092e 0x29c077c0cf117d 0xec0018577001a 0x3207fc03b010e) (w 0x3fc05385770216 0x12d447140a7898e 0xec0538135021a 0xc6405a855e81ff)) (q (w 0x15dc00684fd0656 0xec07f8131016b 0x1f408b81e081ff 0x3fc00188be80fb) (w 0x33c006410b8076 0x42c2bb80ff021b 0x18c42a40ff898e 0x125c05380ff110e))))) (q (q (q (q (w 0x18c0de885880c7 0x238a031c4c701fe 0x4a409a809301ce 0x29c01d80ff00c6) (w 0x5ec1a885f680c7 0xd64444807d088a 0x342908bd3052a 0x33c2f7407d8aee)) (q (w 0xec0018577001a 0x2d40cc886a8127 0x3400185210126 0x22c401d80630aee) (w 0x2172031c4c7096a 0x32f44394093837a 0xec0098183014f 0x39e0a48876816b))) (q (q (w 0x3400980b511c6 0x46401d80630aee 0x221a05ac063028a 0xa5400988d30036) (w 0x23c1f7401b8076 0x4fc43a88770136 0x2a74444801b0cde 0xec00981828037)) (q (w 0x7e407085e8811f 0x21dc4f6840f04f2 0x4fc08d8875017e 0x1a2400d808f0cde) (w 0xfca00dc53f1112 0x1400b825f048e 0x28c018817b00a6 0x11140ce88c30296)))) (q (q (q (w 0x5dc1a580b913b2 0x6c206806f003e 0x3405a8083024a 0xa5403180130aee) (w 0x12f407e40058076 0x15dc0068005002f 0xb6c469400580c6 0x6e031803b0026)) (q (w 0x1a2415785770219 0x514018c063052a 0x351c0d6405380c6 0x6c22f852100fa) (w 0x142bb800d024a 0xc4031840d00a6 0x5ec04081ac80fb 0x37c27b82b70a3a))) (q (q (w 0x34092845f052a 0x103402980050aee 0x18c03e88c30062 0x18c2bb800d002e) (w 0x2154391885a800b 0x148403180050332 0x312018c577001a 0x18c2bb800d0a7e)) (q (w 0x40c01c40538076 0x103201cc1410cc2 0x39c00d80630062 0x6c0318577081a) (w 0xc401c82728063 0x140298083024a 0x66442c403180c6 0x3400d8521000a)))))) (q (q (q (q (q (w 0x4c03d40398aee 0x1272029c03b00c6 0x27b4290840f1a66 0xe4029885b00f7) (w 0x140318577001a 0xc4049801b0062 0x340318017000a 0x130c06840058aee)) (q (w 0xec00180ee8037 0x29466e40318036 0xc7415a89dd005a 0xb601888d9052a) (w 0xc6c4ee82170e09 0xc443b8509005a 0xb40ad812c805b 0x6a016c4c70062))) (q (q (w 0xc45f8031815a 0x216201cc4c70076 0xf0c011402d805a 0x6c408084f30c52) (w 0x25c059846b0206 0x2304083805b06c6 0x8e2638039005a 0x131c01180870075)) (q (w 0xb606788588047 0xec00188bf0036 0x131c0184039898e 0x25c05d87c28063) (w 0x57c0ad816704de 0x117a029c5210206 0x131c029405b8192 0x8c01884c301a2)))) (q (q (q (w 0xec00185ef0072 0x342011c4c71162 0x8c0a2802d01c6 0xfc489402d8076) (w 0x8c01588d311fa 0x28da015c03b000a 0x35040fc848b01b2 0x1443088c701ba)) (q (w 0xe6344802b0046 0xe4067847b01d9 0xac011803b0a42 0xe426680d08073) (w 0x1684089402d805a 0x18402f8521119a 0xac016811f02c2 0xb601180050076))) (q (q (w 0x32a01cc07b118d 0x14e290803b08f6 0x14c18f80af0121 0xb2401180050072) (w 0x14e015866f005a 0x14c06885470029 0x11a00ac0230076 0xc740ef854f1aa2)) (q (w 0x3245eb815316f6 0xac01688890a42 0x7c0378005023e 0xec0118015081a) (w 0x8c00a8138808f 0x103402382ed099a 0x56011803b002a 0x8c00280390019))))) (q (q (q (w 0x16015802d0592 0xec016852100b5 0x1600a80050056 0xec002801901a1) (w 0x1451e88c2800b 0x16002895f0046 0x12d407e400d897a 0x12006c005001a)) (q (w 0x82002c00d00da 0x5a006c00504c2 0x5624b895f096a 0x2fdc68080c701c9) (w 0x1bc44480f50a42 0x18b414a803b002a 0xc0eb4017800a 0x6601d80150bde))) (q (q (w 0x13a010c015095d 0x27e42eb82410422 0x31c381817d0f36 0x25406a80db089a) (w 0x222454f84fd0632 0xa5401080f500fe 0x315c0174023800a 0x67c04681d908ce)) (q (w 0xa5407a82650492 0x35a015c03b000a 0xac016c8890656 0x22da011c0210046) (w 0x5400d8023098e 0xdc47d0032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,139102516093015),(2,434216),(3,66527433515093),(4,1581108),(5,2040039),(6,571992890830921775),(8,16711123029),(9,17114497145),(10,1761333),(11,4686031494408172920885),(12,14295203893),(13,117110203023413),(14,14362001460),(15,1139528367697559616),(16,14294892597),(18,68725986730004),(19,16711745600),(20,1035933475532513344),(22,4612194978517433622574),(24,117662039933053),(25,544992185599828009),(26,954846144130785364),(27,134151425646644),(29,983093),(30,262472608211071987804788867116),(31,544997684231725141),(32,16712015912),(33,14428930100),(34,1148524020132905000),(36,1044926384022028328),(38,103366374359080),(40,32040297778966558713430092),(42,9195020328),(43,104465886683271),(44,100609676443681),(46,4575283467173465800748),(47,116556554829908),(50,1745016),(51,9187334333252005560372),(52,563003285439995957),(53,2535563671553217339956758638018564),(56,100059853537332),(57,1108003718585311284),(58,1139537163924963430),(59,9195003944),(60,968374534258720808),(63,562980193548214313),(65,13490004008),(66,572010484829167648),(67,109959619485782),(68,1207024624592855044),(69,1108003718115483700),(76,508963389318750249),(78,544997683157966889),(79,106115557081140),(80,68725986836545),(83,60453375102481641866190903),(84,279806488991789450800054853664),(85,1040382097162141736),(88,20771337609744868921526411570994069548),(91,1107986125325435030),(94,100615246479400),(96,12819292332),(97,1067480666646577192),(101,7896161332229927927872),(102,20771337627074517686963335886377615368),(104,15034138720),(116,123159664304181),(117,12483674284),(118,7896161326732369788982),(120,139101174472878),(121,1098981675722113076),(123,2576175538829649071197918239146049),(124,139100905914420),(125,12819341489),(130,1416267480067650669642932407658787813928058924),(132,106114751782952),(138,508967238012215341),(145,15638011944),(147,103363018915880),(149,100617059360808),(151,96218475716648),(153,127005338427432),(161,876630),(162,117661972889724),(163,116556689252436),(170,68725986828350),(176,8322211925),(179,100616522227752),(181,1044931881714614312),(182,792724804889280552),(184,1035923583015108649),(185,1044959371517657128),(187,1144053407936053374),(190,2150098843603716459575852614696964),(198,824256050333138984),(201,74960411403087976164425768),(202,11611185204),(211,41875671909497801828624671033093308457),(212,70126183859667699789512744),(215,11073388584),(221,66527433588823),(239,572010484829118496),(240,1044931881580167208),(241,35737148137504),(260,954863736451006548),(262,1121499673590276148),(273,100615448461398),(279,138551351550127),(301,12282011700),(316,50583239565331),(325,1098976176620339252),(336,12282388532),(337,12550823988),(341,1098981675118002228),(348,81922005672021),(352,2007092),(354,15034146912),(355,9371900821291441750069),(367,104465886920854),(371,1098981675453677620),(372,70126220757660545743331415),(376,9076897063189559279668),(378,1153058409375260724),(386,1843320),(392,1135037411715752108),(396,68726725287989),(400,17114259508),(401,1153060604707446836),(404,1098976177224319028),(407,1107986125392363572),(412,563012082338471996),(413,124807187562548),(435,1139516820879081524),(438,42374213577169033840686215347518963760),(464,9371513496330056687701),(496,69826370871355),(500,15503646772),(507,1135012664918409236),(511,15053020595190753755202),(518,138552828133500),(520,508960090381541455),(528,571992889958408224),(541,139096342003799),(546,70126220505421030774784055),(550,68725651234869),(565,9798992004),(566,963839045975851093),(589,118210453495860),(622,7084351447509968093238),(629,68725986951233),(636,917568),(654,62128917282833),(675,123703179010133),(704,9150598488138068787264),(735,1139537157682937943),(742,4685981958111276572727),(759,16913178748),(764,2064508),(768,17047396478),(790,571987392802971689),(843,16711024736),(902,3350797),(912,3350811),(919,68725986992181),(941,4685981960860659482665),(964,55313042229327946379411543),(1092,67),(1103,1116993323036344440),(1180,2039892),(1196,1843284),(1197,786516),(1198,4464621033075656753200),(1199,786518),(1200,1843286),(1203,140200014921878),(1204,12885590080),(1247,69825498669118),(1256,68727664812085),(1259,69827377725500),(1272,68723839205408),(1312,508942496047636512),(1317,30240126844950),(1318,563017031214440493),(1353,38387232159450402621153321),(1354,572010485164728352),(1361,69827377766453),(1392,69827377872990),(1400,563012080190726176),(1404,10000244821),(1444,106115154362518),(1447,109959283810345),(1461,4686036006804967399511),(1485,16912310332),(1515,69825297129531),(1589,563003285842878496),(1630,4686035998007800373303),(1642,1139538264241610925),(1696,68725986992148),(1701,2576128491667288936085707345477676),(1719,68725987065921),(1748,382836208453361669),(1754,105007723020320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5dc00b801511b9 0x3440768013081a 0x8e01d80150036 0x12c06682b11a81) (w 0x9e40be806b1496 0x1a46d4862d13ae 0x236446188e309ea 0x8c03f80131112)) (q (w 0x5400d80ed01a2 0xb1a015c03b000a 0x344011802b000e 0xec00a801b0026) (w 0x1c466402392c2 0x8e01d801b0046 0x5400d80e91185 0x234c55180168057))) (q (q (w 0x14068802b013a 0x5400d80ed0026 0x258400bc0230076 0x22bc26680168057) (w 0x6c011802b013a 0x230a00bc03b000a 0x5407480150042 0x2842f7401b92c2)) (q (w 0xec00d80031112 0x4ea011c4f90043 0x1c342a281210112 0xd8c1b680510e42) (w 0x99404c83ff0cba 0x180433686190ce2 0x147406d80d50ba2 0x25a45cd8411089a)))) (q (q (q (w 0xc6455189d1005a 0x6419584fd004a 0x5c44480210046 0x3440018005000e) (w 0x130c01d801b002a 0x77c01e854c8033 0xc740a9800d03c6 0x14845eb88c91112)) (q (w 0x234c002801501a2 0x6c00380190026 0x64466400d8076 0x8601d801b000e) (w 0x14fc01d81bb0035 0x33541cd400d801a 0x40c0ad8361016e 0x16ac17481bf01e2))) (q (q (w 0x1e2403a85610cc2 0x17c29080cb0042 0x5c006801311a6 0x6c003801911a2) (w 0x512006c0150076 0x3600680150032 0x6c0038013058d 0x256c006803b0032)) (q (w 0x3601d801b000e 0xec00684c7169d 0x10ec00d4017800a 0x1034002800d0b4e) (w 0x6601d8015002e 0xec00b8013058e 0x233200cc0190e5e 0x64068801b0a8e))))) (q (q (q (q (w 0x5c002800d0b4e 0x72002c0150076 0x1425a85f90006 0x1400e400380ca) (w 0x5619d856c801b 0xc25a80090061 0x3ec02b4003800a 0x5e0b3816b0092)) (q (w 0xa841ba806712cd 0x1dc0d44019800a 0x3cc075401b88d6 0x124191812f01f2) (w 0x76002805503c2 0x49c024813301f1 0x74235801b00ee 0x2a200ec005006e))) (q (q (w 0xd2c4df88bb02a6 0xc457814310b2 0x3425e88bd010e 0x3400280428043) (w 0x2444140218042 0x962908d6e8047 0xd2c54984450b7d 0x7409188ae8057)) (q (w 0xc160840d02c2 0x9400281af092e 0xfc05588fc803b 0x7446989130742) (w 0x7600280030026 0x16fc01585ab0289 0x103421d85cd0b4e 0x148424b8003197a)))) (q (q (q (w 0x216c04e8866804b 0x234c04e89128057 0x1bb400e802b004a 0x4c1bd80210a7e) (w 0x1184058401d8006 0x5542758af10692 0x30c00a402582a6 0x6bc0f082c10452)) (q (w 0x31ac0124015800a 0x243c0a983250672 0x233c481886902c2 0x844448003003a) (w 0x15b400a8310803b 0x15840d7808302e6 0x29c4408029013a 0x32c44381610b3e))) (q (q (w 0xb040048875003e 0x140018013092e 0x1400e80710042 0x76002801d0046) (w 0x72010c0031199 0x72011c8bb09a2 0x7400880259272 0xa8c15c828a8023)) (q (w 0x54024824b01d6 0xdc00d805503c2 0x1040d7800b0582 0x27c2005c005003a) (w 0x8c008800b04ee 0x9a005c153004a 0x2e00e800b09a2 0xb02008c0050555)))))) (q (q (q (q (q (w 0x141504015800a 0x7600281948037 0xbc2011c00505cd 0x141064025800a) (w 0xa6002809e804f 0xc82015c00505e9 0x14194402d800a 0xc600280f8805f)) (q (w 0xcba01cc00506cd 0x1412d403b800a 0x10e00283e8807b 0x6ba023c0050935) (w 0x140044049800a 0x12e00280588013 0xda027c0050115 0x140224037800a))) (q (q (w 0x136002804c808b 0x1e2028c0050179 0x140394053800a 0x16600582c4800b) (w 0x16e24b800b12bd 0x2e02c800b01a1 0x166001800910e9 0x2c4ac85470019)) (q (w 0x132c467405b80b6 0xc1202fc003115e 0x1602005c00b00b6 0x51c467405b8012) (w 0x18e26780d080c3 0x1a342e88d4b15c1 0xf401b846a80cb 0xde0058049002a)))) (q (q (q (w 0xda029c00b00a6 0x1c2cf8017802e 0x34005804d0092 0x5e0208016800f) (w 0x840298007121e 0x106005804d0092 0x82402a818d02d9 0x124001803d006e)) (q (w 0x134018800b0256 0x2a5403040678016 0x13f449c88c51186 0x2c029804b118a) (w 0x1a6001806711a2 0x233c03085a101ed 0x14c461888d1192 0x23440058043118e))) (q (q (w 0x19e001804100ce 0x1a4033866500bd 0x17c029800680bf 0x64c07d816c800f) (w 0xf401b805502ce 0x1c005804d0092 0x1340248016800f 0x7a003c00b000e)) (q (w 0x12400580030072 0x2d2200fc053000e 0x424095816d006a 0x12400188750052) (w 0x1c0058051009a 0x238c23689d68053 0x23b45b58916806b 0x35044724037807e))))) (q (q (q (q (w 0x220a01ac035006e 0x2c0018013008a 0x10c01a4013800e 0x144069804d061a) (w 0x7c20680410016 0x4c014800300a6 0x14c003800300b6 0x2c024804d002e)) (q (w 0x8c00e80b6800f 0xf4111804f0062 0x2c3318497002a 0x1d6c08a805c8027) (w 0x290421083e112ba 0x2c2d182770096 0x36d200bc5e7000e 0x198c0258005064a))) (q (q (w 0x4e00985f8800b 0x1600980050015 0x10c47e8033122d 0xc03080070016) (w 0x7e002800c8027 0x15c16f822f02e1 0x44017811d0182 0x151c44f815d15f2)) (q (w 0x6c00a808501a2 0x12c1bd80070086 0xf40008161000a 0xb400940118016) (w 0x2c01080110027 0x21434b4011803e 0x8400580110096 0x69c0134029803e)))) (q (q (q (w 0x641ba800f004f 0x8400080291226 0x6c00f80110cae 0xdec003800b0086) (w 0x168c07b8016801f 0x233c0308007001e 0xc464888d118e 0x4600f800b0086)) (q (w 0xd1c526810500c9 0x179c3378389069a 0x22940b082770096 0x4404e88f91206) (w 0x3c0058043003e 0x2c00f8013000e 0x18a008c939001f 0x440078085000a))) (q (q (w 0x16005804b003e 0x3c268802d1181 0x9a002c0050016 0x3e00c8375021e) (w 0x32a008c00500b1 0x2443d88830b4a 0x2c0218003092e 0xfda009c005000e)) (q (w 0x7406980230062 0x44401d80b7004a 0x4c0068663008e 0x1400580150022) (w 0x1443b84bf001b 0x1bac2d9802a8023 0x4006800b10e6 0xc00288750022))))))) (q (q (w 0x132c43940138d52 0x4e002800d0026 0x4c443800f09b9 0xc43a80110002) (w 0x1c021801b0592 0x2c0068657000a 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h41 h44 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2852⟩,⟨⟨Z186,(R Z4075 u120 120),Z186,Z186⟩,Z1213,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4155 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u85 Z1484 85),(R u14 Z2347 14),Z3326⟩,⟨Z900,Z1614,(R (R Z2615 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4022 u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u37 Z1912 37),(R u121 Z2930 121)⟩,⟨⟨(R u79 Z346 79),(R Z4095 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3207⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1514 14),Z2388,Z3449⟩,⟨Z943,Z1656,Z2652,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u121 Z2973 121)⟩,⟨⟨(R u1 Z420 1),(R Z4113 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1337 u92 92),(R u108 Z2260 108),Z3246⟩,⟨(R u79 Z771 79),(R Z1551 u78 78),Z2437,Z3521⟩,⟨Z981,(R u114 Z1757 114),(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2019,(R u121 Z3040 121)⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R Z1389 u92 92),(R u101 Z2304 101),Z3302⟩,⟨(R u79 Z813 79),(R u79 Z1585 79),(R u121 (R u114 Z2516 114) 121),Z3635⟩,⟨Z1022,Z1814,Z2799,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4010 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),(R u101 Z1894 101),Z2862⟩,⟨⟨(R Z270 u5 5),(R Z4079 u36 36),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1220,Z2135,Z3158⟩,⟨⟨(R u76 Z547 76),Z4159,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1493 85),Z2367,Z3359⟩,⟨Z921,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨(R Z375 u136 136),Z4100,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1277 121),(R u108 Z2203 108),Z3211⟩,⟨(R u14 Z672 14),Z1518,(R Z2406 u15 15),Z3491⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),(R u114 Z2675 114),Z3865⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,(R u108 (R u76 Z2265 76) 108),Z3258⟩,⟨(R u79 Z775 79),Z1558,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨Z985,Z1782,(R u101 (R u85 Z2742 85) 101),Z3909⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,Z1191,(R Z2033 u36 36),(R u108 Z3095 108)⟩,⟨⟨(R u76 Z499 76),Z4136,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1393,Z2330,(R Z3311 u120 120)⟩,⟨Z830,(R u79 Z1589 79),(R u114 Z2586 114),Z3644⟩,⟨(R Z1037 u92 92),(R u108 Z1855 108),Z2812,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4083,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1231 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z557 79),(R Z4163 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u14 Z1503 14),(R Z2378 u78 78),Z3385⟩,⟨(R u114 Z925 114),Z1641,Z2640,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z400,(R Z4104 u36 36),Z400,Z400⟩,Z1305,Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z684 14),Z1530,(R u79 Z2417 79),Z3498⟩,⟨Z962,(R u101 (R u65 Z1703 65) 101),Z2683,Z3871⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2982 121)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1358,(R u108 (R u76 Z2269 76) 108),Z3262⟩,⟨(R u14 Z792 14),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩,⟨Z992,(R Z1788 u36 36),Z2767,Z3915⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4066,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1196,Z2050,(R u57 Z3111 57)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u21 Z1456 21),(R u14 Z2336 14),Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1596 79),(R u114 Z2591 114),Z3651⟩,⟨(R Z1041 u92 92),(R u108 Z1864 108),Z2823,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z335 79),Z4090,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1245 57),Z2188,Z3199⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4167,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u14 Z1510 14),Z2382,Z3428⟩,⟨(R u114 Z929 114),Z1652,Z2644,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z1957,(R u121 Z2942 121)⟩,⟨⟨Z404,(R Z4109 u36 36),Z404,Z404⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u76 Z2256 76) 108),Z3239⟩,⟨(R (R u14 Z692 14) u142 142),Z1541,(R u79 Z2427 79),Z3505⟩,⟨Z970,(R u114 Z1750 114),Z2693,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4053 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u121 Z3036 121)⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3294⟩,⟨(R u79 (R u76 Z808 76) 79),Z1580,(R u108 Z2478 108),Z3610⟩,⟨(R (R Z1014 u28 28) u148 148),Z1808,(R Z2778 u50 50),Z3982⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4070,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1201,(R Z2062 u120 120),(R u57 Z3124 57)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4151,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u21 Z1467 21),Z2343,Z3321⟩,⟨(R u85 (R u65 Z875 65) 85),Z1601,Z2600,Z3666⟩,⟨(R u21 Z1050 21),(R u37 Z1879 37),Z2832,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u101 Z1890 101),(R Z2855 u120 120)⟩,⟨⟨(R u76 Z187 76),Z4076,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1214,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4156,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u85 Z1487 85),(R u14 Z2348 14),Z3327⟩,⟨(R Z906 u50 50),(R (R Z1627 u28 28) u160 160),(R (R Z2616 u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨Z35,Z4023,Z35,Z35⟩,(R u21 Z1086 21),(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨⟨(R Z349 u69 69),(R Z4096 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1268 121),(R u108 Z2197 108),Z3208⟩,⟨(R u79 Z656 79),Z1515,Z2390,Z3470⟩,⟨Z944,(R Z1657 u92 92),Z2654,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4114,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R Z1338 u92 92),(R u108 (R u76 Z2262 76) 108),Z3247⟩,⟨(R u79 Z772 79),Z1553,Z2439,Z3522⟩,⟨Z982,(R u114 Z1758 114),(R u37 (R u21 Z2719 21) 37),(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2025,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z488 76),Z4132,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3303⟩,⟨(R u76 Z820 76),Z1586,(R u114 Z2574 114),Z3639⟩,⟨Z1027,(R u108 Z1846 108),(R Z2803 u120 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4011,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2863⟩,⟨⟨Z285,(R Z4080 u36 36),Z285,Z285⟩,Z1222,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3178⟩,⟨⟨(R u76 Z548 76),Z4160,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1496,Z2369,Z3372⟩,⟨(R u114 Z922 114),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1105 85),(R u101 Z1935 101),(R u121 Z2935 121)⟩,⟨⟨(R Z376 u136 136),Z4101,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u121 Z1280 121),(R u108 Z2204 108),Z3225⟩,⟨(R u14 Z674 14),(R u14 Z1519 14),Z2411,Z3493⟩,⟨Z956,(R u37 (R u1 Z1678 1) 37),(R u114 Z2676 114),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R Z1983 u167 167),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1352,(R u108 Z2266 108),Z3259⟩,⟨(R u79 Z776 79),Z1560,(R (R Z2457 u44 44) u176 176),Z3546⟩,⟨Z988,Z1784,(R u101 (R u85 Z2745 85) 101),Z3912⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4063,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1193,(R Z2034 u36 36),(R Z3100 u92 92)⟩,⟨⟨(R u76 Z500 76),(R Z4137 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1447,Z2332,(R Z3314 u120 120)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1591 79),(R u114 Z2588 114),Z3645⟩,⟨Z1038,(R u108 Z1858 108),Z2813,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R Z2882 u184 184)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4084,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1235,(R u108 Z2154 108),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z558,(R Z4164 u120 120),Z558,Z558⟩,Z1504,(R Z2379 u78 78),Z3424⟩,⟨Z926,Z1646,Z2641,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z401,(R Z4105 u36 36),Z401,Z401⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2252 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z687 14),Z1533,(R u79 Z2418 79),Z3500⟩,⟨Z967,(R u101 (R u65 Z1704 65) 101),(R u114 Z2687 114),Z3872⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u121 Z3026 121)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2270 108),Z3263⟩,⟨(R u14 Z793 14),(R Z1574 u15 15),(R u108 Z2462 108),Z3559⟩,⟨Z995,Z1797,Z2768,Z3916⟩⟩,⟨⟨⟨Z177,(R Z4067 u36 36),Z177,Z177⟩,Z1197,Z2052,(R u57 Z3112 57)⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,(R u21 Z1458 21),Z2340,Z3318⟩,⟨(R u85 (R u65 Z862 65) 85),Z1597,(R u114 Z2592 114),Z3661⟩,⟨(R u21 Z1044 21),(R u37 Z1873 37),Z2824,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,(R u57 Z1248 57),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3204⟩,⟨(R u108 (R u76 Z606 76) 108),Z1511,Z2383,Z3430⟩,⟨Z930,(R Z1653 u92 92),Z2645,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,Z1958,(R u121 Z2943 121)⟩,⟨⟨Z405,(R (R Z4110 u36 36) u120 120),Z405,Z405⟩,Z1331,(R u108 Z2257 108),Z3241⟩,⟨(R (R u14 Z695 14) u142 142),Z1544,(R u79 Z2428 79),Z3506⟩,⟨Z971,(R u114 Z1752 114),(R Z2698 u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z3037 121)⟩,⟨⟨(R u14 Z476 14),Z4128,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1378,(R u37 Z2290 37),Z3296⟩,⟨(R u79 (R u76 Z809 76) 79),(R u79 Z1582 79),Z2485,Z3612⟩,⟨(R (R Z1015 u28 28) u148 148),Z1811,(R u114 Z2796 114),Z3983⟩⟩,⟨⟨⟨Z183,Z4072,Z183,Z183⟩,Z1202,(R Z2063 u120 120),Z3129⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4152,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u85 Z1475 85),(R u14 Z2344 14),Z3322⟩,⟨Z883,Z1606,Z2606,Z3668⟩,⟨(R u21 Z1052 21),(R u37 Z1880 37),Z2849,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R Z2856 u120 120)⟩,⟨⟨Z190,Z4077,Z190,Z190⟩,Z1216,Z2112,(R u121 Z3150 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4157,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u85 Z1488 85),Z2358,Z3328⟩,⟨(R Z908 u50 50),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1102 u150 150),(R u37 Z1915 37),(R u121 Z2932 121)⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,(R u121 Z1271 121),(R u108 Z2201 108),Z3209⟩,⟨(R u79 Z660 79),(R u14 Z1516 14),Z2394,Z3488⟩,⟨Z945,(R Z1658 u92 92),Z2656,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1339,(R u108 Z2263 108),Z3251⟩,⟨(R u79 Z773 79),Z1554,Z2444,Z3524⟩,⟨Z983,Z1760,(R u37 (R u21 Z2720 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2026,Z3052⟩,⟨⟨(R u76 Z489 76),Z4134,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3306⟩,⟨(R u76 Z822 76),(R u79 Z1587 79),(R u114 Z2580 114),Z3641⟩,⟨Z1031,(R u108 Z1852 108),Z2806,Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z2872⟩,⟨⟨Z289,Z4081,Z289,Z289⟩,Z1225,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1500,Z2372,Z3380⟩,⟨Z923,Z1634,Z2636,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨(R Z377 u136 136),Z4102,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1282,(R u108 Z2205 108),Z3227⟩,⟨(R u14 Z681 14),(R u14 Z1520 14),Z2414,Z3495⟩,⟨Z957,(R u101 (R u65 Z1692 65) 101),(R u114 Z2677 114),Z3867⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4046 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u65 Z449 65),(R Z4120 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,(R u108 (R u76 Z2267 76) 108),Z3260⟩,⟨Z777,Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩,⟨Z989,Z1785,(R u101 (R u85 Z2746 85) 101),Z3913⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4064,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1194,Z2044,Z3105⟩,⟨⟨(R u76 Z501 76),Z4138,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1449 21),(R u14 Z2333 14),(R Z3315 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1592,(R u114 Z2589 114),Z3647⟩,⟨(R Z1039 u92 92),(R u108 Z1859 108),Z2814,(R Z3993 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,Z1905,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1239 57),Z2168,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4165,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u14 Z1506 14),(R Z2380 u78 78),Z3425⟩,⟨(R u114 Z927 114),Z1647,Z2642,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z402,(R Z4107 u36 36),Z402,Z402⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R u76 Z2253 76) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z689 14),Z1537,Z2420,Z3501⟩,⟨Z968,Z1712,(R u114 Z2688 114),Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u121 Z3027 121)⟩,⟨⟨(R u14 Z465 14),Z4124,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3291⟩,⟨Z797,(R Z1577 u15 15),(R u108 Z2466 108),Z3560⟩,⟨(R (R Z1011 u28 28) u148 148),Z1799,Z2769,Z3917⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4068,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1199,(R Z2058 u120 120),(R u57 Z3117 57)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,(R u21 Z1461 21),Z2341,Z3319⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1598 79),(R u114 Z2593 114),Z3663⟩,⟨(R u21 Z1046 21),(R u37 Z1875 37),Z2829,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z343 79),Z4092,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3205⟩,⟨(R (R u76 Z612 76) u92 92),(R u14 Z1512 14),Z2385,Z3445⟩,⟨Z936,(R Z1654 u92 92),Z2646,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z408 1),(R Z4111 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1335 u92 92),(R u108 (R u76 Z2258 76) 108),Z3242⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1547 u78 78),Z2429,Z3517⟩,⟨Z972,(R u114 Z1754 114),Z2700,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2009,(R u121 Z3038 121)⟩,⟨⟨(R u14 Z477 14),(R Z4129 u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1381,(R u37 Z2296 37),Z3297⟩,⟨(R u79 (R u76 Z810 76) 79),Z1583,Z2488,Z3613⟩,⟨Z1016,Z1812,(R u114 Z2797 114),Z3984⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4073,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1203,(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z541 76),Z4153,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1481 85),(R u14 Z2345 14),Z3323⟩,⟨Z894,Z1608,Z2610,Z3670⟩,⟨(R u21 Z1057 21),(R u37 Z1885 37),Z2850,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4009 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u101 Z1892 101),Z2860⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,Z1219,Z2117,Z3155⟩,⟨⟨(R u76 Z546 76),Z4158,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1490 85),Z2361,Z3351⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨Z370,Z4098,Z370,Z370⟩,(R u121 Z1274 121),(R u108 Z2202 108),Z3210⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1517 14),Z2399,Z3489⟩,⟨Z946,(R u37 (R u1 Z1666 1) 37),Z2665,Z3854⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1340 u92 92),(R u108 (R u76 Z2264 76) 108),Z3252⟩,⟨(R u79 Z774 79),Z1557,Z2450,Z3525⟩,⟨Z984,Z1765,(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨Z139,(R Z4061 u120 120),Z139,Z139⟩,Z1190,Z2031,(R u108 Z3090 108)⟩,⟨⟨Z495,Z4135,Z495,Z495⟩,(R Z1392 u92 92),Z2329,Z3309⟩,⟨Z823,Z1588,(R u114 Z2583 114),Z3642⟩,⟨(R Z1036 u92 92),(R u108 Z1853 108),Z2811,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4082,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1230 u120 120),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z555 79),(R Z4162 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1501,(R Z2377 u78 78),Z3384⟩,⟨(R u114 Z924 114),Z1636,Z2639,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z385,(R Z4103 u36 36),Z385,Z385⟩,Z1288,Z2214,Z3231⟩,⟨(R u14 Z683 14),Z1527,Z2416,Z3496⟩,⟨Z959,(R u101 (R u65 Z1698 65) 101),Z2682,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,(R u108 (R u76 Z2268 76) 108),Z3261⟩,⟨(R u14 Z791 14),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨Z990,(R Z1787 u36 36),Z2753,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4065,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1195,Z2046,(R u57 Z3106 57)⟩,⟨⟨(R Z510 u78 78),Z4139,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u21 Z1452 21),Z2335,(R Z3316 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1595 79),(R u114 Z2590 114),Z3649⟩,⟨(R Z1040 u92 92),(R u108 Z1861 108),Z2815,(R Z3994 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1242 57),Z2170,Z3186⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4166,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1507,(R Z2381 u78 78),Z3427⟩,⟨(R u114 Z928 114),Z1648,Z2643,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z403,(R Z4108 u36 36),Z403,Z403⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2254 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z690 14),Z1539,(R u79 Z2424 79),Z3503⟩,⟨Z969,(R (R Z1735 u36 36) u50 50),(R u114 Z2689 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4052,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u121 Z3029 121)⟩,⟨⟨(R u14 Z466 14),Z4126,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3293⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1579 u15 15),(R u108 Z2467 108),Z3608⟩,⟨(R (R Z1013 u28 28) u148 148),Z1801,(R Z2776 u50 50),Z3981⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4069,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1200,(R Z2060 u120 120),(R u57 Z3118 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4150 u120 120),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u21 Z1462 21),(R u14 Z2342 14),Z3320⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1599 79),Z2594,Z3665⟩,⟨(R u21 Z1049 21),(R u37 Z1876 37),Z2830,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1256,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3206⟩,⟨Z618,Z1513,Z2387,Z3446⟩,⟨Z941,(R Z1655 u92 92),Z2647,Z3822⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R u121 Z2945 121)⟩,⟨⟨(R u1 Z414 1),(R Z4112 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1336 u92 92),(R u108 (R u76 Z2259 76) 108),Z3245⟩,⟨(R u79 Z767 79),(R Z1550 u78 78),Z2435,Z3519⟩,⟨Z980,(R u114 Z1755 114),(R u37 (R u21 Z2710 21) 37),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2011,(R u121 Z3039 121)⟩,⟨⟨(R u14 Z478 14),Z4130,(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1388 u92 92),(R (R Z2299 u41 41) u173 173),Z3300⟩,⟨(R u79 Z811 79),Z1584,(R Z2511 u50 50),Z3632⟩,⟨Z1019,Z1813,(R u114 Z2798 114),Z3985⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4074,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1206,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z542 76),(R Z4154 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1482 85),Z2346,Z3325⟩,⟨Z897,Z1609,Z2613,Z3689⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2851,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
