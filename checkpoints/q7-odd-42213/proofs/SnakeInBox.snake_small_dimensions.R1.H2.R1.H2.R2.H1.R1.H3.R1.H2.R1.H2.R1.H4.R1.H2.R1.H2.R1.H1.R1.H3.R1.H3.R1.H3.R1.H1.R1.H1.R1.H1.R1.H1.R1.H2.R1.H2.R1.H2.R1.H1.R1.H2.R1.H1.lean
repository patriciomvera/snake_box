import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 3959857203) (lf 14698586323) (lf 13577312605488510992432)) (node (node (lf 112710479126669) (lf 2031779) (lf 112710479126669) (lf 112710479126669)) (lf 4228341791) (lf 14967087323) (lf 1153060609606910172)) (node (node (lf 119857237680274) (lf 138551887888456) (lf 119857237680274) (lf 119857237680274)) (lf 98531217821735768159698950) (lf 69825364353055) (lf 3457327)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 1108016365720617126) (lf 3539287))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 12148170917) (lf 117112149942421) (lf 1007667)) (node (node (lf 1812111379) (lf 16107503728) (lf 1812111379) (lf 1812111379)) (lf 175926021685296) (lf 68725718605853) (lf 141304157569248)) (node (node (lf 8117414157133615939724) (lf 15772336214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 44535120453641) (lf 141302345490653) (lf 3359035)) (node (lf 4094042157) (lf 16040714439) (lf 62129722662989) (lf 3391845))) (node (node (node (lf 1006706695) (lf 548894) (lf 1006706695) (lf 1006706695)) (lf 4094124059) (lf 1540282755446358086) (lf 16712130791)) (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 55530505183301) (lf 123709890978005) (lf 3514795)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 1859683) (lf 3227975)) (node (lf 3288719399) (lf 53331750363153) (lf 139104127590573) (lf 3342703))) (node (node (node (lf 4899020807) (lf 548899) (lf 4899020807) (lf 4899020807)) (lf 4094009373) (lf 123709622509769) (lf 1135045110511911098)) (node (node (lf 810733704834072708) (lf 1597547) (lf 810733704834072708) (lf 810733704834072708)) (lf 125907840311429) (lf 9298167940976811278492) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 1032299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241787981) (lf 129757741613220) (lf 3359055)) (node (lf 1450033) (lf 123709085556881) (lf 110621361574202983892762670) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550840499) (lf 14698569875) (lf 141303419363565)) (node (node (lf 96216999387271) (lf 1335422) (lf 96216999387271) (lf 96216999387271)) (lf 1040447) (lf 14967070931) (lf 1153060608667254972)) (node (node (lf 51129237069845) (lf 125358553464916) (lf 51129237069845) (lf 51129237069845)) (lf 127008023060679) (lf 123710025195735) (lf 3375413)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 62129454243913) (lf 3293533))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 12148056213) (lf 121510330671253) (lf 1666398938913718322)) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (lf 21475328048) (lf 68725987057741) (lf 3195139)) (node (node (lf 1288081174635470874) (lf 14362329174) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 12101424440460528091144) (lf 141302345490593) (lf 3350935)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 68726792429645) (lf 3539301))) (node (node (node (lf 9597689991) (lf 14362001438) (lf 9597689991) (lf 9597689991)) (lf 16845873339) (lf 118211661586583) (lf 16712130777)) (node (node (lf 3556941829) (lf 14227767363) (lf 3556941829) (lf 3556941829)) (lf 55530236715013) (lf 121510733455517) (lf 3211529)) (node (node (lf 10773348927599370608674) (lf 15435915366) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 647245) (lf 1876069) (lf 3408201)) (node (lf 4228243495) (lf 101553901283135817486237712) (lf 9298226494919463764140) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 14227767331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723570810909) (lf 136904298930389) (lf 1711436586065690684)) (node (node (lf 18790645768) (lf 2031811) (lf 18790645768) (lf 18790645768)) (lf 8412670170696942895236) (lf 53332690034719) (lf 3178789)) (node (node (lf 10847144907794593103878) (lf 16107159664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7315628109) (lf 56631493189671) (lf 3277139)) (node (lf 7583703085) (lf 132505178546321) (lf 131407143362735) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 1531274456545771588) (lf 141303419117745)) (node (node (lf 1187857) (lf 13423149128) (lf 1187857) (lf 1187857)) (lf 8523341883) (lf 16846119067) (lf 1720444884831944766)) (node (node (lf 88521223397525) (lf 131955623329876) (lf 88521223397525) (lf 88521223397525)) (lf 127007486173319) (lf 53332690051153) (lf 3506485)) (node (lf 1925293) (lf 5302181903) (lf 876643) (lf 3375457))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 20804157478) (lf 990909030104334484) (lf 2023603)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (lf 680003) (lf 51132995575837) (lf 3293443)) (node (node (lf 15033704604) (lf 15772418144) (lf 15033704604) (lf 15033704604)) (lf 114912455614661) (lf 141302345474209) (lf 3473729)) (node (lf 11879686285) (lf 44535523123217) (lf 110016824881924623630434348) (lf 3457383))) (node (node (node (lf 10134610055) (lf 16107044894) (lf 10134610055) (lf 10134610055)) (lf 1548349) (lf 8191327264458147414166) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 15033172035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 117111747322053) (lf 123709890928797) (lf 3408153)) (node (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 1679555) (lf 13134550210374361710628) (lf 3539273)) (node (lf 7449600047) (lf 114912858284177) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 92918464454789) (lf 15033172003) (lf 92918464454789) (lf 92918464454789)) (lf 139100906021021) (lf 1794139) (lf 141304224768237)) (node (node (lf 18790645768) (lf 1597566) (lf 18790645768) (lf 18790645768)) (lf 56630151028807) (lf 69825498701903) (lf 3227943)) (node (lf 127005338427527) (lf 15906513101) (lf 13208337187768711561254) (lf 3473749)) (node (lf 132503030849705) (lf 1728595) (lf 1076488969238724782) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 1387141674136125476) (lf 1531274456545656852) (lf 1153054011731607728)) (node (node (lf 7674638247921714299016) (lf 15302197348) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 69823216607263) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 8486466157489704943750) (lf 193520556818512) (lf 3424567)) (node (lf 1532067) (lf 14027448519) (lf 1925347) (lf 3490145))) (node (node (node (lf 13221666949) (lf 10470015004) (lf 13221666949) (lf 13221666949)) (lf 1474728) (lf 1540282755446358086) (lf 1859795)) (node (node (lf 1220629) (lf 12080472116) (lf 1220629) (lf 1220629)) (lf 1728707) (lf 105181121531399715726983196) (lf 3416479)) (node (node (lf 1351843) (lf 15033417824) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 9445746397716005191840) (lf 3227973)) (node (lf 15906349229) (lf 62127843418185) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 13355901063) (lf 1376291) (lf 13355901063) (lf 13355901063)) (lf 68723570860085) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 117111478853765) (lf 139103053717709) (lf 3522841)) (node (node (lf 6641602578041397330052) (lf 2031723) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1794243) (lf 129757741859012) (lf 3260747)) (node (lf 16040468655) (lf 123709085556937) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 1335403) (lf 756683911430455428) (lf 756683911430455428)) (lf 139100905906333) (lf 6241869851) (lf 141304224653533)) (node (node (lf 10404369013426366930962) (lf 126457259802696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 56630687948871) (lf 52232909938719) (lf 3244331)) (node (lf 11342766217) (lf 13758931085) (lf 1108016365720846534) (lf 3408215)) (node (lf 797232803100295312) (lf 6107619411) (lf 62129856716849) (lf 9663922192))))) (node (node (node (node (node (lf 548869) (lf 13087408144) (lf 548869) (lf 548869)) (lf 3557187603) (lf 14295916691) (lf 13577312605488510795824)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 8523341883) (lf 14832853203) (lf 1153060609606910140)) (node (node (lf 119859250954395) (lf 13422805064) (lf 119859250954395) (lf 119859250954395)) (lf 118211393167559) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 385069) (lf 1695823) (lf 9076870067985174806694) (lf 3391835))) (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 12148170901) (lf 121510599237829) (lf 811091)) (node (node (lf 5570207763) (lf 2031784) (lf 5570207763) (lf 5570207763)) (lf 175926021685296) (lf 53332555767885) (lf 141303889133792)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120437257) (lf 123710025212065) (lf 3277117)) (node (lf 3288702989) (lf 16040845519) (lf 62129722662957) (lf 3424613))) (node (node (node (lf 2617319431) (lf 1597470) (lf 2617319431) (lf 2617319431)) (lf 8254906427) (lf 119311441748167) (lf 16712130775)) (node (node (lf 1946329093) (lf 12080627764) (lf 1946329093) (lf 1946329093)) (lf 42336097181701) (lf 139103322218715) (lf 3547567)) (node (node (lf 55528894341157) (lf 16644866148) (lf 55528894341157) (lf 55528894341157)) (lf 972888033719779464) (lf 6913040483) (lf 3293511)) (node (lf 4228259887) (lf 62127843385361) (lf 139104127393965) (lf 3375473))) (node (node (node (lf 1140924421) (lf 1335363) (lf 1140924421) (lf 1140924421)) (lf 8389107757) (lf 136904298930391) (lf 2072701)) (node (node (lf 10134634630) (lf 16107044931) (lf 10134634630) (lf 10134634630)) (lf 125908377182341) (lf 1826911) (lf 3440927)) (node (node (lf 1368103) (lf 1925246) (lf 1368103) (lf 1368103)) (lf 7315529805) (lf 1892455) (lf 3178833)) (node (lf 3288719377) (lf 132505178579089) (lf 132507192058063) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 8043744303020015894674) (lf 141303419363537)) (node (node (lf 113809185431687) (lf 12080971828) (lf 113809185431687) (lf 113809185431687)) (lf 4228243487) (lf 16846151899) (lf 69827243663455)) (node (node (lf 51131384569883) (lf 126458065109076) (lf 51131384569883) (lf 51131384569883)) (lf 118210990497927) (lf 123710025162959) (lf 3391797)) (node (lf 1433773) (lf 5436465167) (lf 62129454227529) (lf 3342685))) (node (node (node (lf 78582687194285503361908741) (lf 125354795368476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 846776247694688404) (lf 990910679573217476) (lf 2056439)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 1597507) (lf 53332555702301) (lf 3227907)) (node (node (lf 1288081174635470862) (lf 125359358771296) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 12101532526851584983048) (lf 123709890961617) (lf 3375425)) (node (lf 7315365933) (lf 1712209) (lf 68726792429613) (lf 3359079))) (node (node (node (lf 10134560903) (lf 15033171998) (lf 10134560903) (lf 10134560903)) (lf 12550824091) (lf 122609976533143) (lf 17249018073)) (node (node (lf 5704425477) (lf 14228676692) (lf 5704425477) (lf 5704425477)) (lf 55531042086981) (lf 139103053766813) (lf 3293449)) (node (node (lf 10773348923200854310916) (lf 15772467302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 745549) (lf 59930162274341) (lf 3424585)) (node (lf 3154436111) (lf 101553901350691461298487312) (lf 1957999) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (lf 95509714816837451367415836) (lf 136903762026697) (lf 1711436586065559612)) (node (node (lf 2293780) (lf 16912449603) (lf 2293780) (lf 2293780)) (lf 8412670172895966150788) (lf 53332690001999) (lf 3227941)) (node (node (lf 96218610196615) (lf 16913465468) (lf 96218610196615) (lf 96218610196615)) (lf 100344827939109294114897932) (lf 61029808136231) (lf 3375445)) (node (lf 7583703057) (lf 132506252353681) (lf 1080995317913796814) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 9664708624) (lf 1204359) (lf 1204359)) (lf 33538661834789) (lf 1531274456545771540) (lf 1153054011731837136)) (node (node (lf 44533509398537) (lf 14228455508) (lf 44533509398537) (lf 44533509398537)) (lf 69823216705567) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (node (lf 103914654638235) (lf 16644735060) (lf 103914654638235) (lf 103914654638235)) (lf 127008023044231) (lf 1585320401457348688) (lf 3522869)) (node (lf 1433763) (lf 7449862223) (lf 1007723) (lf 3408225))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (lf 20804255782) (lf 990910679573102740) (lf 2056419)) (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (lf 811075) (lf 68725718556701) (lf 3326211)) (node (node (lf 303139) (lf 131956428636256) (lf 303139) (lf 303139)) (lf 119310502125765) (lf 123709622460577) (lf 3506497)) (node (lf 15906250925) (lf 62128917192783) (lf 110016824868412175078228012) (lf 3506535))) (node (node (node (lf 11208351879) (lf 2031646) (lf 11208351879) (lf 11208351879)) (lf 4094124085) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 125907840344261) (lf 139103322218701) (lf 3424537)) (node (node (lf 125905424130181) (lf 15436071014) (lf 125905424130181) (lf 125905424130181)) (lf 1794253) (lf 13134568224772871192612) (lf 3162443)) (node (lf 7449468943) (lf 132506252353743) (lf 69826572574799) (lf 3539315))) (node (node (node (lf 110510650499205) (lf 15033720928) (lf 110510650499205) (lf 110510650499205)) (lf 103915996946589) (lf 6376104027) (lf 141304224768221)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 56630687899719) (lf 53332689936415) (lf 3309863)) (node (lf 783718705347707014) (lf 14027432077) (lf 13208364209366475784230) (lf 3490133)) (node (lf 97318390276241) (lf 5839167571) (lf 1974385) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 11275567132) (lf 1597587) (lf 1597587)) (lf 1387141674136125460) (lf 119311307530437) (lf 1153054011597390000)) (node (node (lf 7674638256168252850316) (lf 15436415078) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564858) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 6936696433977169445004) (lf 125358687682646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1646665) (lf 193520556802128) (lf 3473719)) (node (lf 1925307) (lf 14966989007) (lf 2056427) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1335326) (lf 13221798021) (lf 13221798021)) (lf 2031796) (lf 188022797295698) (lf 1859763)) (node (node (lf 1946329107) (lf 15772057652) (lf 1946329107) (lf 1946329107)) (lf 1859779) (lf 105181121531399715726917660) (lf 3449251)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 119311039013061) (lf 9445746397716005126304) (lf 3260741)) (node (lf 15906218125) (lf 62128917192781) (lf 139104396091597) (lf 3211631))) (node (node (node (lf 13356032135) (lf 1376419) (lf 13356032135) (lf 13356032135)) (lf 4094074925) (lf 123709622509781) (lf 16980599003)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 125907571875973) (lf 121510330736797) (lf 3244315)) (node (node (lf 8412526040113757855906) (lf 2031851) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1053962173398220994) (lf 129757741858980) (lf 3293515)) (node (lf 11745419407) (lf 132505178579145) (lf 69826438094895) (lf 3219847))) (node (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 851282596235411612) (lf 6376087635) (lf 141304224653501)) (node (node (lf 120407060603027) (lf 15772221512) (lf 120407060603027) (lf 120407060603027)) (lf 56630687883271) (lf 69825364451359) (lf 3260715)) (node (lf 11879653541) (lf 15906611405) (lf 1108016365720846502) (lf 3424599)) (node (lf 1080961229026328744) (lf 5839151123) (lf 62129722499121) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 109960827043856) (lf 155655) (lf 155655)) (lf 483379) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 516143) (lf 16846135515) (lf 1153060609606779068)) (node (node (lf 119859250946194) (lf 117661971955796) (lf 119859250946194) (lf 119859250946194)) (lf 127007486189767) (lf 105785658228184424664121374) (lf 3211569)) (node (lf 483373) (lf 5436465223) (lf 62129454243941) (lf 3178845))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 12685058213) (lf 121510599237781) (lf 811059)) (node (node (lf 10134659219) (lf 16912810108) (lf 10134659219) (lf 10134659219)) (lf 21475344444) (lf 68725987057749) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 16644751446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 57729259970569) (lf 141302345490641) (lf 3309885)) (node (lf 7315267629) (lf 14966972559) (lf 68727060930637) (lf 3457381))) (node (node (node (lf 4764803079) (lf 13422362654) (lf 4764803079) (lf 4764803079)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 16577781975)) (node (node (lf 3557007381) (lf 13422362691) (lf 3557007381) (lf 3557007381)) (lf 55531042054213) (lf 123709890977949) (lf 3383707)) (node (node (lf 55528894275589) (lf 138553766936676) (lf 55528894275589) (lf 55528894275589)) (lf 972891882211819656) (lf 15504023779) (lf 3342663)) (node (lf 3288719375) (lf 62128917192721) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 4899020805) (lf 1597603) (lf 4899020805) (lf 4899020805)) (lf 8389107741) (lf 136903762043081) (lf 68726792364093)) (node (node (lf 14362534034) (lf 16107724912) (lf 14362534034) (lf 14362534034)) (lf 7822338331541218279556) (lf 53332690034775) (lf 3490079)) (node (node (lf 6912598055) (lf 16644964464) (lf 6912598055) (lf 6912598055)) (lf 6241755205) (lf 61029942616103) (lf 3211601)) (node (lf 7583703087) (lf 132506252353737) (lf 132507192058031) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 1744981) (lf 141303419347153)) (node (node (lf 113811198713999) (lf 1376323) (lf 113811198713999) (lf 113811198713999)) (lf 8523341871) (lf 14967070875) (lf 1720444884832075870)) (node (node (lf 51131384569877) (lf 14227955796) (lf 51131384569877) (lf 51131384569877)) (lf 127007083520135) (lf 123160269373646) (lf 3424565)) (node (lf 1417379) (lf 6375989319) (lf 893035) (lf 3211615))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 170428463464486) (lf 990910679573217428) (lf 2023651)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 565315) (lf 68725987057693) (lf 3252619)) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 12101532530700077023240) (lf 123709890961569) (lf 3408193)) (node (lf 7315234829) (lf 53331750412361) (lf 68726792233005) (lf 3408231))) (node (node (node (lf 11208302727) (lf 15301640222) (lf 11208302727) (lf 11208302727)) (lf 16845856923) (lf 135804653068439) (lf 140754200477912)) (node (node (lf 5704687637) (lf 14362001475) (lf 5704687637) (lf 5704687637)) (lf 55531042021381) (lf 123709890928845) (lf 3277077)) (node (node (lf 125905692598437) (lf 131956831289446) (lf 125905692598437) (lf 125905692598437)) (lf 12175328519692063703106) (lf 13134568226422340206660) (lf 3457353)) (node (lf 7449468967) (lf 123709085573321) (lf 69826572574823) (lf 3539313))) (node (node (node (lf 110510650499207) (lf 14362001443) (lf 110510650499207) (lf 110510650499207)) (lf 103916399665309) (lf 136904298930377) (lf 14020088513050138345532)) (node (node (lf 18790645768) (lf 16913031292) (lf 18790645768) (lf 18790645768)) (lf 1630279) (lf 69825498701911) (lf 3309861)) (node (node (lf 127005338443943) (lf 2031742) (lf 127005338443943) (lf 127005338443943)) (lf 14027432133) (lf 13208364209916567371846) (lf 3391829)) (node (lf 11216124826914795126800) (lf 8855378520966094717072) (lf 1080995317913796782) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 10469228572) (lf 1335431) (lf 1335431)) (lf 33538661834773) (lf 1531270608053633044) (lf 1153054011731837104)) (node (node (lf 97317584773257) (lf 14362673238) (lf 97317584773257) (lf 97317584773257)) (lf 8523341871) (lf 1810525) (lf 14093884496544365527102)) (node (node (lf 121508719730843) (lf 138552693194836) (lf 121508719730843) (lf 121508719730843)) (lf 7896134315035445444742) (lf 193520556818524) (lf 3359031)) (node (lf 1532079) (lf 7449731087) (lf 1941739) (lf 3440993))) (node (node (node (lf 13221601413) (lf 16644276252) (lf 13221601413) (lf 13221601413)) (lf 170428463464486) (lf 1761367) (lf 2056403)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (lf 1614019) (lf 68725718491165) (lf 3350935)) (node (node (lf 319523) (lf 16644833376) (lf 319523) (lf 319523)) (lf 110514274869385) (lf 9445746397716005191888) (lf 3522881)) (node (lf 12684992677) (lf 53331750412305) (lf 139104396091621) (lf 3539303))) (node (node (node (lf 13355835527) (lf 16912449566) (lf 13355835527) (lf 13355835527)) (lf 4094124061) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 112713432342661) (lf 123709890863261) (lf 3473689)) (node (node (lf 125906229502117) (lf 16107044971) (lf 125906229502117) (lf 125906229502117)) (lf 1695939) (lf 13134568226422339960868) (lf 3195211)) (node (lf 91277957943850287122137102) (lf 123709085573265) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 15302156388) (lf 110512261111941) (lf 110512261111941)) (lf 139100905971885) (lf 6241869907) (lf 141304224768189)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 47833655336967) (lf 69825498701855) (lf 3162411)) (node (lf 11342766245) (lf 14832738501) (lf 127008828350631) (lf 3539285)) (node (lf 132503030833321) (lf 6107603027) (lf 62129856946225) (lf 3506559)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1387137825643986964) (lf 121510330785989) (lf 1007715)) (node (node (lf 7674638256168252850312) (lf 1376363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564846) (lf 68725718605909) (lf 141303956250849)) (node (node (lf 8117288054694580748428) (lf 126458199326806) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 44535120453701) (lf 123710025212121) (lf 3506487)) (node (lf 1053944579064430754) (lf 16040730831) (lf 1941613) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 1376286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228358203) (lf 188022327492678) (lf 1728691)) (node (node (lf 3556941843) (lf 131953475846196) (lf 3556941843) (lf 3556941843)) (lf 1613893) (lf 105181121517887267174711324) (lf 3457285)) (node (node (lf 1466531) (lf 15301697636) (lf 1466531) (lf 1466531)) (lf 972891882211819716) (lf 9445746397715736690848) (lf 3162439)) (node (lf 8707709976289488437388) (lf 53331750395921) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 4094074909) (lf 119311441764553) (lf 16980598971)) (node (node (lf 117110136348821) (lf 876611) (lf 117110136348821) (lf 117110136348821)) (lf 125908377247941) (lf 139103053717661) (lf 3326235)) (node (node (lf 8412490009117514285188) (lf 16912449643) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 125909249589412) (lf 3342667)) (node (lf 16040452263) (lf 114912724066449) (lf 110620845065368920025317422) (lf 3375485))) (node (node (node (lf 112709673787525) (lf 16107462768) (lf 112709673787525) (lf 112709673787525)) (lf 1135011022429847708) (lf 6376087579) (lf 141304224522429)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 98530627489893313900199942) (lf 69825364418639) (lf 3309867)) (node (lf 11342749833) (lf 14832738445) (lf 1071983720075411622) (lf 3473751)) (node (lf 1466419) (lf 102157552558725185994768402) (lf 62129454063665) (lf 11275468816))))) (node (node (node (node (node (lf 548871) (lf 116557896908816) (lf 548871) (lf 548871)) (lf 417811) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 43432789811215) (lf 1032227) (lf 43432789811215) (lf 43432789811215)) (lf 516127) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 113812943986823) (lf 105785658223678075989245982) (lf 3326257)) (node (lf 483375) (lf 6376005711) (lf 57731273498697) (lf 3277149))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 12685058197) (lf 119311307415701) (lf 679987)) (node (node (lf 10403094675) (lf 1376382) (lf 10403094675) (lf 10403094675)) (lf 21475344432) (lf 53332555767837) (lf 3187075)) (node (node (lf 1288063580369010702) (lf 138552827412566) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 12101532530700077023300) (lf 123710025113761) (lf 3326269)) (node (lf 4094009381) (lf 16040714383) (lf 68727060930605) (lf 3506533))) (node (node (node (lf 4765048839) (lf 14227767326) (lf 4765048839) (lf 4765048839)) (lf 12685107355) (lf 119311441649815) (lf 17249018103)) (node (node (lf 5704491029) (lf 13423370312) (lf 5704491029) (lf 5704491029)) (lf 46734143692805) (lf 139103053766869) (lf 3178761)) (node (node (lf 10773132750418740527108) (lf 15301853284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 972891882211803272) (lf 8634112179769926238370) (lf 3375433)) (node (lf 7449485359) (lf 101553310987325458780586000) (lf 9298240007368015970476) (lf 3441009))) (node (node (node (lf 4899086345) (lf 13423108168) (lf 4899086345) (lf 4899086345)) (lf 68723570810925) (lf 123709622493385) (lf 1711436586065690716)) (node (node (lf 14362534022) (lf 2031683) (lf 14362534022) (lf 14362534022)) (lf 8412634141899923931268) (lf 69825498701915) (lf 3522847)) (node (node (lf 6912532487) (lf 138554572243056) (lf 6912532487) (lf 6912532487)) (lf 7315497029) (lf 57731273252903) (lf 3342673)) (node (lf 3288702993) (lf 123709085524113) (lf 132507191861423) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 16644177936) (lf 1335429) (lf 1335429)) (lf 837768498751226002) (lf 51132995510293) (lf 132507057660081)) (node (node (lf 113261375774854) (lf 1597608) (lf 113261375774854) (lf 113261375774854)) (lf 8523341855) (lf 14698569883) (lf 1720444884832075838)) (node (node (lf 10478164998020038606868) (lf 15772319828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 127008023109831) (lf 1843297) (lf 3473717)) (node (lf 1532077) (lf 7449731143) (lf 909419) (lf 3318163))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 20804255794) (lf 972894631594852500) (lf 2023635)) (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 68725718556749) (lf 3260675)) (node (node (lf 10805805200) (lf 15033262176) (lf 10805805200) (lf 10805805200)) (lf 12101532530700077006856) (lf 141302345474257) (lf 3440961)) (node (lf 11879686309) (lf 62127843434569) (lf 110016382146554406048989228) (lf 3424615))) (node (node (node (lf 13355786375) (lf 15435874334) (lf 13355786375) (lf 13355786375)) (lf 9224227824150620029082) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 97926681079912863791333380) (lf 139103322218709) (lf 3375385)) (node (node (lf 99517145063557) (lf 16644882534) (lf 99517145063557) (lf 99517145063557)) (lf 1695949) (lf 13134568226422340206628) (lf 3490121)) (node (lf 4228243471) (lf 132505178595529) (lf 62129856897103) (lf 3359091))) (node (node (node (lf 110512261111943) (lf 14362632278) (lf 110512261111943) (lf 110512261111943)) (lf 139100906021045) (lf 1008925627905638600) (lf 1711436585126035516)) (node (node (lf 2293768) (lf 1032259) (lf 2293768) (lf 2293768)) (lf 47834058006599) (lf 53332690001951) (lf 3211559)) (node (node (lf 127004935774343) (lf 16912466044) (lf 127004935774343) (lf 127004935774343)) (lf 14832771277) (lf 13208364209916567371814) (lf 3424597)) (node (lf 97318524493969) (lf 8855446076609906966672) (lf 1080995317913600174) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 29140480991253) (lf 12544200348022960848916) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 15033761888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8523341855) (lf 53332555817045) (lf 141304224751857)) (node (node (lf 103914654638229) (lf 14228111444) (lf 103914654638229) (lf 103914654638229)) (lf 8486430125394151096454) (lf 1585320401457348688) (lf 3408183)) (node (lf 1925295) (lf 100949364644900102929432590) (lf 1958123) (lf 3473761))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 16711590057) (lf 52232641470535) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630403) (lf 105180088500219139439820828) (lf 3375365)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 119311039013063) (lf 8302034753247350751392) (lf 3547567)) (node (lf 15906218149) (lf 53331750395977) (lf 132507057823949) (lf 3178861))) (node (node (node (lf 11208417415) (lf 1032222) (lf 11208417415) (lf 11208417415)) (lf 8389107771) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 125908377215173) (lf 139103322218653) (lf 3490073)) (node (node (lf 125906229436549) (lf 16108052592) (lf 125906229436549) (lf 125906229436549)) (lf 1794255) (lf 130307497435301) (lf 3244363)) (node (lf 11879702695) (lf 132505178595473) (lf 69826438291535) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 139100905971869) (lf 8255152219) (lf 139105067180253)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 56629748359175) (lf 69825364451415) (lf 3195179)) (node (lf 11879653543) (lf 15906480325) (lf 131407143297191) (lf 3359063)) (node (lf 132503030800529) (lf 5704933395) (lf 62129856913457) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 1387141674136010772) (lf 121510330785941) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 1925288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358193) (lf 51133398294557) (lf 141304157634800)) (node (node (lf 8117414157133615939732) (lf 14362173526) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 40136939708425) (lf 123710025212113) (lf 3522871)) (node (lf 3288703013) (lf 14966972615) (lf 68727060930661) (lf 3375461))) (node (node (node (lf 1105927) (lf 12080021534) (lf 1105927) (lf 1105927)) (lf 4094124083) (lf 188022797295686) (lf 1126035161941164210)) (node (node (lf 5704425491) (lf 16644472884) (lf 5704425491) (lf 5704425491)) (lf 46734412161093) (lf 105181121531399715324264476) (lf 3482023)) (node (node (lf 1859747) (lf 15772450916) (lf 1859747) (lf 1859747)) (lf 7969930299079227113608) (lf 9445746396616225063072) (lf 3211591)) (node (lf 1433647) (lf 62128917192777) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 1140924423) (lf 12080930868) (lf 1140924423) (lf 1140924423)) (lf 8389107765) (lf 136903762043093) (lf 16846119099)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 117111747289221) (lf 139103053652125) (lf 3522845)) (node (node (lf 8412526037914533249156) (lf 16913358972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436448837) (lf 1062975421309026468) (lf 3391821)) (node (lf 16040452239) (lf 132506252353741) (lf 110621361578709332567638062) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 2031651) (lf 95118293082253) (lf 95118293082253)) (lf 516155) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 102265051635858) (lf 16644636744) (lf 102265051635858) (lf 102265051635858)) (lf 98531217785703672605851654) (lf 69825364418591) (lf 3326251)) (node (lf 11879653513) (lf 15906480269) (lf 1108012517094375590) (lf 3490135)) (node (lf 434227) (lf 14430150867) (lf 13577312605488510992464) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e24b8c2870549 0x13ac21c497385e6 0x137441a497585f2 0x25de128825d0d0e) (w 0x25e636987d70f29 0xa5c4bdc6510d21 0x25fe1f9843a92fb 0x2606333861f0821)) (q (w 0x1e824c1c61f0d21 0x261e3e289858fc2 0x10fa4c4c6070aaa 0x262e36786c50eee) (w 0x263e277898d81de 0x86a4c8c4ef087d 0x26560ff8993819a 0x1d1c4cbc7ed0eed))) (q (q (w 0x266e3f687149333 0x3ac117899d8d9e 0x2686066899f83fe 0x1e4c4d1c7e10fbd) (w 0x269e28a8667134b 0x26a61bc83750245 0x1a9435386e90295 0x173434749ab8012)) (q (w 0x20c0458098935b 0xe4173408b86b6 0x1a04215842d0b6a 0x3fa4d7c4010cb6) (w 0x412088c111014e 0x4740928105848e 0x26ce4cb86ce9363 0x188411749b58876)))) (q (q (q (w 0x1c744dcc691136f 0x1dfc35d86c10fe2 0x189c21d49bb8ef6 0xe406a801c937b) (w 0x10b24dfc42b085a 0x8ba4e0c6810c6a 0x191418b49c383fe 0x1faa4e2c45108a6)) (q (w 0x27263ee89c78fda 0x10f24e5c17d0455 0x26ec21d49cd87e6 0x115a4e7c3f309fe) (w 0xc0c228c4510c5e 0xb6421744578a16 0x1f124e9c0df13a3 0x27562ff86671346))) (q (q (w 0x9744ebc0c50435 0x18ac34049d98c4e 0x27762a1856c93b7 0x22fc456846b115d) (w 0x1b143e7862893bf 0x27863f0872c8f9f 0x1e424f1c7db0ea9 0x279e3f589e58fda)) (q (w 0x1f5c38649e98a32 0x27b63c9851693d7 0x1ccc36087990a31 0x1ec43e5877c93df) (w 0x27ce4cd870893e3 0x1db24fac6230aa1 0x27e63c989f78fc2 0x27ee35c870b0439))))) (q (q (q (q (w 0x146a4fec9e50eed 0x27fe3b686b90f26 0x1e4436287eb0d25 0x280e36287089403) (w 0x1e62502c3090afd 0x281e39987998f36 0x145a504c9e10e15 0x1152505c7f50f32)) (q (w 0x19443464a0d8612 0x28463eb876e941f 0x1dcc36087110439 0x285630f868c9427) (w 0x27a43484a178872 0x286e3f087929433 0x1a3a50ec2d10855 0xa243484a1f8ca2))) (q (q (w 0x14d2511c6511443 0x1fb43954a25899e 0x28a639582a6944f 0x1a3c515c7eb0d8a) (w 0x28be4cd872a945b 0x72e0e781cb0459 0x8720e7c2d10865 0x190c4944a3183fe)) (q (w 0x28d63f687c29467 0xa9a51bc5b50d11 0x261c3034a39945e 0x1bf43c7875a9477) (w 0x7251ec189069a 0xe5450b4a3f81ae 0xc2c00e43958722 0x62435a86fe942f)))) (q (q (q (w 0x29061ff842c8dff 0x1a12521c9830871 0x17343494a4584ee 0x292626e842c948f) (w 0x292e26484db06b5 0x29361a1836d0689 0x72527c7e10e15 0x1a22474c88111d2)) (q (w 0x1c42528c4df0b76 0x284c20a4a538f36 0x1dc252ac1ff1427 0x1faa52bc7a50f96) (w 0x28ac3494a27944e 0x296e50482a894b3 0x1dca4ffc9ff0831 0xadc50b4a5d8f36))) (q (q (w 0x297e2948684942f 0x1eaa530c59d0d11 0x195c34847ab8fda 0x299632d849294c7) (w 0xd6a533c4d30a69 0x189c20a4a698996 0x1bf637e818894d7 0x1a3c51aca350fd5)) (q (w 0x29be26b8a4494db 0x184a538c3a10be1 0xdd41ad4a7386ee 0x14f429f839f0902) (w 0x29de51589ac94eb 0x7253cc9830875 0x8ca421c83b1086 0x29f638a8a7b8512)))))) (q (q (q (q (q (w 0x86c38486c51206 0x2a0651782a494ff 0x240c541c2890462 0x240431f81fd04ca) (w 0x132426384851046 0x10b4217837506b6 0x8c2542c8fb02c6 0x1c24543c6c50e2a)) (q (w 0x7fc12e8a898436 0x36c06f8823115a 0x2a1405c80a5003a 0xffc0b1813b138a) (w 0x27ae4f587e2938b 0x9a43358a858436 0x26fa545c0c5095a 0x7fc53f4a4b9496))) (q (q (w 0x1f5c3f14a7f84d2 0x2a3e4f5866a951b 0x28fa53fc16314fd 0x29fc4568a3f81be) (w 0xdd4480842f0172 0x208c240835b09b2 0x4ec47d83ff1496 0x5d40de819c9523)) (q (w 0x19d4448816d02ee 0xde453f89010cba 0x18fc245835b06ee 0x7406b80a9115a) (w 0x10b421580b90072 0x271452588231522 0xc5447983ff0c9a 0x4ec32082b711f6)))) (q (q (q (w 0x24a20dec57500b6 0x1ae439682a50512 0x271610d86758e16 0x12b43354a7f83fe) (w 0x31412e8a7e9523 0xbc1154a7f9162 0x13641b7827d068e 0xd6c00e82d10866)) (q (w 0x2a4e31e84010806 0x82c54ac4850c7d 0xb64168801d06b6 0x28fc549842f085a) (w 0x5cc0c581951527 0x4ec0838a7f046e 0x10ca53fc6411242 0x7426d82d101b6))) (q (q (w 0x292c200840306b6 0x2a6626d81ce952f 0x198254dc40106b6 0x2a760cb81950916) (w 0x19ac116899b0fb9 0x8b254fc6510512 0x1cac1524aa18512 0x27864f087de9547)) (q (w 0x19cc2164aa5854a 0xb5c2ae4aa78c7e 0x2aae32f863e9553 0x2a6a556c6c30fd1) (w 0x6545498a4b01ba 0x4ec11b81730316 0x189c10d4a9388d6 0xd344f187ba9537))))) (q (q (q (q (w 0xffc5254aaf8bba 0x16c09d82b7062a 0x1fc43bf8a429563 0x1c6438e86bb0d82) (w 0x2ace14484ed045a 0x1fc43bdc7d70ef5 0x288455bc439156b 0x13b455986210c4e)) (q (w 0x2ae614782a69567 0x1e5455dc7d70e95 0x19a255fc32d157b 0x1c62556c71f155a) (w 0x2b063f887198fae 0x1aaa561c691045a 0x2437c8ac58faa 0x15740db85c6958f))) (q (q (w 0x9d40ce4ac98ab2 0x2b143ab4acb84de 0x19aa562c34d0012 0x279438a4acd934a) (w 0xa1c27782350a32 0x2b3e1718ac893cb 0x1d5a568c1ff0431 0x18742a74ad38faa)) (q (w 0x2b5e276843895ab 0xa9a56cc5bf0ab1 0x16fc2ad4adb8512 0x83432e863e95bb) (w 0x53400e819d15bf 0x16fc2ac855b05c2 0x2b8e312822c95c3 0x672572c1ff0459)))) (q (q (q (w 0x29a213cc27104f2 0x279c3484a6989be 0xa3c27a8a1895cf 0x1ace35a86b29433) (w 0x8b235ac20b016d 0x1532574c4110c4e 0x1e842088aeb8c46 0x1dfa3d0c6b90eda)) (q (w 0x2bbe38e8aed8f36 0x1452578c2210471 0x1ddc3628af38f22 0x2b9257bc43915eb) (w 0x196c31f4af98512 0xd6c2e1819c95f7 0x1a24342865b0cba 0x19aa534ca6904f2))) (q (q (w 0xa5c5614afd8ca2 0x1c2a57fc65109ea 0x50410e4a1b9436 0x2c0e4d2851a9603) (w 0x1f743354b058cce 0x2c2650382a4960f 0x86a585c25f1329 0x2a943354a1b9436)) (q (w 0x2c3e50482a4961b 0x7fc12f8b118436 0x22d458ac0cd1627 0x1b1438a8ae4962f) (w 0xefc28d4b198fba 0x22c418488ad1637 0x1f7c35c87931632 0x167c2ad8b169633))))))) (q (q (q (q (q (q (w 0x129458c86670b3a 0x2b365668514962f 0x2c6630c81b30c25 0x193258ecaf51321) (w 0x2bbc21f4b1f88be 0x184c58c85c89643 0xcdc30c89109633 0x5dc0b9433788d6)) (q (w 0x27843344b2383ae 0x2c9612f82a913c3 0x2c9e0ff825f1505 0x4ec0b982371162) (w 0x5b444a4b2982c6 0x2ca602d89291652 0x10fc595caef0461 0x2cbe2768b2d83fe))) (q (q (w 0x2aca598c6c30ea1 0x2cd60b18b3385da 0x19a259bc46b1121 0x2cd45944b398b4e) (w 0x1d3e3cd874e9677 0x19a259dcb3b114d 0x13bc42b4b3d8bea 0x2acc4618b2d167f)) (q (w 0xbb45948b3b046e 0x2c9c4574b2982c6 0x1b6259dc163046e 0x2cec44946d98d86) (w 0x19045948b1f122e 0x2cee57f88469653 0x22f25a0c3c50a31 0x2d0e2ce859f0c2a)))) (q (q (q (w 0x20725a2c2c50821 0xeac28d4b47818e 0x22f435c86190f26 0x2c5e3338b170fbe) (w 0x2d0c3288ab30512 0x8dc0ba81771186 0x15d42bb816305da 0x167458b4b43894a)) (q (w 0x5dc2ad8ab30512 0x230c45a865102ea 0x15d42bb816305da 0x1f8a58bcb43094a) (w 0x187c2094a119422 0x1f8c3b98b438cd6 0x1c3438886bb0d82 0x97c3b9c9950e1b))) (q (q (w 0x2c5c5a4c0cd094a 0x1aac0044b17846e 0x1dbc20946ab8d5a 0x86c3f186270d76) (w 0x229a356c70d0cd6 0x20f25a5cb29162e 0x58c5a581ff15fe 0x2da5a5cb29162e)) (q (w 0x18fc00e86610922 0x654110822902ae 0x5cc11c8b4d832e 0x17225a7c6630276) (w 0x2d4630a861906e2 0x22841df859f1609 0x5cc0c581d716a2 0x4ec44f88a70ca2))))) (q (q (q (q (w 0x2c1625288990cc6 0x199c2ce8b4f0ab5 0xaf44c04b4f8ca2 0x2d342ad855d0b3a) (w 0x1f7c5a788c302e6 0x1294331813b0eda 0x1c5c53d88a696a7 0x110c2238b530d72)) (q (w 0x190415b864d08de 0x10342ba81630a1e 0x2c5c5a58b050636 0x29ee02d85771652) (w 0x22c42768b1d107d 0x129417688ad0612 0xc245598894960b 0x29ec0b182ed1122))) (q (q (w 0x8c258ecb29162e 0x1f7438e86670c42 0x1dfc2cf86c50d82 0x2d4421e89690eee) (w 0x24a40c581d707e6 0x251c481830902e6 0x4ec1768b1d12c6 0x198c2bb805b02c6)) (q (w 0x2ca458b8a7b094a 0x1dfe27a88488d83 0x1e4c28a8b1d89da 0x167433387df0d72) (w 0x143c23783330ab2 0xcce32884a5081a 0x1c5c15e876f15d1 0x1f8c35c855d0d76)))) (q (q (q (w 0x2d3c5a98b4d0512 0x5cc19984470886 0x193436088a7160a 0x129458b8b4b14f6) (w 0x4ec32082b71652 0x198c2ba805b02c6 0x1b062028aaa8667 0x29ee45682c51169)) (q (w 0x1ab6066825f0d59 0xeac574c59d0c2d 0x1f8c582c51b0cce 0x1dbc35c86bb0f26) (w 0x3aa3b6c4a50eda 0x1c54362876f8d9e 0x1e443ee8b04962f 0x1b1453e4b05894a))) (q (q (w 0x4ec0b981d7160a 0x19442bb805b02c6 0xccc28786630d42 0xaf42ae8a7a94fb) (w 0x8b431384111653 0x2c1414486c50e2a 0x8dc0ba81770eda 0x15dc0b186ad14fa)) (q (w 0x129418486510aea 0x143c19986630d42 0x29f61b386668edb 0x1c7a582c0b90831) (w 0x2d361168b4b8d86 0x28c25a7c16d0339 0x189c1184a31819a 0x2d4e361871296a3)))))) (q (q (q (q (q (w 0x199a563cac70311 0x2af428d4b558b3a 0x2d6611b88a696af 0x334310870d0435) (w 0x230a356c6ad04be 0x1c363b68b591692 0x104a37cc6f90311 0x187c333476d9422)) (q (w 0x2d7630e854c96b7 0x6723abc7570699 0x1f22139c27304da 0x181c3cb87c98f96) (w 0x2af41934b5f8a36 0xb142c58b618a36 0x2d9644c8b63877e 0x2d644614b679142))) (q (q (w 0xb142c5832696d3 0x25bc34b896896d7 0x2db45b1890296db 0x2c8c30c4b6f928e) (w 0x3345b44b718276 0x2dc25b9c2c513fe 0x2d8c5b989690756 0xbb45b78903128e)) (q (w 0x5b44534b6380b6 0x25bc4b1883914d2 0xc3c253813b056e 0x2dce11b88a496df) (w 0x3345bac2371185 0x1b5445380eb16ef 0xefc5b5874d0d7e 0x251c4818b6d05da)))) (q (q (q (w 0xc242bb8b6316de 0x6742038ade8d7f 0x2b7e0a9814d003a 0x20e45b1c4a713fd) (w 0xd431f824b0246 0xd6c17284050072 0x16fc15e8b77033a 0x19ec33c86710b82)) (q (w 0x5b456f855b0aba 0x258c48183bf114e 0x4ec32082b716da 0xc3c184857500b6) (w 0x19ee20686bf12de 0x25a456fc3bf13fd 0x3342da82bd094e 0x230c2ad855d1072))) (q (q (w 0x5b411b817514d2 0x1b425b7c9630276 0x229a5bbc70b0fc2 0x25bc33d890316de) (w 0xc242ba82b70d7e 0x6d40ac467b861e 0xb941ba8689044a 0x2bc235fc5590076)) (q (w 0x26143a44af182ea 0x1afa5bcc55516df 0x162c4c446bf8b7e 0x1ff445081eb078a) (w 0x75c01782c50132 0x6740ae889903b6 0x170c2dd837f06e2 0x166c0a0813b0b3a))))) (q (q (q (q (w 0x184c5b345c38cba 0x2626176849506de 0x56e11281b502b5 0x1afc2e189890d12) (w 0x18fc32d859b06b6 0x103409d82b715e2 0x110c0ba889102ea 0x15d42bb86410c9a)) (q (w 0x20f22e1c30f0612 0x224445083bf1432 0x15d4320863f0c9e 0x5d4578870d0cf6) (w 0x1afe18485c30d2e 0x12541768b651121 0x15640ad86871142 0x18d4203801d0076))) (q (q (w 0x16c09d82b70d7e 0x170c34b81750aea 0x2de45b5415b8612 0x22641df82c50b16) (w 0xd6c2df88a11122 0x1674338863f080a 0x5d4578815b0b2a 0x15d432082ed056e)) (q (w 0x1a5c0a0830f0612 0x13d441e415b8b86 0x1afe066821c8b87 0x114a4c4c2971341) (w 0x138c3428af18c96 0x18dc28d8519092a 0xa244d04b658c7a 0x2de6386867b16cf)))) (q (q (q (w 0x31c2da8a7b13fd 0x207430a83ab094e 0x1a5c534817716e2 0xadc5bc88bb117a) (w 0xc242bb805b0276 0x2de611b816d061e 0x2dee1448a391541 0x1b543a6c7cb0e99)) (q (w 0x2d1e0668b4696fb 0x672059c0b3041d 0x1704249863f0496 0x156c1ad86790ce2) (w 0x1d2c5b54ae195c2 0x1cbc45688b50d76 0xa245bd82a703fe 0x2dfe5be80f08d77))) (q (q (w 0x1c7c1df8b3116d5 0x268411988ad116a 0x16545704b318512 0xbb415b8b310ab6) (w 0xbb42ae8b3095c3 0x23c04c4b3182c6 0x7403e8b3106da 0x1f615b805b0276)) (q (w 0x1ffc0f58add0d75 0x22b41ad83bf00fa 0x58c1768b671176 0x2b842038405056e) (w 0x15d402d81630276 0x1f60b6830f0612 0x2882047cb671159 0x1c543f58aa10c42)))))))) (q (q (q (q (q (q (q (w 0x1e44570c6c50d77 0x2e061df8b318a32 0x138c1848163011e 0x5dc0bc823700fa) (w 0x19ec5bc864102b6 0x974541407d8e1a 0x22b453481ff1046 0x23e0b1813b11f6)) (q (w 0x2d9c5948b631039 0x2a0a594c3bf168e 0x22ec34181ff04a2 0x2ca453485950b36) (w 0x2de403e8237011e 0x58c09d82b702da 0x19ec18783090aea 0x2cc203ec15b0e1a))) (q (q (w 0x19ec0b183bf0b86 0x1ff2047c07d0e1a 0x17042ad415b80ce 0xc2404788909653) (w 0x1b0c3ce408f80fa 0x2a84128871f16ca 0x2282361c1fd1506 0x110c38fc64d0d2e)) (q (w 0x2d964ce80f096c7 0xd6c32d86c30c7d 0x2dc430a83ab0b76 0xadc223864b1142) (w 0xc3c2bb81630c82 0x4ec0b981d7032e 0x19ec03e808f00b6 0x1a420cbc5750e1a)))) (q (q (q (w 0x267407746c38c42 0x19040cb871e96e3 0x23c5b1807d011e 0x1b4203ec64100fa) (w 0x1a94004408f93ee 0x268446041978d4e 0x19ee33d828916e6 0x8ca352c98910a9)) (q (w 0x1f433d46a7852e 0x265c384407d8e1a 0x1c364d9843c8cf7 0xbb438fc3f301d6) (w 0x2cac21e49b3819a 0xfcc5bcc1ff16c7 0x2e1604780ea9707 0x4dc35f4b878826))) (q (q (w 0x2bfc4244b898266 0x1b143bb843c9717 0x1b4a5c6c4130ed6 0x2e3e39786d38fae) (w 0x2e4e1538b9181d6 0x26cc5cacb671251 0x22c455988c29367 0x2e660b182ed172f)) (q (w 0x8ca5cdcb33114d 0x8dc5cd4b9d850e 0x1f44d98b9902c6 0x2e7e1f98b869737) (w 0x2e6c5d0c2371129 0x1f603e89b31732 0xc524d9c13b1645 0xadc4828b2388d6))))) (q (q (q (q (w 0x2e6e18788949733 0x2e6c5cc8b1f1125 0x1904326807d00b6 0x2e6459a88a69733) (w 0xc525ccc16d166b 0x17cc30c83370732 0x13b44b44337856e 0xcdc17688bd165a)) (q (w 0x215a5cdc64d086a 0x240c0ff83bf13ca 0x27961768ab31186 0x27942358ab3122d) (w 0x2cd411b81771736 0x15dc02d816305da 0x2796320864d00fa 0x2cd6184846b1209))) (q (q (w 0x245c541825d1049 0xc3c534c1ff14d2 0xadc487846f115e 0x2e640b1813b0a1e) (w 0x1f432689e5166a 0x2cc25cdc641046e 0x23d41df89290efe 0x2cd40b18b9b08be)) (q (w 0x190403e864d13ca 0xcde19b89228eff 0x2c7c4878a69115d 0x5dc3bf8337061e) (w 0x58c09d82b7046e 0x193403e857700b6 0xcde4f28b990c82 0x224c3bfc45f1129)))) (q (q (q (w 0x193403e89e5066e 0x13d442343378c82 0xc3c0de83bf1662 0xbb455989050612) (w 0x1a5c488891702c6 0x6f603e83370c96 0x10b24f2c05d01dd 0x2cd605c8a69892a)) (q (w 0x2e66107819b06b5 0x10b41ba80af098e 0x18fa553c42f154e 0x19cc26c84c71732) (w 0x29400e80390856 0x117c1ff8453154e 0x4ec32082b7061e 0x209a553c57500b6))) (q (q (w 0x2a9c58e4a7f94fe 0x2acc4904b1d89c6 0x2e6e2fc85189733 0x2e6454b8b3314fd) (w 0xbb415b8309060a 0x15d402d81630276 0x208c5c0883294ff 0x22f41df88ac9667)) (q (w 0x1b1439582a504ba 0x2ccc14486bb1662 0x1aee0b18697163a 0x2cce47a8b811245) (w 0x1aec26e89bf07fe 0x16c0b1813b056e 0x2acc53f8b1d0d2e 0xcdc0de816305da)))))) (q (q (q (q (q (w 0xbb45598b328d77 0x2c7435d845f08d6 0x6f419b869702c6 0xefc50d85188d77) (w 0x20e4062825d03fe 0xc3c22f89031562 0xbb459689290612 0x24a24dfc96302c6)) (q (w 0x26fc2718aa7167e 0x1aec4618b6d037a 0x2a4a35dc3370cc6 0x16c32082b7060a) (w 0x131c1ad49bf8aea 0xffc217842d06ea 0x286e15b831508be 0xc3c44a84ed1661))) (q (q (w 0x26fc4488a1b077e 0x28fc0b1889f1142 0x8dc15b813b00b6 0x1a5c0de86bb16b2) (w 0x2d4421e41bd866e 0x225455988a6866f 0x2a0c45346bb85da 0xd6c242863f03fa)) (q (w 0x10bc40d837504ca 0xc3c1ff8a4b085a 0x16c0b1813b056e 0x192c35d889f0aea) (w 0x58c32088a50666 0xadc09d805b147e 0x15722bac1bd046e 0x189c21e46bb85c6)))) (q (q (q (w 0x1c543bb8336937f 0x1dde5c780ee8e2b 0xa245864a3f8552 0x8dc4494a7f8ca2) (w 0x15d603e85751527 0x245a553c0c901e1 0x245445781ff1676 0x15d40de807d02c6)) (q (w 0x974525883680fb 0x7fc5938a8312be 0x16c0b1813b056e 0x6f418783ff08be) (w 0x2cbc4934a4b80fa 0x7fc5978b8a9567 0x58c0de8a4b1566 0x11ac54b4a4b85da))) (q (q (w 0x16c09d82b7062a 0x86c310866a952f 0x1ae438587df1567 0xc2422f8ab08d73) (w 0x2a5e4b187df952e 0xaa433481e115d1 0x1c54362872b0fba 0x24a43508b790c3e)) (q (w 0xbb454b8399061e 0x6f42bb81630a1e 0x15de12f8a4b00fa 0x15de2bb8a4b1071) (w 0x97c2bb80c51511 0x86a2bbc1ff02c6 0x3ac362c6d714a6 0x974525c0c50e2b))))) (q (q (q (q (w 0xc3c3ef883714a7 0x6f44af81ff00fa 0x2a5e27788549513 0x2a244938ab1965a) (w 0x6f40b182ed0aee 0x10fc4fe85188aef 0x2a265be80ee93fb 0x2e5a574c2e30865)) (q (w 0x15d417681630aee 0x58c5584b1d861e 0x2c7419988c1124e 0x15d40de82ed061e) (w 0x193458f8b228667 0x29fc4614ab1856e 0x207446084ad04ca 0x6f42bb88bb0fbe))) (q (q (w 0x1f41998ab10aea 0x2aca03ec64100b6 0x27f20dec7e70e22 0x1a5c30c4333877e) (w 0x15de14b89ce8aeb 0x2b9458ec28710ad 0x2c3e58782189647 0x114a593c59f0ccd)) (q (w 0x92c31f4b2d87fe 0x17ec154424d849a 0xd344f1878c965f 0x10f2283c50713c7) (w 0x8d611a8b3195de 0x2cce3468a350c01 0x2cee1538a2f0465 0x19a259fc46d0c99)))) (q (q (q (w 0x1c5c5914b51950a 0x1932385c70b0fc2 0x2e0c48b4b238c82 0x2df623184691252) (w 0x24e45b482ed1646 0x24a25c0c07d02c6 0x10b418783f116f2 0x245c41c84d10fbe)) (q (w 0x86c4ca80b9018a 0x97c4b182ed02c6 0x1f449c869912de 0x58c38581ff1702) (w 0x24e4176816316fa 0xddc2ad470b80fa 0x10ca5bcc55d0fbf 0x134441c4b7d857a))) (q (q (w 0x1c2e3858b689703 0xaa238fc0c70e3d 0x9941544b839722 0x2e5e11b88969717) (w 0x2e6627f828f0d21 0x8745d1c6250a9d 0x1cdc3eb87130f46 0x8ca389c7e90fc6)) (q (w 0x2e961448b7196e2 0x2e9e187830508dd 0x10fa536ca6d0c01 0x15b25d4c2f309fe) (w 0x1a325d5c43d0c46 0x12cc2094bad8b9a 0x3d407b8a3c975f 0x3de51a860481eb))))))) (q (q (q (q (q (q (w 0x15fa5d8c7d70fe1 0x1e8a5d9c6410a8a 0x142c2274a8d951a 0x1014284844e976b) (w 0x2ee62038454976f 0x19aa5ddc2bd0abd 0x31c32884b30eda 0x2ef65bf832c8edb)) (q (w 0x28f25dfc3a10bdd 0xcaa5e0c5d70bb2 0x1f5c3e349999332 0xfcc1798b8c8f8f) (w 0x2f0e27f897c971b 0x14fa5e2c61d0ad9 0x19b25e3c4d307b2 0x1e8a5e4c4171422))) (q (q (w 0x1e6c3d347a38fae 0x295e52b854c9797 0x1eba3f5ca030fd5 0x1f2c3d84a039762) (w 0xf4c285853c8f63 0x142426285389763 0x2f3e2cf8668979b 0x1e925e8c3230aa9)) (q (w 0x1f1c3a547a58f96 0x1f1e55a897e8e97 0x1a0a596c45b1659 0x17344854bd38b6a) (w 0x1f1c5e14bd59222 0x13c2bf47c789fe 0x2f661b8853e97af 0x225edc3e50c31)))) (q (q (q (w 0x142422846b38d66 0x2f7e259866a97bb 0x1734302874b0659 0x150c2b7474b8786) (w 0x2f8e186834497c3 0x27a39ac7370e69 0x150c2b84be587d6 0x2ad421d4be785e6)) (q (w 0x2ad632884ff1732 0x1b5a5ccc3e50689 0x4c0724bcb9796 0x280c34940e581ce) (w 0x1ebe3eb87ae81cf 0xd1a3ebc4cf0859 0x15142bc4be98732 0x1b9e39b86e697d7))) (q (q (w 0xb3c1a68ad30e71 0x2f0c1478a2a8e73 0x83e09e820e9457 0x17c2330c59b0cc1) (w 0x165c2f545f18b2e 0xc6615b83188bd7 0xc5a2f6c5970bd9 0xaec2a34317856e)) (q (w 0xc5615b83148a8f 0xbaa205c2b90815 0xad417242eb856a 0xb9e15a82e685cb) (w 0x115a174c2b505d1 0x4ec0b9445788c2 0x17be2cb85ee82e7 0x171a2e2c5950b89))))) (q (q (q (q (w 0x16542e445c78b2a 0x57609c815c8b93 0x57a0acc13902b1 0x4e40b0415f8272) (w 0x29c62cb8a7082c3 0x2ca569c643163d 0x165c5df40b38496 0x16ce2c685b28497)) (q (w 0x16ba2d8c58d0b61 0x4d40b445af8b1a 0xff615883fc82d3 0xbf2167c2ad059d) (w 0xabc18042fd855e 0xbfe15782fe8603 0x177a0a3c133028d 0x163c2f045df8b1e))) (q (q (w 0x17762c785dc8bc3 0x5220a5c1330295 0x161c5f341498266 0x29d615a8a74963f) (w 0xe524d7c359135d 0x163c5e0439589fa 0x1d2e2c4874a977f 0x26aa045c0170115)) (q (w 0x1ac400449ab8266 0x1aa635480088d63 0xaa004c6af0011 0x1adc01546af8d7a) (w 0x1ade37a81888057 0x62235ec6f70311 0x1c040ea41898df6 0x916390824483ab)))) (q (q (q (w 0xd3237ac7530699 0x1d641a646f78eaa 0x1c063ad834c8df7 0xdaa1a6c75d0699) (w 0x1d841cb436b8ebe 0xff63b483fc872f 0x18a223fc78308fd 0x1f4c31447218fa2)) (q (w 0x1b863f686e08c53 0xe5a122c7ed0489 0x1f841b543978fda 0x11fe3f0847e86d7) (w 0x1aba390c7e10e41 0x1f2c0ea46af8f96 0x1b5e3cd86d683ab 0x1b7a372c79b0dc9))) (q (q (w 0x1f6439e46df8e6e 0x1ade3ec86b68e6f 0x1aa237ac7d90de9 0x1f6c35e46a98fb6) (w 0x1bde3ed86f68d7b 0x1bc2375c7d50dd5 0x1f543a046f18faa 0x1cee3de873a8e7b)) (q (w 0x622004c7bd0011 0x1ef437d41898f7a 0x1b2e3c786ca8df7 0x1e223a0c78f0e85) (w 0x1e3c35847438f1e 0x1c063c787008d63 0x1c9a36ec7290db9 0x1ca438347278e52)))))) (q (q (q (q (q (w 0xd561aa801c8e0f 0x7215cc2b90039 0x238400e42b5856a 0xaae155801c8e53) (w 0x7215bc2b70039 0xd4400e42bb8576 0xd661ac801c86a3 0x723a9c88f0039)) (q (w 0x231c00e475591ae 0x1d6e465801c8eb3 0x723aec8ed0039 0x239400e475f91e2) (w 0x1da6467801c8ec3 0x723c1c8db0039 0x22ac00e478991a6 0x1e6e401801c8f1f))) (q (q (w 0xd6a00ec8210039 0x21941ad401b8036 0x46008835a8f7b 0x1ef200bc01706b5) (w 0x4fc2a3435b90f6 0x2ce09e80b28a8f 0xaaa394c8790e51 0x4fc15d42ab90c6)) (q (w 0x1d4e42d87528577 0x1d623aac8750ea9 0x21ac3ad475990ce 0x1d76442875c8eb7) (w 0x1d823afc8890ebd 0x21bc3b4476190fa 0x1e0e43b87828ed3 0x1e3a3c4c8730f11)))) (q (q (q (w 0x1fec3cd478f90be 0x7640c801c8f37 0x22a3dec353135d 0x28bc150408b8016) (w 0x1f4614387cb9386 0x1f4e12e825f106d 0x80e1018201158d 0x1f561f282d7068d)) (q (w 0x4400b801b11d1 0x1ae439647d992b6 0x33c12e84b30552 0x1f86143822e8fb7) (w 0x1fb63fb8b4b045d 0x1fee2e281b90d09 0x10b421983770c6a 0x1aaa401c4cf1382))) (q (q (w 0x10ec21f83fb05ea 0x22f42e688b69043 0x251c162890290cb 0x223e0ff87e090f7) (w 0x22ae12f82651039 0x14d23fdc7fb0d01 0xddc3fd48c787a6 0xaf42a648cb8856)) (q (w 0x1f4612e87d0919f 0xa1c469c1ff1621 0x1c3c3d2854e91af 0xfd456248db8c3a) (w 0xefc19748e187ee 0x23e047841891cb 0x2d5c19748ed81e2 0x27dc535821a91e3))))) (q (q (q (q (w 0x139c53149af949e 0xecc1dd834c9383 0x2b162d085fe94c7 0x26e2274c4e90a29) (w 0x1b643e64ac7852e 0x1c043dc85b296af 0x2f06278834c8b67 0x139c4e089e70a29)) (q (w 0x81c1174be7892e 0x2fbe24b841097db 0x125c5f8c4e70a29 0x13a624b84e897e7) (w 0x17125fac0bf01d5 0x260c2094bf786f6 0x1e4c3c889f7138e 0x189c11749838a2a))) (q (q (w 0x27dc4cd841317f3 0x2fee07586d10d9e 0x1c8a5fec65d0d09 0x1b32391c26b0312) (w 0x126c5f840098012 0xa5c27a869297e3 0x3006183833e97ff 0x10b2601c4d91439)) (q (w 0x2ec3584c0581be 0x150c2e6856c980f 0xbb4184894f1813 0x3036310822c9817) (w 0x258c00880170ebd 0x30462ce85fe981f 0x20b2609c3bb0a35 0x214a60ac8230612)))) (q (q (q (w 0x1b9c0944c1789ea 0x26e260dc7f71833 0x1e445a589b9938e 0x167c2a64c1d8f3a) (w 0x3086252851a983f 0x16342c9866912b9 0x30963288bce9847 0x199a613c0b90859)) (q (w 0x11742164c298b26 0x19aa616c0dd1857 0x71c3474c2f8caa 0x2e40784c318386) (w 0x1bd43db85b09867 0x30de0d28c358b1a 0x70c0e08c0d1861 0xf2437a8762981b))) (q (q (w 0x1914184844e9873 0x16c60d285b09877 0x30f61ff845d08a5 0x2b2a61fc5910a9d) (w 0x310609d859703ba 0x8ca383c7070699 0x30a2621c1c30382 0x6843374c298b1a)) (q (w 0x30be12b8c2e988b 0x2f82004c00901a1 0x15b2623c1c70382 0x1532624c38d0726) (w 0x2ec25e4c4b8a86 0x1bec3558787017e 0xffc6154c4d8eae 0x8ac31b86849857))))))))) (q (q (q (q (q (q (q (q (w 0x31461848578989f 0xa92629c3ff0861 0x163461f4c5584a2 0x315e14182a4987f) (w 0x19a2616c3ff1859 0xec15a4b5d96ba 0x95c14082a498b3 0x31160d28c448503)) (q (w 0x316e1ff845d1419 0x316262ec6d701d5 0xd8c3d04c598272 0xa2c153435f86be) (w 0x317e32c868e8517 0x16ba630c01b056d 0x1772631c7010f72 0x95c62b4c658f82))) (q (q (w 0x4400b876898af 0xcba633c9210036 0x2bf255ec519157a 0x2afc28d4c6984a2) (w 0x31ae1fa8410957f 0x31b6369872f0549 0x1a1a637cb8f01e1 0x266c4dc4c718cba)) (q (w 0x31ce36c80ee9373 0x31d636a874d065d 0x153263bc9c70d21 0xffc61d4c79951a) (w 0x7740ce4c7b88ba 0x18cc32e857f0af2 0x31f634486850b7a 0x1f6263fc3090689)))) (q (q (q (w 0xb9a640c3cf07b6 0x320e216842f06ea 0x2bf2642c00d01ae 0x13d44b74aa5954a) (w 0x17942c04c8790aa 0x113c02c80e29913 0x5c62c4c8b88a6 0x323e00882e6991b)) (q (w 0x3246216842f06ea 0x8b4649cb4b0f69 0x12b41328b0c992b 0x27864f082a4961b) (w 0x325e27884e70e01 0x1d5a64ccac117d9 0x260a64dc4f109ce 0x2fba64ec4a7018e))) (q (q (w 0x6c6074bef87ea 0x117c2164c0f92c6 0x1fdc3494c9f87fe 0x328e1438b709943) (w 0x329634b827714a1 0x1e82653c4a50a29 0x723d0c4a50b3e 0x3182654c0dd01be)) (q (w 0x1d82630c3030616 0x32ae4ab801b002e 0x32b6395899b045d 0x274a657c0d7056d) (w 0xb541a34cb187fe 0xbac1a142d587ba 0x1e7428d4cb3949a 0x32a606b8ca8996b))))) (q (q (q (q (w 0x5ca4dcc2891371 0x32de2bf857903ba 0x113c2718c1d0a31 0x1ce03982d49973) (w 0x151a16ac9f90831 0xc419e45478b32 0xbac19e4cbb868a 0x28a64dc8a28997b)) (q (w 0x35c2174cbf8512 0x29de3288a769983 0xae2661c4850cc1 0x279c3464cc5880e) (w 0x1b7c08749e78a2a 0x13d41478a58821f 0x331e1ce85ee8dbf 0xa2a664c06101dd))) (q (q (w 0x31c5d7428b83c6 0x311e62382a6975f 0x1f82665c28710a5 0xddc1734ccd8c4e) (w 0xc9c0308300999f 0x312428c4301865e 0x334602382fc9893 0x27dc2d482cb1301)) (q (w 0xa1c0954cd39346 0x335e02e818099ab 0x336614281650459 0x1ac466dc1670461) (w 0xe142b64cdd8dfa 0x31266248cdf8712 0xabc15683271189 0x338e0f382a899c3)))) (q (q (q (w 0x51a279c4f30a31 0x1c2c2bd4ce58352 0x339e12f86688e17 0x13040528011056d) (w 0x164215842f099a 0x33ae1e0851899d3 0x1fba676c3cd0a79 0x19445994cef8e42)) (q (w 0x268c5e74b338b9a 0x65414e4cf18fde 0x464041429b8536 0x2740d8803306fa) (w 0xe7c18c4033812e 0x167c3288a6c8107 0x6c62918a5e8233 0x10ca14ec69b0d01))) (q (q (w 0x16d4340437d899e 0x29b62cf8b5c94bf 0x2f2630e86231791 0x187c3d38a5d082d) (w 0x2f265e4866d0a9a 0x2f5a3a5c2f30e95 0x265c21d4bd7809a 0x269428b4cf38f22)) (q (w 0x29b612f8a6c99eb 0x19ba67bc61f0875 0x31e612f859f18f2 0x1532679ccf30a29) (w 0x265c4bf4cf98b3a 0x33f61e2860699f7 0x2d7a67fc4ef19e5 0x27f25afc1eb078a)))))) (q (q (q (q (q (w 0x34061df84ef05e6 0x340e229839f062d 0x3416321840708aa 0x341e2e782f10ad9) (w 0x342614784f5148d 0x156a581cb030cdd 0x15ea685c5b902aa 0x146203ec57900fa)) (q (w 0x15142ad4d0d89de 0x34462a285589a1f 0x2242689c3ff08a9 0x35c3a94d1588ca) (w 0x2b9c28a4d1781be 0x19042a2807c95cf 0xbbc1ca83969a33 0xe564e389970ba6))) (q (q (w 0x307a1cbc9f10ad9 0x27c42b84c1f8a86 0x1194184833c93e3 0x28d651a85fe9a37) (w 0x10aa68ec5cd175a 0xb5c2154d1f87fe 0x1d2a691c4671a43 0x116c520474b80ce)) (q (w 0x265c3d58baa9483 0x33ee67d86ce9757 0x186a692c4cf0d11 0x42c0944d2787ca) (w 0x34a6501868e8217 0x153a695c2c50831 0x33ca696c5430b0a 0x12642728d2f87f2)))) (q (q (q (w 0x2c6c4d2866e9a63 0xaa24d2c4a90b4a 0x14f2622c263188a 0x11ec2094d3387ca) (w 0x151431f4d3588e6 0x34e60ff821a9a6f 0x114a69dcc5d0e21 0x190c247848d01c6)) (q (w 0x97c34288ea9a7b 0x1dd45a9899504a2 0x192c46480cd082a 0x34fe15682b108be) (w 0x34fc22980ad1a79 0x121c246848f0922 0xe4216448f8c86 0x8dc44644918856))) (q (q (w 0x123c69fc8a91a7b 0x23e04780ea891f 0x3aa6a0c0c7094e 0x33469f4d438db2) (w 0x10f43c086d901d6 0x351646682af0562 0x351e0ff87e11081 0x351c6a4c2371151)) (q (w 0x10f43c08b4b111a 0x3aa6a3c2af0562 0x351c4664d4b818a 0x353e14382a69a9b) (w 0x354627f89bb0881 0x354e06384a70831 0x355627682891375 0x1a3a247c48f1a99))))) (q (q (q (q (w 0x1fbc3ee82a3167a 0x97c39087cf0e5a 0x194415982b103fe 0xabc21e4b3d8512) (w 0x30643c04d578562 0xf9423085349833 0x36c16c84329ab3 0x357614388409ab7)) (q (w 0x357e34d83eb0a75 0xa24551c7cf1545 0xacc15888ef0ca2 0x239a6b0c25f03fe) (w 0xc142bc448f891e 0x355c2778c189ac7 0x97c3e78b069833 0x2c1e15982b103fe))) (q (q (w 0x359628583cd0a6d 0x35426b3c64518a1 0xaaa6a8c2b1055e 0x86a6b4c01b0022) (w 0x6dc0ac4d6b819e 0x28363228a0c9adb 0x10ba6b7c5570861 0x91c0814d7185ae)) (q (w 0x35d618483429ae7 0x32f26bbc4dd0d0d 0x11842dd8cbd9976 0x1a126bccd2707ca) (w 0x13b44dd4105820a 0x2b5e15882af15ae 0xffc24884dd0201 0xaac56b88cd08be)))) (q (q (q (w 0x412080c8ef0512 0x11a426784910c6a 0x2342082c2ab0d32 0x15b2080c1050202) (w 0x5a40a580690b0e 0x33451888ed0126 0x1be436586ef0dd6 0x303434586fd0d7a)) (q (w 0x196428a851b04b6 0x1e4c15282a715ca 0x2d4c3d589c70f9e 0x1dac4fb87351696) (w 0xac415784110eea 0x1c00188dd10c2 0x7fc14482b3055a 0x7840c0888c8007))) (q (q (w 0xa2457c82a702c6 0x1b64078805d11de 0x1dd40a087351696 0xac4066841514aa) (w 0x4164548007855a 0x404345c8c91a7a 0x14f2080c48f11ce 0x2d4c3d446cb87aa)) (q (w 0x114c1cf845490c3 0x190c22f845291bb 0x2b5e60e851494ab 0x234442088ef050e) (w 0x23ba6bdc4e30a16 0x118c46488d10006 0x190c6bd845314aa 0x327c00388c88007))))))) (q (q (q (q (q (q (w 0x29c69f8003092a 0x237c00d80ad016a 0x1a1434c850c8007 0x2d43218453069e) (w 0x27e46a94007815a 0x2344464881f0a2a 0x125426984d909be 0x192c00349f9855a)) (q (w 0x138c57840078d0a 0x1c1bd89f90d06 0x2b405a86430006 0x1e6a888408007) (w 0x23344fccd5d11de 0x86a001c00315e3 0x1a6a8c7cf0e12 0x118c32640078512))) (q (q (w 0x1a6400388cd1abb 0x306e60d8690800f 0x2344477884109ea 0x23bc0798289000e) (w 0x35ee26c8c9e800f 0x1a6bec7210ef1 0xe001862b0c9e 0x1e39689f71aa5)) (q (w 0x265409486e50e21 0x9dc42088a9050e 0x6c6bd88c90206 0x114c22a84e3073e) (w 0x2d405380f311be 0x190c1238251015a 0x35ee13b81048207 0x354c253810f0ee9)))) (q (q (q (w 0x23246bd881f018e 0x40c231845f11a2 0x40e12880f3055a 0x22a413b871f103d) (w 0x355c3c08b53132a 0x2342087c251055e 0x10b414384691832 0x23246b981151082)) (q (w 0x3cc08188cd021e 0x1f5a05ac0b5014e 0x2d4001410388d2 0xe473848f0202) (w 0x2d62168375085d 0x38a080ccad0549 0xc24526410f880e 0x23ac6b08d3e822b))) (q (q (w 0x1102001c8e70006 0x270a220c2b1055e 0x1334219448f852e 0x113c02c8452903f) (w 0x30661bb85c480b3 0xac420a80cd1a91 0x33420a4cad855a 0x41611b81049aaf)) (q (w 0x190c1ff845f00b1 0x1c726b9c68b1ac3 0xa1c0948d7b8dca 0x7fc4208d7f8fc2) (w 0x3cc4468d4909c6 0x39c2b64d739ae6 0x238c47785cd0512 0x360615982af0d2e))))) (q (q (q (q (w 0x17ba001cd730005 0x15fc2bc81710746 0x360e232864c9ae7 0x11441cd8405002d) (w 0x11941a28a4d08aa 0x361602680570c86 0x190c231869d0c99 0x118c2288d731b0f)) (q (w 0x190c189857f00ae 0x362e2da855a9b13 0x17fa6c6c05708a9 0xd124c3c54d130e) (w 0xac46ab4d8f998e 0xc6a64d57855a 0x3646112855a8007 0xb9a6c9c62f0c99))) (q (q (w 0x3ba6cac5b50b76 0x2e410d4d9780ce 0xffc22e8c029b33 0x36761e783469b37) (w 0x162001c00311cd 0x8ba6cfc62b0c6a 0x1a226d0c1291af6 0x7fc3904bd997b2)) (q (w 0x36961ec85369b47 0x10b26d3c2d70865 0x5c6b44da98806 0x6ec2e34d6991be) (w 0x36b62018d709b57 0x15726d7c251023d 0x14245324db18a8a 0x36d63288b069b67)))) (q (q (q (w 0xdc421586350d01 0xc242c04db786da 0x2cf44714db98c8a 0x1a6434e88ef11d6) (w 0x36ee321864c967b 0x8ba59cc2631671 0x36fe0ff8dbd8512 0x239c32686431a99)) (q (w 0x7ac1e186049a9b 0x36d66da88ee9b83 0x34fa6e1c1b90b8d 0x2cf64738d4d167a) (w 0x15b43d9874f19c1 0x118c6a2474f8b12 0x239c59e84691192 0x2cf64e18d3e8f67))) (q (q (w 0x351c4668ad30d15 0x34fe12f82188d17 0x1a2c2f986630d41 0x2d2c6504d458f66) (w 0x32fc11785190bf2 0x232463d84e3183a 0x22a411c81ff020a 0xa243d988d11a7a)) (q (w 0x32864fc88cd11de 0x190c65b8d850afd 0x17f428c4d4d8612 0x138c52c8d81183a) (w 0x23442e68289089e 0x41446483ff0f66 0x2364446864308ca 0x23ac34588ef1942)))))) (q (q (q (q (q (w 0x17f64fc88cd1a8a 0x138c46a85851b01 0x131c215849305ae 0x17f41818d690cb6) (w 0x4144648d9b07fe 0x119465088d9111a 0x23ac4fc88cd0006 0x1d3a001c68b1a8a)) (q (w 0x231415982af0b9a 0x1d445a58b3c8bfb 0x23141df828919c2 0x23bc00187b311a2) (w 0x2e41878a1a8d17 0x138c075844f00b2 0x2d2c36b87f70d26 0xa24321822f0e3a))) (q (q (w 0x1a4a3a7c3ff08be 0x1d3c4644a1b93d2 0x8dc45481ff020a 0x223446a8d190b96) (w 0x17f446c868b0b16 0x23bc00188c5077e 0x234446f8d4511d6 0xe4fc88cd0f66)) (q (w 0x3532082c17d0685 0x129458345fd8a8a 0x1a5c47788eb0ca2 0x238c3d988d10c9a) (w 0x34f445486430006 0x366464f468b88ca 0x36d4314849516a6 0x23bc475865104be)))) (q (q (q (w 0x1a2c4648ad30d2e 0xac469e88a903fe 0x2bc400188e30566 0xf8c040809e8d17) (w 0x7fc12f8aa28e9f 0x23bc45482890ca2 0x2b4c34b823711d6 0x351c46682b30562)) (q (w 0xace00188e3111a 0x1dd436c80cd01e1 0x223415988c9195a 0x21023d9c88d1a92) (w 0x5040c08163173a 0x7dc11b88a91462 0x1ecc02e80671002 0x32b43ba8b4b16a6))) (q (q (w 0x231444682b31192 0xe00188e30d16 0xcf2159c1ff13ad 0xc0c1e7868b85ae) (w 0x20062f386148f67 0x1452420c39b067d 0xb5c68f48c589de 0xe00188e691ab)) (q (w 0x156246fc40508a5 0x35b42ac49f98c72 0xd1a551c6390aba 0x19e42704af187ca) (w 0x2cf6267842a960f 0x10e2650c3530a19 0x10e615882af09de 0xa92656c2770455))))) (q (q (q (q (w 0xddc1754ce184be 0x3aa68fc33d1976 0x26f41184d3d819a 0x4400d875a9a8b) (w 0x33126a3c90f002e 0x191422884530626 0x35260ec85ee998b 0x9e42f281f10c29)) (q (w 0x13c18c4d698d12 0x35b619e83470742 0x36061b484730699 0x193262dc64518b5) (w 0xec0ac4d8588d2 0x156c2ac81b51b6b 0x16d451b86810c66 0x19444f34dc58d2e))) (q (q (w 0x341e2c48d0693cf 0x31c60ce827918e1 0x1ad620180d70d69 0x36ce26184051b65) (w 0x371e1e683d9002d 0x265c4cd89bd045d 0x20cc26e89109b93 0x32aa6e5c0c5019a)) (q (w 0x83a655c9570022 0x36026e6c0a90446 0x86c33480270d66 0x86a6e7c2190cd6) (w 0x9a454842038406 0x133450e4a918ca2 0xa242768a78943b 0x216611b88589ba3)))) (q (q (q (w 0x34fe09981371a7d 0x2b322fdc5fb0a2d 0x10fa6e9c4ad04ca 0x31b40754dd585da) (w 0x32c622e8cb098db 0x31b26ebc2c50aa1 0x285421d4dd984a2 0x2cae595843a942b)) (q (w 0x2ca26c1c6431b05 0x11746b84ddb82aa 0x4d41184ddd87fe 0x216443f4ddf826e) (w 0x378631c8aa890b3 0x2a82628c54518a1 0x1bec1fe4de39696 0x39e073856e87fb))) (q (q (w 0x37961448ac10d1d 0x1a326f3c37705c9 0x146a6f4c65109da 0x5b464443c18782) (w 0x37ae1d083149913 0x34fc42e4ded8af6 0xb5c2184d3f90b2 0x34fe5278d3e9bdf)) (q (w 0x37c60b7830d0afd 0x37ce69f87171bbd 0x377a6fac3710ab1 0x4cc5188df793e6) (w 0x17126fcc85910ba 0x304a6fdc37f0376 0x2e2442e4c138946 0x135c3424b8990b2)))))))) (q (q (q (q (q (q (q (w 0x2e46fb821e9bfb 0x18bc342842d04a2 0x11a42678d850c56 0x216442e81330d32) (w 0x37cc4418df910d2 0x1fdc6e888869be7 0x377c38e8b4b15da 0x2df2438cdf310e2)) (q (w 0x27ec38b4b7d8172 0x4cc09b81351542 0x1ed2099c85910ba 0xe6c29f49fb96a6) (w 0x37ce14782a49bbf 0x14fa6fcc3610979 0x14626ffc3e508ce 0x21c443f4e018756))) (q (q (w 0x327c05c813290e3 0x2a0c12e881709ba 0x2be438b8d3f1106 0x216442e8137026a) (w 0x4ce443887110da 0x37dc0998b8910d1 0x4d601d82e48267 0x4de2dd83df0c35)) (q (w 0x1f5a40bc4d317b1 0x21fa42cc3ff08b6 0xdfc6d541338266 0x21a61ff8a5490bb) (w 0x1f52436c45d11a9 0x190403e47d588ce 0x456232811480fb 0x3592438c36f1b6d)))) (q (q (q (w 0x190469b487f88c2 0x1ece22e87b29107 0x1ef2443c58d1b01 0x161460447bd898e) (w 0x29562578cd291ab 0x16ca5c4c0131a09 0x13f41ca45b38b1a 0x2f6634d8d78872b)) (q (w 0x15f62be862d0b01 0xd7a2c0c4031909 0xebc1ca435f86c2 0x228c03b880e872b) (w 0x228c03788e89813 0x2ee60528bb8990b 0x334e24b84a30699 0x301e09980c3180d))) (q (q (w 0x1a2462786351add 0x37413b84dd0d0a 0x179c00d8c8c9a0b 0xb9c0bd833b0c32) (w 0xec1bb815d0b8a 0x6dc2168431033a 0x18d432e865b0272 0x291462786890b36)) (q (w 0xcee26e80dd04ee 0x2912646c1450439 0x1a2269fc65b0996 0x265c6a24d6586ee) (w 0xf9c29f4d459336 0x35e61ba81349adf 0x218610e88610aa1 0x8b267dccfb01d5))))) (q (q (q (q (w 0x15ba6c0c23d047e 0x71c0e18ae395c6 0xefc2cf8b029b57 0x37de179856c9b6f) (w 0x9d62de82750d11 0x380e1f284670a69 0x141637b878d0a09 0x32ba3c6c2f30879)) (q (w 0x29f42084caf81be 0x29f64d189f7095e 0x24a2702c1cd0bc1 0x215a703c4f509de) (w 0x381e703884909da 0x29e2704c4ad1069 0x2f3a705c4ff052e 0x377c29c4ad595aa))) (q (q (w 0x383626b86869bbf 0x383e1ef84d50a75 0x19aa708c45b1679 0xa243e54e1384c6) (w 0x15c02d84508f97 0x12c02784509c2b 0x3de07b86929c2f 0x153c1b385a31479)) (q (w 0x2eda1b3c1330aa2 0x1a3270cc6450612 0x10ea70dc65709ee 0x13f451e44f989f2) (w 0x264a70ec13309ee 0xf5400849938402 0x18e42184e1f87c2 0x14641b085149c43)))) (q (q (q (w 0x389634b864c9c47 0x4cc07a4e278c86 0x2efe0998bbe81eb 0x1aa20cbc133032d) (w 0x4cc47046a98266 0x1ace09986b291c3 0x1ac2355c1330d55 0x4cc37e46b18266)) (q (w 0x1bfe09986fe8dfb 0x1ada37cc1330df1 0x4cc35e46b78266 0x62609981888d7b) (w 0x28f2410c1331041 0x4cc3914a3d8266 0x31360998c4c8e47 0x3372004c1330011))) (q (q (w 0x4cc1014cdd8266 0x4ce0998dce8407 0x1d4a6e7c3ad1479 0x175c4a64e2981aa) (w 0xb641a14e2b8ba6 0x13d43618b109c5b 0x1bcc0b44e2f851e 0x1bec3c34e318d62)) (q (w 0x4a271acdf91c67 0x3e409441098212 0x1e140848df90182 0xe241a686f50dba) (w 0x163c28a85191c46 0x1ccc3cc872b0dc2 0x1a4c15288e70183 0x1a4432c89c112f6)))))) (q (q (q (q (q (w 0x426717828f09ea 0x327a36ec6b10df9 0x145446688c9092a 0x27dc3cc84391aae) (w 0x1cb439980c1132e 0x2e408482a50e56 0x270434886591c5e 0x13d4147869312f6)) (q (w 0x1fdc39a82a48183 0x30614780c10213 0x6be0db81af0c2d 0x150c2e6858501cd) (w 0x1a40cb86c68873 0x1b861df86048d8f 0x1e22464c64112a5 0x24c400d8011002e))) (q (q (w 0x37e6359834c9aaf 0x3592717c5b50c35 0x3144124d6586ea 0x2d3a71cc0cd1c6f) (w 0x1e1425b4b4f8276 0xc5c22844b78dea 0x9c4d54e3b998a 0x15fa71ec2190436)) (q (w 0x38fe322816f0626 0x390627584e50ead 0x293c25980cf1565 0x28bc4b840cf9346) (w 0x390e143822f1567 0x37e26b5c25d1ad5 0x37c2184e45857e 0x18cc31d824e9c8f)))) (q (q (q (w 0x392e09a855a9c93 0x39362bd805b0af1 0x393e3ab873d05fd 0x462728c6511359) (w 0x166c34141198b9a 0x13ec5df4e538b2a 0x3b272ac68f12f6 0x169c51e4e578db2)) (q (w 0x396e3128df69cb3 0x20c272ec0c51061 0x355a72fc95f1aee 0x36d42ac4e6180fa) (w 0x16540c88db58ab6 0x15c0b941918b32 0x3996128822a9cc7 0x29e01c80a7056d))) (q (q (w 0x10fa65fc4ed197d 0x10f2733c4ed1aaa 0xffc7084e6997f2 0x133c1ff84909c23) (w 0x97412f8e5e9cd7 0x397e2ca859b04a2 0x270a0bdc17b0ab5 0x33ea736c72b1336)) (q (w 0x96c37f4e6f819a 0x28241514e7184a6 0x4662c281189ce7 0x8dc73ac9a11175) (w 0x22ec72f87ca9cef 0x39dc487823703c2 0x227c4ad89630512 0x39e606e84329cef))))) (q (q (q (q (w 0x39ee329849d0ccd 0x2e626c6c05b1b19 0x174451e4e7d88ce 0x16642ca855a9cff) (w 0x13b46c189209d03 0x252c47d85cd0d26 0x255c2cc807d1636 0x16542cb8e770c2a)) (q (w 0x23ee06380ea8c2b 0x133c26b890f1062 0x1b4c3cc86151262 0x1cac3978733138e) (w 0x12547298251054a 0xa242cd85950d02 0x270a2cac95f12c6 0xa244b146159502))) (q (q (w 0x8dc45d825f0c2a 0x1a4a2cac89f0b2a 0xa246aa89bd0fda 0x252c2e6883189da) (w 0x255c2cc859700fa 0x1a6449889630d2e 0x8dc44f4a818b2a 0x292472e8b10913f)) (q (w 0x7f40cd8dcd0512 0xffc31f864b1cbe 0x16642cd8a811242 0x227c45d89630c8e) (w 0x227c73a4a818b2a 0x2a0448789630512 0x1fdc5a589c29503 0x2be2729c2891ca2)))) (q (q (q (w 0x16642cb857b02c6 0x26f42b58ac29cbb 0x20c42768d551cce 0x252c3288e5f8512) (w 0x165c4b1859900fa 0x29fa73aca8112be 0x18fc0cd8dcd14d2 0x243c73a892107fe)) (q (w 0x227c45d825f1692 0x257c32586470b36 0x165454089630b32 0x166e729894a8337) (w 0x2f3c3f48b4b1cba 0x191c44f88bb04be 0x2a044af89630ca2 0x66c498869d12ae))) (q (q (w 0x15ec2cd490f8b2a 0x227c45d819102ea 0x255c487893f1d02 0x258c0cd89310d3a) (w 0x1654540895f0c8e 0x1a3a0c8c5990b2e 0x66e2e6865119e2 0x2f3c300829f1359)) (q (w 0x1ec44d187c30fe6 0x17342cf87ad0f56 0x3344d745958ca2 0x15345b783268b2f) (w 0x166e18e85fe8b33 0x28f2116c1fd0459 0xaa244fc5a30b42 0x26f43f648bb98de))))))) (q (q (q (q (q (q (w 0xa2451189bb121f 0x199c5088b449243 0x24fe55b8bac9263 0x1fc431187af1bed) (w 0xbcc2e68bad127e 0x252e1628414927f 0x15324abc4ed087d 0x1a324afc55119ca)) (q (w 0x26ba4b1c4f10bae 0x31aa508c0cd058a 0x1eda534c2c5093a 0x1aa438247b78d6e) (w 0x2a060f6806500c2 0x14da55bc28318bd 0x12645314b6f87ce 0x28f2637c5150a32))) (q (q (w 0x19445d64ce58766 0x98c0f482a2975b 0x39d6251851a9cbb 0xcde0228043066d) (w 0x39de0b486bd0ddd 0xa0e14682830df9 0x2f162e68bc51359 0x8ca574c0db15d1)) (q (w 0x2fcc61a4e8182c6 0x3a1630e856e9d07 0x3a1e27789bd0fc1 0x15ba744cc131479) (w 0x28f2745c1c903a2 0x27d2746c28b076a 0x5840c049f5858a 0x6460c8895a9d1f)))) (q (q (q (w 0x29ba4adc26517bd 0x1e1c25d4a6f8d36 0x34c05b46fb8df6 0x2f7e2d58668816f) (w 0x1a3a748c6550cd1 0xc7c39c4e938512 0x10f4076838d004a 0x10541b2897f1a6a)) (q (w 0xd3218fc3f30826 0x50c10f473985de 0x98c5ef4e9584b6 0x3a5e1f2833c97bf) (w 0x1f3a748c2571d21 0x17fa3e7c5930b22 0xd321c7c385071e 0x17543494e998cae))) (q (q (w 0x1cec17782ce9d37 0x12ec3c287870dea 0x12743ab42cf86ca 0x196c60744bb895e) (w 0x1cee31985588deb 0x6723c2c5c102b1 0x644045419d8322 0x1e1e0c88a748117)) (q (w 0x9e253ac191159d 0x64413942798322 0x2b260c88ac884e7 0x2b2a567c1911631) (w 0x6440084acb8322 0x5e0c880168023 0x31f200dc1910035 0x6446484b198322))))) (q (q (q (q (w 0x323e0c88c8e98fb 0x3182648c19119d1 0x6446a64c618322 0x35360c88d6899d3) (w 0x371a2fec1910bf9 0x6446384d698322 0x371e0c88e1e98e3 0x1e3a0c8c191169d)) (q (w 0xa1437e4b4f8022 0x3a7600d875c9c3f 0x3a7e1ec83cd181d 0x4400d80170f05) (w 0x6c00b8b4e9d43 0x5342dc855a969f 0x4400d87528b73 0x3a9612f866e9d47))) (q (q (w 0x3a7600880171d39 0x3a9e129825b0df9 0x22ca754c2651035 0xbd421e4eab819a) (w 0x3abe2a185509d5b 0x1552758c0cd1179 0x17c0774eb38b3e 0x7c40fa819c9d6b)) (q (w 0x1a2275cc1811d6f 0xdc41a041b5836a 0x11fe329847e9d77 0x3af612d81430431) (w 0x1784702828515c9 0x381600b8ea28bc3 0x26ae014825b1355 0x5a2751c4ff1079)))) (q (q (q (w 0x2943c74ebf8392 0x39161638e449d83 0x3b0e05f80cb0d65 0xc7e20a82c5063d) (w 0x26b2762c5d50d1d 0xa8a6fbcdf70c3a 0x17543004ec79862 0x297c2da873a9d93)) (q (w 0x37b66f6857e8e77 0x20d2765c24b0af5 0x217401e4ecd818e 0x3b3e2778852807b) (w 0x1bea768c28f10a5 0x1a646fe4ed386ca 0x3b560a68b289bfb 0x1f6276bc5e50af5))) (q (q (w 0x2e1420a4ed9898a 0x27c421e4b8587e6 0x1a6c1f5853e93e3 0x3b7616586fa9db7) (w 0x3b7e2768d5512fd 0x297a770c7e110a5 0x17040ce4ee38d36 0x3b9e39a87cc9dcb)) (q (w 0x2e12774c717045d 0x67c3004b85818e 0x156c01c8de69dd7 0x17407640398aba) (w 0x8146778c5e9bcf 0x324c5f04cef8cb2 0x317438e8bec9ddb 0x3bbe19b80ee98bb)))))) (q (q (q (q (q (w 0x13ac1d982f913f9 0x17440b2856e9de3 0x39662d28e588ba3 0x6a779cbd71bd9) (w 0x104277ac4c509aa 0x3b9c1534a5794ae 0x34442e58c109def 0xcdc0764c119a32)) (q (w 0x3bee4e788529df3 0x8dc4b682370512 0x31d663a80ee9dfb 0xa9a77dcefb12d9) (w 0x332c77d4eff83ca 0x26664cc843c9997 0x20fa77dc9211185 0x273e77e88c3139e))) (q (q (w 0x273c780c287107d 0xb9456449cf9dfa 0x3b6626a8ed89dfb 0x3c0e2db82d30ac1) (w 0x4a252bc2c514ad 0x64476b4f0581e6 0x18cc32e8f07833a 0x1ec472d822e9e13)) (q (w 0x1e343c0877d1696 0x396e1468ec68efb 0x3b2763c1e51d91 0x3344e74ec980c2) (w 0xd1c1cc83189e17 0x172c2be4f0d8686 0x3c4617988d49e1f 0x1582789c5f519cd)))) (q (q (q (w 0x1f6278ac15305b6 0x26f410d4f1787b2 0xb6c01e8f149e33 0x235c42b403d82a6) (w 0x2ad655a88449e2b 0x2daa78dc62d0ab9 0x34a45f04b6b8e92 0x2a5e54b8cfa97c3)) (q (w 0x220a694c1b30b8d 0x58c1184f1d8816 0x12bc24e8a3c9e3f 0x1ede3db85ae9e43) (w 0xbcc4b9861d072d 0xf1428d4397927e 0x22ee0f588ba92e7 0xf7c29f4f2380ce))) (q (q (w 0x3c9e27f8cfa9e4b 0x186a794c96d10a6 0x3345cf4f2b87b6 0x34ce2368d32973f) (w 0x97c69e8b771329 0x266c4474f2d939e 0x223e42a80eb0d9e 0x273c7968f2f819a)) (q (w 0x273457787e09e5b 0x2bbe14389a0939b 0x24da5cfc4a5173d 0x19046f64a97952e) (w 0x3cce5d488549e63 0x37e617d82f91bf1 0xa9a79ac2ed1e1d 0xee41a64f3783d6))))) (q (q (q (q (w 0x87412d814a9e73 0x3b74209414b8436 0x293c4fb8d6b082a 0x10f401482ce9dbb) (w 0x35ac10e84150826 0x1c7452789f715da 0x7fc1f9822f0e2e 0x7cc0f7819c859f)) (q (w 0xf144f78f369e77 0x105476984129e7b 0x86c4d586be9da7 0x78c52c49ab819a) (w 0xa2476e8ee89e7f 0x7fc1f984fd09ee 0x33f60f58cfc9dbb 0xb3a70fc27f1c3d))) (q (q (w 0x291a167c4f70512 0x2d4c4ca4ee9851e 0x3d0e57788529e83 0xb3a7a2c6211359) (w 0x9e458c42cf9dba 0xee437d4c899912 0xe5e2e683968df7 0x5fc6c5813705d5)) (q (w 0x2e6465d833d02fa 0xb3c7374edd87ca 0xc7858663139e 0x41478d4f0b9e5a) (w 0x3c2c2768e6e820b 0x2bbc42b4f0b939e 0x3c2e4e78f0b1e5b 0x3d1e09c8d8b10f9)))) (q (q (q (w 0x3d261cf83990a75 0x2eca6f5cdeb196d 0x39127a5c2ed02c6 0x172c03e4e45855a) (w 0x3d3e2f1857c9e9b 0x1e162ac87850ab9 0x3d464a1858b12c9 0x3d4e16d81570ab9)) (q (w 0x36c27aac0570afd 0x15fa7abc2db02a6 0xf947174f599d96 0x4400b87589c5f) (w 0x368c45c47598036 0x3d3e1828f4e9b47 0x2b627adc1f70c35 0x16f40ce4ad985a6))) (q (q (w 0x358e2f18d628b7b 0x1b0a2f3c5e70c25 0x2a0c15286c3944e 0x2c0ac4f5d8512) (w 0x196c26586869ebf 0x3cd60b18f349ec3 0x4d27b1cf271079 0x18cc2ac855b1aca)) (q (w 0x3d962da869717a6 0x3a9a7b3c641167d 0x19747724f698d62 0x16fc26f86809dcb) (w 0x3db65608a469ed7 0x37aa7b7c3630b65 0xdc43fd4f718016 0x3dd6096809c9ee7)))))))))) (q (q (q (q (q (q (w 0x9e43428ee50d11 0x3dce7b986809dcb 0x2c3c2c2e50f09 0x17040da8b289eef) (w 0x3d8e7b188a6836b 0x3a9a015c2c70055 0x37243674f7983ca 0x3df626b8ee49ef7)) (q (w 0xe0273fc5cf1cfd 0xb4c26f83dd0102 0x1b0c58843818b7e 0x86a7bfc2a30d87) (w 0x39ce0ff82891ce6 0x314270cc4611c31 0x116c7354c518c8a 0x4de34d81369cd7))) (q (q (w 0x34ca7a3c13f1e8d 0x1a6c7174d338d3a 0xac615888e09c5f 0x165227cc3f909f1) (w 0x1d401e45958b0a 0x23861578e4e807b 0x227a727c58d1cb1 0xabc6fc489f8b1a)) (q (w 0x37e62c78e7e855f 0x36aa5ecce2f17b1 0x162449f4dab82ca 0xe5e2c48396927f) (w 0xd9a677c29119dd 0x1a6c76e4367987e 0xcee682833a987f 0x3d9a067c269019d)))) (q (q (q (w 0x18945a64d058d32 0x173452380e70fee 0x15de2bb883c81cf 0x18125a6c9f71295) (w 0xf547024e2f9ede 0x39fe577884a9cb3 0x211276ecf2d1185 0x19742de4f6f95de)) (q (w 0x9e613c86850d12 0x2d2c2c985910c51 0x7fc73789c3059e 0x3b7c001828907e6) (w 0x3b743318f27107e 0x16f61838340859f 0xb3e7b18237059d 0x3d6a314c06701e1))) (q (q (w 0x13fc7744e6f87d6 0xa244e18ac11dbb 0xb3e1678f289e4f 0x1802794c6330d0d) (w 0xf340084f5b8356 0x324c2b84f6387b2 0x2a1e54386ce9f03 0x28f2361c6c30549)) (q (w 0x31c40d4f838cae 0x27c43128b629f0b 0x2066063881893e3 0x29622bbc577114d) (w 0x1f2438d4f878baa 0x265c3698eee9f13 0x3bbe395872f1336 0x15da7c5c6971645))))) (q (q (q (q (w 0xb3e16780cd139e 0x1bfa4e7c5c518e1 0x38c2638c1e903ca 0xa3c41f4f8d839a) (w 0x2b2c5fe819c9f1f 0x3e4603b812e97fb 0x5c00d80110575 0x3e5631986849f27)) (q (w 0x6160c282531c79 0x19327cbc7e11095 0x245c5b68f9988d6 0x26d40754f9b92da) (w 0x3e7669d821c936b 0x3e1e1418f870df9 0x3e1a7cfc3fb1369 0x20f27c3c25304b6))) (q (q (w 0x262c0754fa1851e 0x87c0a282029317 0x3de47c342039d2a 0x3e8e14182a49f0f) (w 0x1fea7d2c6991b09 0x13647024fa78cb6 0x100c5244fa9898e 0x25e40754fab81aa)) (q (w 0x13bc7d7c5191f5b 0x3ece01b84329f63 0x298a7dac2e30d76 0x3de41534fb78d66) (w 0x3ee61418f79854a 0x2aa26b7c4671add 0x6dc0b04fbb8a8a 0x3efe23c8a629f7b)))) (q (q (q (w 0x3f0626384d90fb1 0x18d432d8c030fb1 0x3f161dc85fe9f87 0x3a3a361c28f0d85) (w 0x3f1e6a48e8f8316 0x335a7e4c6411f49 0x335e15480f103c2 0x1aea7e5c1e90505)) (q (w 0x20927e6c54502a6 0x1bf27e7c4cf09ae 0xaa27e8c25504c2 0x3f127e5c2a51f96) (w 0x386e70d834d0b42 0x3a9a7e2c36d05cd 0x3ee67dc8fcb0306 0x28527e9c3e7068d))) (q (q (w 0x255e4ab8d451e6a 0x1b3c50ac99b1b7d 0x3f244234d4581d6 0x1b3c4cd87e110a6) (w 0x3cd60ff82cf01d6 0x146c17a83650651 0x28f437883b702d2 0xca627284eb0df2)) (q (w 0x96c10f819f0551 0xcdc19488209fab 0x1be437881690002 0x158c7ea89610006) (w 0xa1413f81ff0462 0x7fc3f0884b1386 0x265c3a687330f3a 0x1b5c36c8a4f1336)))))) (q (q (q (q (w 0x3ac36886cf0daa 0x3b82194cd451e6a 0x3ac367899b03fe 0xa7c44f8602866f) (w 0x86c0a58a630bc2 0x10f421f83f909d6 0x1bc40b48001008e 0x1be47cd87c10dd6)) (q (w 0x198c4b089030dfe 0x7fc11882cf0006 0x270c142827f1b7e 0xcdc320884b1faa) (w 0x1f2439987e11e6a 0x1b5c527899b132e 0x3ac36886cf0daa 0x52e19481ff0ac6))) (q (q (w 0x13b44cb89c712ad 0x2d2c3fb869082d3 0xca61438614853f 0x3ac36781691185) (w 0x22bc3208fa51166 0x52e167814b117e 0x7fc367899b1f2d 0x3ac4bc8b1a866f)) (q (w 0x96c0f48e728bc3 0x255e2338da69043 0xad24bcc12d1abd 0xb741ad80170036) (w 0xbd44c64d4585c6 0x13b45794d5f80c2 0xb9c0058ab095e7 0x16d42ba8e210732)))) (q (q (q (w 0x15d60f88ed70b76 0x100c200835b056d 0xc1418682d905a2 0x11ac1a28347085a) (w 0x2f5c09d82b89563 0xcd431c84030afe 0x2ac421684330062 0x212a558c64108d6)) (q (w 0x2d2c57687f71c16 0x8ec7e48dbf0e3a 0x20c45cd8cbe9b4f 0x2b0453c4ee189da) (w 0xa246df8d551e6b 0x369e6d38f9b89da 0x3534644816d0ae9 0x17947c5846b0c82))) (q (q (w 0x15d634b84dd04f2 0x2bb43fb8e0b108d 0xb3c6df871d1696 0x1e447704c899b4e) (w 0x22bc7e488b302d2 0x15d44454d4d859e 0x353445e80b910be 0x3224457823b0296)) (q (w 0xeb46264575859e 0x146428a8e2317e2 0x30c0b48d5f0f22 0x3e2c4ef8575103a) (w 0x22e43318d4d117a 0x3f2445984ed1152 0x52c11d82cf115e 0xc39912)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1445708812404686877),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,1020088284738206932730942390277),(25,66800826099900788803485832),(28,8449626715836416032917),(30,76171182104311845520310405),(44,9076798002144061571207),(57,972890232943943813),(62,1121527164602957921),(65,1035950524204638342),(69,4422080338314117699579800034803847),(71,50583239688212),(83,7342691439533838475398),(89,12081062043),(90,972894631594926228),(91,63475284052849770200481939),(96,572010483016966175),(97,1139537711398379607),(103,1878069769794920477),(114,1753239),(115,38387564205356127059689510),(122,2150128559605231334346751075393563),(123,314470926191642825358326612016),(128,4161241138),(129,9335174021313602404500),(130,74659618942877144232525993),(132,25703202876),(133,86441664509200697687007261),(135,118211661193350),(136,102265387180181),(138,9187518998432538239112),(140,38388006967746293205024816),(153,34714098371530974360876913147404806476809793323014),(154,954875284611965093),(155,1139543211977056432),(163,1315079681447600132),(164,1315106070263595045),(165,1139537711398051860),(172,810742502202318980),(173,92368641007625),(174,1026915284316102788),(175,1026919682362613892),(176,1026919682631049348),(180,1860113648220643415),(185,95668787273862),(189,1062975421308870825),(194,762601289780520574315317575686),(196,1806001728584532012),(200,1040433780048076967),(203,1751936540138848260),(205,38388006967746293205024828),(206,102266259734690),(215,1085498366040055973),(216,9335178524913900683425),(218,9445872502354264948909),(222,15790975927630359339028),(229,170427658133519),(231,8117540287063462060180),(234,128452426897000134244352014),(257,6247244631740855176926266120110086),(263,102266662445202),(278,170436315299878),(282,3210102802481974493222),(290,124826092160020613624643610),(293,131957435981998),(294,1108009767241474203),(313,851279847053607069),(314,9445872508950931742893),(316,77380587593326032367927453),(320,175930249535519),(321,1819524075560099884),(325,175925014814737),(333,191),(334,9335178533710866424028),(335,1400689311288639550),(341,80273342496835),(343,262474421489161483201370275844),(344,32039670540121858879045636),(345,169328817643549),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(359,16979255381),(362,1589821251701473300),(370,954875284611965060),(371,1026932878649892996),(372,1026937276696404100),(373,1026937276964839556),(382,12027664488512367419398),(383,12027736546106405347334),(384,6653437518339196800118881595760708),(394,963883583378350214),(395,1035941177416278150),(396,1035945575865442438),(399,56831393532348856878730955387725955092),(404,4026966047),(409,4169401061505099178054),(411,154496416874549),(413,1153060607123431581),(422,15053020595190753755202),(424,923326993851793540),(426,932334193106534532),(428,986377388634980484),(429,119860593524899),(431,15385052987366054699085),(435,484580867950477526198262923972349360717860),(437,126034501605920164077404172),(446,9335065929974743072916),(448,9335083938325132976273),(455,13577312604388730724423),(458,15237582624165011775561),(459,38387564200847579160395849),(480,1585320401322975249),(510,2150158273189152981948456065581074),(517,981902380739747986),(540,38387564200851427920691238),(544,188022797295683),(552,999917878962077846),(555,1013428127551529110),(575,126035128804232467466305562),(583,170432825565215),(584,990910679573217413),(603,2150173130585465956269840052797468),(605,119688268305299409180672066),(628,1585320401255964703),(633,1585320400517718047),(636,188022595969055),(642,2555846082366163931527589801771038),(643,2555846082063747991168796903096350),(675,15436906723),(699,11275001941),(702,130857387475110),(704,8412688192242479177875),(714,13245334270803194994789),(715,1878047778421571637),(716,267426484283635819374929559620),(717,911158025127214137755302420549),(727,13429734148748914294828),(728,13429788193594314162225),(729,307042076661112988414421516332),(732,1085493419445690537),(734,7674777890300112208007),(737,92367500353631),(738,1080994217999302828),(739,1135039063399170220),(740,1135037413527748780),(744,13208377720715449483311),(750,13503521126143398363182),(751,13503584177088541343790),(752,508960090381426708),(755,9445818463005819134127),(757,131957436235982),(758,131957436235950),(759,131957436039342),(760,131407076245678),(765,106389641581193717739126833),(766,9187519006129790722216),(778,4161241141),(788,153936526999569),(816,138555311210682),(826,169888908492860),(829,2810165),(837,8449581680390435315910),(850,1134976933407924277),(851,170432825442335),(852,1769950938648330244),(853,1787965337157812228),(854,68725651447861),(855,128450877253388956818538501),(856,1823994134176776196),(857,1842008532686258180),(858,959366236768223379),(859,1751958533056086060),(860,15385147558008749203476),(861,1031448573777313925),(862,1769972931565568044),(863,1387155418031472676),(864,9076816018191838306482),(865,4685896366076104794132),(866,1265544484197122068),(867,21763099804354644795244548),(869,77379554490087314904318097),(873,3449113),(875,3514649),(876,3547417),(878,262463237744553761983627837444),(879,572017632325533727),(880,111225344864159682557190192),(882,3514655),(883,3547423),(885,3252517),(888,3252519),(890,1139548708260118654),(891,14499618272979467206722),(892,1783483730447679532),(893,168798831488399070400004514319924462108700),(894,1819512527466643500),(895,1842030525603495980),(896,14942340130748496445506),(899,11252991316006586122306),(901,75264709141078651300274302),(902,154487222845510),(905,115154169283443240294711316),(906,32988906012692),(908,3449143),(911,47834460635165),(912,1878068121400131634),(913,307041168527758110209454997532),(915,3350845),(916,80273342496875),(922,3547457),(923,3187015),(924,1010191111911895880212456988738),(925,9445872508951536042180),(926,3252551),(928,3318087),(929,3318109),(933,38387564200843729929895953),(934,3481929),(935,72845344589573134576918664),(937,92368775725188),(938,1026900988382969956),(939,14610298737421724516418),(940,981897982156275784),(941,954843394345042004),(942,1134987379439861884),(943,80273342496894),(944,1080944183911415920),(948,963850593599782998),(950,4686035991410395021341),(951,3375124),(953,4612100396326377136148),(955,2629640),(957,3449175),(958,33249297426088229769650238),(959,1121515618522431574),(961,1035908187637710950),(962,5132016674573996467982646822371460),(963,77379554463061318557016224),(964,1008886589873487968),(966,1540287703248683081),(967,810728206269186100),(972,3514721),(973,657604719426961424),(976,1032479775865302696979031826500),(977,3449189),(978,3481957),(981,3383655),(983,3449191),(984,3481959),(985,8892362086054467592393),(987,277331515939669825596911108140),(990,77380587593325485431103688),(995,572025877991956511),(996,3481969),(997,69823015329840),(999,227056332455986),(1000,29140279615517),(1001,138548934582325),(1002,8892362091552025682056),(1003,9335065929974743187604),(1004,136354073264332),(1005,562996686222655517),(1007,1031448573240713380),(1008,20804157471),(1013,3137845),(1014,25703202866),(1021,77380587633869427754893516),(1024,9445818463005751771311),(1025,633901773527669425848832401556),(1035,77380587521266241387331744),(1036,89620667342869),(1039,8302007727800557535380),(1040,572019278640160788),(1048,69826371133527),(1056,67405584369311056089612424),(1057,80273342496798),(1068,1139534415213011092),(1070,138554573168781),(1072,257522057164172478927826354196),(1074,8855473082259450224692),(1076,1121518367436087446),(1078,1031445275377049801),(1080,9445872495206566863053),(1085,1026930674659663941),(1087,8302025743298712903840),(1089,9224493560170953719986),(1091,15053034108739421585474),(1095,138546787033108),(1103,279807395833728110513388732462),(1109,98966516506685),(1117,508939744584015880),(1122,1585320401323089951),(1123,77380144799411771899838671),(1124,136905774579814),(1125,42540427933789595742189732397735125202),(1127,13134969048988400787554),(1129,34088887427092),(1130,13208440776058035019846),(1131,32988905857044),(1133,11400641839687277518884),(1134,9076770979996205965462),(1135,9076798003793396162710),(1136,262474119257666047147497807878),(1138,99136086640987943144554504),(1140,136349240836228),(1142,414377899525832712),(1144,31435650392705809278074888),(1149,18791178269),(1159,1725066680080195646),(1168,69827377741911),(1176,309521886043794948981476966473),(1183,38387896287281850478157897),(1189,12544240880419607224340),(1195,8449622216635707891860),(1197,1711436586065502237),(1199,881501563393400308432514744324),(1201,14093884496543895789647),(1208,21475328031),(1209,1585329197751697425),(1210,12618036870511105556559),(1211,76473782579684614330622005),(1212,76473450434700800018325649),(1213,1720444885033271358),(1214,1720444885033271327),(1215,188022797295701),(1216,114860497212369227316109380),(1217,38386973864503724162400276),(1218,3416421),(1219,279807698323500494243930701892),(1220,69824693051423),(1221,51682885550100),(1222,51682885550088),(1223,436896997308620808),(1224,1540284404713701407),(1225,1387155418501308469),(1226,169330495422517),(1227,3383639),(1228,31435281412784490321313800),(1229,3383607),(1230,2547993),(1231,4161183764),(1232,5704761397),(1233,3416445),(1234,4612194978516762697788),(1235,4612235516962065334364),(1236,7564052382712138514580),(1237,6247229771624791181390490921746438),(1238,14093884496544566927422),(1239,15384967400829514850324),(1240,66498963579883003948712076),(1241,11879637126),(1242,51682885648404),(1243,20804755518),(1244,27717001310),(1245,188574767759422),(1246,188022797295667),(1247,188022327394355),(1248,1720444883154198590),(1249,20804255797),(1250,7895593806104547966996),(1251,3383679),(1252,3137917),(1253,6936791021115222950025),(1254,391859901523443743),(1255,5132043909859618804046894355202205),(1256,7969952822025367224453),(1257,7969952822025367494789),(1258,309521886228302930912586989648),(1259,1387141674136125469),(1260,169330361147421),(1261,1153060609405583580),(1262,13208364209916567396422),(1263,977380080823631924),(1264,563017030878871612),(1265,12950091770787864870978),(1266,2293897),(1267,4686036005155297280092),(1268,210562987049040),(1269,3121461),(1270,1873550777609060432),(1271,176478126587984),(1272,3837386685927465205798),(1273,2548021),(1274,107598235323379625314820132),(1275,3416405),(1276,129757741736132),(1277,2941237),(1278,436900846740570182),(1279,3579082728199984545812),(1280,1589840494832894014),(1281,3137895),(1282,9076838540038265970854),(1283,2892097),(1284,2629941),(1285,1724931989905834064),(1286,8523368657784919367830),(1287,1720444885033402462),(1288,15385039467770274086965),(1289,25692699239112873404039188),(1290,27717001269),(1291,7933005284632488460420),(1292,572024229395562527),(1293,4685968444013859700798),(1294,8302007727800893153481),(1295,1720444885033402430),(1296,210015244730462),(1297,210015244755038),(1298,77380587521269540660617424),(1299,3137857),(1300,69825297104944),(1301,572025877991653407),(1302,572024230267830320),(1303,2629943),(1304,169330495365156),(1305,136905774579798),(1306,14130714927699797540944),(1307,9445872508951536042172),(1308,20871364656),(1309,13171484234767120597040),(1310,262470492037476332793191841836),(1311,4026925064),(1312,1013430876867567764),(1313,115465033918152339079348286),(1314,9445872513898734067869),(1315,14093884491596093440062),(1316,9335025395928627650708),(1317,32988906012701),(1318,972890232944377992),(1319,3416373),(1320,9445872508949925167261),(1321,3557179421),(1322,1878069770868924493),(1323,267426484283635825972804730953),(1324,572017632124321840),(1325,20737130544),(1326,3514709),(1327,9445872513900143747292),(1328,1153060607593250925),(1329,123314603042287727034376258),(1330,9335052421375286984858),(1331,77380587521269540660576461),(1332,12544348975607361216585),(1333,1531270607113969684),(1334,940942028867029693286547226677),(1335,9335178533710127866013),(1336,131407076188334),(1337,9445818464105330745541),(1338,76171182104325592368906373),(1339,4686036006804967112752),(1340,14094852773211955454014),(1341,8412616116498780954676),(1342,15385147574503101579341),(1343,69827377725500),(1344,2271810634803806764752605657825289),(1345,69823015305254),(1346,1715904446934171668),(1347,18858000422),(1348,2695176),(1349,4612235510911798231069),(1350,3121509),(1351,1391681012522254396),(1352,14020097521897922011165),(1353,136903426220116),(1354,9076816019291618558130),(1355,9298167887641705095188),(1356,7969952819276588228756),(1357,1387154318989631508),(1358,138555311251631),(1359,4686035995257209241638),(1360,170432825540646),(1361,8449559153044570308740),(1362,572025878327312444),(1363,153935184723973),(1364,1031448573777617060),(1365,9076816018191502762162),(1366,1400688211777126460),(1367,2271904730338006202848682145497134),(1368,75264155657681749908463764),(1369,20871348255),(1370,7379269655361812578376),(1371,210015244632123),(1372,175930383663135),(1373,3449161),(1374,31435650401713008532815880),(1375,31435650392705809278091272),(1376,3137847),(1377,4686022485557972975654),(1378,111225344864159682825683021),(1379,1720545490481430559),(1380,9298240002969432588484),(1381,1139514621721690274),(1382,4612235510914550038588),(1383,77380550699847784177729740),(1384,169328817643556),(1385,140754200223957),(1386,7708197100478707265419444872511524),(1387,572010485298987070),(1388,1139536614974398665),(1389,21475876912),(1390,1139536614974398628),(1391,34155733486841473700233236),(1392,227057674731558),(1393,108210298332288151586324518),(1394,170428463489062),(1395,4686022487209388245054),(1396,8449599696438547423365),(1397,13134568226422340083780),(1398,3514711),(1399,5704687647),(1400,8892344072204908527752),(1401,1855552871975321687),(1402,188572754493532),(1403,3579091739247999860806),(1404,170432825565222),(1405,9335160511064878760114),(1406,1711437685778513980),(1407,4686035998005317124127),(1408,1387199398496583700),(1409,4612172460519632535612),(1410,1531305793096949828),(1411,77682228675858689999601820),(1412,23689936956),(1413,169333179981877),(1414,563017030140674077),(1415,279256165802983460),(1416,279256165802983444),(1417,68723637919764),(1418,68725181497397),(1419,2547732),(1420,5192923330552536308345291025121442),(1421,1585329197751697481),(1422,1032255),(1423,13208332683068834390054),(1424,170980367065158),(1425,140754200355032),(1426,563017030878797872),(1427,14020088513050473963612),(1428,1139536614974136484),(1429,423386199231971366),(1430,9076811516241478590614),(1431,1441214010481057852),(1432,170979897262150),(1433,314474553079800153585719427120),(1434,972894631594008597),(1435,1121515618522431560),(1436,1711436586065731629),(1437,4161142822),(1438,9335065929974743187652),(1439,1153058410315129033),(1440,1585329197751713809),(1441,114860497212360430753120276),(1442,12544240884268099321929),(1443,98966516178965),(1444,68725986992181),(1445,3547447),(1446,15385039467770878173204),(1447,981897982156111924),(1448,37783433354932895502188564),(1449,3547445),(1450,1711498158918287452),(1451,3023129),(1452,16711590014),(1453,1711436585126035539),(1454,940942028867007175288410374204),(1455,4169450606599229636625),(1456,31435650392705809278091332),(1457,391858252256002086),(1458,20871020552),(1459,8523522101),(1460,16711139380),(1461,125732454658992389506015302),(1462,1157562001888608368),(1463,68010268698602296885641361),(1464,4161060872),(1465,138555176689788),(1466,136900540088372),(1467,2531609),(1468,125909249663140),(1469,69822344200230),(1470,990910679572062229),(1471,22078980104),(1472,1013431426488451100),(1473,4026925076),(1474,47834460618781),(1475,50583239802900),(1476,75264118746180302954217619),(1477,175930249445405),(1478,3800443658184346378260),(1479,2629913),(1480,2629652),(1481,4161142804),(1482,117653516230709),(1483,136904231526496),(1484,8892344072204908544136),(1485,12987016795678822875185),(1486,20804059167),(1487,563003285574426677),(1488,136903560437846),(1489,13134568226422339821604),(1490,8523137032),(1491,8523404687681584226503),(1492,12618144960200697258015),(1493,15237506058024617959494),(1494,14093884498193834369118),(1495,1531292598487629853),(1496,77380144799408473029337248),(1497,1121523316177813670),(1498,74357239914028594649227462),(1499,9076811514592278274246),(1500,9076770979995400183955),(1501,1062975421308764229),(1502,3837283095438648573960),(1503,314470321470415540720478142508),(1504,1010197459362789713817104908354),(1505,1720444885033213983),(1506,945894393560867997995703517246),(1507,77380587521266241387438240),(1508,63140865368410444705342629295335899156),(1509,2924825),(1510,77379554476576516559077533),(1511,14020088513050473963580),(1512,881445952805698026144964837385),(1513,9445872513900143747260),(1514,8855473099851636269140),(1515,1108012517093875847),(1516,626470505961037424157638836400),(1517,9445818464106471563440),(1518,8302021240249378193558),(1519,1711436586065633325),(1520,314473646274736963223181312038),(1521,8523368653936024158343),(1522,72846082459336082153635976),(1523,572010485097603134),(1524,7969925795479666851976),(1525,1108016365720871110),(1526,20804255763),(1527,1531277205727518788),(1529,1585336894333083733),(1530,18791178259),(1531,1080994217999442092),(1532,20804427838),(1533,50583239639060),(1534,77380587498728999716487330),(1535,1720444884026662943),(1536,65289669037080275546341511),(1537,9335025395928628043977),(1538,8117540287063797440645),(1539,1823994134915096582),(1540,136352931848208),(1541,7261716721353962852079567725461605),(1542,1720545490481061935),(1543,119860593524862),(1544,7464543298107294409687738402742352),(1545,1585329197751640141),(1546,7932996253789706584092),(1547,136347965464671),(1548,1080994217999245484),(1549,4686022485557972819994),(1550,194072325898302),(1551,107599010140684363347304516),(1552,1585335794821406800),(1553,208924121587772),(1554,14020097521898996146236),(1555,990910679573217301),(1556,208915598762076),(1557,990910129817329812),(1558,8117535783463566090397),(1559,208915598639163),(1560,1720444884831576111),(1561,18791702536),(1562,307042983687519092713074475052),(1563,307042983687519092713074475057),(1564,2271892346101135253292025345753104),(1565,8523395679932775022793),(1566,9076798001594171465878),(1567,5132046385135418986504954857439401),(1568,1139542110049312935),(1569,20804149295),(1570,1711543788650594349),(1571,108210667240147478123102255),(1572,108211847831768195333365839),(1573,13134568226422474448964),(1574,20605184100368234123130393486312914948),(1575,77380587498732848476881044),(1576,1071983720276877513),(1577,990910129817288852),(1578,21476384830),(1579,175930384293947),(1580,108312969494662),(1581,1040449725718405270),(1582,4160913427),(1583,1720444884026376251),(1584,65894390187793823386845316),(1585,2271899778577775274351287710793772),(1586,15053047628335000698926),(1587,981902380337037398),(1588,1711471770773463132),(1589,1531274456948449348),(1590,4161241108),(1591,1010265462141191375150966882370),(1592,1842034377115516977),(1593,3547144),(1594,468418346611146760),(1595,1860056473280430142),(1596,309519165813126866775161995317),(1597,1040453574143418569),(1598,564566552341255224669725327508),(1599,8523368657784785150088),(1600,1117025213370474697),(1601,68916741670855888258367620),(1602,1117003218305491076),(1603,138546787393631),(1605,9076798002144061571218),(1606,11363649242107861958661),(1607,8412697195593711812805),(1608,4564077015301645584507787325751447),(1609,2941239),(1610,197366498344998),(1611,122408425186410819356295234),(1612,25703202835),(1613,119688342092277903713206338),(1614,4685909895568832315421),(1615,1121517267924459668),(1616,123160269275341),(1617,2550390792),(1618,9335174030109158318237),(1619,1585335794821480533),(1620,959366236432547868),(1621,1080983771162443888),(1622,9334867750697129189524),(1623,7859209291242790887558),(1624,968391031363379333),(1625,68916741666347340694356100),(1626,237501021913168),(1627,9076838540037124849798),(1628,4990007617582793537149608108097598),(1629,972891882211819653),(1630,68916741666351189388239046),(1631,69825498636336),(1632,7969952822025031950483),(1633,138555311235258),(1634,69823657410009289765077124),(1635,131957436063918),(1636,18791079943),(1637,16643711061),(1638,20804427807),(1639,1067478469435760772),(1640,12027664488512367419431),(1641,123314344747336099095494722),(1642,157236471259150),(1643,96724396507051218822463508),(1644,170431214927919),(1645,170431214927879),(1646,51509735027119074660946957828498800644),(1647,13208337187768711651407),(1648,175930249560117),(1649,175925887344657),(1650,18777495616067495222851165422361100332),(1651,1711436586065690677),(1652,9187519004480523280552),(1653,1585320401457192977),(1654,77379554490087314904653984),(1655,572017632392921147),(1656,14130768977492731273276),(1657,436900847076171858),(1658,1715924790651093072),(1659,188024743510103),(1660,13135149190774271000644),(1661,51682885672980),(1662,13577312604388730871825),(1663,436899747228958751),(1664,4169428084752130842655),(1665,4990042280206309504225034221305990),(1666,1139547610426384585),(1667,13208377720165357969481),(1668,14093884491596093464607),(1669,1085493419445756077),(1670,1585320400987488287),(1671,129757876101284),(1672,129757876101316),(1673,9076770979996407218326),(1674,1121515618656649288),(1675,959366237707739270),(1676,1121527164602982497),(1677,9187518998432739565764),(1678,314473646385435442613838397520),(1679,71637267500358471861739718),(1680,8449599696438547857609),(1681,8449622216635707965641),(1682,9445872506202488479932),(1683,9445818463006959935664),(1684,1135039063399170225),(1685,12544240884268099248148),(1686,13134590746619634556964),(1687,436900847076204631),(1688,68725987041367),(1689,9187564039927510933664),(1690,1531276106215890964),(1691,9224480049372071608498),(1692,169328817643540),(1693,2531348),(1694,18791178293),(1695,1153060607526084765),(1696,53332018757661),(1697,3547156),(1698,1031444175731146949),(1699,981901280825409620),(1700,131957436039345),(1701,18790916125),(1703,21475229727),(1704,36875853429412795251048468),(1705,1531277205324726301),(1706,188574767784023),(1707,1008926177124515936),(1708,77380144799411771899830473),(1709,8117540287063193264261),(1710,1153058410315129047),(1712,1121518367436087431),(1713,9076883578784056991945),(1714,1153060606586691772),(1715,1071983720075550921),(1716,1013429776953188487),(1717,1387155418031472669),(1718,72241804197143180798927044),(1719,77379554481078465979482257),(1720,8449581680390569533588),(1721,74357793383910848532627591),(1722,8523368657784315347080),(1723,9335178530960543547549),(1724,995412079304810661),(1725,2547999),(1726,1544801748974714930),(1727,51680402202650),(1728,170428396429350),(1729,140754200223945),(1730,1153058410315129045),(1731,136905372737751),(1732,9187519004481194483847),(1733,1139543212245663908),(1734,9076770979996205637767),(1735,72544367693433017367642248),(1736,1062975421308969141),(1737,140754200232147),(1738,9335137999112780685444),(1739,18791079953),(1740,1387190602873348146),(1741,1139528917520589001),(1742,8892303534860459868296),(1743,1130525566757953671),(1744,423372453188984858),(1745,15385395272484083482706),(1746,68010268698602297154412704),(1748,990910679572709523),(1749,13209264929842041069615),(1750,8449581680389965119635),(1751,8117288054694580748349),(1752,127008962543780),(1753,1139534415481462938),(1754,8707894651362471149736),(1755,37783101282034714921214012),(1756,1071983719337238694),(1757,140754200232151),(1758,20804788274),(1759,20804788277),(1760,13577312605488242302993),(1761,1135039063399170237),(1762,76473745654667421699965096),(1763,1013429776952729733),(1764,227055460081726),(1765,9335133486711153532949),(1766,12483715221),(1767,17614238560735380151456110419145769004),(1768,1720563082667499607),(1769,563017030140936221),(1770,188029843783767),(1771,107598235323386772274618404),(1772,12684083220),(1773,1139536614974202029),(1774,1031442526463664276),(1775,9445746396616225054880),(1776,1031441426817818788),(1777,238052790648870),(1778,170982581944430),(1779,18791604244),(1780,14093884498193632993367),(1781,609138741169542762574323712134),(1782,74357461319992925010313350),(1783,8449599694789079015572),(1784,9076838540037326184583),(1785,175930383761439),(1786,1031448573509214404),(1787,63477898215838766420811390550945636414),(1788,279808000370424893023302664236),(1789,131957302001805),(1790,9335178538108174434461),(1791,77380144799410671918325920),(1792,193528073035870),(1793,77380144799411771899814089),(1794,119860593524904),(1795,14362091615),(1796,1116978477884252253),(1798,9335178530961348853917),(1799,77380144799411770892746909),(1800,1139534415213011140),(1801,1711436586065559597),(1802,999917878961823879),(1803,999917878961578119),(1804,1040455223679312073),(1805,37272551695187691657453164375678201947836954255426),(1806,2576128491667288936085707345477676),(1807,222108462866476),(1808,1022438075987951764),(1809,193520556818509),(1810,1139547611433148632),(1811,1139547611097399511),(1812,7859069666459330330756),(1813,1080990362929848399),(1814,7969952817077363474565),(1815,4103505915361204218941152709762555478542778412),(1816,30830043577577798159613956),(1817,12876304794493026664514),(1818,20605184100368234344513846969725632540),(1819,954848888547090453),(1820,116558701961237),(1821,4503229787095005882048728666259588),(1822,6247229765882061438279230744051718),(1823,1040455773166313607),(1824,119687567288493311217205314),(1825,4026941471),(1826,262470492295739760873408970758),(1827,8117526774614708363397),(1828,1022421581635739802),(1829,71335072983978957992427717),(1830,1108016365720846471),(1831,309519165997544756919495245870),(1832,14093884498193834369086),(1833,572025879736934453),(1834,519972560685230346670207241320874834755615),(1835,29058301960),(1836,8302016732800721682577),(1837,14094753694022032130095),(1838,1441220607819104301),(1839,572024229798355031),(1840,616566079173800146065191190732),(1841,95668787273879),(1842,815249400095998013),(1843,69825498636358),(1844,1540401502702059582),(1845,1139534415213011077),(1846,21542453301),(1847,9445818463006959673489),(1848,1842030525804879918),(1849,571990141582049300),(1850,1585320400853270605),(1851,32040297616812779986280454),(1852,8117540287062857916573),(1853,1711436585126027349),(1854,8892344070555641102472),(1855,123151745458229),(1856,20805115966),(1857,479138676634410564464328488649847200038956),(1858,13208422760010325221414),(1859,1540401503373287455),(1860,479136350120297424051801881389140933984300),(1861,13208337187768711503919),(1862,435579043897361968613270922093486078681105),(1863,564555066070058200467288162436),(1864,208915598770235),(1865,210015244730478),(1866,1387164214124453908),(1867,8892344072204908544196),(1868,123315119627687931564097602),(1869,14093884491595489198127),(1870,1135026966690889852),(1871,1013429776953188478),(1872,1035947774888738918),(1873,92367500337239),(1874,1711436585126035509),(1875,1819512527668027438),(1876,92369446740029),(1877,1008905279020638229),(1878,1540278906820042759),(1879,13134550211474074664996),(1880,1080962874132307989),(1881,107599010140684363212816420),(1882,18790621191),(1883,1085469776657326242),(1884,72844643581776435227148424),(1885,8744680039376146169992),(1886,1387164214124494893),(1887,1324114369768120326),(1888,6641507992001781465140),(1889,1842018981268070406),(1890,14093884496544566591535),(1891,13577375657532561621039),(1892,153936526999559),(1893,74357793383910846921818278),(1894,136349911523349),(1895,136345952182359),(1896,16644038719),(1897,462804624196584106184806590227570263031828),(1898,1139536614974136489),(1899,9076883578784056729766),(1900,1117016417478754461),(1901,76473450434699700238286993),(1902,14093884491596093382687),(1903,69825498636373),(1905,9335178533710396661980),(1906,77380587539282836839481501),(1907,3023169),(1908,14093884491596093440031),(1909,111225344864161882049978405),(1910,11474370266987869544486),(1911,21542658055),(1912,508963389251969103),(1913,74357461319992925010313353),(1914,1013431426018943123),(1915,24763678768),(1916,12618969216239284682759),(1917,810716658712371252),(1918,623994323798635252136325742724),(1919,175929444253743),(1920,12080111668),(1921,1085493418036633764),(1922,1288114711887855647),(1923,609139345632452554493869236386),(1924,626473529050466815860102471842),(1925,92915846799445),(1926,69521204585161854402232454),(1927,127006881923183),(1928,108203546837467422882717769),(1929,114852565098909483380678705),(1930,69273259515924),(1931,9150598490336890831049),(1932,103374521194786397276774420),(1933,135805055565988),(1934,5071218964876397398796687138766994),(1935,20805115954),(1936,2535563671855448907461402672087084),(1937,508946894093975569),(1938,77380144799410672119685280),(1939,4685981958110806712351),(1940,1139540463332327612),(1941,9445818463005617758384),(1942,8456413237),(1943,138546787295285),(1944,75264155684703896891342982),(1945,103372455308089273361293385),(1946,12618973635726742839358),(1947,175929444253713),(1948,1010193228122389529720215117890),(1949,837766848812695697),(1950,508960090515554321),(1951,4685968442362444505105),(1952,238049972158517),(1953,16643694645),(1954,14093884491596093177907),(1955,139103590178928),(1956,9445746396615621009568),(1957,1121523316176773159),(1958,1121523315975774305),(1959,1085494517682479270),(1960,1117024664284897353),(1961,1031448572972146821),(1962,9076838540037124710535),(1963,1040457421494231173),(1964,9076879075184429351078),(1965,111225344864159680141066285),(1966,69825297088550),(1967,810742502202318983),(1968,1139540462795194525),(1969,1013429776953188485),(1970,76473745654667421163258044),(1971,1153058409308496073),(1972,262463237855265752722788368388),(1973,9445872513899338244253),(1974,11474446833129337110590),(1975,109956867620917),(1976,609138741169542762574323712133),(1977,77380587633869427754893521),(1978,68009751991577410062631048),(1979,5132016674573996467982646822371463),(1980,14906410425567597281333),(1981,154487692648510),(1982,77380587539285585618550941),(1983,38386863039906499495591956),(1984,11474343244840013709350),(1985,2576170584952838601561957374214188),(1986,92369446412309),(1987,122106193763037307189305397),(1988,3023159),(1989,1139547611097522392),(1990,33551454927356013437829124),(1991,98964569841716),(1992,905316444639821961),(1993,124809201172684),(1994,1153060608063275196),(1995,170439335477298),(1996,1153058410315030729),(1997,69825498636341),(1998,29140413874196),(1999,51682885140499),(2000,11275329599),(2001,14906410433264178659372),(2002,1139547611433017557),(2003,77380587588826833874542796),(2004,1139532216055480488),(2005,1139529467276009619),(2006,2891796),(2007,53332622835732),(2008,436896997979709460),(2009,8117540287062857785477),(2010,8449626720235536687237),(2011,2292174757820739162940198124306436),(2012,14906410433264648798261),(2013,1040457422299799716),(2014,1067478468093321348),(2015,1010193228122421061514877747227),(2016,1139547059999383758),(2017,76473819473161766634635465),(2018,1026935627428962436),(2019,39881687934005673171805183348067860612),(2020,1139547610426384597),(2021,14906410433264648798268),(2022,1040457422299537541),(2023,1139534415614607388),(2024,1819512527667970077),(2025,8302007721202883371144),(2026,1441321209106374676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b22bac0611c61 0x7fc7cb4bf18186 0xe146264c899696 0x3bc28c8e23008a) (w 0x215c4c884f9118a 0x10d44b088ef1c0e 0x13e636b8aed0f32 0x215c27c871d0fc1)) (q (w 0x30c331893903fe 0x52c5f88fc90192 0x13e63f088468297 0x30c167814b122d) (w 0x131c26c8b4e8297 0x30c0a588c297e3 0x35361fc843a8187 0xfec21d4d5f89ee))) (q (q (w 0x382e0f587fc9b4f 0xe7400b4e319142 0x1bfc6324ee186da 0x3e5e1738b3c98cb) (w 0x351a5ddc59d1775 0x97440b8fcf1bbe 0x27e46b84fd784a2 0x10aa4fcc5b505ae)) (q (w 0x3f6e2638fd98802 0x26d43688a4f13b1 0x34e24dac0c51a96 0x292a7eec0eb16ee) (w 0x265c78c4a4b83fe 0x3ac36886cf149e 0xa5c59089c29e33 0x266c4cb8e869643)))) (q (q (q (w 0x203c03388fe9d0f 0x81c0508d7e9fbf 0x1244667842a8143 0x18cc5e94fe18d02) (w 0x18bc3248fe097a7 0x2a2419646498c56 0x294e0ff8a529513 0x297c39d865b1a89)) (q (w 0x351432d8a5e8e77 0x346468885e30846 0x3e027f0cf8b0b6a 0x3e065b182310c46) (w 0x204a78fcf1f0afd 0x189c7c04fe380ce 0x18d421549f193e2 0x131c26c8d569f03))) (q (q (w 0x3adc400819c9fcb 0x16d4319865d1daa 0x2c8627f8b209003 0x3ade26784911f2d) (w 0x1b727cbc8010e75 0x1bd43fd46dd840a 0x5c418885828deb 0xf3429a4fe78bd2)) (q (w 0x3827f5c4671fd3 0xf6429a4fed814a 0xcdc0754fef88ce 0x18cc6c84337818a) (w 0x16d452f8a371b8a 0x371631a8eb69b23 0x371278cc4e31e31 0x3fc62678f7310e2))))) (q (q (q (q (w 0x297c7f9c62b1f49 0x364c0814ff5899e 0xd6c15c4ff788d2 0x133c7f986849ff3) (w 0xa1c7bd80ea9fe7 0x22442c4889a9ef7 0x9d45fe4ffb9142 0x3ffe255851a9ffb)) (q (w 0x243c53c5001876e 0x2312487c2971376 0xe5a53cce870f22 0x1a121cbc93f0c3e) (w 0xc1c1a1493f9f02 0x400e143883c9f03 0xaa415281e91c3d 0x401e1dd8ffea00b))) (q (q (w 0x2772719ce330979 0x1772804c5cf05f2 0x298a0e8c68d03a2 0x402e28c85150936) (w 0x1a4a806c3b70699 0xa1477f500f8532 0x3bfe38090051fa2 0x3c7a808cfd12009)) (q (w 0x401c77f4f1f85da 0x32405e86b2a027 0x1464190843ea02b 0x3132190d0011c82) (w 0x388c21f83850936 0x3ffa80bc5190a2a 0x1a480b8e41077a 0x1aac35486c90642)))) (q (q (q (w 0x1bca034c0210176 0xb5c1a043218e82 0x188c21b856c8683 0x1a41fd8008886f) (w 0x10ec21f8021008a 0x1a622080ef01d6 0x1552220c0290a99 0x1a2364c023004a)) (q (w 0x30744dd86cf0b1e 0x13b414481691062 0x3ffe00882b880d3 0x405e09c813f1551) (w 0xe5a80cc6b11fa1 0x301c7e8501b89c6 0xd1c027833ca03b 0x243e27f890ea03f))) (q (q (w 0x1ac2810cbf90f19 0x3e7a66dce1f19b6 0xf6c0084f9f817a 0xbec21f5023879e) (w 0x3ac6039010a04b 0x2dbe0968b6ea04f 0x3d1c2678f971dc5 0x37da7cbc69b0be6)) (q (w 0x37de2e687ab138e 0x612814cde11a45 0x5f41a341858402 0x7947178ec6a057) (w 0x18bc6f84e2f8306 0x377c37a4df18c72 0x6547fe46f5978e 0x8a40c04bc78332)))))) (q (q (q (q (q (w 0x40b62ab822a9ffb 0x1c0a817c1d90301 0x40c60f687038d6e 0x1932819c6991145) (w 0x399c45350358c92 0x8ba81bc2f3112e 0x10de31384371926 0x33da81bd0371135)) (q (w 0x33de2768e5f1aaa 0x3e9272fd0371121 0x133c45190378c92 0x397e72f90331cbe) (w 0xb3c331821100d1 0x229c44b8e5f0186 0x944060883c80d3 0x1a47e48e5ea067))) (q (q (w 0x397e6b285c480d3 0x1a42034c0691145 0x1e82148c6590522 0x278232cc58b058a) (w 0x116c22747a184be 0x178c5f5503987fe 0x40f64e48ce6a077 0x104a3d0c28f0f41)) (q (w 0x1a5c7f04a9b9536 0x12b41348acc9fc3 0xf6c2f881aea07f 0x259a0d7c18b069e) (w 0x1a3a820c9370d3a 0x2d4c4e387e91e26 0x7fc10d8e730e12 0x268c3374f138ca2)))) (q (q (q (w 0x410e44c872d0b3e 0x2f826dbc4ad1b6d 0x5ca5f0c29502ca 0x41162bd857900b6) (w 0x1b5c52e8aed063d 0x44c07f431f87e6 0x1a14823c0ad048e 0xd5c3de83eca093)) (q (w 0x348c7b9504b86a6 0x130c32d904b07ca 0x18a27b9c9130802 0xb142c38c4b1796) (w 0x202448e891b018e 0x3b8c713882711ea 0xd4c1ab83ed1f16 0x196c26186810b3a))) (q (q (w 0xa9c77386029dc7 0x24742e681eb0512 0x190c51989231012 0xeac7b383e5167e) (w 0x2412301c6810b3a 0xfb47718e272096 0x130c1a983570c06 0x66407f4ee38cb6)) (q (w 0x114400983169ecf 0x1a14123904701fe 0x36cc0898684a08f 0x412e261865b0a72) (w 0x411c322904911bd 0x130c29c865b06ae 0x124a823d04b1b66 0x412629c81131b26))))) (q (q (q (q (w 0x37ca771c3eb1dc5 0x17342ff87cd0e6a 0x2c8c48e89290b12 0x16748248ee31246) (w 0x23d4342868104a2 0x196c82389251092 0xb3c26185350756 0x180e1f386029dc7)) (q (w 0x1a14089c113025d 0xf9c30189251b66 0x14d429c865b1dc6 0x442301c2cf0986) (w 0x10043eb8493048e 0x290a088c4c30cb6 0x1b8c372877b0fea 0xa5c27f82f30252))) (q (q (w 0x124c48b890b01e6 0x244c326862f0c82 0x444423890511e6 0x14e432d90470d0a) (w 0x124a088c6030986 0x4441f385390226 0x196c26186850a6a 0x18bc59f8f728227)) (q (w 0x14d408883e70226 0x18fa088c6030986 0x215a089c13d027e 0x647b3460392e2) (w 0x22bc16788b08faf 0x201c03388f29487 0x3b8e181844e9b67 0x312a7b3c50b1fd1)))) (q (q (q (w 0xb146254f73930a 0x411e16788949fd3 0x3b8e28584611dc5 0x2baa824ccbb0571) (w 0x261434484150b3a 0x56c4484aeb93ee 0x11842858ceca097 0xad46308e9699db)) (q (w 0x5c00d80111956 0x411c4494cab88c2 0x319c1678d46a08f 0xe6400b8316a09b) (w 0xd6c15a8e10a09f 0x371c6a380170036 0x142c3654dc787c2 0x414628481108d97))) (q (q (w 0x414e27885d30d25 0x32c07880250831 0x1e4c4fb879d0db2 0x415616b8560804b) (w 0xaca82bc2691495 0x8407542b384d2 0xbec4f8505981de 0x4164359505b82ce)) (q (w 0x1cbc4cd86d317da 0x35ec5ce505d8e56 0x24020804319aa 0x28482c80ef194e) (w 0x3a1c7bd86cf0f22 0x19045f5404189de 0x3514266842a97d7 0x417e657842c9af7))))))) (q (q (q (q (q (q (w 0x113a520c0dd1481 0x113a830c6310c7a 0x2b12831c2b70572 0x13b41cb4ac58776) (w 0x31de63b872aa0cb 0x211a833c25d0181 0x41ae12f90698182 0x393a836c25f0181)) (q (w 0xcca32ac6550ca6 0x27643c6433385e6 0x1b443678a4f132e 0x15fa3c6c0c501d6) (w 0xc24837c13b027e 0x2c8a838c86f0c8a 0x1cf437c50738d3a 0x41de143883aa0eb))) (q (q (w 0x343a83ccf0b0ea5 0x643a9507b8b6a 0x37b283ec015001e 0x37b609f813b002a) (w 0x20ea281c9e30a05 0xa3c41d49e389ea 0x10cc24a866ea0ff 0x4fc09c855aa103)) (q (w 0xaf42a59080a107 0x337c17883268a97 0xb4c2df855ea103 0x157a842c13f0272) (w 0x157e09f81390b6a 0x2de26d2c4d51b49 0x1b825bcc13f0272 0x2de42e346e19dee)))) (q (q (q (w 0x3c4744ef78ab6 0x2222843c0150032 0x4ec2bd49e393c6 0x1a4c4445089827e) (w 0x422632090890b96 0x42243c18a471111 0x278c28c8791138e 0xefc00a800f0032)) (q (w 0x8dc3a949e39102 0x5400780192113 0x3382846c85f2117 0x41dc4f14e6d9cda) (w 0x4e40c68ef693c7 0x19644f64ef7827e 0x144a4f6c3bf094a 0x38421742d585aa))) (q (q (w 0x217c654822aa11f 0xafc2d289809953 0x11660718458a123 0x217a849c5cd0dbd) (w 0x2e40668819195a 0x15b240cc139027a 0x421a656c56f19a2 0x236c3344cd1a116)) (q (w 0x97c0a28713043e 0x1d54668878f0192 0x642f986631dee 0x3c2389c015001e) (w 0x1c443d286d70d92 0x3240a2821f0e1e 0x1b4466b885a8e1f 0x21ac15e89af0e5a))))) (q (q (q (q (w 0x1c3c43a8aa90aba 0x32409f813b0272 0x1e4c7178e888e1f 0x1dc44fb83830f92) (w 0xfc4202841506b6 0x41fc2e6811317ce 0x1e0c32688890ce2 0x1da483884650c86)) (q (w 0x157443582bd059e 0x21d48428aa90ab6 0x4e400a800f0032 0x219c43c8863027e) (w 0x21d6843888513c6 0x1ea45a981ff1919 0x3232364c0c90d92 0x51452789851746))) (q (q (w 0x1b4436480f091b7 0x94c12d887511b6 0x1c4c4f188670e1e 0x360c3b446c98192) (w 0x1c3e554886b059e 0x1b2684386c92119 0x221477b859f0ea9 0x5400780190be6)) (q (w 0x7fc69d8c8c8e27 0x1e3c84187550192 0x64364859d19a2 0x41c2364c015001e) (w 0x6438748758186 0x4fc09c8015001e 0x1b644f281808e1f 0x19a459287e903c2)))) (q (q (q (w 0x1e6a46dc13b0272 0x7840f5818100ee 0x4e400a800f0032 0x194444449af8276) (w 0x216c11b878f11b6 0x3c8438713110a 0x4232389c019002a 0x1c4e442871304be)) (q (w 0x28e411748dba10e 0x219c4d7885a9473 0x326c4444ba393c6 0x1aac00490072016) (w 0x28e482e8bed03fe 0x3ac07780431032 0x266c36987990466 0xa9c395872f0e66))) (q (q (w 0x41dc5d1887910c6 0x2c8a364c8db0d92 0x21dc43a88198d42 0x11ac80b87550b0a) (w 0x219c36482370a1e 0x5484385f313c6 0x20ea364c019001e 0x21d6435886395de)) (q (w 0x6411b878f0d92 0x1d4c8438015001e 0x1b2600a800f0032 0x2eca33dc67b0879) (w 0x3d6243cc6411d96 0x64c09f813b0be6 0x45c29f413b8c82 0x99465448db9aca)))))) (q (q (q (q (q (w 0x5409e825104be 0x89c7f949e38272 0x14e25d1c6991fee 0x45c444886f2036) (w 0x3fdc7f980e115a6 0x3c00c813b0f06 0x133c2348699002a 0x1b2443987131746)) (q (w 0x349472f893e8277 0x26bc7394ba3899e 0x1e3c83e81170dea 0x2e8c128822704f6) (w 0x219c38788030172 0x17cc23484cf0276 0x3c00c8199031a 0x21cc3898699002a))) (q (q (w 0x543c788750d92 0x648448019001e 0x14e209dc015001e 0x19ba13dc5090982) (w 0x7ac154440f881e 0x1bd63228a048d93 0xc52387c4d11481 0x13041ad47139e92)) (q (w 0x29842a64803899a 0x3c09d88e890cf 0x113a09dc0150032 0x1e0a43ac64308c6) (w 0x387a2c1c1630b06 0xd0a4d7d00504c6 0x138c22c4a4180ee 0x291c2e5858294c3)))) (q (q (q (w 0xadc15d8a5915c2 0xa9c39589c70276 0x41642ba45838512 0x18436e457581de) (w 0x3bc82c8bed045e 0x298236ec6d30e32 0x190c09d82b9056e 0x172c2bc878294c3)) (q (w 0xadc15d8693148e 0x11945204ae18276 0x2b843f886dd0eb2 0x7ac0f481e50f36) (w 0xa243a98a610b06 0xd6415587290c86 0xd441aa82b7056a 0x23a43af85838276))) (q (q (w 0x298625790909483 0x2b8605f80cb0d61 0x17ba5d1ce4f0ccd 0x32a62bf857903ba) (w 0x32b2668c45f085d 0x335e3ab873d8e7a 0x23a269dc45b0855 0x134421545838b06)) (q (w 0x38be23588e89b07 0x12a424c84eb1479 0xd6471787589cbf 0x10ac09d835106aa) (w 0x39ce09d82b9056a 0xcf41a1807707dd 0x1d6415b82b50be6 0x4ec1a8835506b2))))) (q (q (q (q (w 0x134407043ef8ea6 0xae415a842f07de 0x38bc09d8e730422 0xd441aa83590eb2) (w 0x2d246ab43ef8276 0x1d6c3ac88e908da 0x29041f7904d0eba 0x4ec1aa835106b2)) (q (w 0x33412f88ba9c5f 0xd0c02e80770f36 0x1d6c826875d1c5e 0xadc15a875307de) (w 0xd541ac87591482 0x1e3a1f7c13b06a2 0xfbe47483ef046e 0x10aa3cdc641196d))) (q (q (w 0xfbc3a948bb88d6 0xefc32c8b6a87df 0x319c39490788cb3 0xd641a883551482) (w 0x84c3344b6b8276 0x26144d187211a5a 0x167c3288f110f5a 0x166c53642138a86)) (q (w 0x1c6c4c289a30f92 0x172c1188b630e2e 0x3cc40b1857903fe 0xd545208c67056e) (w 0x42243c7831b06b2 0x1d542cf83ef0b16 0xad41a886631592 0x19042f982bb0276)))) (q (q (q (w 0x1d543af82130f06 0xaec2f986631592 0xd545208c67056a 0xfbc09d835906a2) (w 0x1d7a109d0890f1e 0x10f43c08b4b1b7e 0x30c3c182f30f1e 0xfbc84482130eba)) (q (w 0xd441aa8a4118ce 0x2cf2109c13b06b2 0x423a2cdcd5708d2 0x2ef2536c4691b06) (w 0xfec72086ab00c2 0x188c2cc82c90582 0xbcc2cf858b0666 0x125455f4bbd877e))) (q (q (w 0x2e4359843100c2 0xb247788bbd069a 0xaac39485990582 0x162c1fc83fb0c46) (w 0x290463382f30b3e 0x1d545368d57077e 0x1d742f982bb1592 0x42245b5875b0426)) (q (w 0xd441aa82b50572 0xaae1f7813b06b2 0xefc1188f890bfd 0x15e42e58a6d1aae) (w 0x1e0c3208f3102c6 0x1d542c5859f0556 0xaec2f9875d1592 0x290415c82b7056a)))))))) (q (q (q (q (q (q (q (w 0x4ec1ac835106aa 0x1d6c84483ef0636 0x84e109862716d6 0x30c3c190650ebd) (w 0x290463390890426 0x4ec1ac835106aa 0xd64109859b07de 0xae41a88355056a)) (q (w 0x23a45b5875b0276 0xaae28580588427 0x10f2164c50900b1 0x37d4564459b8c3e) (w 0x295a3aac33d0e53 0x199c52bc61f0c3a 0x1aa605e86a894db 0x2afe2a18e8b188d))) (q (q (w 0x2dae48b8e791185 0x19ee1f9867b1329 0x397a5dec3051979 0x146c28c81c304fe) (w 0x10b2623c2a9054a 0x27d42084df59b26 0x25b24fac9f7130a 0x12a428d4b7596ea)) (q (w 0x40ea72fc3b71c5f 0x2dd44534e73861e 0x124416b815e96eb 0xec7d94e798856) (w 0x3a2e16b8aa29d13 0x57e744815f1cf2 0x39e65688b7701dd 0x35c2765c5b70ab1)))) (q (q (q (w 0x97c5874e8b9d16 0x3bde14381ff161f 0x265c3f4859b0ccd 0x27f22cdc70916a6) (w 0x3ba788c4eb075a 0x2a1e0308167150e 0x188c3d881c70ae5 0xa1411a871b1472)) (q (w 0x2f3a11ac16519b2 0x2d4c3f282190c42 0x167c69687a90f4a 0x3d261ff8cd09473) (w 0xffc01d803719a1 0x2f40648f6899a3 0xbcc5438f9d046a 0x1b1c0774f6983fe))) (q (q (w 0x2f406486cf1f13 0x3dec7438f3d007e 0x3a247d582870ebe 0x254c680890308d6) (w 0x84447784ef0186 0x24e43318b6d09ba 0x16144304d018d32 0x21b44a381ff0a86)) (q (w 0x10ac15e8c9f0172 0x3eba7bdc45f07fe 0x3dec4818f9d877e 0x17ba7bdcc9f0172) (w 0x15f40b083a30316 0x3dec4a983131766 0x1d7c6b08d8d09c6 0x117c1ff8cd11f56))))) (q (q (q (q (w 0x24e468089291466 0x50434c869716da 0x58626e86630422 0x18ac7cc8f691205) (w 0xa1c30a82510d0a 0x2b4c49480c312a6 0x504477896102c2 0x215c4b684dd0422)) (q (w 0x58477b896e82c3 0x180a0b0c8570282 0x340652786038e5a 0x3140a0825d043e) (w 0x245c5ba81611072 0x2106420845082c3 0x1154240839f1a89 0x2dd632283ff198a))) (q (q (w 0x19142bc83a3089d 0xe841d184509def 0x3d567aa8cb69ed3 0x3dee26d84c90021) (w 0x2ed6322830f1769 0x46a792c4cd1e49 0x330208dc0a5015a 0xe344704cc18806)) (q (w 0x7b413f870291c3 0x1c1475a81ec8e07 0x70c37e86bd0d62 0x255a75ac2a9054a) (w 0x1a64569495789a2 0x188c4334fb38476 0x26142cb841504a2 0xebc37d486793ee)))) (q (q (q (w 0x401628488de8df7 0x401e1e9869d0a69 0xd1a74bc3091d2d 0x1324216500b8c1a) (w 0x35c431c855ca037 0x10b2832c46b05ae 0x389a838c40301ae 0x1c2c5f5507788ca)) (q (w 0x2c42385c5451192 0xa2483cc1ff018a 0x138283fc26520fb 0x22c2842c34f06ae) (w 0x20fa843c3090186 0x423650d908b89ea 0x34642e588c30512 0x162445a88bf116e))) (q (q (w 0x42847c3bf0b16 0x4122630cc610606 0x3bdc1ce80570162 0x15145d98ca91ed2) (w 0xc2423286431a32 0xd3c1ce8bbc8163 0x1aea5dec5791952 0x162445a88b70a8a)) (q (w 0x38c4344f698b16 0x3182824c00b001a 0xdbc82483430902 0x22b416c8075068e) (w 0x217c2488cd11ed2 0x2d3a668c45f07fe 0x3da6240839b06de 0xdec2c290551169)))))) (q (q (q (q (q (w 0xc24630817d116e 0x12047b4833d068e 0x117c1ff885f1176 0x172c1448a58a093) (w 0x1ffc2be81eb1186 0x4246184807702f2 0x15f46a48e8f198d 0x294461858300ae)) (q (w 0xd141cd8f69085a 0x22dc62d83092122 0x412416b88b50b0a 0x117c1ff85f309c6) (w 0x37742c288b48b07 0x418c63d80a5116e 0x190c42f8d6110d2 0x160c445504988be))) (q (q (w 0xdec5834583a092 0x344406a85210902 0x117c1ff8f490856 0x220c2458d44960f) (w 0x190405280a911ba 0x3bda824c45f07fe 0x12045ba8b4f0896 0x2c1c16e9049085a)) (q (w 0x117c5698e3f0f1e 0x3f342a2885f07fe 0x23042718efa8897 0x22dc22588b10186) (w 0x162c2c488b51116 0xb7440f444b915a 0x207e2608b4e8f1f 0x2c1e1f083d5169d)))) (q (q (q (w 0x18b450e82d71591 0x1e8c7f44efb8c5e 0xa3c55250498fc6 0x295e52b8930a0c7) (w 0x40284ac26520c5 0x33c284bc9e10c42 0x33c63288a231156 0x235284cc5d31e41)) (q (w 0x307428b509b8b2a 0x427e1448438a13b 0x1b1a773cee70c01 0x2fb407790591e6e) (w 0x235402390a19152 0x1cd45a586d90f5e 0x3ba421c87f70fe2 0x290c83b88bd116e))) (q (q (w 0x13d446088ad081a 0x1caa851c8c3051e 0x13d451450a59372 0x30747004a29851e) (w 0x222c3ff8077068a 0x428c1848a2903d6 0x290c83b88bd08ca 0x13d446088ad081a)) (q (w 0x2e72700c8c3051e 0x2d2c36c90a102ce 0x22dc77487f70e6a 0xa3c70088b50162) (w 0x290c83b88bd10be 0x13d446088ad081a 0x312466b40b19186 0x1cf437c4cd79826))))) (q (q (q (q (w 0x2c6058883e8e7b 0x22cc700c6990c99 0x290c32184650162 0x2c645688c1081a) (w 0x22ca850c6971f31 0x230c4608d051452 0x3d43914a29915a 0x4a446a82050722)) (q (w 0xa94562822f19aa 0x1f0c5a586e70f5e 0x1fc40f481e50e56 0x1b7c27a89b90fee) (w 0xa2445c88a917fe 0x602851c5850b9a 0x3d840b785c5036e 0x14340528fed06b2))) (q (q (w 0x3da41cd82d9193e 0x42441a281e10686 0x421c63d8c5b1452 0x217c2a490a3116e) (w 0x94483b88bd1b36 0x13d44dc872b054a 0x230c4ef8289107e 0x23043218fa51166)) (q (w 0x2c445788ad1116 0x3f6c63083428b8b 0x171403b88b505ae 0x26e43958f370ffe) (w 0x22cc144883f09ea 0x41dc6cd8fa5117a 0x230c460885f0c86 0x2c44ef888b115e)))) (q (q (q (w 0x243c45840b1915a 0x2c641f88c30162 0x23040618cf7116d 0x423446145c59186) (w 0x21944efc0b1077e 0x389c45e85631186 0x23042e288b108be 0x3132514c8c31f1e)) (q (w 0x416407780eb00c2 0x388c36783ad189b 0x30744dc85190a2a 0x22bc5f3883f09ea) (w 0x2c45148c5b9e02 0x28a645488b91186 0x29ec192c3251821 0x1f240788d53057a))) (q (q (w 0x1e4c3cb86d913ee 0x2d1c2538b1b0f3a 0xefc51488b70636 0x38a53dc81d0162) (w 0x23742be8bb900ae 0x3d242158bf1061e 0xffc22f86431182 0x1e5c4e0901280af)) (q (w 0x1d1c3a68735138e 0x32e417683270ea2 0x172c2e98057057a 0xffc847828913be) (w 0x22a453d88af08be 0x22dc46186431172 0xefc2e288b11452 0x15e45e881d0162))))))) (q (q (q (q (q (q (w 0x7943918205045d 0x2d2c15382a503d2 0x41c45e88b90e6a 0x15e461828900ae) (w 0x15c3ce908b0a31 0x2c445e83bf1186 0x1a5c5698c5a80af 0x230445c88a900ae)) (q (w 0x171445880b11186 0x171600580e080af 0x1d1e5a587af15c5 0x1a6440ec6431ab9) (w 0x277e02b88b31182 0x277c52184cf206d 0x1a64058831b0a92 0x277e02b88b31182))) (q (q (w 0x2c1c3ff81eb0e95 0xe5c27181110a6a 0x11a42678ff5117a 0x2c446188b11486) (w 0x15c45988c10d32 0x1a6440e89df116a 0x2c646080571166 0x2c8a3a5c12d0a7d)) (q (w 0x22dc06188b108c6 0x15c45986990162 0x3b8c5a740579182 0x190c23683ff143a) (w 0xfbc128811a8163 0x1bc3958df306f2 0x33c441f833d1976 0x14942948a4d1372)))) (q (q (q (w 0x28342278b4f09c6 0x2ef431c864d1dc6 0x230c23685f30a92 0x2c4184864300ae) (w 0x363a08dc8ad1c32 0x2ecc628816d02f2 0x11b42f9811b116a 0x46e11c88ad0612)) (q (w 0xcaa1f7c28f14ed 0x161462542f785ee 0x22da4efc59f103b 0x28a6176830911aa) (w 0x1a3c3fb87470fe1 0x290e8248a6c8e8f 0x2fac2bd805b0e25 0x1c4e3208b3f0a8a))) (q (q (w 0x15e42bd805b1365 0x29ee6bd8b4e94db 0x2a4229848b0c7d 0x2bc31f40a9814a) (w 0x10b4217848516ea 0x151432283ff0152 0x114e3228e72815f 0x146a242c5b71a21)) (q (w 0x1244760448b9f5a 0x130480282c9085a 0x19141ff8bb514f6 0x184355463f88b6) (w 0x54c5544ae380ca 0x117c1ff844e960f 0x25d451e4b758c86 0x25cc50386c892eb))))) (q (q (q (q (w 0x281e31c8ac892e7 0x2fc62358d7105ae 0x8bc5df862714f9 0x29f632882891d26) (w 0xcf2608c61f1d25 0x11746cd82d718c2 0x32e627a851898b7 0x188c22782ed0ad9)) (q (w 0x7742bf4d5387e2 0x17bc32283090a8a 0x26dc74945eb8bd6 0x335e5f98cd6936f) (w 0x1a42650c34f1941 0xeb428941d183a2 0x151471f4d5d89e2 0x363e14b8a1a9af7))) (q (q (w 0xff623d80a307f9 0x11ee03783070681 0xb5c20180d50861 0x3b067b987c49ce7) (w 0x3c1279bc8ab14fd 0x9443fb81210dce 0xde44f08a2319e2 0x2d3c41f842b051e)) (q (w 0x138c28485210a52 0x167c1ff8bb50ca2 0x2b4c350863f116a 0x48602b88bd0cc6) (w 0x327c17380a506a1 0x207a678c3ff0922 0x21a46488cf106ea 0xc6c09088751ac2)))) (q (q (q (w 0x217c08d863f176a 0x2b4c35088bd07fe 0x2772090c0570cc6 0x22b231fc5950b0a) (w 0x15b42c48cd10b06 0x2d2c3d7822f0c4a 0xa2474987f70fe2 0xffc43a888b05da)) (q (w 0x2b4c35088bd0ca2 0x22dc43280570cc6 0x261460f456d8242 0x1fbc22588b5057a) (w 0x2eb40588a7b0856 0x138c284850b0a42 0x1a8409088b70ada 0x15c33183ff117a))) (q (q (w 0x29415b40b195a6 0x4865ba8d6110d2 0x1e44225c9c71441 0xa2427a8ad68adb) (w 0x125440fc83f0b07 0x2b4c058869d1166 0x1a446a187f68163 0x2e4271883f051e)) (q (w 0x2c42488c9f0242 0x15c32883ff10be 0x1a4627a85148163 0x124a2e2c0130b89) (w 0x2d3a053c42b014e 0x22fa42fc5090a16 0x117c45f40b18162 0x48464f40b18162)))))) (q (q (q (q (q (w 0x21a61ff845f0922 0x40fa279c3ad09e5 0x268c5ae4a7b8ca2 0x3b043004ad7930a) (w 0x3b525a7c5cd0b0a 0xde41724c1f8a8a 0x280c46a4cd1806a 0x1cdc3b14a039dd2)) (q (w 0xe140f583c705fa 0x18fc68e8b33008e 0x17342c285950ade 0xf1e2cf86510a86) (w 0x5f42bf83351b61 0xcd6320854502f2 0x15ec0c086091a51 0x18fe06486a88adf))) (q (q (w 0x209a354d04b01d9 0x13446b74737818a 0xa244694763825a 0x97483e896e9667) (w 0x134441b8b731182 0x33c6311886096e7 0x12e625f834b0971 0x2aaa25fc4091529)) (q (w 0x6e41154a958812 0x21f20dcc1550ab6 0x2aae09c813b20f6 0x34762ae86bb0569) (w 0x55c3b0c2130ec1 0x4ec43e4d1d9a3a 0x2bee2028afa90fb 0x2ae227fc4ff14b1)))) (q (q (q (w 0x35142ac47778eee 0x244c16789249a53 0x10ac26485c49ac3 0x19826b7c401085e) (w 0x11fa760c24b032a 0x381276ac3f5093a 0xd0a782c4c1099a 0x28f27b4c2b7056a)) (q (w 0xa9433781c306c6 0xd8e6228c2f0552 0xc8617f83211d7d 0x245c622c90f108d) (w 0x3e3e06280f09ee7 0x16d46888d7920f5 0x146424c8dce9af3 0x28f26e7ce230a2a))) (q (q (w 0x3afc1184e5f9cbe 0xfdc4a54ebf845e 0x1ba4376819715c2 0x1aaa7fac06100ca) (w 0x40de25d80bf0196 0x98c15181a50cd1 0x130426687d8a07f 0xfcc5988232a093)) (q (w 0x4ee09d8f469663 0x3f922afc55f10f9 0x158c3854f47899e 0x3f962668fee8e17) (w 0x3fda4bcc4d712f1 0x1a647f94fef8d32 0x28762338a1c9fe7 0x15e27b3c4611ecd))))) (q (q (q (q (w 0x10141644ff78c82 0x360e2348d828593 0x3a5a345c46b0d15 0x4ec4004e9788c2) (w 0x20061ea8dc68277 0x57a6e3c62b1e11 0xc3c77b415f88d6 0xc8602383209def)) (q (w 0x1922632c58f18c9 0x16246fb46478c8e 0x21e62a288788c93 0x3bea655c35b1955) (w 0xbbc7884df788d6 0x27d616289f49df7 0x2c6271ac3611c69 0xab44d54b19a0de))) (q (q (w 0x26ae3208bbc855b 0x219a5dec58b1c35 0x30a41b14867819a 0x1f1e3e3883c86c7) (w 0x30a62c985911b45 0x12126d1c0cd1181 0x75c822448585a6 0x21520ebc6170af6)) (q (w 0x98c6714e1b921e 0x29ce5398ace99c7 0x742784c0110ec1 0x3a643e0834d09ee) (w 0x38641698caa83a3 0x13de2f98e9708a6 0x19aa6c7c4f51b1d 0x37ca239c65308e6)))) (q (q (q (w 0x3ba74ccbc3144e 0xedc73a4f1195c6 0x125c2528c4c9ceb 0x3b0c0754c4d8946) (w 0x2c9a825c0ef00c2 0x9a44eb4b278ca2 0x8fc11e822e93af 0x19142a28a04847b)) (q (w 0x2816188903a847f 0x100415c80171592 0x10cc2178cc106f6 0x281400b503b8a8a) (w 0x281632085451d96 0x41ee1ea83e10eb1 0x3a4a843c69b1a49 0x36a2845c2890212))) (q (q (w 0x238421d4da981aa 0xf8475048e1887a 0x14fc5e68800a11b 0x253a400c12d09ae) (w 0x24745e6908f8d32 0x4232848c12d059e 0x423c29f508d87aa 0x4b426b9091211a)) (q (w 0x423c231894ea11f 0x602847c2cf123a 0x155c79d806b02d6 0x3df434082710472) (w 0x196c7ed83591fe6 0x37d48468ff101b6 0x1d8c19d8edb1b52 0x253c34c84690a7e))))))))) (q (q (q (q (q (q (q (q (w 0x21dc096908f1216 0x2e4361427189ae 0x254c427810304a2 0x138c32d84890d0a) (w 0x135c6ef85391d42 0x1a6419d88b708d2 0x2474167890b129e 0x1d8e08b8ff28913)) (q (w 0x1a6443884891fde 0xb3c485894f08d2 0x1d8c29f4489923a 0x11a426b86990912) (w 0x2474167890b129e 0xb3c485894f1fde 0x21c446d4489923a 0x21a464f850b1d42))) (q (q (w 0x414426b88771c22 0x1d8e24484630d32 0x138c55c844b0e55 0xdc44a6853503d6) (w 0x21d2225c6990b76 0x142c7b38535209e 0x193c4a9844b1d42 0x213c6fe86890c6a)) (q (w 0x203426b81170897 0x1224231905104e2 0xa3c7bf48db8d32 0x9dc4a688b703d6) (w 0x205c1ef884f04a2 0x14e475084e312a6 0x2e446d853f1bbe 0x4144138880d09ae)))) (q (q (q (w 0x205e24484630d32 0x26c408e80ad1711 0x21d208ec4630a4e 0x18d408e8d9f062e) (w 0xdc41b983d90d02 0x118c34c905109ae 0x1b0c4a9411d869e 0x14d427180cd109e)) (q (w 0x122434c846309ae 0x242c13b88b704a2 0x7ac3bb43738ec6 0x23e44a6884f00ce) (w 0x142c7b3900712a6 0x135c1b9811d1d42 0x1a648288271101a 0x112c40b848908c6))) (q (q (w 0x135c34c846320a2 0x253c2448271101a 0xb8c710855c823b 0xa3c27f427182a6) (w 0x112e247885486e7 0x3cd2244c1790689 0x13fe38e8aed09c6 0xe8c2e4818b0be1)) (q (w 0x1a2c0bf8acf1a4e 0xf942348b231cfa 0x149e6c2862f143a 0x2304225828909fd) (w 0x1f4c096809689ff 0x174033821b1022 0xdb405c890101d2 0x10ac2168a1d06f2))))) (q (q (q (q (w 0x1a2e23183ff099a 0x2143458aef1229 0x293c36b86e519aa 0x215474e87170e3a) (w 0x138c284850b0896 0xdbc29e444b83fe 0x2b8c17b453d8a72 0xfdc84087570562)) (q (w 0x3cbc48a42b187ea 0x1a2e1f9894a85ef 0x10de14484370ef9 0x1ec45a587f3136d) (w 0x3a4a3b1c2890f6a 0xa24313861f0fda 0x13443e981008fdb 0x112c0ff888510d2))) (q (q (w 0x25bc14482371182 0x8dc46082f7114a 0x7ac56d480d914a 0x100461380ea902f) (w 0x14dc1f083d51d3a 0x2454268812d08d2 0x7fc0808d3d0fa6 0x204445282371182)) (q (w 0x1b5c4cd872b102e 0x13fc4608dbf0e3a 0xa244068927046e 0x380a43ac96f114a) (w 0x2bb4799890116e6 0x254427f8dbf0e3a 0x24542348b2312de 0x203449382371182)))) (q (q (q (w 0x21d44b3850f2082 0x8dc4608f2f114a 0xdd465e44ff914a 0x13446ad480d867a) (w 0x2fb4121872090eb 0x1adc0cb82050146 0x9c0d4895f0dd2 0x26142a18eaf1896)) (q (w 0x28e6d28c60804f 0x65e20084c11a45 0x3bf2121c4ff12d5 0x32a465b834f0016) (w 0xc5465b46b78a8a 0x3341218a968dd3 0x25ac11b80568487 0x1562121c8a50486))) (q (q (w 0x391245bc2d31d76 0x106420983f507ee 0x1bee1fa86fa9183 0x13941a68a631c5d) (w 0x172246dcc6f09d6 0x24c21bfc1bb06fe 0x2482498c5a9095e 0x81408049b189da)) (q (w 0x2cc406849b784ae 0x3bc0758043008a 0x26fa000c001000a 0x265c119822f008e) (w 0x1b3400086cf1336 0xa940f282650312 0x26dc7778e5d054e 0x266c4cb8e688003)))))) (q (q (q (q (q (w 0x3b147288e76800b 0x19444cd89c70466 0x62616f843281a3 0x2e8a16fc3c31511) (w 0x243c41f46cd9e42 0x1c3407749bf9186 0x2a5e1d08ace8e1b 0x2cc64df8d871161)) (q (w 0x268c0308b3901a1 0x1cac3968777136e 0x20fc068c6511572 0x15c59888bd1172) (w 0x2dce4618f01115a 0x199a5d1cae10df9 0x3a4c28085f51e42 0x1b743f187f112fa))) (q (q (w 0x7a40f28651136e 0x36962598a7e98df 0x3c045b98c6f107d 0x2cc445e88a91172) (w 0x22c446180b1115e 0x22a64568057137e 0x22ac0968ef50a6d 0x290442f883f12e2)) (q (w 0xc0c45a82db05a6 0xd141a38a290616 0x205c3ff83e700ee 0x1fdc3f887350f5e) (w 0x46c432888b1d26 0x230c32888a90636 0x22c42318b31117a 0x193208dc057137e)))) (q (q (q (w 0x129440f42db8d42 0x22cc46180b1115e 0x29f2058c0570236 0x13d457347ff938e) (w 0x320a41fc28f103f 0x378242fc3ff0242 0x2aa20afc8bb02be 0x219631c8aa3005e)) (q (w 0x22c402b89b11185 0x15e08d88b30162 0x26bc58d84a90e01 0x36da058c72f0f2a) (w 0x1e4c73a411b84ca 0x22a6825834c9117 0x2d82445ca551115 0x2bda456c3ad05e2))) (q (q (w 0x102457c4e507f2 0x69c5e848b1895a 0x7a42d182a90c0e 0x3fd4311895e9167) (w 0x22d6078894b00ca 0x22e62ac837b1591 0x22a245ecf110ead 0x13ce2748e7509e6)) (q (w 0x51a461c065065d 0x118405149af9fea 0x15e02b88be937f 0x319a45fc35b18c1) (w 0xdc61b88a298732 0x5a53ec05b0685 0x342a155c2c90556 0x116c13d4b318a8a))))) (q (q (q (q (w 0x299e34d8a6684f7 0x10b4218846b05cd 0x13b44de81008863 0x3b1463149bd9aaa) (w 0x25ec3478393147a 0xe4c2fa8c6296c3 0x25ec34782a319ce 0x2d4c4e3872d0fd2)) (q (w 0x2c6a5b9c709149e 0x13340c44bd19612 0x249c12189148313 0x36c06a87609a17) (w 0x274606d89d09aab 0x36de4498ad31129 0x1e1c041804f15e1 0x2624424478787ca))) (q (q (w 0x33cc30f8ae69bc3 0x36ac0ea4df589da 0xa540e585d902ca 0x123c560897c8397) (w 0x73e26681ce83ab 0xcf214acb4b17f1 0xdec2e44307860e 0xc0c28583a892fb)) (q (w 0x15c5a38e3697f3 0x38be2848d589b57 0x87a0e7c467039d 0x1a44423421f8352) (w 0x3344854e37922e 0x156c16e85c69cd3 0x344274ec5451b62 0xb5c7a982292076)))) (q (q (q (w 0x3aee2a286411f76 0x307c6e38d7914bd 0x35e66bc8d909db7 0x14cc536ca6d0c31) (w 0x156c0ab8db48a67 0xd3c56485c705ca 0x15e40c58171062a 0x36d62a290450af6)) (q (w 0x6a4c9c2531325 0xdec6884a95952a 0x15147da8a7505c6 0x29d62328d7485c7) (w 0x41426bac463112d 0x42780c69908c6 0x188467342e185c2 0x30c34c89189e23))) (q (q (w 0x3cd674c88469e67 0x3cee441818f0cc1 0x1e827b3c4ff126d 0x3cd448b47a18ca2) (w 0x120c4414f35920a 0x2bd421f44838cbe 0x167c2c58a56887f 0x295e64b8fb88cbf)) (q (w 0x3a9c141861f1d89 0x27dc2cb8e951296 0x1cac39689c7149e 0x27fc2518a57192e) (w 0x1ac22cbc2c5077e 0x27dc7dc894b07ee 0x1e4c03080650e6a 0x165c28c8abd0f3a))))))) (q (q (q (q (q (q (w 0x165e16283bf0b16 0xbb427183f1089d 0x129432c89ed0cbe 0x356c6d482128cb3) (w 0x27b61f0853e8427 0x2baa57ac4d70d11 0x3c447686d1092a 0x114431c8f5491db)) (q (w 0x2bae187850b176a 0x29743d287e716b9 0x98c37f4b5d8ee2 0x189c30f8b509d2b) (w 0x2d744a54b5184be 0x2d762cf858b058a 0x209a788cf110435 0x1ce27aac825059e))) (q (q (w 0x374c00447399d86 0x4164075897f0c3e 0x369c3ce86d919e6 0x374e28a8791132e) (w 0x1d5a362c6c501d1 0x3dfe05e8ae31df6 0x327a46dc6b311b5 0x46c40d503b89ba)) (q (w 0x13d44f78ab88237 0x26144d18ad493df 0x18e45064ad58b3e 0xd14305857ca083) (w 0x245a827c06f02de 0x351a835cb4920d6 0x21526a3c4cb09be 0x3dec248508d931e)))) (q (q (q (w 0x178c187857ca11f 0x1b5c77c88e0a123 0x12bc24e899b132e 0x265435687090e22) (w 0x90c12f83f3019a 0x182c6634ef9859e 0x77402690a3868a 0x429e2a28bb30f36)) (q (w 0x17bc65b834f1eed 0x35e27bbc5450496 0x2d445ae50a98d2e 0x2d46066859f04be) (w 0x204a5aec6991645 0x5b476b4f239e46 0x1d2a856cf952157 0x3cb45b4474b89ae))) (q (q (w 0x42c611b8056a15f 0x12541d58d1f0d0d 0x15f475c8d489a3f 0x5bc71f8e490302) (w 0x2ee45888f6904a2 0x12341438c9f0172 0x303c14d88570902 0x4541a282d90736)) (q (w 0x7fc320888914ea 0x584235823700ae 0xc24857891718f6 0x2d42408c0e9c7f) (w 0x15f45dc83a3085a 0x1bc03a81790ebe 0x31ec1ff83091c7e 0x42bc48b846b0c82))))) (q (q (q (q (w 0xb441b7833c9773 0x2c7658e86149c7f 0x42ce4b78e4984be 0x15c5dc89290186) (w 0x35c1154bb9846e 0x37c11c50b58416 0x2ee445350b78866 0x15c12f8fdc9773)) (q (w 0x138c7d750b9846e 0x52c1df892910d2 0x15c85c896f16da 0x109c45382371646) (w 0x42bc48b88890172 0x109e49c8bb91206 0x7840fb8fe3147d 0x25a44d28f7e9fc7))) (q (q (w 0x7847f18a3f1706 0x34c412f89610006 0x2f40cf8eb4934b 0x34e410c90590552) (w 0x293c36b872b0162 0x1c5c38e899b0e32 0x9fc6988efb0006 0x2c60ff825f0202)) (q (w 0x1e7451e83b7188d 0x1b5c36c819f0e66 0x1740778a3f1cf2 0x2c411881630302) (w 0x404142827f134a 0x7fc4b7825f1a62 0x3bec11b80570186 0x5844b08003114e)))) (q (q (q (w 0x109c64f89290433 0x240c49c90af122e 0x13946a644279772 0x97c680821a8e33) (w 0x190405c8fa512de 0x7fc21390af122e 0x15a5c1cb5900ae 0x3fbc4b78b591c92)) (q (w 0x42bc48b84271706 0x13045da8c7c884f 0x2e0e07188dc96b3 0x2d6435084c718fa) (w 0x320c005800d0c82 0x108c20e8bb90852 0x2d668578917084e 0x97c2cf8a850cdd))) (q (q (w 0x15c06181ff12de 0x2a162138495046e 0x25bc35082651701 0x24a454288a69a03) (w 0x2a164b4894716b2 0x5e468080991e45 0x17bc5d983a7114e 0x62c0d98cc70496)) (q (w 0x156c33c885d0b8e 0x58454285450e16 0x42bc48b8bb91206 0x2c8c4b4842706ea) (w 0x42bc48b84270846 0x2db485c88a68497 0x108c12585f31646 0x92e8578917084e)))))) (q (q (q (q (q (w 0x151438586090ab5 0x402385d0af02c2 0x16a432987011c3e 0xc752866b0b56) (w 0x1c0a42ec25f03fe 0xaa475e83c1050a 0x1cd45a9879919c2 0xe0c42e87e90fce)) (q (w 0x7fc12f88391ef6 0x229c11b8057018a 0x2db438589471906 0x17cc8398b231272) (w 0x12545dc890312c2 0x109c214841d0846 0xf0612590af122e 0x1344381c0c51071))) (q (q (w 0x1c0a385c6630d42 0x109c385896f09ba 0xf0412590af122e 0x109c2118b2316d2) (w 0x10aa125d0af122e 0x311a1e0c3ff08be 0x1e746e7885d0a22 0x1b640a189a30e66)) (q (w 0x3bc73c86d10dae 0x9fc0b1818100ba 0x26944e18231050a 0x7fc4b780b104be) (w 0x2c611b80570186 0x24e45dc82191205 0x2b4c49486411b0a 0x15f2061d0af122e)))) (q (q (q (w 0x3634189850d0746 0x148424083ff0c82 0x117c12580c30782 0x275a10cd0af122e) (w 0x14544b7879d16a6 0x20e40ff8c0f09b2 0x29406a805711ba 0x24e410c875f0b02)) (q (w 0x217c27184810a42 0x36c45dc88890c82 0x12541ff80c302c2 0x117c1258f490782) (w 0x20e210cd0af122e 0x37c02b80db14a6 0x245c1258f490432 0x292c02b4219a15e))) (q (q (w 0x25bc13288a7046e 0x2daa213c0c30d32 0x109c41c84d11c92 0x92c48b869912de) (w 0x2c2213c0c3215e 0x36c44a389610006 0x3bec85781610496 0x109c49c8bb91206)) (q (w 0x2c645382191252 0x2c6058864b0185 0x19aa022c04511c1 0x97c69c40c3910e) (w 0x92e13f89b68433 0x9fe256826517a1 0x109e74387911a19 0x15f4286cee10689))))) (q (q (q (q (w 0xc34037816f0686 0x172c74947038426 0x1f740b189c70af6 0x1c2e3288afd153e) (w 0x2eca42ec287108d 0xa2478948e19baa 0x1a4c5608dbe934b 0x292e144844f09c6)) (q (w 0x8344414a858b96 0x30442084a9f8cba 0x40bc2bd4ac18fee 0x2b025acc191033a) (w 0x2be438b8b4b13ee 0x1194542857c9583 0x2c9a542c6410612 0x14ac3894b69951a))) (q (q (w 0x2c8c2a2864114da 0x1c4e2f790448a57 0xb1456b4a6d8316 0x35ac4154b6b8b3e) (w 0x3fc429f4bb99212 0x382c1514c11899e 0x6c520904c988f 0x134c2678011002e)) (q (w 0x2abc23e82449483 0x197a122c39318ca 0x1f8c3d1854d0c46 0x188e2a08f4c88fb) (w 0x340632085e91eed 0x406a6a6c46b1d75 0x152c56a4d6b8802 0x152e4d1859f15ae)))) (q (q (q (w 0x2f8a3efc7df1b61 0xefc2134ad597ae 0x2f8e740857c884f 0x373e232904119d1) (w 0x375644882c51125 0x1462724c4dd104d 0x400c60e85151a3e 0x2c8c34c8277112e)) (q (w 0x138c31985fd0162 0x8dc6748639089e 0x206a68fc6410612 0x225c4499003193a) (w 0x18e422784e31a3e 0x190411b8ce90612 0x347e0588b230d32 0x411a5cdcc1d1735))) (q (q (w 0x2faa68fc2371a3e 0x3d8c65d4e79a14e 0x8dc3e388929d03 0x15c5d08d1f1a16) (w 0x39e465e4e878162 0x1e444dc80b09cf3 0x347c4528893194e 0x33a431c844f09c6)) (q (w 0x329e3208309046e 0x35242f781df0135 0x26cc0ed809a83bf 0x1e40ef857d1cc6) (w 0xd1473c83790096 0x14942948e811a36 0x225c8398e1915d6 0x373c31c844f194e)))))))) (q (q (q (q (q (q (q (w 0x8dc7438ce90612 0x76e02b86411646 0x172c5078e570fed 0xd1402e804d0afa) (w 0x10b43b080b9061a 0x138c290852520e2 0x38c459d41df93a6 0xd141f385258512)) (q (w 0x17bc2be8163009a 0xc3400980ff032a 0x1b3c4e38e92941f 0x283a674c651194f) (w 0x18cc216849301ba 0xc3400b8ca90982 0x2c411b81df143a 0x76c8398d0509fe))) (q (q (w 0x77e02b8b230c82 0x1d8483884c10035 0x274c50e907303be 0x22620efc05703b6) (w 0x283e3f789a3164e 0x15f41d4808d02e5 0x20cc132908a811b 0xea63288e93141e)) (q (w 0x1484268808d0b96 0x1d8403c9071092a 0x353427f8b23046e 0x2c4839887d1a0a) (w 0x23618283cd068a 0x172c24a84d10751 0xea4619842c8753 0x1342be85cb19d2)))) (q (q (q (w 0xc141a2805d011a 0x13fc4e981df079a 0x41cc43e8d051a9a 0x15c11b81db0162) (w 0x2ac406f82b8809b 0x100c31c864115aa 0xf346b48ffe811b 0xc1400841df87b2)) (q (w 0x23415c879b099a 0x100420181df15aa 0x41cc43e804d0c72 0x76c02b82370c82) (w 0x3d9c8468926809b 0x382c82182a8811b 0x248c4c788508753 0x94404683a91266))) (q (q (w 0xd1c02e802f0456 0x4426c807306de 0x1e6c68e82ed060a 0x18f424a82370572) (w 0x100c1ff84010c72 0x1ce43e841d083e 0xea61868bd70685 0x107e1ed860b1cc1)) (q (w 0x279a507c0111ff1 0x174058808d1c0e 0x29fa046c07d0b96 0x30ce7b3882904ca) (w 0xd1c50784db011a 0xc147c580b1083e 0xea43cd807305da 0x10041ff8403083a))))) (q (q (q (q (w 0x190459182370c72 0x399c4444073892a 0x32bc046c7890ed2 0xea6176842f1982) (w 0x236176808d056d 0x6c24380e50d69 0xc341d482d1011a 0x1cc4e983050612)) (q (w 0x6842fc8c6481cb 0x3d740df8bff0522 0x5cc3fb85171676 0x15f45a58c1d02c6) (w 0xe0c1d18be30162 0x120441e801b050e 0x158c44a8c7b09c6 0xb440098495046e))) (q (q (w 0xa246fa42919982 0x107e75488a48753 0x2c4243c16915e5 0x12545cb82910d6b) (w 0x29e441e429181ca 0x29e602b8237092a 0x12042be850d14e9 0x373c63d8d8d0096)) (q (w 0x274c11b88950ea6 0x3940398a790c82 0x15c0ed804d0522 0x13402b8237112e) (w 0x39616c90b680e7 0x18e42008ee10af1 0x2c2148c42d0866 0x3ac367816982d2)))) (q (q (q (w 0x1fdc373810a8a1b 0x1cac349851712e2 0x400c4dc85cb183a 0x138c41e857d0162) (w 0x22541ff8c7b1b1a 0x2e406e881b0a1a 0x190411b83ab0522 0x29e641880b08523)) (q (w 0x373c11b850d1129 0xd14558804b0172 0xa465cb82370522 0x41c414882bb0f35) (w 0x232148c23701ca 0x3941488309061a 0x76c026807320e2 0x225a026c057046e))) (q (q (w 0xffc18a83a100fa 0x8dc8448c050c72 0x18e465b4073a0e2 0x1cc11b8641180a) (w 0x39415d8cb681cb 0x41c411b864100e6 0x226408d88a080e7 0x39644b88a51122)) (q (w 0x2dd41e08ca105cd 0x2c20edc00b0237 0x1a445282919362 0x2e5c286c237112a) (w 0x1cc005811b0f37 0x19c430486a08237 0x88c11488830ab6 0x19c62a28b23085a)))))) (q (q (q (q (q (w 0x2ac62f18d451409 0x2bce31e84212059 0x2cee21982291b61 0x1a841378af30d0d) (w 0x2cec21081b9033a 0x18d431e84011562 0x2fac5d981710ce2 0x54591811b0a8a)) (q (w 0x351459d411b80e6 0x5c4286889682e3 0x1cc18983110802 0x1e6a0b8c2370236) (w 0x9be039811b0626 0x9bc2a286710af5 0x1cc08d805b02e2 0x8a474e40738c82))) (q (q (w 0x21e4200818b085a 0x3474188805b1a8a 0x41cc43e90710a8a 0x3a7208dcb5d1676) (w 0x10b411482231e76 0x88e045852482e3 0x7ec111812d0a49 0x5c431e84210372)) (q (w 0x3f9c1ce81630a6e 0x2fac5d98d7306ae 0x2d74058811b1952 0x347459d82dd17ae) (w 0x8dc83886410a8a 0x46e039907310fa 0x1fdc39a8c471141 0x8ac1288e930512)))) (q (q (q (w 0x35240c5809902ba 0x16c2bd8f590b96 0x19045eb8ca900aa 0xdb41bc800b0162) (w 0x18f431c82e7069e 0x41cc06e8c830866 0x3d9c05886510236 0x1cc28782371f92)) (q (w 0x2f3c45040558016 0xa9439688991346 0x576144865104ca 0x57405841719036) (w 0x41cc2878fc91ece 0x8dc08d80551036 0x15602b804d00e6 0x3a4c1b48e4f155d))) (q (q (w 0x268c61189e108e6 0x1cac39689c71372 0xc1528a7f0496 0x9cc0df82890ca2) (w 0x158c0b8838304a2 0x3d9c839887d046e 0x8ac50780b10a1e 0x3a2431e84010312)) (q (w 0x1543b08c0501be 0x3f2408d907320e2 0x15602b804d00e6 0x2284039c59f13c1) (w 0x8dc20f88992006 0x2c432884d120e6 0x46e28784cf1ece 0x411444181951985))))) (q (q (q (q (w 0x19043b08deb0416 0x7ec111415d8a8a 0x5c6320854517ae 0x156c0dd80970a49) (w 0xe9c0b1817102aa 0x3f9c7268bd710f2 0x10746a28bb502ba 0x46c2a282e31592)) (q (w 0x190429785310162 0x13342609073046e 0x25e59184cf09a2 0x2e4a08dc0171e11) (w 0x55645090031c16 0x5520aec9b90d9d 0x12c64180330172 0xe9409880e30016))) (q (q (w 0xc3c46e8b750736 0x136444a811b07fe 0x16040728069098e 0xce11b80970c82) (w 0x156c20e82211a6d 0x190433986791a22 0x400c13f40e58a8a 0x224445288a11036)) (q (w 0xcc59180e5112e 0x120a019c237012e 0x343c694819d0442 0x15142f286092106) (w 0x107c53f40e59662 0xcc7c580b1114a 0x8dc0268055092a 0x138c5ba403380ae)))) (q (q (q (w 0x3814328830f15ce 0xa242438895114a 0x75a098c0b1046e 0x41141cc818b12fa) (w 0x10ba0aac5e30af2 0x18e41158c830076 0x29fc12881550c76 0x12540988f671aae)) (q (w 0x2c43208237012e 0x34642f180e48077 0x8dc591803b112e 0x132426d8819012e) (w 0x25c01984dd01ba 0xce026805700aa 0x226445286591141 0x26ba01dc8911126))) (q (q (w 0x26144fa87c91166 0x94478873513ee 0xefc3ce87930f2e 0x224c4508dd51636) (w 0x9600188971122 0x135477a84c50235 0x25e00d811a80ab 0x25a072c12d13d9)) (q (w 0x4b40728bcd0d96 0x4c67738ada8237 0x5562cf847d164d 0x46e34c84d70235) (w 0x15146da8f711df9 0x22943e380b082e3 0xcc8238893112a 0x22420c4c057046e))))))) (q (q (w 0xb846d841bb846e 0x3b0482241d782ae 0x82c2038883153a 0x40140eb87611c76) (w 0x190411b8aeb10fa 0x41120fdc5451b12 0x220c7608661032a 0x1d8477e820b06a6)) (q (w 0x88e32086b70a8a 0x156c1a98a6d0b8d 0x1124111815703ae 0x1adc5758d8903f6) (w 0x8dc32085450d42 0x1579646 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37783101304547213486489607),(1,67),(2,227054990180414),(3,1445708812404686877),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,4868332966094448645977243978006580),(19,4650127341642997458499982912847999035603329030),(21,1020088284738206932730942390277),(25,1121523315305521204),(28,8449626715836416032917),(29,41875671934267483906056609561251741793),(30,76171182104311845520310405),(32,37782510923156916317446172),(34,56826647007790112698964401252653916169),(38,1121523315305422900),(42,1080987620459790493),(43,1474612),(44,9076798002144061571207),(52,9335079439123485098071),(57,4612235519711112577084),(62,1121527164602957921),(65,1035950524204638342),(69,4422080338314117699579800034803847),(70,8265105224753342365828),(71,50583239688212),(75,131956026753228),(80,51679127052307),(81,37389040616189916651943964324111057053),(83,340319257460493890709275695937201821098118),(84,609134811717862121814629720211),(87,4685803661178187157829537433280644),(88,16711999614),(89,12081062043),(90,972894631594926228),(91,63475284052849770200481939),(96,572010483016966175),(97,8276163990503171781435140120002620),(103,1878069769794920477),(104,314474553079791129341282615327),(114,77379554481080115515334801),(115,38387564205356127059689510),(122,2150128559605231334346751075393563),(123,314470926191642825358326612016),(128,4161241138),(129,9335174021313602404500),(130,74659618942877144232525993),(132,25703202876),(133,86441664509200697687007261),(135,118211661193350),(136,9445872500154973249752),(137,137455463973027),(138,9187518998432538239112),(140,38388006967746293205024816),(141,626472924366124013823510945937),(142,1139537164662710374),(144,75263823593770421912248452),(152,4685981961960507113520),(153,34714098371530974360876913147404806476809793323014),(154,954875284611965093),(155,1139543211977056432),(157,77380587638373577205080233),(163,1315079681447600132),(164,1315106070263595045),(165,1139537711398051893),(170,2576175538829575270704777070714948),(171,41875732781497202035052443541035352245),(172,810742502202318980),(173,92368641007625),(174,18858631262),(175,616563358684819084086921822376),(176,11073994836),(180,1860123550804615255),(184,41875671934268391080032162850222440616),(185,95668787273862),(189,1062975421308870825),(194,93090977756411202919088134),(196,1121523315305529396),(200,1040433780048076967),(203,1031448024424554697),(205,38388006967746293205024828),(206,102266259734690),(215,8892366584155731239077),(216,9335178524913900683425),(218,9445872502354264948909),(220,8449626698792509481108),(221,136902620913736),(222,15790975927630359339028),(229,1052357243690982083009507115055),(231,1013427027905683604),(232,67798375979969928268801065987965812802),(234,572025878461456415),(235,8523427206229074026629),(237,5050884559675143503170916853530759),(239,68010121084113462272213138),(257,6247244631740855176926266120110086),(263,102266662445202),(265,66498890031621679220834417),(268,169333179719700),(271,11363685274753373151252),(278,170436315299878),(282,463918595072999471),(286,20804247611),(287,1040457422434017446),(289,138546787311701),(290,309054435422420889709397460848769041859487946475159596),(293,1024059),(294,1108009767241474203),(312,8449599694786327117957),(313,851279847053607069),(314,9445872508950931742893),(316,77380587593326032367927453),(317,9445746396066402181280),(320,175930249535519),(321,1819524075560099884),(325,175925014814737),(328,1121523309197664343),(330,29058818110),(333,191),(334,9335178533710866424028),(335,1400689311288639550),(341,74357239914028594649202823),(342,762601290481541885112554242054),(343,262474421489161483201370275844),(344,32704756601788517444756623521200286780203114971140),(345,169333179719709),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(356,9076811514592278274183),(359,16979255381),(362,29319919527918515213860884),(365,9298280544712867447000),(367,4169432575156477370376),(370,954875284611965060),(371,1026932878649892996),(372,1026937276696404100),(373,1026937276964839556),(379,138552693194805),(382,12027664488512367419398),(383,12027736546106405347334),(384,6653437518339196800118881595760708),(387,7969930302377963323527),(394,963883583378350214),(395,1035941177416278150),(396,1035945575865442438),(399,129661205255272507137081364),(400,3763487111394867273767),(402,500937021014793877947694687402670017781769),(404,4026966047),(409,4169428084752600719433),(410,9187519006128850935945),(411,123151745196061),(413,1153060607123431581),(416,8449568166842304348296),(422,15053020595190753755202),(424,923326993851793540),(426,932334193106534532),(428,986377388634980484),(429,119860593524899),(431,15385052987366054699085),(433,7708107968795103873711117114556476),(435,484580867950477526198262923972349360717860),(437,126034501605920164077404172),(440,8744738593318865789014),(441,572017631654445087),(446,9335065929974743072916),(447,138554371768461),(448,9335083938325132976273),(455,13577312604388730724423),(458,15237582624165011775561),(459,4685981958111276752969),(468,69825498677335),(480,1121517267924459716),(483,21104030014091578386176649453187465288),(503,4686036006804966998047),(510,2150170652589545835751205056823317),(517,981902380739747986),(519,114852565035843692616187925),(527,138549740666941),(531,508960090045882399),(536,616563056453364185377967079556),(539,38387453524891684869693513),(540,38387564200851427920691238),(543,436900847076171846),(544,107598382910851810972704773),(549,623997043734141923307509743669),(552,999917878962077846),(553,1085494519158989007),(555,1013428127551529110),(556,74357129229057803179671686),(569,1711436584253612092),(573,69218862422775455957721223),(575,126035128804232467466305562),(578,1085494519158907081),(579,1040401339421261911),(580,7969930299079226892455),(581,53332488618004),(583,170432825565215),(584,990910679573217413),(603,2150173130585465956269840052797468),(604,12839492374438441811996),(605,119688268305299409180672066),(607,9076816019291618295955),(628,1585320401255964703),(633,871594416375427377095636434975),(635,8892371100951109099721),(636,170438530072626),(639,138555177050236),(641,2150173131189928875084353894891550),(642,2555846082366163931527589801771038),(643,2555846082063747991168796903096350),(659,42540407648904413800659071941515722921),(661,5192913425520954070325312720912544),(665,5192905997880718358042014058750113),(670,9445746397715736666272),(675,15436906723),(677,8458299659200478544801664596746300),(687,139103590449315),(694,194072326127710),(695,349852148866651581191082690796977967628424),(698,84628570837614138747052050),(699,11275001941),(702,130857387475110),(704,8412688192242479177875),(705,69825498677279),(714,13245334270803194994789),(715,21103786607844569405602927191204995092),(716,267426484283635819374929559620),(717,11400650846885726838854),(727,13429734148748914294828),(728,13429788193594314162225),(729,307042076661112988414421516332),(732,1085493419445690537),(734,7674777890300112208007),(737,92367500353631),(738,98966516703367),(739,1135039063399170220),(740,1135037413527748780),(744,13208377720715449483311),(750,13503521126143398363182),(751,13503584177088541343790),(752,508960090381426708),(755,9445818463005819134127),(757,8855513641600037798089),(758,131957436235950),(759,131957436039342),(760,131407076245678),(765,106389641581193717739126833),(766,9187519006129790722216),(769,27918319676),(778,4161241141),(785,1121523308258156641),(788,153936526999569),(799,1769950940997263366),(803,76473745681688469708644552),(804,124826276857168573095288894),(810,37783470270965980770877486),(815,37783101282031965672456265),(826,169888908492860),(829,391859901523525685),(837,12544240881519320178708),(840,1585336894333091871),(850,1134976933407924277),(851,170432825442335),(852,1261117858101985300),(853,1787965337157812228),(854,68725651447861),(855,128450877253388956818538501),(856,1823994134176776196),(857,1842008532686258180),(858,1121523307318575191),(859,5111776359163621958010638312194216),(860,15385147558008749203476),(861,1031448573777313925),(862,1769972931565568044),(863,1387155418031472676),(864,9076816018191838306482),(865,4685896366076104794132),(866,270245118055972872),(867,21763099804354644795244548),(868,175929444237329),(869,77379554463065167384281233),(870,4237311749177297976599190155387625303292887084),(873,3449113),(875,3514649),(876,3547417),(878,127243353552982407905656876),(879,572017632325533727),(880,34156213156237182746738736),(882,3514655),(883,3547423),(884,609136323133382044985303826566),(885,3252517),(888,3252519),(890,1040455773166575782),(891,14499618272979467206722),(892,1783483730447679532),(893,168798831488399070399820055888035888775196),(894,1819512527466643500),(895,1842030525603495980),(896,14942340130748496445506),(897,4685781377955248557067136100704369),(899,11252991316006586122306),(901,609136323132990187280253026354),(902,47834259308552),(903,1013428127954018461),(905,74357793383910847391580328),(906,32988906012692),(908,188022998655063),(911,47834460635165),(912,1878068121400131634),(913,307041168527758110209454997532),(915,3350845),(916,9298240002969432629444),(922,3547457),(923,963856087936049173),(924,17614096576441723279870478517482463238),(925,77380587593330983257678030),(926,3991983132392807325053002493891056829720805420),(928,3318087),(929,3318109),(931,38387896273771601955635238),(933,77380587521266241588404369),(934,3481929),(935,72845344589573134576918664),(937,92368775725188),(938,623994323798635254335147655364),(939,14610298737421724516418),(940,981897982156275784),(941,954843394345042004),(942,1134987379439861884),(943,80273342496894),(944,131951194325124),(945,24093122670),(948,963850593599782998),(950,4686035991410395021341),(951,3375124),(953,4612100396326377136148),(955,69822209843208),(957,3449175),(958,33249297426088229769650238),(959,1121515618522431574),(961,1035908187637710950),(962,5132016674573996467982646822371460),(963,42540184495352216362342998616412053664),(964,1008886589873487968),(966,463918595274350621),(967,8449622214436684669076),(972,3514721),(976,572025879400980511),(977,3449189),(978,3481957),(981,3383655),(983,3449191),(984,3481959),(985,8892362086054467592393),(987,277331515939669825596911108140),(990,77380587593325485431103688),(996,3481969),(997,69823015329840),(999,227056332455986),(1000,29140279615517),(1001,138548934582325),(1002,8892362091552025682056),(1003,10940022939),(1004,136354073264332),(1005,562996686222655517),(1007,1040457423172247716),(1008,20804157471),(1013,3137845),(1014,8523726931),(1021,77380587633869427754893516),(1023,567659615707269205023576119856194640101420),(1024,633901772974213054940499288148),(1025,1013431426489106595),(1030,68916926151808524284928198),(1035,175930384195601),(1036,9298280541413728583896),(1038,13134590746619634556996),(1039,4686022487209253781535),(1040,572019278640160788),(1048,69826371133527),(1055,572024229395660831),(1056,534855084371945943980223676552),(1057,80273342496798),(1068,1139534415213011092),(1070,14227767359),(1071,5050884559070533019411012589469828),(1072,257522057164172478927826354196),(1073,10939441205),(1074,567040921078029975302104744073),(1075,8458398706495535807934371929292853),(1076,9187478468785342161058),(1078,1031445275377049801),(1080,9445872495206566863053),(1082,8302007727800288780421),(1085,1026930674659663941),(1086,1966243),(1087,8302025743298712903840),(1089,9224493560170953719986),(1091,15053034108739421585474),(1093,4612140935321771155529),(1095,138546787033108),(1103,279807395833728110513388732462),(1108,693278461854829523738739417154),(1109,98966516506685),(1110,31435871776159289402007620),(1111,436899747497435206),(1112,37782510950190059893456927),(1114,484618588364569441975596151147387133788180),(1115,8449626711988192723080),(1116,9298240002969432727748),(1117,9187469457737461080260),(1118,693278461854797997441634811922),(1119,8043748803320638677191),(1120,841831266642862133021270769670),(1121,12101532530700077006853),(1122,1585320401323089951),(1123,77380144799411771899838671),(1124,136905774579814),(1125,42540427933789595742189732397735125202),(1127,13134969048988400787554),(1129,34088887427092),(1130,13208440776058035019846),(1131,32988905857044),(1133,58488567395543243858346433611403673604),(1134,9076770979996205965462),(1135,9076798003793396162710),(1136,103372345096056920938889303),(1138,99136086640987943144554504),(1140,136349240836228),(1142,5192923313018056930514794256171016),(1149,18791178269),(1159,8523538463),(1168,69827377741911),(1176,37783433323421443952320585),(1183,77380587498748243787415740),(1189,12544240880419607224340),(1195,8449622212786611527828),(1197,1711436586065502237),(1199,881501563393400308432514744324),(1201,14093884496543895789647),(1208,21475328031),(1209,508960090381320209),(1210,3813571725788089097428966604677465285943738412),(1211,76473782579684614330622005),(1212,9335137992517186986129),(1213,1720444885033271358),(1215,188022797295701),(1216,114860497212369227316109380),(1217,38386973864503724162400276),(1218,3416421),(1219,279807698323500494243930701892),(1220,69824693051423),(1221,51682885550100),(1222,51682885550088),(1223,436896997308620808),(1224,1540284404713701407),(1225,169330495414325),(1226,169330495422517),(1227,3383639),(1228,31435281412784490321313800),(1229,3383607),(1230,2547993),(1231,4161183764),(1232,5704761397),(1233,3416445),(1234,4686036006802081357844),(1235,4612235516962065334364),(1236,7564052382712138514580),(1237,5050914272352001734069540814921926),(1238,14093884496544566927422),(1239,56494238554700765427051661551607029764),(1240,69827377766487),(1241,11879637126),(1242,51682885410845),(1243,8389115963),(1244,27717001310),(1245,188574767759422),(1246,572010484828979260),(1247,4564091872093458728512109260570781),(1248,1720444883154198590),(1249,20804255797),(1250,7895593806104547966996),(1251,3383679),(1252,3137917),(1253,6936791021115222950025),(1254,391859901523443743),(1255,5132043909859618804046894355202205),(1256,7969952822025367298181),(1257,7969952822025367494789),(1258,309521886228302930912586989648),(1259,1387177408264028189),(1260,169330361147421),(1261,1153060609405583580),(1262,13208364209916567396422),(1263,13134644792563942072388),(1264,563017030878871612),(1265,117108928127037),(1266,2293897),(1267,4686036005155297280092),(1268,210562987049040),(1269,3121461),(1271,572010484359102495),(1272,468430991934406694),(1273,2548021),(1275,3416405),(1276,76473450452711899523522708),(1277,2941237),(1278,436900846740570182),(1279,3579082728199984545812),(1280,1589840494832894014),(1281,38387564200851427920756767),(1282,75264524642111616764641415),(1283,9298240002968425955524),(1284,2629941),(1285,1724931989905834064),(1286,8523368657784919367830),(1287,8043730788922128744582),(1288,15385039467770274086965),(1289,25692699239112873404039188),(1290,27717001269),(1291,7933005284632488460420),(1292,572024229395562527),(1293,4685968444013859700798),(1294,1013427028241260745),(1295,1720444885033402430),(1296,210015244730462),(1297,210015244755038),(1298,77380587521269540660617424),(1299,3137857),(1300,8043744301370278731862),(1301,572025877991653407),(1302,572024230267830320),(1303,2629943),(1304,169330495365156),(1305,136905774579798),(1306,14130714927699797540944),(1307,9445872508951536042172),(1308,37783101291044111051563044),(1309,13171484234767120597040),(1310,262470492037476332793191841836),(1311,4026925064),(1312,9335065932723857768561),(1313,309517654655861357337215934537),(1314,9445872513898734067869),(1315,14093884491596093440062),(1316,9335025395928627650708),(1317,609131789255712101702833127477),(1318,972890232944377992),(1319,3416373),(1320,9445872508949925167261),(1321,434205),(1322,1878069770868924493),(1323,6490685544094578573011241157541941),(1324,572017632124321840),(1325,20737130544),(1326,3514709),(1327,9445872513900143747292),(1328,114860497212371975625351241),(1329,123314603042287727034376258),(1330,9335052421375286984858),(1331,76473450434700799750308045),(1332,12544348975607361216585),(1333,1531270607113969684),(1335,9335178533710127866013),(1336,131407076188334),(1337,77380550699847784177729733),(1338,9187518998432269762696),(1339,4686036006804967112752),(1340,1121523308191031383),(1341,4686035998008270037021),(1342,7969898771130975584391),(1343,69827377725500),(1344,2271810634803806764752605657825289),(1345,69823015305254),(1346,616563962963247939863517847605),(1347,56629748187143),(1348,468418346611163144),(1349,4612235510911798231069),(1350,3121509),(1351,1391681012522254396),(1352,14020097521897922011165),(1353,136903426220116),(1354,74357276762474696936931475),(1355,633901471333108000992504938695),(1356,7969952819276588228756),(1357,102770058275970783923052564),(1359,76473745609631424755228819),(1360,170432825540646),(1361,8449559153044570308740),(1362,572025878327312444),(1363,153935184723973),(1364,1031448573777617060),(1365,139103724937379),(1366,1400688211777126460),(1369,20871348255),(1370,7379269655361812578376),(1371,210015244632123),(1372,175930383663135),(1373,3449161),(1374,31435650401713008532815880),(1375,13209309965838315200559),(1376,38387453470838591924379686),(1377,4686022485557972975654),(1378,111225344864159682825822285),(1379,1720545490481430559),(1380,9298240002969432588484),(1381,1139514621721690274),(1382,4612235510914550038588),(1383,77380550699847784177729740),(1384,169328817643556),(1385,140754200223957),(1386,74357461319994025059098759),(1387,126035128867289459990233148),(1388,1139536614974398665),(1389,21475876912),(1390,1139536614974398628),(1391,34155733486841473700233236),(1392,1824004582758588422),(1393,1787969188669833225),(1394,170428463489062),(1395,4686022487209388245054),(1396,8449599696438547423365),(1398,3514711),(1399,5704687647),(1400,8892344072204908527752),(1402,9445872506202488275101),(1403,3579091739247999860806),(1404,170432825565222),(1405,9335160511064878801074),(1406,1711437685778513980),(1407,4686035998005317124127),(1408,1387199398496583700),(1409,4612172460519632535612),(1410,1531305793096949828),(1411,8449626716386238996613),(1412,23689936956),(1413,169333179981877),(1414,563017030140674077),(1415,562984041838952484),(1416,279256165802983444),(1417,68723637919764),(1418,68725181497397),(1419,2547732),(1420,633901773749088904827306033340),(1421,1585329197751697481),(1422,8456208437),(1423,13208332683068834390054),(1424,572004986129915935),(1425,140754200355032),(1426,563017030878797872),(1427,14020097521898996146268),(1428,1139536614974136484),(1429,423386199231971366),(1430,9076811516241478590614),(1431,1441214010481057852),(1432,1085494519158710445),(1433,69823015329812),(1434,972894631594008597),(1435,1121515618522431560),(1436,1711436586065731629),(1438,9335065929974743187652),(1439,1153058410315129033),(1440,1585329197751713809),(1441,114860497212360430753120276),(1442,12544240884268099321929),(1443,98966516178965),(1444,68725986992181),(1445,3547447),(1446,15385039467770878173204),(1447,38387564223370526038982704),(1448,4612194980716322824245),(1449,3547445),(1450,1711498158918287452),(1451,3023129),(1452,4990044759107632541712051183304840),(1453,1711436585126035539),(1454,1139547610426384600),(1455,4169450606599229636625),(1456,34894767858756870265132534910787480476180216758316),(1457,391858252256002086),(1458,20871020552),(1459,8523522101),(1460,13171547294508356771932),(1461,1032479775865302696978226421820),(1462,1157562001888608368),(1463,68010268698602296885616785),(1464,4161060872),(1465,28226666638434625639966135747261900455027245752364),(1466,1121518367436087494),(1467,2531609),(1468,15369609379),(1469,69822344200230),(1470,990910679572062229),(1471,22078980104),(1472,1013431426488451100),(1473,74356907868128919269032070),(1474,47834460618781),(1475,50583239802900),(1476,75264118746180302954217619),(1477,175930249445405),(1478,3800443658184346378260),(1479,2629913),(1480,2629652),(1481,4161142804),(1482,117653516230709),(1483,136904231526496),(1484,8892344072204908544136),(1485,38387564236878025916399665),(1486,20804059167),(1487,563003285574426677),(1488,136903560437846),(1489,262468980437398880948345544710),(1490,8523137032),(1491,8523404687681584226503),(1492,12618144960200697258015),(1493,15237506058024617959494),(1494,14093884498193834369118),(1495,1531292598487629853),(1496,77380144799408473029337248),(1497,1121523316177813670),(1498,8523409190731657134287),(1499,9076811514592278274246),(1500,93095700780472947628744754),(1501,1031448570488528965),(1502,4549872033103966266778950729439387015143039042),(1503,314470321470415540720478142508),(1504,1010197459362789713817104908354),(1505,1720444885033213983),(1506,945894393560867997995703517246),(1507,9445872508950931792053),(1508,63140865368410444705342629295335899156),(1509,2924825),(1510,77379554476576516559077533),(1511,14020088513050473963580),(1512,4169401060404647936060),(1513,9445872508951536099516),(1514,8855473099851636269140),(1516,626470505961037424157638836400),(1517,9445818464106471563440),(1518,8302021240249378193558),(1519,1711436586065633325),(1520,38387896273771601955954735),(1522,72846082459336082153635976),(1523,572010485097603134),(1524,7969925795479666851976),(1525,1121527164602982598),(1526,20804255763),(1527,1531277205727518788),(1528,623997044287571266022216900756),(1529,1585336894333083733),(1530,18791178259),(1531,1080994217999442092),(1532,71939388270291888180371598),(1533,50583239639060),(1534,77380587498728999716487330),(1535,1720444884026662943),(1536,65289669037080275546341511),(1537,9335025395928628043977),(1539,1823994134915096582),(1540,136352931848208),(1541,7261716721353962852079567725461605),(1542,1720545490481061935),(1543,119860593524862),(1544,5192923328738667936553635033972896),(1545,1585329197751640141),(1546,7932996253789706584092),(1547,136347965464671),(1548,1080994217999245484),(1549,4686022485557972819994),(1550,194072325898302),(1551,1139537714687090857),(1552,1585335794821406800),(1553,208924121587772),(1554,14020097521898996146236),(1555,990910679573217301),(1556,229260254863442),(1557,990910129817329812),(1558,8117535783463566090397),(1559,208915598639163),(1560,1720444884831576111),(1561,76171514123162432324763740),(1562,307042983687519092713074475052),(1563,307042983687519092713074475057),(1564,2271892346101135253292025345753104),(1565,8523395679932775022793),(1566,9076798001594171465878),(1567,5132046385135418986504954857439401),(1568,1139542110049312935),(1569,20804149295),(1570,116556756082772),(1572,108211847831768195333365839),(1573,13134568226422474448964),(1574,693278462113119973416117018690),(1575,77380587498732848476881044),(1576,1071983720276877513),(1577,990910129817288852),(1578,21476384830),(1579,175930384293947),(1580,108312969494662),(1581,626466878925324163788406595746),(1582,4160913427),(1583,1720444884026376251),(1584,8043748802220925706402),(1585,2271899778577775274351287710793772),(1586,33854018585804027250196524),(1587,981902380337037398),(1588,1711471770773463132),(1589,1531274456948449348),(1590,4161241108),(1591,21104030014092484490141951880159698975),(1592,1842034377115516977),(1593,3547144),(1594,468418346611146760),(1595,1445725307562344510),(1596,309519165813126866775161995317),(1597,1040453574143418569),(1598,564566552341255224669725327508),(1599,8523368657784785150088),(1600,1117025213370474697),(1601,68916741670855888258367620),(1602,1117003218305491076),(1603,138546787393631),(1604,238059300585525),(1605,9076798002144061571218),(1606,11363649242107861958661),(1607,8412697195593711812805),(1608,4564077015301645584507787325751447),(1609,2941239),(1610,197366498344998),(1611,122408425186410819356295234),(1612,25703202835),(1613,119688342092277903713206338),(1614,4685909895568832315421),(1615,1121517267924459668),(1616,15034212557),(1617,2550390792),(1618,9335174030109158318237),(1619,154489907527790),(1620,9076879075184429613254),(1621,68010121102126211715899504),(1622,7261909808262209505806627541467208),(1623,7859209291242790887558),(1624,968391031363379333),(1625,68916741666347340694356100),(1626,237501021913168),(1627,9076838540037124849798),(1628,1585336894332993567),(1629,972891882211819653),(1630,68916741666351189388239046),(1631,69825498636336),(1632,972894630655205523),(1633,138555311235258),(1634,69823657410009289765077124),(1635,131957436063918),(1636,18791079943),(1637,16643711061),(1638,20804427807),(1639,1067478469435760772),(1640,116561655931021),(1641,123314344747336099095494722),(1642,157236471259150),(1643,267919558568477607174841064820129082938210620164079682),(1644,170431214927919),(1645,6287809451552621441090624690470916),(1646,51509735027119074660946957828498800644),(1647,13208337187768711651407),(1648,175930249560117),(1649,175930249420817),(1650,18777495616067495222851165422361100332),(1651,1711436586065690677),(1653,1585320401457192977),(1654,9445746393866841956512),(1655,572017632392921147),(1656,257522056610770156716539805716),(1657,436900847076171858),(1658,1715924790651093072),(1659,69825901371479),(1660,13135149190774271000644),(1661,51682885672980),(1662,13577312604388730871825),(1663,436899747228958751),(1664,344407132413728640570574193641970438930600),(1665,4990042280206309504225034221305990),(1667,13208377720165357969481),(1668,14093884491596093464607),(1669,138552828133500),(1670,1585320400987488287),(1671,129757876101284),(1672,129757876101316),(1673,9076770979996407218326),(1674,1121515618656649288),(1675,959366237707739270),(1676,1121527164602982497),(1677,9187518998432739565764),(1678,594280438199043157025853948038),(1680,8449599696438547857609),(1681,8449622216635707965641),(1682,9445872506202488479932),(1683,9445818463006959935664),(1684,8707894651365021622478),(1685,12544240884268099248148),(1686,13134590746619634556964),(1687,436900847076204631),(1688,68725987041367),(1689,9187564039927510933664),(1690,1531276106215890964),(1691,9224480049372071608498),(1692,169328817643540),(1693,8302025743299115630788),(1694,18791178293),(1695,1153060607526084765),(1696,53332018757661),(1697,3547156),(1698,1031444175731146949),(1699,9335047913376740253780),(1701,18790916125),(1703,21475229727),(1704,36875853429412795251048468),(1705,7261711771709979369254528056352851),(1706,1080981019094589574),(1708,77380144799411771899830473),(1709,8117540287063193264261),(1710,12987079838376689000521),(1711,188025011920983),(1712,139104865665236),(1713,9076883578784056991945),(1714,1153060606586691772),(1715,1071983720075550921),(1717,986407079945412756),(1718,72241804197143180798927044),(1719,8080646798915438805127),(1720,8449581680390569533588),(1722,1121515618656649312),(1723,9335178530960543547549),(1724,5192923331459230673061211648098472),(1725,1040457422433755271),(1726,1544801748974714930),(1727,51680402202650),(1728,170428396429350),(1729,9187491975735597891741),(1730,1153058410315129045),(1731,136905372737751),(1732,9187519004481194483847),(1733,1139543212245663908),(1734,9076770979996205637767),(1735,572017632325795871),(1736,77380587629366377950445736),(1737,140754200232147),(1738,9335137999112780685444),(1739,18791079953),(1740,1387190602873348146),(1741,1139528917520589001),(1742,8892303534860459868296),(1743,1130525566757953671),(1744,423372453188984858),(1745,1135006070466060309),(1746,572025877857533981),(1747,188022797295635),(1748,990910679572783251),(1749,116560313417749),(1750,8449581680389965119635),(1751,8117288054694580748349),(1752,127008962543780),(1753,954873081829687305),(1754,41875671934270506774071019840575439016),(1755,1153058405079498836),(1756,1071983719337238694),(1757,140754200232151),(1758,20804788274),(1759,20804788277),(1760,13577312605488242302993),(1761,1135039063399170237),(1762,626473528386311963368935227592),(1763,76473819441644812828483746),(1764,227055460081726),(1765,9335133486711153532949),(1766,12483715221),(1768,1720563082667499607),(1769,309514329740872988338566889478),(1770,954873083440439365),(1771,107598235323386772274618404),(1772,12684083220),(1773,1139536614974202029),(1774,1031442526463664276),(1775,9445746396616225054880),(1776,963840145017708597),(1777,238052790648870),(1778,170982581944430),(1779,18791604244),(1780,14093884498193632993367),(1781,609138741169542762574323712134),(1782,1108012516289085603),(1783,8449599694789079015572),(1784,1040447525889581191),(1785,175930383761439),(1787,623997044545875231447554105545),(1788,279808000370424893023302664236),(1789,131957302001805),(1790,9335178538108174434461),(1791,77380144799410671918325920),(1792,1139547611433017560),(1793,77380144799411771899814089),(1794,119860593524904),(1795,14362091615),(1796,1116978477884252253),(1797,92368641335345),(1798,9335178530961348853917),(1799,77380144799411770892746909),(1800,1139534415213011140),(1801,1711436586065559597),(1802,999917878961823879),(1803,999917878961578119),(1804,1040455223679312073),(1805,138546988941399),(1806,2576128491667288936085707345477676),(1807,222108462866476),(1808,1022438075987951764),(1809,193520556818509),(1810,1139547611433148632),(1811,1139547611097399511),(1812,7859069666459330330756),(1813,1080990362929848399),(1814,7969952817077363474565),(1815,77380144799410672321093833),(1817,2515281262251981731506388558430236),(1818,2515281262251981731508037960089628),(1819,1585383623577272404),(1820,116558701961237),(1822,6247229765882061438279230744051718),(1823,8154433775210881163462),(1824,119687567288493311217205314),(1825,4026941471),(1826,262470492295739760873408970758),(1827,8117526774614708363397),(1828,9335047914476721061916),(1829,71335072983978957992427717),(1830,1108016365720846471),(1831,309519165997544756919495245870),(1832,14093884498193834369086),(1833,572025879736934453),(1834,519972560685230346670207241320874834755615),(1836,8302016732800721682577),(1837,14094753694022032130095),(1838,1441220607819104301),(1839,479138343962291101425352960164701283926060),(1842,815249400095998013),(1844,1035944469373296661),(1845,1139534415213011077),(1846,8389115957),(1847,9445818463006959673489),(1848,1842030525804879918),(1849,8449599694788474675347),(1850,1585320400853246025),(1851,32040297616812779986280454),(1853,1711436585126027349),(1854,8892344070555641102472),(1855,123151745458229),(1856,8302016736648811298949),(1857,479138676634410564464328488649847200038956),(1858,13208422760010325221414),(1861,567041827846181653771925487748),(1862,435579043897361968613270922093486078681105),(1863,564555066070058200467288162436),(1864,208915598770235),(1865,210015244730478),(1866,15089999660526044921902),(1867,8892371098751414640836),(1868,572025877991751711),(1869,14093884491595489198127),(1871,1013429776953188478),(1872,1035947774888738918),(1873,92367500337239),(1874,1711436585126035509),(1875,1819512527668027438),(1877,1008905279020638229),(1878,1540278906820042759),(1879,13134550211474074664996),(1880,1080962874132307989),(1881,107599010140684363212816420),(1883,626466576952128180762808254664),(1884,72844643581776435227148424),(1886,1387164214124494893),(1887,1396277519539650566),(1888,9298289548613520146631),(1889,1842018981268070406),(1890,14093884496544566591535),(1891,13577375657532561621039),(1892,153936526999559),(1893,1085493419445952708),(1894,136349911523349),(1895,136345952182359),(1896,16644038719),(1897,462804624196584106184806590227570263031828),(1898,15385147559110341468186),(1899,9076883578784056729766),(1900,1117016417478754461),(1901,5192923329041010089933933198516386),(1902,14093884491596093382687),(1903,69825498636373),(1905,9076811512392852299977),(1906,77380587539282836839481501),(1908,14093884491596093440031),(1909,111225344864161882049978405),(1910,11474370266987869544486),(1911,21542658055),(1912,508963389251969103),(1913,74357461319992925010313353),(1915,8523413694331284504783),(1916,3911169158622877384757),(1917,53332153065545),(1918,623994323798635252136325742724),(1919,792315781208162599688567537693),(1920,1139547610023682263),(1921,1085493418036633764),(1922,1013431426489106600),(1923,609139345632452554493869236386),(1925,92915846799445),(1926,69521204585161854402232454),(1927,127006881923183),(1928,114859316620748507757060116),(1929,38388006967723750465118228),(1930,69273259515924),(1931,9150598490336890831049),(1932,1004350549686394900),(1933,135805055565988),(1934,5071218964876397398796687138766994),(1935,11438089338217015337010),(1936,2535563671855448907461402672087084),(1938,77380144799408472895103136),(1939,4685981958110806712351),(1940,1139540463332327612),(1941,9445818463005617758384),(1942,8456413237),(1943,138546787295285),(1944,75264155684703896891342982),(1945,77682819084264536679022688),(1946,963886876879126588),(1947,810733703357505628),(1948,1010193228122389529720215117890),(1950,508960090515554321),(1951,4685968442362444505105),(1952,238049972158517),(1953,16643694645),(1954,14093884491596093177907),(1955,1139532216055480416),(1957,1121523316176773159),(1958,1121523315975774305),(1959,1085494517682479270),(1960,1117024664284897353),(1961,1031448572972146821),(1962,1139528367697264668),(1963,1040457421494231173),(1964,9076879075184429351078),(1965,111225344864159680141066285),(1967,810742502202318983),(1968,1139540462795194525),(1970,76473745654667421163258044),(1971,138555176222816),(1972,65289410579971019784634500),(1973,9445872513899338244253),(1974,11474446833129337110590),(1975,109956867620917),(1977,14227791956),(1978,68009751991577410062631048),(1980,14906410425567597281333),(1982,77380587539285585618550941),(1984,7969925795479465033863),(1985,2576170584952838601561957374214188),(1986,92369446412309),(1987,122106193763037307189305397),(1988,84627464001418128489758724),(1989,1139547611097522392),(1990,33551454927356013437829124),(1991,153935184896008),(1992,905316444639821961),(1993,124809201172684),(1994,1153060608063275196),(1995,9335137994716412027049),(1996,1153058410315030729),(1997,69825498636341),(1998,508960090515644436),(1999,51682885410835),(2000,11275329599),(2001,14906410433264178659372),(2002,1139547611433017557),(2003,77380587588826833874542796),(2004,1139532216055480488),(2005,1139529467276009619),(2006,2891796),(2007,53332622835732),(2008,436896997979709460),(2009,1139534415213011124),(2010,8449626720235536687237),(2011,2292174757820739162940198124306436),(2012,14906410433264648798261),(2013,1040457422299799716),(2014,1067478468093321348),(2015,1010193228122421061514877747227),(2016,1139547059999383758),(2017,76473819473161766634635465),(2018,1026935627428962436),(2019,39881687934005673171805183348067860612),(2021,14906410433264648798268),(2022,1040457422299537541),(2023,1139534415614607388),(2024,1819512527667970077),(2025,8302007721202883371144),(2026,1441321209106374676),(2027,42540427871885943911077496508270485557),(2028,990912329042010308),(2029,1139531116745236676),(2030,4026966036),(2031,136352864796681),(2032,76473745654668521815842913),(2034,9445746397715535339721),(2036,107598382910852910686052425),(2037,77379554490089514330611913),(2038,810733704968315012),(2039,1139547610023633044),(2040,5192923328738667936553635034046664),(2041,1139547610023633084),(2042,102769504914180970155360265),(2043,1121527164602958022),(2045,1080990367829262441),(2046,6678514081137148731528),(2048,1585320400316342301),(2049,1376319),(2050,9076811514592278274198),(2051,75264524615086170844102863),(2052,108203030288100962368938063),(2053,77682376308355324911845512),(2054,1010191112170163810792387452994),(2055,14093884489946221633567),(2056,14906410425567597150237),(2057,7140200496266596183360915615793181),(2058,1842008535035191302),(2059,125908377215139),(2060,262463237855234218179547938820),(2062,32038969464750270773895174),(2063,972891882211803271),(2064,12618969118932506058814),(2065,1085487370991116421),(2066,1540287703718486023),(2067,792366254119457978483499835398),(2068,8449622216635707891876),(2069,7969930299079092674725),(2072,33853833920188962826453008),(2073,851272697073377333),(2074,633901773859710816426825261256),(2075,309517049787042102961596702726),(2076,9076811516241478590662),(2077,9335174015816043831444),(2078,1724947384947802165),(2079,14020966716627682312237),(2083,139102583947432),(2084,1117016417478811854),(2085,1842126184927273026),(2086,9335034403677772824780),(2087,636374026496685892793458303111),(2088,9445872500154771898583),(2089,14093884491595690663998),(2090,1062975420436652196),(2091,8389042205),(2092,2293765),(2093,57181517570055),(2094,1842148723640483846),(2095,544758907139085351666620579974),(2096,999917878962077875),(2097,572025878327296031),(2098,9187509990133503131796),(2099,572010482547023901),(2100,7821991497737477521461),(2101,116556621946933),(2102,572025878662783007),(2103,135255433986211),(2104,990910679572979859),(2105,1121528813870391512),(2106,1472735356159115308),(2107,1139547611097391305),(2108,34088887427101),(2109,8302016732800453058632),(2110,69823015329821),(2111,69827377405981),(2112,886464203882927368394676707396),(2113,15839568035),(2114,1135030266232430748),(2115,9335137998564702724284),(2117,69827176546364),(2119,7969952822025702842501),(2120,1085494518219399334),(2121,4685981958111477760031),(2122,572025878327058461),(2123,68726725001276),(2124,172884213875458018691234231915361341915180),(2125,4686036006804967432262),(2126,4685909895569302224958),(2127,4685981958111746572326),(2128,9335174032860353568969),(2129,77682302426795191360143496),(2130,21542985822),(2132,626472924403044530715318878376),(2133,9076883578784056729769),(2134,5192923330552536308345290353926313),(2136,16711491636),(2137,16912465973),(2138,959370086870974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c41e8c6f01a1 0xa2411b8003113a 0x34611b88a10162 0x7ee450858b1131) (w 0x190401d80d11ecd 0xcc0c481bb02ae 0xee02b8237009a 0x1d5c068c5d31435)) (q (w 0x2fc62e41579936 0x55c0018c7515c6 0x37542518497077e 0x227444988a12006) (w 0xc0fd8025112e 0xcc02681bb1132 0x15c5918699046e 0x20f2012c03b0162))) (q (q (w 0xefc68c85cb1b1e 0x9444888a1112e 0x2c8c01d86990162 0x9602b8237009a) (w 0x1294328881f1079 0xee44988a52006 0x3e2c8398033112e 0x15c01280b1046e)) (q (w 0x8cc7a5843c804b 0x1fdc3f88b4b0ef6 0x1fda019c2891d26 0xa247498033052a) (w 0x8dc2e58651112a 0x14aa019c0570162 0x1a742a286410a66 0x8dc6bc8f670066)))) (q (q (q (w 0x9423780570d3a 0x1362a287de8067 0x8844418ec10d6d 0x5c41a9840b009a) (w 0x151411b8deb0026 0x89434441578c82 0x5c656e85bf09a6 0x1a142f4865b2099)) (q (w 0x19dc78e418997fa 0x88411281890986 0x5c41728db11a22 0x4c00581571bb6) (w 0x19046f685451bd6 0x411c6da4157846e 0x190411b864b02ae 0xcc012846f00ae))) (q (q (w 0x55e85888968067 0xce019802508da 0x15c0198463172d 0x35d40124033804a) (w 0x15a0b8c057046e 0x626012846d0376 0x131456785e31c09 0x4b41f5853b1c1e)) (q (w 0x138c49080b08377 0x6ee34e86630376 0x1a2c21e8ead0e71 0x27dc52a899714d2) (w 0xfcc00186d10d9e 0x1a2c81b8b4483f7 0x88617a82ef07e6 0x188449881d10161))))) (q (q (q (q (w 0x1bcc25d865f1d7e 0x2fc7618ae10d56 0xbbc1f985630196 0x271c3ba8b4b05ea) (w 0x3ac00182210ed6 0x26ba0e8c18903f6 0x3acc5b58999034e 0xb144c280030b16)) (q (w 0x1de44fb868b0196 0x22820d3c3f3087a 0x1ff2110c057046e 0x88411b881b0376) (w 0x7ec6cb81d1034e 0x6241628b8500ae 0x2e40a08e64834f 0x1a2c2a98c2303fa))) (q (q (w 0x27dc4c289a30e42 0x164c2c682c507e6 0x3a4c05841bb8b22 0x164c2c781bb0fde) (w 0x198c02b8189034e 0x2e820c4c0571742 0x15c0c48f67059e 0x62485888988313)) (q (w 0xce0b8803302ae 0x2a4a0abc2890161 0x30a019c0570066 0x37244d189e105de) (w 0x1cb482e8621000a 0x415281010e56 0x2e5a000c00304ca 0x9402b803308d2)))) (q (q (q (w 0x30e25a8e1c8067 0x556162858b02a9 0x288c27884e70699 0x268c4e3904b14c2) (w 0x1e4c3c886d913ee 0xefc0018c210f3a 0x2294020883c82e3 0x15c19d81070006)) (q (w 0x143c012843508de 0x94325831b0066 0x626325833a8083 0x92020d0b10081) (w 0x1b7c41e41a78efe 0xdb4325861b03c2 0x114c502801706ee 0x11bc10486c10b96))) (q (q (w 0x143c0128041034e 0x15c598819d0636 0x15140198d190bca 0x93405b41bb8c82) (w 0x32dc2218447056e 0x82436081d70376 0x2cc42a28641033a 0x69c237845300ae)) (q (w 0xc6c28780250082 0x2de0198d190bca 0x4e45bc82e51b61 0x1040d380b7001e) (w 0x30c456d40b78636 0x1b3c36b89c70e66 0x13c451e834d2096 0x2a94573826304ae)))))) (q (q (q (q (q (w 0x1294328888b17ce 0x227445288930512 0xcc00180b71132 0x2a8205bc041034e) (w 0x27dc4cd84110c4e 0x1c8a09cc6d10d9e 0xa940d18c0d1b02 0x2d2c1b589c715b6)) (q (w 0x1e743c987910e6a 0x412c1a68e75076e 0x18cc341859d0272 0x2c642bc8163092a) (w 0xe0c5d385e32122 0x381444e8be71baa 0x34fc14488991b6e 0x42a434b8277194a))) (q (q (w 0x69c23780b70cc6 0x9402b80030c82 0x41c18d80330a1e 0x2adc39140b78082) (w 0xc040f281e90bee 0xafc39a8abb15b6 0x1d141a6879d0f2a 0x31348258b1b17a2)) (q (w 0x414c1df8be70006 0x8f451e41398512 0xa9473a81e503d2 0x1b64399879d15b6) (w 0x271c82981390dae 0xa245f380031336 0x39d45e085188273 0x4e436787912096)))) (q (q (q (w 0x224c4508be7077e 0x158c1448003113a 0x15c33181890066 0x224a09cc107004a) (w 0x2294450845f02e2 0x2dc09c8895113a 0x2c40208033004a 0x5c5074041a162)) (q (w 0x4e60b48032816f 0x3ac07780bb15c5 0xc3ab81390d9e 0x4e6020881b113a) (w 0x5a6272849b1a5d 0x5a409c84ab0d69 0xcc020881b1df6 0x19448454139912a))) (q (q (w 0x172c452841f0162 0x35020b8cd192152 0xc6c0b888991baa 0x224c01980411036) (w 0x5c6012813908be 0x106444c82bd0649 0x27dc3e480f11a56 0x1e743c987970db2)) (q (w 0x5c445083bf1636 0x206c0638033094e 0x4e422f88930082 0x19445864041804a) (w 0x4e649388270512 0x224a020d0b10081 0x1048588b372162 0x345444a4171804a))))) (q (q (q (q (w 0x9602080250313 0x10668584651201 0x2c20d1cba100ad 0x9401981711dbe) (w 0x23d2012c057046e 0x2412019c46b08be 0xce01988f308ca 0x24020b8ca010a29)) (q (w 0x25a020c04108d6 0x3dbc01941a78902 0x119401282110296 0x74624788488377) (w 0x74401280cd162d 0x52c01980b10376 0x41e20ddc0250422 0x73437041d784ba))) (q (q (w 0x94c73b81fb8382 0x8440a581d08443 0x42ac13c4223804a 0x3d54433858b1246) (w 0x9444ec84951f2a 0xb14508894b0832 0x11a44829047019a 0x6ec3208f331232)) (q (w 0x8440a5891b10de 0x9be4fb8a4f004a 0x1a5c13c90ad0471 0x9fe01282110c82) (w 0x38cc14ac3650601 0x3ee458d90530e82 0x9fc49183bf0b16 0x2704413825109ba)))) (q (q (q (w 0x158c14481d7054a 0x247c43786630006 0x103401282110296 0x6ec18d850f08de) (w 0x1e6439587f704de 0x1c744cd8b4b0e9a 0x246c11187170e36 0x2c401282110296)) (q (w 0x2c46f089048447 0x9be01282110296 0xb862a28e4b1a21 0x5ca0e8cb4b03a1) (w 0x17a45d981751ebe 0x319c2e081738742 0x131c26c8d111b62 0x11a448c8d190846))) (q (q (w 0x94108814b04de 0x8440b942e38446 0x3f343744173804a 0x34da177c5450016) (w 0x319a17ac4010cb6 0x83c17a8d290b7e 0x4c2f7819505eb 0xbbc0ac81751e62)) (q (w 0x52c32081b502e6 0x5d62a280250422 0x5d20dac403153d 0x34640dd831b0c96) (w 0x88c23489191fc2 0x94108814b04de 0x5bc44a417585c6 0x2ecc0ce8a9f056a))))))) (q (q (q (q (q (q (w 0x346443783a10bd2 0x8440a584691232 0x151459486bb004a 0x88c0ba8db10836) (w 0x52c44a42e384de 0x17ba177c0250422 0x3bcc5ac4311832a 0xb8c17783110322)) (q (w 0x34647f081751652 0x151413784691232 0x52c320886f0446 0x6ec18d80250422) (w 0x17040c88bb282eb 0x29941708785088a 0x117c0dd831b06a6 0x2cc31e854502ea))) (q (q (w 0x94108820f001a 0x16fc32586808167 0x2ce31b80b3012e 0x94c664890d1ced) (w 0xa9455086bf0342 0x1cd45a58b5315b6 0x7fc1448e930fee 0x110c441864f194e)) (q (w 0x2c42f78ca9037e 0x2bec04b804d0282 0x9432085630166 0x151468c85cb08be) (w 0x25a059c1750376 0x2f420c8c4cb09be 0x2d9c488882504ba 0x12540dd80b10512)))) (q (q (q (w 0x117c01280b30322 0x84411c40b382ea 0x1a5c76d8d788447 0x5d422f81bb0636) (w 0x39fc483426f9556 0x117c13780b305c7 0x2ce012817508c6 0x6542a286410e25)) (q (w 0xa240eb882885df 0x111468c84930322 0x9340588ca90bde 0x118c0128641080a) (w 0x2cc32e81950a8a 0x2a7a0c8c17504de 0x34440a982b5080e 0x64404b85bf009a))) (q (q (w 0x5d405982ef1af6 0x1a12059c26f1556 0x7fc54182510c96 0x2aac0ee819d0cba) (w 0x58c1a782e10b82 0x2e9c2bc80b11766 0xc6c2a2864108c6 0x940ba845f0376)) (q (w 0x7ac40341918166 0x2645608b7b1222 0xc40c884951366 0x54c6d882bd19a2) (w 0x2c40ff84070ec2 0xe742e58bb302c6 0x15e46808d7b074e 0x15143208463174e))))) (q (q (q (q (w 0x117c13781bb0636 0x5d405980250422 0x64454f84588323 0x34041d1819d1af6) (w 0x2ecc2bc85c103ba 0x2cc1a78ba705c2 0x19042a28aab04de 0x6ec18d80250422)) (q (w 0x2ce0ba845f08c6 0x295c82987450529 0x1fdc37f8b1b0a32 0x7943a687990e56) (w 0x266c5a5825304b6 0x2a0c5bd871b0e3a 0xefc0ff800315f2 0x94c73b41918512))) (q (q (w 0x1cac75e8cc9054a 0x1c744cd8a4f0dae 0x6440fd8dbf0e2e 0x158c0fdc28903bb) (w 0x94108814b03fe 0x24240dd858b121a 0x118c22f89070166 0x5d422f891102ea)) (q (w 0x9fc24a8e368167 0x2a0c0eb8251104a 0x118c483886b03fe 0x2be438e87990512) (w 0x940ba845f0166 0x9fc12890688377 0xa240eb88251a8e 0x117c4358463120e)))) (q (q (q (w 0x6ec0b19091004a 0x3232059c1750166 0x5d60328aa716ee 0x3afc1fb8b4d0e2d) (w 0x6ee00186f10d56 0x286a126ccf11425 0x514126426f8bb6 0x945b380b2849b)) (q (w 0x36fc0308b648167 0x6ee06681ff0376 0x5d2059c0b30161 0x7ec05841758192) (w 0x2434108814b0ac6 0x2cc7c589110b16 0x2dea0fdc02503fe 0x113c0b184e31736))) (q (q (w 0x18e454282891496 0x23cc18489ab0162 0x15240ff864103f6 0x94108814b120a) (w 0x7ee0598f8b1222 0x1a4c6c683131e1d 0xf0424884e3056a 0x21f432083ff10d2)) (q (w 0x9fe05880b31f16 0x5bc0c08fbd1ec1 0x356c10980770e06 0x162c0c8429589ba) (w 0x2254404829511ea 0x9fc48f892303d6 0x9445a581e10fee 0x2a0c1448aa116f6)))))) (q (q (q (q (q (w 0x52c0ff85630162 0x15247c580250422 0x64626e80b31f56 0x2c4214ac0b31645) (w 0x2084144858b0442 0x88648f892311ea 0x158c21983c10172 0x3e2c108814b03fe)) (q (w 0xb8605880250166 0x2c420edc31303b5 0x76c11042ef84a6 0x35dc31a8a490172) (w 0x1d8401f82e1199e 0x8440a581ff0ac6 0x3eac28780251f16 0x64405884dd0166))) (q (q (w 0xffc79841db8a92 0x2cc00584910c72 0xb8614481008443 0x76c128831183fe) (w 0x2c426e80250442 0x3a3a0edc19102c6 0xd142be8cc703b2 0x8e43b0806f061a)) (q (w 0x6440b181db1ab6 0x3eac7c580250422 0x7ec2a484dd0166 0x131c26c80968323) (w 0x7ee60e8cb883b7 0x20f4110c4f5052e 0xa240eb4325877e 0x162c0ee436b904e)))) (q (q (q (w 0x233a0eec28903fe 0xd0c2a085f50bee 0x5e46b3879f16f6 0x138c2e589b902c6) (w 0x31ec5258a850472 0x20cc0ee8823182a 0x158c14481d7105e 0xdac1ff81ff0c82)) (q (w 0x2cc7c581910162 0x77601282110296 0x774412815703ad 0x241a0c8c0250322) (w 0x7760c880b316ba 0xdae3fb8b4b091d 0x3eac26e827f1096 0x2c414481d71052))) (q (q (w 0x77414a86991e66 0x2cc01282110322 0x7760578d448323 0x35ec7e683c10f12) (w 0x151477b823903b6 0x1a64799892b07fe 0x21f40128211052a 0x9213fc0b31f16)) (q (w 0x267a14ac28903ae 0xa54415903b0172 0x94108814b1236 0x319a14ac0b10512) (w 0xcd40b98fdb14ea 0x52c7dd82d715b2 0x2cc2a280250422 0x4c17a4399983e))))) (q (q (q (q (w 0x32a42f78315032a 0x6d43b442f58a8a 0x17a47ac819d02de 0x8440a5864105ea) (w 0x2cc7c5887d004a 0xe647e68c1f0a8a 0x1d840ee83c0836b 0xffc77b8d7b03b6)) (q (w 0x346411c8fcd036a 0x84413f82950a8a 0x2cc7c5887d004a 0xefc6c78846836b) (w 0x52c48285eb11e6 0x941088f8b1222 0x241c68c85cb0162 0x6d448480b316ba))) (q (q (w 0x36cc07741dd8322 0xd41a286d70132 0x5e40bb871d0ec2 0x2ecc6df84071b62) (w 0x3bdc1ce83a702e6 0x307c6bd81dd061e 0x241c05882391a32 0x2414484854516ba)) (q (w 0x8440a58191036a 0xd60598f8b004a 0xd40128b670161 0x2ce58b848e806b) (w 0x8fc19a816d2145 0x2c8c18485fd18a2 0x5de01a86a082e7 0x402c68841919646)))) (q (q (q (w 0x84411c83351646 0x182c5f541b5804a 0x83454a41dd8662 0x23400c8f07041b) (w 0x6d40ee8ad5068a 0x8e419a8f570b72 0x5cc0c884851ac6 0x84432085451646)) (q (w 0x121c09c4191804a 0x10b424a81b59866 0x77605880351ad6 0x8fe09c84ed1315) (w 0x3d9c13fd07f1051 0x77405c80d5047e 0xd401282ed0612 0xd120eec0b10812))) (q (q (w 0x3fdc2bf81790c16 0x94108823903ba 0x35aa0eec6411646 0x7740bb429581aa) (w 0x34591819105d6 0x373425f41778036 0x102432088bb085e 0x24644978ef883bb)) (q (w 0x20c448242f5920e 0xd468580b11692 0x2d244824315804a 0x1bd40bc8a74866b) (w 0xbd47a683148733 0x158c11c8399062b 0x77418d80250422 0x190400d820d02ee)))))))) (q (q (q (q (q (q (q (w 0x3fdc3058cbc82ef 0x774184831483bb 0xc6c01a85630d42 0x7760128b230322) (w 0x83601a860b0d41 0x83403e8c330161 0x100445d89d1092a 0x1d400882d9068e)) (q (w 0xd4184830d011a 0x84411c81771646 0x3da2046c1dd004a 0x15fc0b781791c5a) (w 0x8e40ee808d20de 0x1904012821102ee 0x5de56a8cb6811b 0x2c8c0468d630d41))) (q (q (w 0x39da046c0350c82 0x270c07681c90086 0x9643c08b4b0db2 0x19ec21e8b6304ce) (w 0x24bc48380cd07e6 0x2462021c1ff1232 0x342c01281dd866a 0xa4417a420d806a)) (q (w 0xd468580250ac6 0x212a106c31b041a 0x947b380b103aa 0x211a133c4e3006a) (w 0x9448a80b103aa 0xd0a17ac4e3006a 0x1e7415e86d91bce 0x2c216ac51305aa)))) (q (q (q (w 0x33416a84a50d4a 0x138c1d5826705ea 0x834184844f197a 0x64401a80250c82) (w 0x8e20c8c08d0c72 0xe6c2be834502f2 0x113c01282110746 0x2a12106c6410612)) (q (w 0x124405282b51b1a 0x12040588c9f0782 0x2834227820d1f26 0x4fc01286410612) (w 0x413c35042678c72 0x2c8c01a830d0472 0x6d216ac0250422 0x6d601a84950992))) (q (q (w 0xa5413f89b10271 0x6d42158491056a 0xb540588035004a 0x99c31c813f1f26) (w 0x122209cc08d0322 0x4fe1828f4f079e 0x4fc49982911245 0x99c01282110472)) (q (w 0x4e609c808d0322 0xd409c85f31031 0x249c7cd80b08273 0x64413381391ece) (w 0x23601a8025011a 0xbb4184823f0161 0x22ec05c8e3f09b6 0xb4401a8f67016a))))) (q (q (q (q (w 0x172c53c40b5811a 0x18e41ff807d124e 0x1f601a8f67016a 0x1bd431c8ca1089d) (w 0x342c184811502f2 0xd4046864100fa 0x1f601282110472 0xb441e0836f1a35)) (q (w 0x19446f28dbe811b 0x97c0ab8100816b 0x1f408ac02503fe 0x125453f80b080fb) (w 0x164c2c88d508273 0x7fc0668ef907e6 0xc6c2b18329108e 0x1f427f802504be))) (q (q (w 0x19d44ca413f806a 0x9412f813f120a 0x4fe01a807d09fe 0x2654384899b1e3d) (w 0x17ba0c8c1ff0cf6 0xd5c0cb857d1f8e 0x1c0c186816f00de 0x5be26888750426)) (q (w 0x1c5c41589a31849 0x2e46df81cf17e2 0x41cc108816f1e26 0x2c414481d704be) (w 0x9401a807d09fe 0x10b46f8876082df 0x134443a8da90172 0x75c0b7883311a6)))) (q (q (q (w 0x8e4058825f0512 0x13fc108813f20e6 0x4fe012803500fa 0xffc1069073012d) (w 0x23603e8e19011a 0x2c40bc86391509 0x84483982391356 0x5cc0468cb3004a)) (q (w 0xc2403e8e191d02 0xf6404b407d827e 0x1cfc31f8b12811b 0x10ec1c6832105fe) (w 0x1040018563087a 0x9418d803500fa 0x50c12c8e76827f 0x1bbc31f821d1a72))) (q (q (w 0x2d4c4e18ebf0392 0x158c09f87811696 0x1f402081ff0006 0x5be012831b006a) (w 0x19446f486230e41 0x1de457687f50162 0x7fc2b18043087a 0x104232846b08da)) (q (w 0x9418d803500fa 0x5bc61487788087 0x8440218047027e 0x11b40ee413f804a) (w 0x1f4020846508d6 0x5be012831b006a 0x30a407684af0089 0x84406684131a6a)))))) (q (q (q (q (q (w 0x13b4058404593ee 0x1b5c5768045120e 0x8c459587170e3a 0x158c0b78043027e) (w 0x11ac236802503fe 0xc6c01a807d0082 0xfcc62280b08087 0x1f4235804302de)) (q (w 0x8c40b188e08087 0x1fdc3f88b4b0ef6 0x2c42e584ed1bd2 0x7fc48389091a32) (w 0x104235846d004a 0x10c18d803500fa 0x151412f8190808b 0x19040228b9f1256))) (q (q (w 0xd403e804108da 0x77402180250636 0x1194235846d004a 0xc6c01a807d0082) (w 0x1064191851a8083 0x3514647404381e2 0x21a464884c1099a 0x1043209039165a)) (q (w 0xffc5da907310fa 0x1f65298024808b 0x1d7430480af1a51 0x3f3468c84531af6) (w 0x2c8c01a88850a8a 0x117c01282110472 0x2c5c1908e815f 0xffc22f8641001a)))) (q (q (q (w 0x266c24780b0801b 0x2e442a80eb0d9e 0xd402080251906 0x4fe00683ff08be) (w 0x4fc59180af0d41 0x2be287803508be 0x245401280351e5d 0xd441b80af006a)) (q (w 0x2bc5a48024815f 0x940ff84f8827f 0x94670872b1336 0x4e464f416f90ba) (w 0x5bc0ab8b110172 0x2bc0ff813f04be 0x2c2057c02500fa 0x114271881503aa))) (q (q (w 0x3a4a09cc463004a 0x12bc72d8bdf048a 0x1064328813f9446 0x29743f481570162) (w 0x1c445a9872d0fde 0xb144ca8a110e12 0x4e44128dab16a2 0x208c417882b04be)) (q (w 0x7fc10880030ac6 0x39b20abc0250082 0x118c839416f8512 0x5e61448b1482e7) (w 0x5e448480731221 0x19440b9825f0512 0x1ce01280351ece 0x5ce06686d10c51))))) (q (q (q (q (w 0x2692039c0730161 0x2c40ea885104be 0x41cc64f84e30172 0x55c03984d1008a) (w 0xd47b3802508c6 0x2d445698906808b 0x3d9c01289330d42 0x1ce02088f7006a)) (q (w 0x2e451087eb1a71 0x3442f8c8309c6 0x97c020845f07fe 0x4fa0abc651004a) (w 0x1dcc39687ef0fd2 0x2654508870916a6 0x17cc0ab8907019a 0x2c4328828900e6))) (q (q (w 0x23dc0ff80030ac6 0x24ac49788730082 0xd47b3802504be 0x40fa022c0451052) (w 0x2d4c5b9872d0fd2 0x2654257849d149e 0xa24328825f0006 0x8e46bd82b480e7)) (q (w 0x117c00683c11b52 0x1c2c24a8073120e 0x24bc414825f0162 0x7fc108864110e6) (w 0x152401280351ece 0x1d82006c0450a8a 0x41cc09c8fcd1b52 0x97c38584951b12)))) (q (q (q (w 0x940ff80b10a8a 0x2c3a039c64108c6 0x7fc77e804d0282 0x41cc0208035004a) (w 0x2c414484630a8a 0x58c6f187e88083 0xc42ce856f0cd2 0x54c6d8804d0ab6)) (q (w 0x190412f80730082 0x1514012803503fe 0x2c432884631646 0x3d9c022800d0472) (w 0xd40128211015e 0xa1c736400d80fa 0x94022c8490083 0x360068035124e))) (q (q (w 0x19a4012c9eb1a71 0x2d42fa8aac809b 0x194412f87cb1b7e 0x97c194884680e7) (w 0x314134804c80fb 0x3470d80b0815f 0x3c2a006c035022a 0x97c4ca87090f9e)) (q (w 0xfcc167824303fe 0x3472988f8806b 0x23f4058d0b11206 0x4e64e48c24822b) (w 0x41e4416413f975a 0x3472982891156 0x55e11b84ff00ae 0x204c4eb8a090d91))))))) (q (q (q (q (q (q (w 0x180a0c8c26500ee 0x9941a382bd15ae 0x7ac3e88856836b 0x6440da83e71026) (w 0x167c11b805703fe 0x344a9846d0b0a 0x7ac3ed8916836b 0xf9c74f8813032e)) (q (w 0x245c06786028393 0x6440e4834705ae 0x251c11b805703fe 0x55c41c8265036a) (w 0x33e27f811508da 0x25a4419907f2161 0x2142067c4ff019e 0x97c858411592e2))) (q (q (w 0x288c3fb8735022a 0x1b0c428411589c6 0x13fc08a896882af 0x4e609c8a22822b) (w 0x268c56b840f0435 0xe3c4ee4191949e 0x39ec2578f211bf2 0x16142cf866f1d22)) (q (w 0x6d47a087e8836b 0x1c5c3d687c519b2 0x167c0ff80030322 0x28e40a1858512c2) (w 0x64612f800d12a6 0x1e8c10d8b7d1039 0x6d63f487e316a6 0x204c02983e71ee9)))) (q (q (q (w 0x1bc0f081eb0302 0x181c1b08df880a7 0x36642a541c98c02 0x7243e687c516a6) (w 0x19bc748865300a6 0x134410981b519ce 0x5040a18191122e 0x4e44a985851472)) (q (w 0x11b4001800d0b3e 0x215a029c25f03fe 0x6d60ff81398fc2 0x37dc5198035122d) (w 0x26544f981b4839f 0x245c0b09028836b 0x73c59f8521036a 0x42c4029825f128e))) (q (q (w 0x33c27184ff022a 0x3344ab890a839f 0xa24789893b0172 0x97c02981cf1ca6) (w 0x13fc271800d2162 0x13fc0588115019e 0x123c4224053822a 0xa2434987f71696)) (q (w 0x240c2e6823700ae 0x138c00688f911fa 0x1a4c0e887f68163 0x24a448e82890b9a) (w 0x1fea067c4e31246 0x4562678d231806 0x73e1448f6d1b7d 0x454488890b122e))))) (q (q (q (q (w 0x18bc32180cf059e 0x8dc32680570c56 0x14c34c80b108da 0x39f2029c4e3001a) (w 0x45c2e280831f22 0x133c21686851bfe 0x2bc42dd82ea8163 0x2c037829d14be)) (q (w 0xe7c3c383190a46 0x18b431780b1187e 0x34713864d0c56 0x2c634e846d046e) (w 0x3cd40da86511649 0x60412781e104a2 0x13fc2ce85571d72 0x361c11b80570162))) (q (q (w 0x5432686310c56 0x1bc5cc805b15e2 0x14c236869d0536 0x33c0bd861a819f) (w 0xf941758017091a 0x2c34e864d0c5a 0x14c236806f15e2 0x186c0ec8a70819f)) (q (w 0x33c169837714e6 0x340378af11732 0x2c41f2846d0d3a 0x97c0da40cf80a6) (w 0x2c427f823700ae 0x40f4346411580a6 0x97c79a81150ca2 0x13fc11b805709c6)))) (q (q (q (w 0x16740298d870162 0x5fc5ed8d270b96 0x3406780831732 0x11b4029869d1b0e) (w 0x2e640bf8bda819f 0x11b4067839f0746 0x349a067c0530d3a 0x4560ec818b0b92)) (q (w 0xf9465e8acf14e2 0x29cc0bf8af082f7 0x17c20bfc3e50c32 0x1bc3ea817f022a) (w 0x18bc041839f143a 0x33c7cc8ad30a4e 0x1a74006846d0162 0x3e5c323408380a6))) (q (q (w 0x1fdc5118f67099e 0x8dc02b8dbf1696 0x1a74271850f1b0a 0x2c602980831206) (w 0x389c22581d51089 0x8dc02b803511ea 0x23cc029890309c6 0x13fa029c0830162)) (q (w 0x23d416783f3156a 0x2c4479805308c6 0x2ad2029c0831206 0x13fc48188f307e6) (w 0x11a447a88f3059e 0xd402b408388c6 0x67c1414035846e 0x394469686010e82)))))) (q (q (q (q (q (w 0x271c3d187c9195a 0x1f743f187e519be 0x16542a18b2713aa 0x19442c2859f0b9a) (w 0x1a6472984fe8163 0x190c6c3864d11fa 0x8dc01a805711ea 0x240c00688f911e6)) (q (w 0x309c46940cf8106 0x208c32684d10c5e 0x97c47e81d70d3a 0x20c00688f91ca6) (w 0xa2411b8057019e 0x1cac40b41159206 0x36fc1e9899b11fa 0x21c483d8759100a))) (q (q (w 0x1a6426781110a6a 0x8dc02b81151ece 0x20c48180530a1e 0x13047ec4083819e) (w 0x97c52d8994819f 0x8dc780805709fe 0x33c48b80351252 0xf9c74f881303d6)) (q (w 0x11b4578834712d2 0xcc45db40cf8106 0x266c09c41159d3e 0x13fc12f89950e12) (w 0x8dc02b81ff1e02 0x1a640c884fe8273 0xb4c1ba89470a6a 0x15c4b48139181e)))) (q (q (q (w 0x11b43218115046e 0x4541a283031b0e 0x45648b846d0c86 0x245c08a80351251) (w 0xd6067808300a6 0x13042678a97181d 0x1a741f28b991c06 0x194c25b411588da)) (q (w 0x181c63c8ce706c2 0x8dc0f080571716 0x15c480481630302 0x1cd43d587c50fca) (w 0x1ea43cf89850f4a 0x16142a1859f103a 0x3d9c34c8a248273 0x143c1a282ed0272))) (q (q (w 0x23bc006895308da 0x25a4206816112c2 0x44634c81108273 0x13fc2cf8a3b1039) (w 0x3a7c40981eb0222 0x161423683ab07ce 0x5fe006895312d2 0x64643484c118c1)) (q (w 0x5fc1a281391252 0xb4416b8947022a 0x14c06782bd006a 0xd6444808308da) (w 0x215c074899d0fc1 0x8dc02b80cd03fe 0x36a2067c03500ba 0x314362411589a2))))) (q (q (q (q (w 0x7fc08a883904ba 0x33c48b823700ae 0x17403a806f0ebe 0xd6041846d006a) (w 0x33e3968df310a1 0xa3c6f98a271ca1 0x4e60668b32822b 0x5e627f81790069)) (q (w 0x3d546fe82510201 0x190c14481ff03ae 0x5e434c864d0c56 0x42c401a808308da) (w 0x2444793884682f3 0x8dc02b800d1216 0x3d9c0eb8fce82ff 0xf9429a828902de))) (q (q (w 0x8dc02b817f0d3a 0x24420bfc46d0a1e 0x13fc59f869d1ca6 0x190c11b80571c02) (w 0x5e4485817f120a 0x20c2368053001a 0x21f40c84179806a 0xffc5ba8d87143a)) (q (w 0x64612f8a7e82ff 0x125401a823700ae 0x2e412f8b3283a3 0x100c02b81d5885a) (w 0x1d4037876120e2 0xd1c20181de83bb 0x77e16b81971a46 0x2f7c4db80c314fd)))) (q (q (q (w 0x176449188331282 0x25ec39689a3135a 0x1cac4e38e930b1e 0x30e3288289054a) (w 0x30c4a68bcf1275 0x1944152872d1346 0x8dc45540c38512 0x77c001800d0186)) (q (w 0x21f40bf846d03ba 0x268c09989208187 0x1c5c05e8e2b149e 0x248c6df88d3016a) (w 0xa2412f865112aa 0x8dc02b807303fe 0x21d46d48761007e 0xd400681d10186))) (q (q (w 0x5e40bf846d0006 0x3cda039c0530106 0x380c11b849509a2 0x5e401a80730d3a) (w 0x25a01ac0530106 0x4447f28feb1c06 0xd47b38699099e 0x11b4029850f02f2)) (q (w 0x40ac78140358106 0x213a029c3db05a6 0x26844824073801a 0x190c1448831016b) (w 0x3bb457c40c38c9a 0x1fdc8298cac8267 0x2eda0bcc5cd0f6a 0x13746c8417f8c86))))))))) (q (q (q (q (q (q (q (q (w 0x13fc450904700d2 0x2bb43fa8bc31dba 0x3444d84351752 0x135407241d19122) (w 0x118c3658bcd1c0a 0x77626e8d5a81cb 0x14e41ec85091c09 0x83667684610a7e)) (q (w 0x1bfc50d8fbf02e1 0x1b9c6f981290482 0x1fdc0f281e90e6a 0xa3c27a8d090dbe) (w 0x59c81342378b9a 0x7940f4823d0e46 0xa9c1528dbf0466 0x8e639a8b4b0db2))) (q (q (w 0x227444682371079 0x1a5c4508699112e 0x2294453800d1136 0x1fdc3da8bc4846f) (w 0x199434488a4847f 0x3fa412884950b3a 0x27dc4c28a110832 0x10aa120c0cd0b0e)) (q (w 0x93e78282459a8a 0x96632183ff1dc5 0x2242133c3531f4d 0x2d2c572427f872e) (w 0x174464982308523 0x2e47ee423182ca 0x1e7466b4295885a 0x173436786d90f56)))) (q (q (q (w 0x99e26382668537 0x1fea14ec36b17fd 0x59c5d142d59a42 0x27cc15942f582ca) (w 0x386474042b39386 0x168c775854e85ff 0xc562398362860b 0x2e32190c0db1c51)) (q (w 0x173c10282f51e42 0x59472e877d045e 0x10f43c08b4b13e2 0x228a191c2f307e6) (w 0xcd644d8331801a 0xbf21a9cd6b1cb1 0x1af47d4873f0706 0x22745938305114a))) (q (q (w 0x12c68b4361892a 0x226416b8ddd0686 0x5942b38cef06c2 0x2d2c11980470ad2) (w 0x1e7c3e180570fee 0x292c3f68a470fba 0x10d418d82891372 0x344c5ba84e307fe)) (q (w 0x229c2e6845d0c86 0xbb4451800d1136 0x296408585fa86c3 0xa9441e88970a9a) (w 0x206c15585430b0a 0xaf416888990dce 0x21b43fb8c2d1a2e 0x1e7c02b8c9f0856))))) (q (q (q (q (w 0x292c1b08a470e56 0x17348018c1d1372 0x2dd444d84e3114e 0xbb4451800d0c86) (w 0x36921b0c3ff08ba 0xd8e331881b083e 0x1b3c24e899b0ffd 0x3ac5fd82630da2)) (q (w 0x31b21b5cc6d136e 0x5bc02b80dd083e 0x224c14b80b90cc6 0xe3e3878056871b) (w 0x3444d829706d5 0xe3405c888d1146 0x15a1c6c8a706d7 0x107c12f80dd81ba))) (q (q (w 0x3444d43998cc6 0x229c450869f0b9a 0x39609680e4873f 0x49a1d1c50b200d) (w 0x19b4042849d01f2 0xa840f081a5013a 0x2b8c17a86db04c6 0x2fd4310820500ba)) (q (w 0xa1c3868b9d01d6 0x1b645a58735139a 0x2ebc4d187810dce 0xbcc21e877913ee) (w 0xfac096883d07e6 0x365c5d787fd1036 0x1e043bc86d913ee 0xbcc44e888d087a)))) (q (q (q (w 0x224c1f9800d1136 0xf7c533409d912a 0x49e1c6883c81f3 0xe36328883f1079) (w 0x25d21d2c499115d 0xaa431382010386 0x86c7ea849919c2 0x293c35c89970e66)) (q (w 0x97c36886cf0dae 0x49e09388a4874f 0x1b441d384a90d71 0xee01d88a687b3) (w 0x327c24a838d1149 0xee45381270076 0x3c2093c20b00ad 0x1264566420b874e))) (q (q (w 0xbec6e9438d8ca6 0x223445884ef087e 0x229a1d3c00d1136 0xe9e41e83a720da) (w 0x10162d483bd1605 0x229401d83a71129 0x226c1f7883c874f 0x1dd43f48b4287df)) (q (w 0x83e108820e8813 0x382115c22b00ad 0x36402b40e18422 0x34e069805681b3) (w 0x15a06bc0d700ad 0x37c02b4227844e 0x8a6114805681bf 0x15a0a7c14f00ad)))))) (q (q (q (q (q (w 0x82402b440b9396 0x9b613680568413 0x8ea0a8c15100ad 0x8440ac423b8422) (w 0x896112805682b3 0x15a13bc27700ad 0x9cc02b440f948a 0x106e565805684e7)) (q (w 0x15a20ecca500ad 0x274c02b44218b02 0x110e62780568847 0x15a223cc4100ad) (w 0x84455144499a2e 0x113e65880568897 0x15a13ac27500ad 0xcec02b44599a7e))) (q (q (w 0x11be65780568677 0x15a239ce4700ad 0x844755447d94de 0x12161088b468907) (w 0x15a243c2111d61 0x8440a544899ea6 0x123e5e380568297 0x3fb224cd05f00ad)) (q (w 0x41c402b449b8422 0x12ee66080568957 0x368a25fc2111f65 0x347402b44cb8422) (w 0x6e60dc805689b3 0x171226fc2111add 0x8440af44f98422 0x1436108886482bf)))) (q (q (q (w 0x3a2a291d0b500ad 0x2cc402b42118422 0x15e7fe80568a4b 0x149e489800d1215) (w 0x32b2295cccb1249 0x140a299c5430b9a 0x1a3c4bd85038726 0x136c04b453b8ca2)) (q (w 0x2dfc472454b8992 0x15a63288a8a8acf 0x1fea2b7c9a10065 0x18ac3178c0309ba) (w 0x24642b7864d0186 0x75c44a8827006a 0xa242e685f30a92 0x2fa40ed40c391ea))) (q (q (w 0x2aa445d810502fa 0x416317862d05ae 0x15c60b281e516f5 0x17cc32681050169) (w 0xa242b7891b0512 0x225447a8e53124e 0x2d672989270186 0x1f34160873514ad)) (q (w 0x30e1df85ff130e 0x227c719825317a1 0x13c427380c30b42 0xa240eb83bf1436) (w 0x7ac1e180f68187 0x1d2c29a880909c6 0x137448c84691fe2 0x209c5b389050186))))) (q (q (q (q (w 0x150c09981d702ca 0x17cc466891f0a92 0xa242e685890636 0x2cca061ce53124e) (w 0x3fbc7f980b904a2 0x3de4928e53124e 0x1eac52e8d071da5 0x9444ca87090e22)) (q (w 0x187430f86570d0a 0xcba082c0cd0c9e 0x8c20c84150df6 0x28c40c282ad19ba) (w 0x2d4c4fb8abb17da 0x1fbc3f881671696 0x4144d687470fee 0x209c26b8ee5037e))) (q (q (w 0x241406681d71042 0x247c061891b01ee 0x16240ff88cd10de 0x394c49382890b9a) (w 0x246449286991232 0x159a061ce53124e 0x28f406480650586 0x271c5f68ab719ba)) (q (w 0x13c40ff85891336 0x17341df8a1b09ce 0x17fc738888680cb 0x1e443e182a51636) (w 0x7a427880650e56 0x16242b886e11436 0x7fc1df82890b9a 0x149c167891c80cb)))) (q (q (q (w 0x4165038d7081ef 0x33ea046c3cd0119 0x61644a88931f0a 0x224c1f98f85170d) (w 0x6142718535092a 0x504128822a8583 0x118463f42c38cda 0x824136822a8787)) (q (w 0x2f3478b853e84db 0xf3667684611db2 0x91622d83ff0489 0x11bc26c86391ae1) (w 0x12ec19e8347009e 0x136612b8e9488df 0x2a422b3c1ff0ad1 0x2f222b4c4ad19ea))) (q (q (w 0x75a2b7cc4b151a 0x268c788457d850e 0x15f44294581949e 0x32ac2f980968b1f) (w 0x21dc434894e8b23 0x253a2d1ce190a12 0xffc2308259176a 0x16e42d185908b73)) (q (w 0x28722c8c3ff143a 0x29c00d45a387fe 0x38422b84510032 0x118431584910936) (w 0x2e62053c5a307fe 0x16e6230830b1c2e 0x38c80288bf08a9 0x16fe2308ee30556))))))) (q (q (q (q (q (q (w 0x1f5c1ad85090925 0x18ac07182b508ae 0x2f7400b435b8b7e 0x1716185846108ae) (w 0x14d429c83e7025d 0x91c60c86870d3e 0x4ba07fc0ff031e 0x17b40c581d90116)) (q (w 0x25c046887f17f2 0x1442dc80ff0926 0xd6c2e2844d0096 0x18ac32184910856) (w 0x21b41ff84610b7e 0x1462d185910ac6 0x6c28480a711bd 0x4c25580a508ae))) (q (q (w 0x4e02885a308c2 0x4c1c786430475 0xffc00980d50b7e 0xffc230842d0b46) (w 0x25ac14b82b28027 0x14641a896d10a6 0x1b5c074805d1731 0x74c07a408b8e3a)) (q (w 0xff46d0812b0d2a 0xa5c32885ab0b52 0x26141618552814f 0x29c39040ff9346) (w 0x194472a40a78ca2 0x22c053820503a7 0x1c745a586e50fee 0x25642308383086a)))) (q (q (q (w 0x16a42d582970a86 0x28f427d847e8117 0x189c102816501ea 0x16a4045822f0d4e) (w 0xc20680ff0b56 0xaf402890610706 0x318428583ff085e 0x20d44ac8461092a)) (q (w 0x37744a1854309a2 0x133c4b58651014a 0x25b422b8853052e 0x1334260801b04b2) (w 0x2e62028c0190026 0x118402886d113ca 0x4c26684c118c2 0x2ed412c894f0032))) (q (q (w 0x1334260801b08c2 0x277a028c3ff0026 0x25944b6896b16d2 0xaf4028894f1286) (w 0x2ed40528ddd085e 0x118400d825908ae 0x1304267849507fe 0x41d2028c013099a)) (q (w 0x1f242998ab7060a 0x1f943d589c70f46 0x2c9c5f087dd0fc6 0x19442e685430b0a) (w 0x250c16b87548117 0x25944b6896b0116 0xe0c18d843512b2 0x2ed4771862d129e))))) (q (q (q (q (w 0x21f404b8c6104b2 0x133c24a83ff08c2 0x22e00984cd0982 0x144071804b1731) (w 0x118418184570116 0xadc15a833c814f 0x29c00b88030022 0x1334028808b07ca)) (q (w 0x4e23080130982 0x14626184d318c1 0x18c431e81270b7d 0x29e05689a88117) (w 0x421c7358d951c21 0xb3c12140ad8026 0x3fe2f58c5081c7 0x90e27a82970871))) (q (q (w 0x91e52789f71535 0x1c8a12cc2d31d95 0x2d2c1528dbf047a 0x422a11ec2890e6a) (w 0xace14481010c42 0xb0e49480c11091 0x10bc01b81b702b1 0x18b43178f1b0ab2)) (q (w 0x9747248926836f 0x9475242d384be 0x125433c892705a6 0x18e4326859d0856) (w 0xcc5548f1b0ac2 0x9648282d70636 0xd0c26f836f1451 0x340be8f0d068e)))) (q (q (q (w 0x241416b835b912a 0x15621fec0b9004a 0x18e41a3834306e2 0x57c7ec88bb02fa) (w 0xb5c05c802507fa 0xd6c2194025920a 0x241416b802520ca 0x5442b040258346)) (q (w 0x68e811834682bf 0x97c4138af5124d 0x3e0a1adc25104ba 0xee44e389ad18be) (w 0x1e7c0f281e9075e 0xb147f48b4f130e 0xdc62e685870a86 0x12942c4859f1485))) (q (q (w 0x10e63d28eae87fb 0x3002226c36f09c1 0x16d4694445787a2 0x2aa223fc4e11f26) (w 0x13b453d449382fa 0x3e644b6896b106a 0x5f482a44ab8c1a 0x9449244ab8956)) (q (w 0x29fc49c44c1881a 0x12ac49b882904d2 0x124c31683e50982 0xb403c849b08a2) (w 0x100424084c71ae2 0xf941f483cf08fe 0xb5c1a1833d06de 0x3f6c23f436f892a)))))) (q (q (q (q (q (w 0x11463d982d71b36 0x1d4016850d1ae1 0x305c2b4449385ae 0x25ac49a883512da) (w 0x15841d5860d15a6 0xb5c0168037068e 0x25b201bc0131bba 0x25ac49a88350ace)) (q (w 0x377480b80370242 0x14c0ac40378026 0xd1c0178f03035e 0x1204270844d1e06) (w 0x4c1848451006e 0x20d201bc36f05ae 0x6dc7cc40538b1e 0xb5c18d80350d3a))) (q (q (w 0x16d434b86128243 0xce41d08121210a 0x14c0068f0d0632 0xde16b836f006e) (w 0x1bc12c87d509c1 0x35c44fc82110c72 0xdc00584f909be 0x3ed4070403785ae)) (q (w 0x10ac21986390806 0x5a01bc2d7006e 0xae412c806f1b3a 0x36a431c84010896) (w 0xb5c80b842b15d2 0xf3c23d4121806e 0x100c05b844b0572 0xc1a0acc2d7202e)))) (q (q (q (w 0x1e20d7c017079e 0xcf455483e902fa 0x35415b82bb0686 0x6bc80b81591ae2) (w 0xdc09084db0992 0x124c0d1407985ae 0xdc09084c900f2 0x12241aa403785ae)) (q (w 0x35ac31c80b7035e 0x405c06e8a991ae2 0x1e616b80370976 0xcf421583e508fd) (w 0xadc1a883550572 0xb5c01b84bb202e 0xf6c80f407980f2 0x18e421140b7835e))) (q (q (w 0x2dc03c41218912 0x1e601b812105ae 0x193430682290ac1 0x57c3078056816f) (w 0x2dc027805b1146 0x4841ac901f0c5a 0x10046b884bb202e 0x16e16b803700f2)) (q (w 0x3c436c8cb5112d 0xd0c02e806f0756 0x35c405c819700b6 0x407c200842b092a) (w 0x405c090807906b2 0x16e16b80370976 0x35c402d82291551 0xde01b80790802))))) (q (q (q (q (w 0x16e1aa806f0b79 0x117449289b112d9 0xdc233846b126a 0x19f42f3841a80f3) (w 0x16d40af88a2816f 0x11ac16b807912d6 0x33dc4b64121806e 0x1e44b5814b129e)) (q (w 0x11ac4928467126a 0xde090803708ba 0x25b403cc90f10a5 0x56606a8dac8243) (w 0x32120d1c06d08ad 0xf147d841af81b6 0x97c4b98c08836f 0x84624a84dd12d6))) (q (q (w 0x84473981af1c41 0x259416b8467126a 0x274464241af806e 0x56631c81af02b2) (w 0x39cc26d84dd1591 0x564554802f190a 0x102a017c03705ae 0xdc16b815f1b86)) (q (w 0x136c26e81599146 0xbc06e8e73024e 0x2b2431d8158824f 0xdc16b84db09ba) (w 0x32120acc02f01ba 0x49c0ac8e210912 0xbe01780dd05ae 0x31442981b71811)))) (q (q (q (w 0xdc4b2802f106a 0x148c1288a3e824f 0x1d40a881eb190a 0xdc4b288a31812) (w 0x69a093c12700ba 0x3c6c1bd8c3d11ba 0x21b401b82d720aa 0x2940be845d07fe)) (q (w 0x377401688a3190a 0x3212052c127124a 0xdf4082402d805a 0x119c16b802d0f1e) (w 0xb60528935006e 0x3140de86d71f1d 0x10ac24a805d04d2 0x20d42018b3d12d6))) (q (q (w 0xb5c01684bb005e 0xb6052893508ce 0x377422780d70ec1 0x151445c402f806e) (w 0x29f447440a5929e 0x148c02b80df084a 0x171c6e181b30456 0x3e04474405786f6)) (q (w 0x8ac29180df084a 0x18ec02b867f1f82 0xb5c0a8815f1552 0x279a02bc02d006e) (w 0x228a082c4ed0b9a 0x1e74809405780ae 0x5a436b86d90e66 0x256447380eb1de2)))))))) (q (q (q (q (q (w 0x8a441a8fbb129e 0x21b449280b901ba 0x49e01b896500ae 0x388445181511551) (w 0x49e02b82d7024e 0x49c49a846703bd 0x15e016901700ae 0x119c0cb808d068d)) (q (w 0xb401b82d7126a 0x5661818342824f 0x253c082892508ba 0x259416b8ac90a8a) (w 0x12544b58127005a 0x136c01b854b12da 0x29460b8bac820b 0x20d454887dd138e))) (q (q (w 0x259416b896d020a 0x25ac0938057006e 0x269c30f8af6814b 0x416176896b1d9e) (w 0x1d8406d82711145 0x41425688351ce6 0x156445b859d061a 0xb416b85451592)) (q (w 0x21b4492896b006e 0x236a082c127014a 0x57e36b879920b2 0x23a406d803d1145) (w 0x2947398037007e 0x27f40108fb6807b 0x86277898f1316 0x12a42d28b5b19fd)))) (q (q (q (w 0x2bb4812815e82d3 0xf4704843e82bf 0x4144a7896b05f6 0x2494093885309de) (w 0xd0201ec0a510da 0xbb40648fb10756 0x1d5c01e80210d56 0x239c0af87e702d2)) (q (w 0x13bc02b802d12b2 0x25ac4298ef11a62 0x21b4492803712ca 0x4144a78127014a) (w 0x214c27780571f3e 0x2944368925024e 0xf6064898a8043 0xbb41a083ab1f5d))) (q (q (w 0x49c064802d007a 0xf60938ecf00ae 0x1374181849b1081 0x3774436845d1f82) (w 0xb5c00f803d124a 0x7e0108057005a 0x21b422e81591f81 0xf6010802d05ae)) (q (w 0x2961768ecf087d 0x1254052802d0681 0xb6093803d124a 0x31401683ab0915) (w 0x49c24a84dd106a 0x16a016c02100ae 0x228c16b9017160e 0x203c1d58381012e))))) (q (q (w 0x25940938b410a32 0x11c43c88021006e 0x3bc405c8e351c42 0x13bc07588c51a1a) (w 0x41c26e8e7310a6 0x256447382d7081a 0xdc4b281270cc6 0x2494010814b129e)) (w 0x15c3c886cf007a 0xb7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309519165886850778929308270621),(1,67),(2,227054990180414),(3,1445708812404686877),(4,207993875794555023565875363844),(6,2040039),(8,119860593524869),(9,123709488275657),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1117018615965097989),(16,1135043460908884169),(18,75264081852691605845885012),(19,4650127341642997458499982912847999035603329030),(21,1020088284738206932730942390277),(22,1117018616502067401),(23,8449577176790337634356),(25,1121515609998917704),(26,136904298537032),(27,132506520821961),(28,8449626715836416032917),(29,1135044009724805217),(30,1117018616099414217),(32,8389042207),(33,871612556682188538033277050900),(34,117656133484597),(38,4612235516959581970452),(40,76472860120872193237770402),(41,16644276277),(42,1080987620459790493),(43,1117018615965098036),(44,9076798002144061571207),(45,15201234135352635629725),(50,314470926044064370817820540981),(52,9335079439123485098071),(57,16710942750),(60,16644038743),(62,116556621840437),(65,1121520015696535624),(69,8302003219252859265076),(70,1080987620258488521),(71,50583239688212),(75,131956026753228),(78,616566985646749878356603281481),(80,51679127052307),(81,37389040616189916651943964324111057053),(83,61964717119177838510112915),(84,609134811717862121814629720211),(86,9335137992516717682876),(87,563017030878797853),(88,2576175538829649066693219435855944),(89,69822545387540),(90,5192913417356609079248167679623221),(91,5132046388157585925557391514157108),(96,572010483016966175),(97,529876724378343606335430008885),(103,1873629394905202748),(104,38387564173825980926386238),(105,86321663205428),(107,117107988783156),(108,86321663090740),(110,117108525670452),(111,117107988668468),(112,702643465285042229),(113,8322211925),(114,77380439947313099471822993),(115,38387564205356127059689510),(122,2150128559605231334346751075393563),(123,1139537163924963430),(124,9335137992517187469517),(127,8855477612803018834121),(128,4161241138),(129,9335174021313602404500),(132,25703202876),(133,86441664509200697687007261),(135,118211661193350),(136,9335174021314206458072),(137,137455463973027),(138,4686036006804967096351),(140,38388006967746293205024816),(141,626472924366124013823510945937),(142,1139537164662710374),(144,2031703),(147,1117018615965098080),(152,4685981961960507113520),(153,38387453524891685272068134),(154,954875284611965093),(155,1139543211977056432),(156,69824693108789),(157,77380587638373577205080233),(159,38388006967746293205286972),(163,1315079681447600132),(164,1315106070263595045),(165,139103723774005),(167,92919806599220),(168,125905424130100),(170,38388006967745193089605705),(171,72540235154327312047448084),(173,92368641007625),(174,18858631262),(176,11073994836),(183,8523849781),(184,4685968444013859799102),(185,1873544179129688081),(186,454903698096013317),(187,609136323133391053284137549992),(188,588062098656355725735044572228868287037502),(189,42540407629094048736778520604417032393),(191,9187491979034535583942),(194,963886879765397598),(196,1121515615501860936),(200,69827377725493),(205,38388006967746293205024828),(206,102266259734690),(209,7969925795479465107591),(216,9335178524913900683425),(218,69274937294901),(220,8449626697142906290228),(221,982962778350955404079458066436),(228,500914421643819640010615308132436888911916),(229,1052357243690982083009507115055),(231,572019281996005429),(232,5192913420683848555550828575514655),(233,63473212974265539158703144723340951583),(234,66498890031626625009819701),(235,4161183773),(237,1139542661952872654),(238,9335025395928023670917),(253,4685909895568496771103),(257,6247244631740855176926266120110086),(260,12550823988),(261,20771337624602265345176693796805705736),(262,77379554481079565491175584),(263,102266595065909),(265,66498890031621679220834417),(268,169333179719700),(271,11363685274753373151252),(272,69825498578975),(273,1376309),(274,12684927028),(275,12684795956),(277,846774597487591476),(278,170436315299878),(280,4169432591651031105583),(282,463918595072999471),(283,141303955652732),(284,1072094461991213577857829191742),(285,2031669),(286,130870906004782961385635868),(287,130568674500338612504674366),(288,8458398680801545589490658151268405),(289,38387564200851428121821215),(290,69219305198682468769243342),(291,15384998935372755279892),(293,1024059),(294,257522056684557133011377881093),(295,567044548113810799563835556008),(307,9445872508401713111253),(310,842263300809064500),(311,38386973864497126689980463),(313,851275997957562420),(314,9445872508950931677236),(315,139100905775156),(316,77380587593326032367927453),(317,9445746396066402181280),(319,60452489658759507140657239),(320,175930249535519),(321,1819524075560099884),(325,175925014814737),(328,238048428597286),(330,8117540287063796449333),(333,3133427582613444021527793220651792040836268098),(334,572017632325574687),(335,1400689311288639550),(341,74357239914028594649202823),(342,762601290481541885112554242054),(343,262474421489161483201370275844),(344,32704756601788517444756623521200286780203114971140),(345,8523726908),(346,887298196832829572),(348,950348591616016516),(349,124804368744580),(352,5192853996842396470185205544747095),(353,963823652343087157),(356,9076811514592278274183),(359,16979255381),(361,8154424768003639320629),(362,42540427933789595114946386847388500169),(365,9298280544712867447000),(367,4169432575156477370376),(368,8523317298),(369,123159530176565),(370,954875284611965060),(371,1026932878649892996),(372,1026937276696404100),(373,1026937276964839556),(375,279255616047169556),(378,262474421304599456974683562005),(379,138552693194805),(382,12027664488512367419398),(383,69823768090473734640025733),(384,6653437518339196800118881595760708),(386,911231467481445198121057140781),(392,8523317301),(394,7708107968795214563182758626607164),(395,1035941177416278150),(396,1035945575865442438),(399,129661205255272507137081364),(400,959359090143961222),(401,435582201138410132480472609141742635597886),(402,756674563970703433),(404,4026966047),(408,1892520),(409,4169428084752600719433),(410,1376358),(411,123151745196061),(413,1153060607123234868),(422,15053020595190753755202),(424,923326993851793540),(425,4564077015301608681995395604316305),(426,932334193106534532),(428,986377388634980484),(429,77379960331966627763953717),(431,15385052987366054699085),(432,7933059328927930916935),(433,756690507829059669),(435,484580867950477526198262923972349360717860),(437,756686659538362399),(440,21103786612797840941451959653362057278),(441,572017631654445087),(447,138554371768461),(454,563003286044237884),(455,1013428127953821748),(458,15237582624165011775561),(459,4685981958111276752969),(460,959359089606893629),(463,1157563658806820975),(465,75264524615085071064031439),(466,563003285842878534),(467,138555176583265),(468,69825498677335),(480,1121517267924459716),(481,8523409190181431484552),(483,21104030014091578386176649453187465288),(486,77380403053824954267336861),(492,46691668915620048241965111133765804052),(503,8486258948471169884208),(510,37783101291044113534853193),(514,37782658542159797596684305),(516,15938549880221713530900),(519,9445872513898733871156),(525,1139514621251829812),(526,9335174030109158121524),(527,138549740666941),(528,8412688192242478899252),(531,508960090045882399),(536,616563056453364185377967079556),(539,38387453524891684869693513),(540,15680200893645992788004),(543,436900847076171846),(544,107598382910851810972704773),(545,77380587498732847335899188),(547,1139542110049198132),(548,959359089606967348),(553,1085494519158989007),(556,1153060607525888052),(567,4868345346704247114937856376979508),(569,8117526774614707970100),(574,9335178533710127669300),(575,4888627758726045617538835345408156),(577,1008859098793811989),(578,85767611654165),(579,1080925488924762133),(581,53332488618004),(583,9445872508950931791924),(584,990910679573217413),(588,544758907139085351665345282100),(589,702644564997996597),(603,2150173130585465956269840052797468),(604,12839492374438441811996),(607,1139534415213010997),(613,1134975281522974741),(620,1842040974185308206),(628,1585320401255964703),(633,871594416375427377095636434975),(635,8892371100951109099721),(636,85771907293237),(639,138555177050236),(641,2251609938311388875172779078991902),(642,2555846082366163931527589801771038),(643,2555846082063747991168796903096350),(657,959370085729984564),(658,1085494519158644788),(659,14227914836),(661,16644751445),(665,59489565191376701727280969474342764616),(669,519972560685190730473846523740230540312606),(670,9445746397715736666272),(675,15436906723),(687,139103590449315),(694,194072326127710),(695,20771378191899166632398626289141383188),(696,572019281995644975),(698,84628570837614138747052050),(699,11275001941),(702,3557023773),(704,15385147566804842225684),(705,69825498677279),(714,13245334270803194994789),(715,21103786607844569405602927191204995092),(716,267426484283635819374929559620),(717,11400650846885726838854),(727,13429734148748914294828),(728,13429788193594314162225),(729,307042076661112988414421516332),(737,92367500353631),(739,1135039063399170220),(744,13208377720715449483311),(750,13503521126143398363182),(751,13503584177088541343790),(752,508960090381426708),(757,8855513641600037798089),(760,131407076245678),(778,4161241141),(788,153936526999569),(799,1769950940997263366),(804,124826276857168573095288894),(810,37783470270965980770877486),(829,391859901523525685),(840,1585336894333091871),(851,170432825442335),(852,1261117858101985300),(853,1787965337157812228),(854,68725651447861),(855,128450877253388956818538501),(856,1823994134176776196),(857,1842008532686258180),(860,15385147558008749203476),(861,1031448573777313925),(862,1769972931565568044),(864,9076816018191838306482),(865,4685896366076104794132),(867,21763099804354644795244548),(868,175929444237329),(869,77379554463065167384281233),(870,4237311749177297976599190155387625303292887084),(873,3449113),(875,3514649),(876,3547417),(878,127243353552982407905656876),(879,572017632325533727),(883,3547423),(885,3252517),(891,14499618272979467206722),(892,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(896,14942340130748496445506),(899,11252991316006586122306),(906,32988906012692),(908,188022998655063),(911,47834460635165),(912,1878068121400131634),(913,307041168527758110209454997532),(915,3350845),(916,9298240002969432629444),(922,3547457),(923,963856087936049173),(925,77380587593330983257678030),(926,3991983132392807325053002493891056829720805420),(928,3318087),(929,3318109),(931,38387896273771601955635238),(934,3481929),(935,72845344589573134576918664),(937,92368775725188),(941,954843394345042004),(942,1134987379439861884),(943,80273342496894),(944,131951194325124),(945,24093122670),(948,963850593599782998),(950,4686035991410395021341),(951,3375124),(955,69822209843208),(957,3449175),(961,1035908187637710950),(964,1008886589873487968),(966,463918595274350621),(972,3514721),(976,572025879400980511),(978,3481957),(981,3383655),(983,3449191),(984,3481959),(987,277331515939669825596911108140),(990,77380587593325485431103688),(996,3481969),(999,227056332455986),(1001,138548934582325),(1004,136354073264332),(1008,20804157471),(1014,8523726931),(1024,633901772974213054940499288148),(1030,68916926151808524284928198),(1035,175930384195601),(1048,69826371133527),(1057,80273342496798),(1068,1139534415213011092),(1070,14227767359),(1072,257522057164172478927826354196),(1073,10939441205),(1076,9187478468785342161058),(1078,1031445275377049801),(1080,9445872495206566863053),(1085,1026930674659663941),(1091,15053034108739421585474),(1095,138546787033108),(1103,279807395833728110513388732462),(1108,693278461854829523738739417154),(1110,31435871776159289402007620),(1114,484618588364569441975596151147387133788180),(1117,9187469457737461080260),(1118,693278461854797997441634811922),(1120,841831266642862133021270769670),(1121,12101532530700077006853),(1123,77380144799411771899838671),(1124,136905774579814),(1125,42540427933789595742189732397735125202),(1130,13208440776058035019846),(1131,32988905857044),(1134,9076770979996205965462),(1140,136349240836228),(1142,5192923313018056930514794256171016),(1149,18791178269),(1159,8523538463),(1168,69827377741911),(1183,77380587498748243787415740),(1189,12544240880419607224340),(1197,1711436586065502237),(1199,881501563393400308432514744324),(1201,14093884496543895789647),(1208,21475328031),(1211,76473782579684614330622005),(1212,9335137992517186986129),(1213,1720444885033271358),(1215,188022797295701),(1216,114860497212369227316109380),(1217,38386973864503724162400276),(1218,3416421),(1219,279807698323500494243930701892),(1220,69824693051423),(1221,51682885550100),(1222,51682885550088),(1224,1540284404713701407),(1225,169330495414325),(1226,169330495422517),(1227,3383639),(1229,3383607),(1231,4161183764),(1233,3416445),(1238,14093884496544566927422),(1240,69827377766487),(1242,51682885410845),(1244,27717001310),(1245,188574767759422),(1246,572010484828979260),(1247,4564091872093458728512109260570781),(1248,1720444883154198590),(1249,20804255797),(1250,7895593806104547966996),(1251,3383679),(1255,5132043909859618804046894355202205),(1256,7969952822025367298181),(1261,1153060609405583580),(1263,13134644792563942072388),(1264,563017030878871612),(1265,117108928127037),(1268,210562987049040),(1271,572010484359102495),(1275,3416405),(1277,2941237),(1278,436900846740570182),(1279,3579082728199984545812),(1281,38387564200851427920756767),(1285,1724931989905834064),(1290,27717001269),(1291,7933005284632488460420),(1292,572024229395562527),(1293,4685968444013859700798),(1294,1013427028241260745),(1295,1720444885033402430),(1296,210015244730462),(1297,210015244755038),(1301,572025877991653407),(1302,572024230267830320),(1303,2629943),(1306,14130714927699797540944),(1307,9445872508951536042172),(1310,262470492037476332793191841836),(1312,9335065932723857768561),(1315,14093884491596093440062),(1316,9335025395928627650708),(1317,609131789255712101702833127477),(1318,972890232944377992),(1319,3416373),(1320,9445872508949925167261),(1321,434205),(1322,1878069770868924493),(1324,572017632124321840),(1326,3514709),(1327,9445872513900143747292),(1328,114860497212371975625351241),(1329,123314603042287727034376258),(1330,9335052421375286984858),(1332,12544348975607361216585),(1333,1531270607113969684),(1339,4686036006804967112752),(1343,69827377725500),(1344,2271810634803806764752605657825289),(1347,56629748187143),(1348,468418346611163144),(1350,3121509),(1351,1391681012522254396),(1356,7969952819276588228756),(1360,170432825540646),(1362,572025878327312444),(1364,1031448573777617060),(1369,20871348255),(1371,210015244632123),(1372,175930383663135),(1373,3449161),(1374,31435650401713008532815880),(1375,13209309965838315200559),(1377,4686022485557972975654),(1378,111225344864159682825822285),(1379,1720545490481430559),(1383,77380550699847784177729740),(1384,169328817643556),(1385,140754200223957),(1386,74357461319994025059098759),(1389,21475876912),(1391,34155733486841473700233236),(1392,1824004582758588422),(1393,1787969188669833225),(1398,3514711),(1399,5704687647),(1400,8892344072204908527752),(1404,170432825565222),(1405,9335160511064878801074),(1406,1711437685778513980),(1407,4686035998005317124127),(1408,1387199398496583700),(1409,4612172460519632535612),(1410,1531305793096949828),(1412,23689936956),(1413,169333179981877),(1414,563017030140674077),(1421,1585329197751697481),(1422,8456208437),(1423,13208332683068834390054),(1424,572004986129915935),(1426,563017030878797872),(1427,14020097521898996146268),(1431,1441214010481057852),(1433,69823015329812),(1434,972894631594008597),(1436,1711436586065731629),(1444,68725986992181),(1445,3547447),(1448,4612194980716322824245),(1449,3547445),(1450,1711498158918287452),(1451,3023129),(1455,4169450606599229636625),(1456,34894767858756870265132534910787480476180216758316),(1459,8523522101),(1462,1157562001888608368),(1463,68010268698602296885616785),(1464,4161060872),(1466,1121518367436087494),(1468,15369609379),(1472,1013431426488451100),(1475,50583239802900),(1476,75264118746180302954217619),(1478,3800443658184346378260),(1479,2629913),(1480,2629652),(1481,4161142804),(1482,117653516230709),(1485,38387564236878025916399665),(1486,20804059167),(1490,8523137032),(1492,12618144960200697258015),(1493,15237506058024617959494),(1494,14093884498193834369118),(1496,77380144799408473029337248),(1498,8523409190731657134287),(1500,93095700780472947628744754),(1501,1031448570488528965),(1502,4549872033103966266778950729439387015143039042),(1503,314470321470415540720478142508),(1505,1720444885033213983),(1509,2924825),(1513,9445872508951536099516),(1514,8855473099851636269140),(1516,626470505961037424157638836400),(1519,1711436586065633325),(1520,38387896273771601955954735),(1522,72846082459336082153635976),(1523,572010485097603134),(1526,20804255763),(1527,1531277205727518788),(1528,623997044287571266022216900756),(1529,1585336894333083733),(1531,1080994217999442092),(1533,50583239639060),(1537,9335025395928628043977),(1539,1823994134915096582),(1540,136352931848208),(1541,7261716721353962852079567725461605),(1542,1720545490481061935),(1544,5192923328738667936553635033972896),(1545,1585329197751640141),(1547,136347965464671),(1549,4686022485557972819994),(1550,194072325898302),(1557,990910129817329812),(1559,208915598639163),(1560,1720444884831576111),(1562,307042983687519092713074475052),(1563,307042983687519092713074475057),(1564,2271892346101135253292025345753104),(1565,8523395679932775022793),(1569,20804149295),(1572,108211847831768195333365839),(1573,13134568226422474448964),(1576,1071983720276877513),(1577,990910129817288852),(1578,21476384830),(1579,175930384293947),(1580,108312969494662),(1581,626466878925324163788406595746),(1583,1720444884026376251),(1584,8043748802220925706402),(1585,2271899778577775274351287710793772),(1586,33854018585804027250196524),(1588,1711471770773463132),(1589,1531274456948449348),(1590,4161241108),(1592,1842034377115516977),(1593,3547144),(1594,468418346611146760),(1595,1445725307562344510),(1598,564566552341255224669725327508),(1600,1117025213370474697),(1602,1117003218305491076),(1603,138546787393631),(1604,238059300585525),(1605,9076798002144061571218),(1610,197366498344998),(1611,122408425186410819356295234),(1612,25703202835),(1613,119688342092277903713206338),(1614,4685909895568832315421),(1615,1121517267924459668),(1617,2550390792),(1622,7261909808262209505806627541467208),(1625,68916741666347340694356100),(1628,1585336894332993567),(1629,972891882211819653),(1630,68916741666351189388239046),(1631,69825498636336),(1633,138555311235258),(1634,69823657410009289765077124),(1636,18791079943),(1638,20804427807),(1639,1067478469435760772),(1641,123314344747336099095494722),(1642,157236471259150),(1643,267919558568477607174841064820129082938210620164079682),(1644,170431214927919),(1645,6287809451552621441090624690470916),(1646,51509735027119074660946957828498800644),(1649,175930249420817),(1650,18777495616067495222851165422361100332),(1653,1585320401457192977),(1655,572017632392921147),(1657,436900847076171858),(1659,69825901371479),(1660,13135149190774271000644),(1662,13577312604388730871825),(1665,4990042280206309504225034221305990),(1667,13208377720165357969481),(1668,14093884491596093464607),(1671,129757876101284),(1673,9076770979996407218326),(1682,9445872506202488479932),(1685,12544240884268099248148),(1686,13134590746619634556964),(1688,68725987041367),(1689,9187564039927510933664),(1692,169328817643540),(1693,8302025743299115630788),(1694,18791178293),(1696,53332018757661),(1697,3547156),(1698,1031444175731146949),(1701,18790916125),(1703,21475229727),(1705,7261711771709979369254528056352851),(1706,1080981019094589574),(1708,77380144799411771899830473),(1710,12987079838376689000521),(1711,188025011920983),(1712,139104865665236),(1714,1153060606586691772),(1717,986407079945412756),(1718,72241804197143180798927044),(1720,8449581680390569533588),(1723,9335178530960543547549),(1726,1544801748974714930),(1727,51680402202650),(1729,9187491975735597891741),(1730,1153058410315129045),(1731,136905372737751),(1733,1139543212245663908),(1734,9076770979996205637767),(1736,77380587629366377950445736),(1737,140754200232147),(1739,18791079953),(1741,1139528917520589001),(1743,1130525566757953671),(1746,572025877857533981),(1747,188022797295635),(1748,990910679572783251),(1751,8117288054694580748349),(1756,1071983719337238694),(1757,140754200232151),(1758,20804788274),(1759,20804788277),(1760,13577312605488242302993),(1761,1135039063399170237),(1762,626473528386311963368935227592),(1763,76473819441644812828483746),(1765,9335133486711153532949),(1768,1720563082667499607),(1770,954873083440439365),(1771,107598235323386772274618404),(1772,12684083220),(1775,9445746396616225054880),(1783,8449599694789079015572),(1785,175930383761439),(1789,131957302001805),(1792,1139547611433017560),(1793,77380144799411771899814089),(1794,119860593524904),(1795,14362091615),(1797,92368641335345),(1798,9335178530961348853917),(1800,1139534415213011140),(1801,1711436586065559597),(1802,999917878961823879),(1803,999917878961578119),(1804,1040455223679312073),(1807,222108462866476),(1809,193520556818509),(1810,1139547611433148632),(1811,1139547611097399511),(1815,77380144799410672321093833),(1817,2515281262251981731506388558430236),(1818,2515281262251981731508037960089628),(1820,116558701961237),(1822,6247229765882061438279230744051718),(1824,119687567288493311217205314),(1825,4026941471),(1826,262470492295739760873408970758),(1830,1108016365720846471),(1831,309519165997544756919495245870),(1832,14093884498193834369086),(1833,572025879736934453),(1836,8302016732800721682577),(1838,1441220607819104301),(1839,479138343962291101425352960164701283926060),(1844,1035944469373296661),(1845,1139534415213011077),(1846,8389115957),(1847,9445818463006959673489),(1848,1842030525804879918),(1850,1585320400853246025),(1853,1711436585126027349),(1855,123151745458229),(1856,8302016736648811298949),(1857,479138676634410564464328488649847200038956),(1858,13208422760010325221414),(1862,435579043897361968613270922093486078681105),(1864,208915598770235),(1865,210015244730478),(1867,8892371098751414640836),(1868,572025877991751711),(1869,14093884491595489198127),(1872,1035947774888738918),(1873,92367500337239),(1874,1711436585126035509),(1875,1819512527668027438),(1879,13134550211474074664996),(1883,626466576952128180762808254664),(1886,1387164214124494893),(1889,1842018981268070406),(1890,14093884496544566591535),(1891,13577375657532561621039),(1892,153936526999559),(1894,136349911523349),(1896,16644038719),(1897,462804624196584106184806590227570263031828),(1898,15385147559110341468186),(1899,9076883578784056729766),(1900,1117016417478754461),(1905,9076811512392852299977),(1906,77380587539282836839481501),(1908,14093884491596093440031),(1911,21542658055),(1912,508963389251969103),(1916,3911169158622877384757),(1917,53332153065545),(1919,792315781208162599688567537693),(1920,1139547610023682263),(1921,1085493418036633764),(1929,38388006967723750465118228),(1930,69273259515924),(1932,1004350549686394900),(1936,2535563671855448907461402672087084),(1938,77380144799408472895103136),(1939,4685981958110806712351),(1940,1139540463332327612),(1941,9445818463005617758384),(1942,8456413237),(1948,1010193228122389529720215117890),(1950,508960090515554321),(1951,4685968442362444505105),(1953,16643694645),(1954,14093884491596093177907),(1955,1139532216055480416),(1960,1117024664284897353),(1962,1139528367697264668),(1964,9076879075184429351078),(1965,111225344864159680141066285),(1968,1139540462795194525),(1970,76473745654667421163258044),(1971,138555176222816),(1973,9445872513899338244253),(1977,14227791956),(1980,14906410425567597281333),(1982,77380587539285585618550941),(1986,92369446412309),(1987,122106193763037307189305397),(1988,84627464001418128489758724),(1990,33551454927356013437829124),(1994,1153060608063275196),(1995,9335137994716412027049),(1996,1153058410315030729),(1997,69825498636341),(1998,508960090515644436),(2000,11275329599),(2001,14906410433264178659372),(2002,1139547611433017557),(2004,1139532216055480488),(2005,1139529467276009619),(2006,2891796),(2008,436896997979709460),(2016,1139547059999383758),(2017,76473819473161766634635465),(2018,1026935627428962436),(2021,14906410433264648798268),(2023,1139534415614607388),(2024,1819512527667970077),(2025,8302007721202883371144),(2027,42540427871885943911077496508270485557),(2029,1139531116745236676),(2030,4026966036),(2031,136352864796681),(2036,107598382910852910686052425),(2039,1139547610023633044),(2041,1139547610023633084),(2042,102769504914180970155360265),(2045,1080990367829262441),(2048,1585320400316342301),(2049,1376319),(2054,1010191112170163810792387452994),(2055,14093884489946221633567),(2056,14906410425567597150237),(2058,1842008535035191302),(2059,125908377215139),(2060,262463237855234218179547938820),(2062,32038969464750270773895174),(2063,972891882211803271),(2064,12618969118932506058814),(2067,792366254119457978483499835398),(2072,33853833920188962826453008),(2073,851272697073377333),(2074,633901773859710816426825261256),(2077,9335174015816043831444),(2079,14020966716627682312237),(2083,139102583947432),(2084,1117016417478811854),(2085,1842126184927273026),(2088,9445872500154771898583),(2091,8389042205),(2092,2293765),(2093,57181517570055),(2094,1842148723640483846),(2097,572025878327296031),(2099,572010482547023901),(2101,116556621946933),(2102,572025878662783007),(2107,1139547611097391305),(2110,69823015329821),(2111,69827377405981),(2112,886464203882927368394676707396),(2113,15839568035),(2117,69827176546364),(2121,4685981958111477760031),(2122,572025878327058461),(2123,68726725001276),(2124,172884213875458018691234231915361341915180),(2125,4686036006804967432262),(2126,4685909895569302224958),(2127,4685981958111746572326),(2128,9335174032860353568969),(2130,21542985822),(2136,16711491636),(2137,16912465973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c02d8d4b1069 0x2e47d8405b8d9e 0xabc1f883bb1bde 0x13bc4c88da70876) (w 0x2564016871910a6 0xdc4b28127003e 0x2494010814b129e 0x15c02d8997007a)) (q (w 0x861d388a2803f 0xb627d8501096d 0x228c01ec45f1c4d 0x1124833881a80b7) (w 0x282c77440a58642 0x125445083bf020b 0x13d40528c9f00b6 0x20f4451800d1136))) (q (q (w 0x126c5c4405b9122 0x39ac19084490ea6 0x117c1ff800d0206 0x16c45341279146) (w 0x226202dc127112e 0x13d40528a031ae2 0x228444b8361114e 0x226c02d90a10026)) (q (w 0x190c22f83ff001a 0x3ea202dc83d1146 0x382c43682d70346 0x173450186df1132) (w 0x228444b88a706c2 0x3444d90a10026 0x16c02c84e3107a 0xffc451864308be)))) (q (q (q (w 0x16e1df8a1a80b3 0x22847d28325112d 0x16444888a30c86 0x229c451845f1c4e) (w 0x2294831883c80b3 0x134420f8495114e 0xec44b885b10d2 0x422052c0591146)) (q (w 0x93c63e897b0732 0x142c41e828f0a12 0x117c1ff80a509c6 0xec44b8013114a) (w 0x16645188a700b2 0x2a22052c1151079 0x3fec1ea82f302b6 0x21c40468e051122))) (q (q (w 0x1a6408885350756 0x228c234800d1136 0xb7a084c059112a 0x2088c7fd02b6) (w 0x4b440d878d050e 0x22447fd82f30222 0x228c006889b113a 0x22944508059112a)) (q (w 0x107c08a88a68003 0x2294006889b16de 0x382c51588a68223 0x42445280010222) (w 0x11a402c88951142 0x229a000c83d1146 0x14d41f5812f03a2 0x2254000869d1c06))))) (q (q (q (q (w 0x20f4451846900b2 0x107c1f083528003 0xdcc1528e0b0732 0x1fdc39a828f08d2) (w 0x229402c88951786 0xe7c45388a11146 0x14dc29c86990d3a 0x20f445184690002)) (q (w 0x107c74c88a68003 0x426784d1114a 0x602c8895107a 0x22540068cf71135) (w 0x42602c88a71146 0x60008127912e 0x73c44b808d08dd 0xb5c7ed88a719ee))) (q (q (w 0x2254006889b10b6 0x17cc00084e300b2 0x38020a5c8a308d6 0x88c11381b10c56) (w 0x3fbc133808d0a7e 0x17cc0008699099e 0x49c0a588a308d6 0x225c05c8fee824f)) (q (w 0x427183331316 0x228c006889b05e6 0x16444a81271122 0x1a141138102824f) (w 0x3894111862b0c5e 0x42444b8469099e 0x228c09388a10d2e 0x138c49088a68213)))) (q (q (q (w 0x229402c88950002 0x2b8c01540018212 0x38141c186cc8057 0xac4488b6f091a) (w 0x1be437586ab0292 0x59c0b282f50102 0x2fb440b80e70ffa 0x1ec0798ed52006)) (q (w 0x223444e8125023e 0x2d2c39a89c70a92 0x1fbc4d18b390fee 0x107c12f82570ca2) (w 0xe9c44b80a504a2 0x224c5d688a30cc6 0xdac41e402b8002 0x2ae2015c02b00b3))) (q (q (w 0x1ee096883d1c16 0x118c236827f1129 0x142c4bf889481cf 0x2dbc040848d1c0a) (w 0x49408f88170ffa 0x39c0158ffb00b2 0x225c128841f00f6 0x158c45183a7014a)) (q (w 0x444986630be6 0x1fc43bd87f70e6a 0x3ba441e402b975a 0xa8a040c9c700b3) (w 0x2960f486010356 0x400c446889d0471 0xae01580590fee 0x3642073c9fb0ae5)))))) (q (q (q (q (q (w 0xec44b41098d2e 0x248444a403b9b0e 0x228c08488a50076 0x18a2015c02b1142) (w 0xac4534125819a 0x49e1468e9a8057 0x5da0a4c19f15a1 0x386423084f7011a)) (q (w 0x52e18486450a8a 0x17fa015c02b0669 0x140441e4159875e 0x5a62e1889682bf) (w 0x118c0bf82c9062d 0x396429a41778c86 0x22941ae86991e02 0x20f427d8e4f147a))) (q (q (w 0x18142ff87fd034a 0x138c446889d1b82 0x1a120bec89708c6 0x2294327869918aa) (w 0x1cd42e68e510d1e 0x3e843e189c70f9a 0x107c08a88a482ff 0x14d40968699107a)) (q (w 0x5f43fe83ab0a6e 0x118c0af817f1b82 0x138c2e188971146 0x226c2e685890056) (w 0x107c152415f8662 0x14dc29a812d0d32 0xf540bb8e0482fb 0x37043fe817d07c2)))) (q (q (q (w 0x1cd43e488a308c6 0xc6c62f87f70fe6 0x5f644d85cd0b12 0x5a40be82931079) (w 0x29dc2d9416989c6 0x22340bf81e51d8e 0x60c198889b0a92 0x226c2c483b91146)) (q (w 0x140427d85c3112e 0x5a40af883d0532 0x18120bec02b0662 0x228c0bf819783ca) (w 0x57c2e1889702fa 0xac2c485cd02d2 0xea0afc3311136 0xe4c55b403b8212))) (q (q (w 0x228a0b4cc630f6e 0x57e0af88a10076 0x5f627d85010699 0x1af430e873f1959) (w 0x29da0cfcc5f0d1e 0x400c41e81111c16 0x198c35086631142 0x226c01584e3046e)) (q (w 0x624326803b0662 0x190c0af8891086a 0x3fea01dc8a71146 0x224c00680e3013a) (w 0xe9c44b88951122 0xfba04ec001208e 0x2dbc45087fd03d6 0x446006846d1a66))))) (q (q (q (q (w 0xec44a8ea3114d 0x2d5c6e0402b8056 0x381436587fd0d52 0x229c2e68ffb1122) (w 0x14f4450800d1136 0xd5c0bb403b88c6 0x1eac6a9415f801a 0x19444ad876d0fba)) (q (w 0xec34c88a5083e 0x190c45385cd02be 0x224c44d881b08c6 0x347fd88a10002) (w 0x107c6a184088077 0xec44a904701c6 0x1c7a01dc0011126 0xec6c3889505e6))) (q (q (w 0x125400088931f0a 0x226c40d88910056 0x361c0c2403b801a 0x22520bbc4e30002) (w 0x2a920c2c0010582 0x290414788a5083e 0x614285883d114e 0x148428f81771142)) (q (w 0xac24a84810a3a 0x61612e8b3282ef 0x62629685311b75 0x62444a8f851719) (w 0x224424a80011126 0x5dc01d800d1136 0xc8a01dc8a30056 0x384c2d78e1f0b12)))) (q (q (q (w 0xafc72286531cf6 0x1cd44fb89a30822 0x2b843c087790f72 0xfcc5c6843d017e) (w 0x27482d417785e6 0x223444e889502ee 0x131470283830a92 0x228c006889b09aa)) (q (w 0x125401d84d7114a 0x444988910056 0x230461782f4813b 0x27dc4d18e5d02ef) (w 0x1fdc3f781670e6a 0x19442e68e510e8e 0x223444e88a72006 0x3444d80011126))) (q (q (w 0x2746c38ffb1142 0x224424a88a3001a 0x38141c184d7114a 0xac01d84d5098a) (w 0x225c33180208077 0x342441e409d8076 0x271c451800d1136 0x170c28941898f22)) (q (w 0x12540c4c3bf0312 0x229c448803b112e 0x40cc7b241a38056 0x225c0d188a11146) (w 0x27445280010076 0xa2415241a3914e 0x12540c488a0834b 0x225c45388910056))))))) (q (q (q (q (q (q (w 0x1c0d241898076 0x1c13b881a800f 0x9441128561057a 0x228c0c485b51eca) (w 0x27445288a70346 0x4449803b112e 0x12542e18170800f 0x41dc45085cd0056)) (q (w 0x1c1d38001208e 0x3e84451800d1136 0xe1c12f83148077 0x5c6582822a813b) (w 0x224a01dc03b114d 0x228a0c4c0010aee 0xec0d1c8971b0e 0xae20d3c189112a))) (q (q (w 0x3a041a2840700da 0x131402a80a31dc6 0x205c57e87fd083e 0x1fdc3f787351346) (w 0x148429785311d26 0x173445186430c9a 0x198c32881a71142 0x1184015849510b6)) (q (w 0x62444a814b1136 0xae003803b112e 0x118402ac6431c01 0x225401588a51146) (w 0x1c01d88970312 0x41dc1d34007914e 0x5f201dc8a30057 0xec0d1406d89b2)))) (q (q (q (w 0xc1455b826a8077 0x1f0c3f987271f96 0x3345318c970e6a 0x14543da87ab0f62) (w 0x304c66b80eb0a36 0x150c14d85cd17e6 0x28f2051c9850b0a 0x139c2788ac5060a)) (q (w 0x1643e48abf156e 0x1e5c39a87ab138e 0x223444e879d0f22 0x1c44c85850a86) (w 0x65c51e40598b9a 0x14620a5c4f10a22 0x2adc0a5812719ca 0x1ec43e187f3060a))) (q (q (w 0x304c66b80a30f56 0x22744c2805917e6 0x150c0008893111a 0x173400388990b0a) (w 0x1e4c3d68cd68147 0x150c2c285cd0146 0x341d3889b0cc6 0x2264446889d1146)) (q (w 0xc6c21a8107000e 0x224c453803b1142 0xf1c19a40a38002 0x10d4003889909c6) (w 0x161419a41279142 0x52e45080071132 0x3444d817f0391 0x2dbc70588a3111a))))) (q (q (q (q (w 0x39ec74884af024e 0x44498b271672 0x28c44b84610636 0x1c44c859f0296) (w 0x229c328803b1142 0x2eb42718110824f 0x1ec451800d1136 0x1fa43ee8735138e)) (q (w 0x225c01d88a1024e 0x44645388a50146 0x44424a80b10669 0x1c44c889d114a) (w 0xec450831b086a 0x138c04040b1914e 0x23403d85350e56 0x1a64780889b041a))) (q (q (w 0x118445388a1001a 0x225c05884d70076 0x16201dc8a30146 0x1a2202cc793130a) (w 0x16458d8495046e 0x229c2e689870b3a 0xefc1d383fd04ee 0x226c2a1858b1baa)) (q (w 0x228c003800d1132 0x4449803b1122 0x400c2cf837080f7 0x118c70088a7114a) (w 0x223444e807b112e 0x224444c80011126 0x1c006889b0c86 0x229203dc8a30076)))) (q (q (q (w 0x224c2318e0116a2 0x190c44c80011122 0x1ec451803b000e 0x229c06685968103) (w 0x4449888d113a 0x20444b80071132 0x1ee01d889100f6 0x193c30e8cf90d0d)) (q (w 0x28e73a82b08103 0x2fbc058ce751151 0x1eac52e87992102 0x1ea43cf87a70db2) (w 0x3754446889d0aa2 0x161c2a180011126 0xec44880071132 0x446451800d1136))) (q (q (w 0x1e9c36c87990161 0x2e44ff40b18f52 0x125431b83b70456 0x6a43448683186a) (w 0x2f9c0588fe90b3a 0x116470283832006 0x223444e841d04ee 0x198c00088931baa)) (q (w 0x8403d88a10d2e 0x224400388990b0e 0x228c006889b0076 0x30d2058c141114e) (w 0x1eb46248bf31cea 0x224c44682410f26 0x22642c385430002 0x228434b8663000e)))))) (q (q (q (q (q (w 0x49e453800d1136 0x1e6406680a30829 0x1e7c3d387ab14ba 0x5140a181271fd2) (w 0x223444e81110162 0x8400088931baa 0x22642c3854300f6 0x226c01d8891000e)) (q (w 0x2c2051c8a3001a 0x1d244c28eaf0482 0x1a5c44d85870146 0x224c01088a3001a) (w 0x401d8dd51122 0x1ec45080071132 0x22642c383348043 0x8ba051c891000e))) (q (q (w 0x27dc4cd802714d6 0x1b44367816502ce 0x5ca013cd9716e2 0x375444888930482) (w 0x2c600388990002 0x56c0588287004d 0x1a7407287fd107a 0x2244449888d113a)) (q (w 0x1c44c80011baa 0x8444b807b1142 0x86451803b0146 0x9e34d82770d11) (w 0x2252010c0210669 0x444980210aee 0x17443a08fd08043 0xe0c3b182b30a66)))) (q (q (q (w 0xc6c2a185351482 0xe4407a403b8b9a 0xd743738cd50252 0x5943fb81e91406) (w 0x291c52c883d1c0a 0xec271850b213e 0x229434c8f01011a 0x229c80185cd06c6)) (q (w 0x1c44c888d113a 0x3444d80011126 0x2254232814b1142 0xee010881b0312) (w 0x1cd417e87412021 0x7943fb80470766 0x342450182430a2e 0x16441e84f52126))) (q (q (w 0x1c44c889d114e 0xc6c450800d1136 0x444984a70312 0xec44b80211036) (w 0x47c288928077 0x129c56f40478042 0x12cc2cf856e80b3 0x118c70088a5083e)) (q (w 0x37540238059112e 0x22840a5803b1122 0x444980071132 0x225432180211036) (w 0xee006889b0312 0x46ea808f1125 0xaa202cc0071132 0x1ccc7f49081186e))))) (q (q (q (q (w 0x1b5c4c287ab0e9a 0x94436886cf0daa 0x1ee2a188ed01e2 0x38142dd8dd90d11) (w 0x14d441e850b051e 0x223403d815b07d6 0x22646ea88910be6 0x127c24a80a3000e)) (q (w 0x2294453869d0962 0x444980590966 0x118c01d80211036 0x226c0c4889502be) (w 0x44498f85001a 0x13a441e40598042 0x3fa46eb81a9186a 0x27dc1db87a50f26))) (q (q (w 0x11c69589ff0ee2 0xe9c2538663115a 0x37540518059112e 0x4449888d1122) (w 0x226c2a180211036 0x17cc0038899001a 0x361c44b40018076 0x225401d80010056)) (q (w 0x31c45a40018312 0x600088a2800f 0x2242010c1211249 0x34750402b8106) (w 0x14243ec403b8fb2 0xfc6219018808f 0x2e44748b9318da 0xaf4221852308e6)))) (q (q (q (w 0x153c2a681410052 0xc5f6822f0c4a 0x20d44ac86850c6a 0x18480e40298676) (w 0x3bc1528adb1862 0x1b5c39587f701d6 0xc38e899b1696 0x303480e40598512)) (q (w 0xa9456d80eb1992 0x1e7c39a86d9138e 0x1ee14480030f52 0x3d444a782751b8d) (w 0x16403d80290b0e 0x250c4b688350512 0x193c19d888112b2 0x133c692859d0d0a))) (q (q (w 0xa68588d612162 0x2fb45de90591f19 0x192436987c90466 0x41744cd89c7072a) (w 0x1cac39787311dde 0x8202cc2890006 0xa92010c0290d32 0x25b44b2828900b2)) (q (w 0x214a014c9591286 0x177202cc9712162 0x26e4159902109fa 0x106c0df896d0512) (w 0x266c12890b11102 0x3ac60387bf132e 0x1cac3978eef0da6 0x166128800300b2)))))))) (q (q (q (q (q (q (q (w 0xa203dd0b11069 0x1ec02c85f32162 0x86010827704a2 0x8601090b11249) (w 0xa623486992069 0x214a02cc4cf0636 0x164090407b8652 0x164014892480b3)) (q (w 0x245a014c31b099e 0xb3c17988471642 0x20e5ca890480b3 0x358400680f700b2) (w 0x3712010c0210052 0x133c49f86851aca 0x16601080008053 0x28e2e68437072d))) (q (q (w 0xb142c384390ee1 0x2fdc34240b19a56 0x53400040e58d06 0x3d659a866a81e3) (w 0x24a2088c5871fd1 0x2602093c917059e 0x1a0a094c9f71346 0x16d434b855b0c66)) (q (w 0x4947378808828b 0xd6c4ca87110dae 0x16d47cb89052162 0x1a5c00080350042) (w 0x49685880008043 0x4ee52f813b0e75 0x7fc16987371389 0x52e00090b109ba)))) (q (q (q (w 0x18ac34282510585 0x42c401089190d2e 0x24a2010c0010296 0x485881ff05c2) (w 0x1ac405e899e829b 0x9e414481bf1d4e 0x5d412e88271252 0x2a1c09d891b029a)) (q (w 0x7fc0108f9911ea 0x233448f814b2162 0x3448e869710de 0x485880830002) (w 0x20e51a868e8043 0x2d600680b51239 0x16143a0823902f1 0xc4448d8ea70a86))) (q (q (w 0x233448f8b67004a 0x7fc2b8828911ea 0x3448e80351232 0x49405a86630c96) (w 0x8449180011252 0x2d67388a62804b 0x2124703828f00b5 0x24a42e680251252)) (q (w 0x84491800d123a 0x9409289290186 0x84491800d123a 0x9637387f68043) (w 0x28f2061c14f0001 0x209dc50109f6 0x5b4000414b82a2 0x53e2958912829b))))) (q (q (q (q (w 0x1a020a8c0350001 0x3d469c415b9196 0x36e207aca4f1346 0x3f0c342416d8bca) (w 0xa7c4e141739f82 0x5fe2c4894e82f3 0x25a44a389df12a5 0x361c474418992de)) (q (w 0x17c430941978ec2 0x1d84006869d0347 0xd3c47482b50326 0x20d3c37706da) (w 0xd447441818302 0x69c173831b0002 0x402690b0834f 0x10b44f186510172))) (q (q (w 0x420c317875d0b3a 0x1d8434e8d851b16 0x69c15a8c590576 0x8ac32880ae809b) (w 0x1d742ce801d04fa 0x362c84184d10852 0x1d844408469009a 0x4f40c68c590576)) (q (w 0x22240d382b50332 0xc6c0a8401d856a 0x744408b7905ca 0x2541a2404d856a) (w 0x186c18c853f03f2 0xd3c1ba8377006a 0xbac18d83e508da 0x3434e804d05d2)))) (q (q (q (w 0x1d840cb801d1102 0x7615a8193031a 0x1363ae8b490249 0x343b081930345) (w 0x1a5c0264095856a 0x1d6c00e8789012a 0xd3c3b082e907b6 0x13647482eb06ee)) (q (w 0x75204ac0b91665 0x664858875f1986 0x190c1ff811308be 0x1340008663056a) (w 0x2be15a87691102 0x1d840578e271109 0x13415a888108be 0x33dc444404d8ed2))) (q (q (w 0x1e0c026801d0f12 0x7615a8881001a 0x1d7415a80411075 0xaec62c801d1b16) (w 0x7647481250ec2 0x2b4c85888630eb5 0x1d743b088810d2e 0x16401a404d8002)) (q (w 0x1e0c3af8cf70f12 0x1343b48881001a 0x1d7400e855f0002 0x1a423f8108806b) (w 0xcec234846b2162 0xd541ac87d90d2e 0x1d743b0803506a2 0x3d1c1d4875e809b)))))) (q (q (q (q (q (w 0x74026842b092a 0xd41aa875d0572 0x10ac26e80e0809b 0x33dc3af4069885e) (w 0x13403484690f12 0xae400e87d90076 0xd41a8835906aa 0xf4474404d8eba)) (q (w 0x1d843ae804d0ed2 0x1a65778842809b 0x49402680af8eb6 0x2361f2808c809b) (w 0x9a01ac0190069 0xdc5f8402789ae 0x44e0098bd88213 0x2a209ec5d917c1))) (q (q (w 0x405c62d40a98156 0x54614489bc8157 0x3c4a0c6c25f0b01 0x19fc05b419384be) (w 0x65e0f98000816f 0x20ccc1f50001 0x7c400041a383ee 0x6ae0f78000834f)) (q (w 0x203bc0770001 0x1ac000407180e2 0x1be037800080d7 0x20b5c16b0001) (w 0x1d4000415382a6 0x1d612f83d88003 0x23a20d7c58d16c1 0x52c2ae404d809a)))) (q (q (q (w 0x1340c8875e8363 0x1d6c00e83c1092a 0x6ce474806980d2 0x23a4217869d1b25) (w 0x6de00e876101c2 0x1d8434e8d931b05 0x76474801d036e 0x23a20dbcce31f45)) (q (w 0x2c0a00ec01d08d2 0x6f61db84a90b5a 0x743c489b10ebd 0x2bc0d98769009a) (w 0x40c200ec8e9024a 0x2be5ef804d9862 0x6ce0d1812d17c9 0x32407680230439))) (q (q (w 0x7261f283c28047 0x6660cc81a70339 0x1b440e18ec90405 0x18840c689e1164a) (w 0x11a0c6c25f0436 0x118c1d140478a16 0x7461ff8d3a8387 0x1ee4b5825f00f5)) (q (w 0x26a0acc5cf02b1 0x72024c09f0092 0x17ac1ce8ad51976 0xc243228c510a8a) (w 0x4037801c8137 0x622a8a4d080e 0x24d409280411095 0x7560378342813f))))) (q (q (q (q (w 0x344a0efc1e10301 0x54c35d41eb9a06 0x9946d241538a8a 0x3eac06d801c83df) (w 0xffc0f540dba076 0x12c0278d1283d7 0x9440a081448097 0x86410d821d126e)) (q (w 0x176450f404f83fe 0x5401a4141851a 0x53476b4035801e 0x5c00d801c828b) (w 0x134c26180118022 0x362c09b8134802f 0x92431981990ab2 0x198c01a8a3714be))) (q (q (w 0x142c463401b8b6a 0x184c0d385f0806b 0x261408841359e56 0x7ce0b388c083e3) (w 0x15820facbd31b15 0x3c9400841f78296 0x7e622d8bb104f6 0x3c62e080f10ab5)) (q (w 0xd32101cc710699 0x4b43fc420d9ce2 0x3c00a801c8423 0x13144df400f8032) (w 0x1dc5b7812d068a 0x56230800f07ce 0x156c15e863b02e1 0x58c0ef40198ac2)))) (q (q (q (w 0x876577885082e3 0x6c42ce82bd0251 0x82436041298ab6 0x19e0338a808447) (w 0x1ae03580710ec1 0x314a038c14b0301 0x129442342259a8a 0x8a67948d8a844f)) (q (w 0x8de5df900f1479 0x16a100c20105dd 0x34211cc4f10ba6 0x1b6469e40d189e2) (w 0xb3412642418f3a 0x1fdc0e082908487 0x13c42ed869314b2 0x30442942498512))) (q (q (w 0x714373812a849b 0x176411b8a590fee 0x286a0c1c4f50306 0x71627883ad0bae) (w 0x8de00786a31dc9 0x214a127cb671e59 0x7fc27384791afe 0x96c050806684b3)) (q (w 0x30405989ef157a 0x39c4584426789ea 0xeb4124878b0a32 0xa2471984bd09e2) (w 0x27bc0e382668493 0xd941db8853053a 0x41c33182590492 0x25b42f988e712b2))))))) (q (q (q (q (q (q (w 0x9ba124c24f11fe 0x93412d8e710506 0x13c41d6878b0e86 0x239c4ac8e33097a) (w 0x96c1299030849b 0x1e6415282a719d6 0x27043fb87f50e6a 0x71c632426789ce)) (q (w 0x27bc50d825b04a6 0x214c27a828f0182 0x3d84306817284d3 0xd141288c81079e) (w 0x2e46428a171666 0x117461581dd1b52 0x7ea0b9c00f12da 0x7ee42981dd89ea))) (q (q (w 0x193c4bb426f8512 0x16d442980c11432 0x9a44b685871286 0x25b42f98349076e) (w 0x244c0b9824911fe 0x932124c495049e 0x5cc47f824904b2 0x41c331849512da)) (q (w 0x16a0b9c24f1226 0x253c2e688ff182e 0x2aec180405b9da2 0x32e47c387950e82) (w 0x214c1df84f50182 0x10d411c8e3306ca 0x23fc4738959020e 0x198c4b2805b0ac6)))) (q (q (q (w 0x25b40b9824f1da2 0x195c2b6851880b7 0x23fc1df805b09ce 0x16e4b6817312ca) (w 0x367c14484e302f1 0x1174109815b0c9e 0x7e4b283ff003e 0x89407d844514c9)) (q (w 0xc4c6aa801d085a 0x19140a6857f061e 0x5fc0a98545046e 0x7c47f805b1ea2) (w 0x5cc4b2896d0d46 0x143c24a891307fe 0x774423401f849e 0xa240e282671c6a))) (q (q (w 0xc2938917121a 0x9e45698033037e 0x10d42f986970c9a 0x93c0838663092a) (w 0xce007801f0c86 0x2f5402dc29d108d 0x7c019800d122e 0x2cc42840fb849e)) (q (w 0x54e64f80b912d2 0x7843f08a2f1a9d 0x5840c0885703fe 0x190c02583ff1b1a) (w 0xa74422415b88be 0x3e740b9c8f90b9a 0x273a0dfc4e3001a 0x2bec107818f032a))))) (q (q (q (q (w 0x151c1a2839b012e 0x6fc6cd886d0616 0x2e4025815302b6 0x117c64f80db1b52) (w 0x190c00680fb10d2 0x1254127801f0066 0x2e440d2401f801e 0x25e00f80528067)) (q (w 0x3ee2538aef1029 0x97471c8033122d 0x7c07d8153904a 0x442a380a881f7) (w 0x23746cd886d0153 0x126c27c80e103d6 0x117c64f849107fe 0x190c07d818f87fe))) (q (q (w 0x125400f8097001a 0x211203dc07b003f 0x97c46b88511f3a 0x327c05c886909c6) (w 0x1a847cc4097801e 0x125404b80fb8c86 0x3e744b340978a1e 0x2e407d80971202)) (q (w 0x12544348c9f09c6 0x89c04bc00f0a1e 0x10600f807b0082 0x7c020809705ed) (w 0x77c154404180f6 0x1a4396804b1b1a 0x58410c80d5149e 0x327c24880b91072)))) (q (q (q (w 0x97c32183ff08be 0x129424a84ad00fa 0x3d43f7409780f6 0x25464f40fb9442) (w 0x25c836884704be 0x256252807b092a 0x17cc5b68ad305ed 0x2e40598854812f)) (q (w 0x28f2059c495193e 0x96c12981c50306 0x128c24b80c1051e 0x23ac059891510aa) (w 0x2404006895112ba 0x2c040c04097812e 0xd144dc86110e12 0x285c034804b1b1a))) (q (q (w 0x7fc0c2883701aa 0x2b4c27180b916da 0xffc4348c9f0922 0x3c23285f30c86) (w 0x125404b82f700d3 0x7c03d8041012a 0x190c006818e803f 0x1ee08e892c8083)) (q (w 0x2b4c04acd87120d 0x12fc49540978d2e 0x24cc7c383288167 0x38044258939125e) (w 0x21a4271845f0c86 0x118c70040d5801e 0x190c06a8907023b 0x198c25c8743012e)))))) (q (q (q (q (q (w 0x25e083801f092a 0x57a06ac6c31099 0x3ea0c1c69d1c5e 0x138c6c389390ca2) (w 0x97c1ff886908be 0x3d9a07dc07d001e 0x97c06a409f813e 0x1b0c42740d589c6)) (q (w 0x97c06a8157027e 0x2d4c0c640d589c6 0x240c0c4859f0f52 0x25a44a3896111de) (w 0x142c2848d4501aa 0xaf405c809f0026 0x3443483c1193e 0x211a04fc00f1ece))) (q (q (w 0x244448b825f022a 0x3d9c07d809f0a4e 0x25e00f8495012e 0x47404fc01f1cfe) (w 0x31dc15240d58c86 0x169c4e381ae81f7 0xa2407d41158e56 0x138c0da825f0ca2)) (q (w 0x60c00883df0a6a 0x118c12f81c30d3a 0x293c10f81d2823b 0x804395872d138e) (w 0x214414787a11be6 0x394c12f88e3090e 0x8042cf8114827f 0x33414787a11be6)))) (q (q (q (w 0x4fc46c894d109e 0x47412f800d0ca2 0x12bc04f825f036a 0x25c06a8f67093a) (w 0x54a04bc01f092a 0x2a2020cf670082 0x7ac46e886d05a2 0x124427c849b01c2)) (q (w 0xffc1e0845f193e 0x245a04fc643001a 0x27c020882520fe 0x97459989388083) (w 0x3d9a04fc4851052 0x27c23186431c02 0x20e46c3813e8153 0x2a425984af105a))) (q (q (w 0x7c24a8041013e 0x7e2020c097001a 0x2164056869b022e 0x3ec1b4802c812f) (w 0x2564429828f0f42 0xb6328825f11ce 0x2854144872b1ef1 0x12e44b689650e86)) (q (w 0x41c4ac8663012e 0x10400f89351226 0x7c083802c812f 0x25b4020809712d6) (w 0x187c4d6401f8082 0x1047a1801e805b 0x414401a8010803f 0x14a01ac69b01f2))))) (q (q (q (q (w 0x214200fc041003e 0x173404140419312 0x20e4c4884e80a7 0x25e1d689e912c5) (w 0x27e284850b0489 0x28f2054c2c71185 0x175484c40d58a02 0x3e61fa8b8681c3)) (q (w 0x34e208ac5d10e79 0x1324008411d951e 0xedc64d413f89b6 0xecc07c850682a7) (w 0x33460985150a36 0x31424540f98482 0x7041db820c82af 0xa9456d851b1aba))) (q (q (w 0x1ccc3ce8af91382 0x1b5c36c899b138e 0x214a0c1c2890d9e 0x27428d41858b06) (w 0x268c399879d0a2a 0x27636886d70db2 0x260a0c4cfad0d21 0x3c0ce418d851e)) (q (w 0x6560078272831f 0x31820cec00f0835 0x3c66241a5801e 0x6d60078f7c835f) (w 0x3b920dfc00f04f1 0x3c24c41c3801e 0x146007805083bb 0x285a05bc00f016d)))) (q (q (q (w 0x3c0cc41df801e 0x271c0168412801f 0xb636886cf13ee 0x116c267809f0069) (w 0x4dc0d281128333 0x44e230869b20a2 0xbfa028c0511019 0x3a0c62541378612)) (q (w 0x22b43d28793076e 0x50c3b889f713fe 0x2c469582c50b0e 0x41627a81048163) (w 0x2be40e280cd03e5 0xef474641eb8512 0x30744dc85170e56 0x42720f9c4f50512))) (q (q (w 0x414423420189ea 0x242c48888f3077e 0x8ec22f800d003e 0x83606685e0820b) (w 0x1e4c5a589f703d5 0xd320f5c51b0f3a 0xa240c1904b17ce 0x4165b381048307)) (q (w 0x2d4c5f6899319b9 0x241a107c1ff1696 0x118c22f810516ce 0x83448b41058476) (w 0x41449c89691206 0x8ec231845f003e 0x87e1288714820b 0xffc52480b90bc1))))))))) (q (q (q (q (q (q (q (q (w 0x25341df8157105a 0x83448582db001a 0x143c321800d129a 0x89600f85e082af) (w 0x89e00180651071 0x89c81d8065122d 0xa2402940658006 0x89e2c6859312c2)) (q (w 0x89405c80c500c9 0x55c1df8589044e 0x83400f823b020a 0x6244284065803e) (w 0x372c64f4189803e 0x8ec0c4820d8172 0xedc1d681828313 0x624488822583d6))) (q (q (w 0x1944b488e312aa 0x7c11d810502ae 0x41411d864305b6 0xca442840658a1e) (w 0x340b9415784be 0x240c032823b11fa 0x322411f406580ca 0x16242e68a4b05da)) (q (w 0x380449689390512 0x5ce1ff8643001a 0x292c176876311a9 0x6262e683ff0c86) (w 0x15602a81731265 0x106420983f70559 0x285476487090ed6 0x7fc1448483005a)))) (q (q (q (w 0x38044968939120e 0xb6321800d0a92 0x24ac5dc811b1015 0x241c2418d2a8237) (w 0x20940968fd682e7 0x86c695825d100e 0x38e440088068437 0x57c34c821b019a)) (q (w 0x1dac40b811b02e6 0x7fc50a872b0e12 0x46c79689168237 0x19400f8055005a) (w 0x2442016c23b020a 0x8ec0168055043a 0x3a92016c065020a 0x1fa466c8d070caa))) (q (q (w 0x2d4c30e87170f5a 0x7fc10c811d0d72 0x2e0464f405584be 0x254c02a80b9018a) (w 0x1a84001800d0322 0x1567b386430c9a 0x3d9c02a819112d1 0x7c0828065005a)) (q (w 0x1ab448540558476 0x394c3568916820b 0x7c7b3800d020a 0x15411d8065005a) (w 0x4143568910820b 0x1940168f67003e 0x23da016c0550476 0x19411d802d0056))))) (q (q (q (q (w 0xb614b82008057 0x2ac0d2839b16e9 0xb5c4368fdb03b6 0x15623283ff1806) (w 0x213c016c3ab0059 0x3eac0ef806f068a 0x341ff89d101b6 0x20c485406588ca)) (q (w 0xa240eb882d00ca 0x8ec015800d12a6 0xa744264065803e 0x1734232818900aa) (w 0x17345b3805a8107 0x16e015823b0106 0x15f441c815b01b5 0xac232840d10ae))) (q (q (w 0x2bbc07c40838476 0x16c4b08083122e 0xc00f843500ca 0x62402a80b280b7) (w 0x24b449c82e308ca 0x8ec015800d00b6 0x254c0b7895080ab 0x25bc5a4891680b7)) (q (w 0x190c02a82da80cb 0x15611d802b08ca 0xa247298e690325 0x2ae03b8fd28107) (w 0x1b2420b8813057a 0x47452e872d0c3e 0x26540668711149e 0x3d9c12f8083122e)))) (q (q (q (w 0x15428780131c02 0x1194321800d003e 0x214202ac02b0476 0xc2c0378345005a) (w 0x2ccc12e883301b6 0x259c11d8465041a 0xb600f802b0322 0x25a401680411221)) (q (w 0x33a016c0551266 0x244412f84870d72 0x143c0098e011ece 0x7c02a8969005a) (w 0xac11d84650c86 0xb619b88288057 0x1064a9819112a1 0x156447809d01d5))) (q (q (w 0x20e4b7858310a9 0x2ce12f81911639 0x64448040838106 0x6447b340cf9206) (w 0x389c04180db9272 0x3d92041cd8708be 0x64409c895104a2 0x3e600689531216)) (q (w 0x10a082c2e1122d 0x1c44368879314ba 0x7fc0828995048e 0x10c06681048087) (w 0x2574112404383fe 0x416001891512de 0x10c1288f6504be 0x4e2021c08301f2)))))) (q (q (q (q (q (w 0x2d244808f6504a2 0x20c021890311e6 0x187c2eb8e928087 0x297476484131182) (w 0x1c2438889c70dae 0x361c496892f009e 0x23dc4838483001a 0x361c04180431272)) (q (w 0x17640b281328087 0x2f417086b11d4e 0x7fc543805502ea 0xc4a2895d0b0e) (w 0x42cc0c8800d0082 0x10622f8e27019e 0x27fc0dd81531305 0x242c1628175019a))) (q (q (w 0x13e14481ff1276 0x60a02ac583108d 0x71402a81eb076e 0x2c2027c289009e) (w 0x2524486893d019a 0x198c2f9800d009e 0x2d9c479404f8006 0x13e0218041009e)) (q (w 0x245c066887b011d 0x13e0218041009e 0x340c8810500b5 0x23cc5a4890080ab) (w 0x16c02a806480b7 0x1060218041009e 0x389c027cd8701b5 0x50c107405588be)))) (q (q (q (w 0x21845a587ab0396 0x1dd43b587710486 0xb1424181ff0512 0x241c0b985430b0e) (w 0x23dc49688d1125e 0x389c231892b1272 0x10402a8043001a 0x3d9c35680948087)) (q (w 0x7c02080550086 0x2542020c02b0476 0x390a021c90b1692 0x7fc48a884704be) (w 0x20dc3e9907c80ab 0x41dc4b78069027e 0x1dc0f9881080b7 0x94c0bc83450cae))) (q (q (w 0xa1c1e7830304b6 0x321c42a805b0182 0x119483b896f12ba 0x215202dc0b30006) (w 0x25bc2658c87031a 0x41dc02d906b122a 0x10400f9077009e 0x1b1a00fc23b0056)) (q (w 0x8c0778cfd017a 0x1b645a987c501d6 0xd9462587a9130a 0x1c62015c1ff06d2) (w 0x38cc23b84751afa 0x416c07181ff0056 0x2d2015ca530a86 0x267c38a848b050a))))) (q (q (q (q (w 0x1b1c639404183fe 0x168428d8b5f0f3a 0x2f480a834d14c6 0x3aa020c0410192) (w 0x4054105404f80ea 0x13ac720834d15c6 0x34b202dc2f3074a 0x85c10a8519165e)) (q (w 0x2614390879101d6 0x1de44cb87350db2 0x11dc23a87190f02 0x26d477885431c66) (w 0x1b645a9802280cb 0xfe41fd879d055e 0x10fc67985150c4e 0x14144bf402380ca))) (q (q (w 0x19ec38482f9132e 0x196071825f1616 0x40541a684a90809 0x176479f406980be) (w 0x1aac35886f90506 0x1a2031c05f00c6 0xe344c689fd076a 0x1d62e58a1e80d3)) (q (w 0xb5203bc5890145 0x3e64315862f1806 0x20b467b88388107 0x7c413823b001a) (w 0x20e2016c02d14a6 0x20b441385890146 0x20c411408f801a 0x3f3c34c8833011e)))) (q (q (q (w 0x3d54234882701c6 0x8ec00f850f1ece 0x2052016ca53005a 0x294c016825f0652) (w 0x860108926805b 0x24b40068f9b12a5 0x1dc47b408f801a 0x60203bc08f19ee)) (q (w 0x215a04ac1c30356 0x7c0108077084e 0x8403b89030476 0x1dc49c801f0476) (w 0x1de00f823b0042 0xb5c2ae86391175 0x13941a580228163 0x161401580410047))) (q (q (w 0x3bc405889470057 0xc6c071896102c2 0x84c01f8cf70006 0x42058c46b09ba) (w 0x3c9c42540b387a2 0x7c01080b11272 0x18e439440b18476 0x11ac16b83471176)) (q (w 0x2d40158944816b 0x38c109803f00de 0x2574001846b0636 0x102015cf671de2) (w 0xfe778858520b6 0x355424583ab203d 0x11ac16b81090172 0x2514011803e8083))))))) (q (q (q (q (q (q (w 0xac24a84db0082 0xc058895d1ece 0x23c07180770636 0x8ec016801f0042) (w 0x3dc67b81268047 0x840718915001a 0x8c483801f0476 0x7c11d802101c6)) (q (w 0x253467b89688047 0x7c0108933001a 0x842011c23b0046 0x138c3958539102e) (w 0x36fc0e78f271336 0xa408b8c108057 0x155c0358094807f 0x14fc7b58d8307da))) (q (q (w 0x18ac31789db1bbe 0x6d4326811702d6 0x135c041803f1fe6 0x35542348fab0d32) (w 0x8ec27f802d1fde 0x28c093403f8046 0x10648888f30b12 0x104236802b024d)) (q (w 0x34287807b09ae 0x8c27f8699005a 0x84071803f1222 0x4032011c01f0476) (w 0x2a1c77d89fd202a 0x1be2015c1ff1316 0x2f4355805b037a 0x2a1c11a824b0192)))) (q (q (q (w 0xb612f81ff1fba 0x12a4202809d1f11 0x34c412f82fb055e 0x59c2ef80e6807f) (w 0x28f435587bb1d7a 0x150c0ff8e410dee 0x1fa45a58cda8083 0x16a42cd8ea51d7a)) (q (w 0x215a02dc1ff0952 0x97c19480731ca6 0x8c0ab80230476 0x10e021892c8047) (w 0xc38487cf00c9 0x97c0ff8b0b0652 0x1ab424e84af07e6 0x1ae278809680cb))) (q (q (w 0x8ec00f80450041 0x24b45d4884a808b 0x2d2c3fb8dd1001a 0x1146df871d15da) (w 0x2924414406f8476 0x1ce07580b9018a 0x18bc039816f1ecd 0x1bc47b846b1f32)) (q (w 0x2bb43fb8dd1120e 0x36fc38e8b4b0dae 0x254a037c0450476 0x262a039c23b001a) (w 0xbcc00f89391c0e 0x362a03bc04500e6 0x1c2203dca5f0c66 0x251c2c38ebd1756))))) (q (q (q (q (w 0x177c30a8e1f00f6 0x405435887c11d4e 0x137411a8a871df6 0x25840b089391072) (w 0x7fc01185f312de 0x324022878d05e6 0x1cc0018077017a 0x1ce037891700de)) (q (w 0x292434280b9043d 0x18bc529883909ba 0x240c2358f990c56 0x245c11d81ff12de) (w 0xaa039c06f00e6 0x24e4179802d1a62 0xae001895312c2 0x38f458f816503d9))) (q (q (w 0x1c243d882a11b2e 0x1438d872b0d9e 0x2a1c1798e1f1386 0xac022402d83fe) (w 0x10203bc23b001a 0x4fc02d843f0706 0xa14216803f092a 0x32405e89470c5e)) (q (w 0x92c69888390172 0x11ac01b8f991cda 0x24e44819057009e 0x8c2f9895312c2) (w 0x8ec022800d0006 0x1cc331805500ee 0x133c4ed405580de 0x1e347e7406f9b0a)))) (q (q (q (w 0x16d403780f70036 0x8c006801f00b2 0x6e18d80450476 0x36fc32880f50e2d) (w 0x134414a405984be 0x164464878d1072 0x8ec2348d850c5e 0xa82037c25f008a)) (q (w 0x1439587090292 0x1ac4382802d10ba 0x3f7406480bd0c7e 0x97c0ff85f3150e) (w 0x1bc48582f3121a 0xc011801b1ece 0x154287823b001a 0x3c647014005808a))) (q (q (w 0x40c81a82510172 0x18ac3178a5f0d0a 0x1142348d85099e 0x3dcc11d84ff0046) (w 0x10c200dc04500aa 0x3c5405c80c51702 0x28745678d6d05b2 0x5844818aa907ca)) (q (w 0x3614316862f00b2 0x8c006801f08d2 0x1f412f86630476 0x1602a80050036) (w 0x1034021816f00c9 0x1140718b49059e 0x1200dc23b001a 0x19477c401f96ce)))))) (q (q (q (q (q (w 0x1c2438887cf063e 0x3341f981ff1616 0x1400180e31692 0x3d9a002c01f008a) (w 0x1434b816f1f36 0x7e11d80450046 0x1d944fe80690791 0xe0c02d86f70082)) (q (w 0x35ac4a38011007e 0x11ac01b82851532 0x20e405c80c9017a 0x34c4481824b0202) (w 0x7fc0158a53009e 0x24e44a9896104be 0x6c00f8b6d122e 0x1a742f9800d0006))) (q (q (w 0x114011823b000a 0x6e1f18010800b 0xd200fc1a11eb5 0x30aa011c45b099e) (w 0x3ac28a80b9092a 0xb61ee80b28057 0x3fc04d84071dc5 0x35da01ac4610c8a)) (q (w 0x88a01bc00504ee 0x1060c7803f800a 0x114c0a281b11a8a 0x1432285450a4a) (w 0x117418581d48087 0xbe00282d7005e 0x1434384290455 0x13e0028124808b)))) (q (q (q (w 0xf447e405592d6 0x400445e403d91fe 0x271c36987991382 0x1cac39787330176) (w 0x20d412882a50066 0x18ec0e28037008a 0x7dc6c5894f0c66 0x259414485b50086)) (q (w 0xf4001814b12b2 0x13c4b68005005e 0xf61df826e806f 0x13c47f8055006e) (w 0xde027896d005e 0x16740c081e10261 0xaca02cc0050296 0x173402c804504a2))) (q (q (w 0x18c4322894f02fe 0x25944b682ab1b3e 0x27c70b8e1505ba 0x38440cc80d711d2) (w 0x216473584cf08b6 0x13c47f8037126a 0x1541ff814b005e 0x1a6c03d402f800a)) (q (w 0x249201bc0050296 0x4944b6802f00f2 0x2bfc429402f800a 0x24038820702c6) (w 0x3ac82c805d00c2 0xc017840d01de 0x9b4007805711fe 0x140a5883501ba))))) (q (q (q (q (w 0x315c81f8e5e808b 0x1ccc3ce81411382 0x1b5c36c89a3138e 0xc02286d10d9e) (w 0x1944035828912b2 0xbc47f8043129e 0xa24586800500ae 0x11649a802f0ca2)) (q (w 0x1c202acab31739 0x1402e8fdf0346 0x2594022896c80b3 0x24d402b88ff007a) (w 0x1aba01ec96d000a 0xaf405c81a9035a 0x10b40b486b300b2 0x221c0b1816703a2))) (q (q (w 0x8cc24a84a1096a 0x271c5f68a7f212e 0x176439587311336 0x422c15280fb0bae) (w 0xc2a486510512 0x116c1ff805712b2 0xe3c41a802f04ca 0x2594021894f007a)) (q (w 0x10e4b68005124a 0x39342bc904903b9 0x253c2a28645176a 0x194484585cb0b9a) (w 0xbc132845b07fe 0x25b4002838f106a 0x4840218925007a 0x77c1a2402f809e)))) (q (q (q (w 0x10e5f988a8807b 0x25ac2da82770451 0xbc4898495094a 0x62022c0050296) (w 0x144fb89a316aa 0x1140c2896c8033 0x129c0c2404592ca 0x20d44b6802f1226)) (q (w 0x5740754045808a 0x110c42980b909ea 0x1254252896b04ee 0xbc489850f0d46) (w 0x17cc0a58185000a 0x304c77f4057800a 0x1b5c36c87330f3a 0xecc068405b81d6))) (q (q (w 0x15c41a8ecd00b6 0xbc489828917ce 0xc022896d12b2 0x15e0028128808b) (w 0x8b2022c04f0089 0x1402b822b0e2e 0x13ca02bc02f0072 0x16e60e89b90d9e)) (q (w 0x1b4c3cc8e750085 0x8aa021c72f0e66 0x1406b4065800a 0x1ae00280de80d3) (w 0x51a037c00504d5 0x141044071800a 0x1de002827680e7 0x65203dc005081d)))))))) (q (q (q (q (q (w 0x140ce407d800a 0x23e00284208107 0x2204ac0050e45 0x142234009800a) (w 0x26e0028458812f 0x123a04ec00508f9 0x141c7409f800a 0x2c6002895e8147)) (q (w 0x1492059c0050371 0x1406940b5800a 0x2f600280d88177 0x9b2045c0050115) (w 0x1405b40c1800a 0x31600281b0816f 0x9a064c0050295 0x140614027800a))) (q (q (w 0x1600280068187 0x3c840be80870255 0x98c12b828b09b2 0x13c49a4007895e) (w 0x2da066c045010f 0xdc0fa801707a6 0x361c4b580c90d36 0x940034037819a)) (q (w 0x12bc67182a503a6 0x2ec642803c800f 0x1d430b403d817a 0x2784395859d138e) (w 0x1940078251054a 0x3c0c045803d0182 0x194406483e508c2 0x268c81f40759b0e)))) (q (q (q (w 0xa8c29d81ed0fde 0x1c1426c8971036e 0x175c37b8701069a 0x2de32882890bb2) (w 0xa2435381650db9 0x3b410282f48177 0xa240b18059045e 0x8cc017891312b2)) (q (w 0x2d2c36c89a3207e 0x2dc50f87f70fde 0x11400184af093a 0xbc48989590ca2) (w 0x10d401b828900ea 0x2e9205bc0cd1b0e 0x98c05f806705ea 0x418c5fd8d4f0502))) (q (q (w 0x31a400c40678512 0xf2a00cc6511346 0xafc35987671b2e 0x164195832d058e) (w 0x58c0b385650ad6 0xbc48980450006 0x175c119805991fe 0x2fb43a486d1143e)) (q (w 0xbc48980190e2e 0x32401b80cd1b0e 0x2dc00c87ef0512 0xdc489828900ea) (w 0x3346c3802f0192 0x14ec02c86a6816f 0x287c257849d0bae 0x6455d86d317da))))) (q (q (q (q (w 0x1cb4397899b138e 0xc03a80b70e56 0xbc4898289008a 0x10d4064803712b2) (w 0x20d200cc0cd1b0e 0x244c00c805983de 0xdc0668d87005e 0x660668d8712da)) (q (w 0x63c2db803f0075 0x114c32281451a1e 0x3244a78545016a 0x660668d870032) (w 0xde79085011371 0x53a01fcca310a5 0x6600c802f009e 0x259203ac29717f5))) (q (q (w 0x6600c80b5809e 0x67c38d87c9003d 0x14043f08e430ae2 0xa244d68a470c42) (w 0x36f200fc5cd0ec6 0x3b3420b40b79336 0x5404a84b1057a 0x203c0f482030156)) (q (w 0x27dc39588171a9e 0x390c2b887171336 0x195c27185010fc2 0x2adc4d68a470c42) (w 0x1fb4144895908c2 0x30240b840ab8b9a 0x2d2c40b8d4f173a 0x214c05587f70e6a)))) (q (w 0x4b440b880e8157 0x1643fb83cd0e6a 0x17cc14489ad0d3e 0x253c05586510cc6) (w 0x64001802f1226 0x2ae066804f0192 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74356907868126170087735446),(1,67),(2,59157542524971855709911639544358780957),(3,3568292115978633163986210663449377857039753233),(4,25389877308237277976117252),(6,2040039),(7,16174760113),(8,14631420108),(9,123709488275657),(10,8302034750497564631185),(11,139103322218702),(12,1876080),(13,1085487370991157393),(14,9798992004),(15,7748194939520982170825566846517279),(16,136903559970902),(17,9335137992517187461333),(18,3137823),(19,1139543212715417757),(20,633901773084934052332917293244),(21,106395803271159676085739614),(22,119860794826897),(23,1876181),(25,8523317268),(26,8855477612803689996489),(27,562167574183387099036426052828171327602719),(28,8449626715836416032917),(29,119860593524838),(30,74961370777935133942194325),(31,16643309576),(32,9076816018191838199980),(33,794795892527133540486293823554),(34,1876065),(35,1117016417613045964),(36,7674638256168252833927),(37,9076770979996406718599),(38,7748194942241286634869824764084240),(39,249),(40,5132014198392018537763210515841225),(41,314473646385435442613838282814),(42,4026843167),(43,38053735699146483418156343423570264102),(44,1116978478018699349),(45,2576128492272010140846299340587039),(49,21103644623547586844193606603924185097),(50,103366039732372),(51,3568292115978754865874495382073231235583688735),(52,14295408787),(53,14295408773),(54,2576175536713622932381563296792607),(55,11658900734477227884572),(56,160531650748420),(57,1532083),(58,572007735915438100),(59,16980091037),(60,16644038743),(61,1153060609606779037),(62,12685000861),(64,881489780646695517812570234948),(65,16980091054),(67,1835104),(69,1013428127350202547),(70,123709689569481),(71,1026939476592099475),(74,37480611392548597035008028),(75,139104261480615),(77,140754468692125),(78,1139548160853287069),(79,1153060609002799291),(80,51679127052307),(81,123709488275613),(82,111232981829720296198225965),(83,61964717119177838510112915),(84,12101532533449325879301),(85,1035953822806646911),(86,9335137992516717682876),(87,520014597561169297225952866256921337143312),(88,107605171312670936087953412),(89,1031448571428577428),(90,1966192),(91,27717001266),(93,8539662004349016130671231193415711),(97,1351813),(98,15369781444),(100,1876133),(102,1876192),(106,21103644603739337658778825546034151455),(112,21104030014093996422269803700605632556),(114,77380587633869427754631340),(120,139103590695085),(125,572024229194088508),(133,86441664509200697687007261),(135,118211661193350),(136,13134568225872584286281),(137,9335137992516717584560),(138,3991987216445864941503620972782266137371426860),(140,38388006967746293205024816),(154,633898146602645627224366620873),(155,8523409190731657060485),(157,2576128491666883062675690609803295),(158,4686022491058282995759),(162,1108018014988288175),(166,15503581351),(167,16644751572),(168,69825498636348),(170,38388006967745193089605705),(172,111225344855152483705151561),(182,8892371093252916764838),(187,34714455183451492334000953552023602420293843607558),(189,42540407629094048736778520604417032393),(190,123315119551120690450546719),(191,1117019159009239113),(192,96768164659336),(194,136347965464668),(199,12483674284),(203,11879686289),(205,38388006967746293205024828),(209,16174686353),(211,16174686383),(213,11879702673),(215,8523395679932774531204),(217,8892344039765556953224),(223,9445872508950931685533),(228,8892371098751414640776),(233,63473212974265539158703144723340951583),(248,15385071002865149583433),(252,9445818456958974992544),(253,1116962533086462014),(272,69825498578975),(280,4169432591651031105583),(286,130870906004782961385635868),(293,1024059),(320,175930249535519),(370,954875284611965060),(371,1026932878649892996),(373,1026937276964839556),(378,262474421304599456974683562005),(386,911231467481445198121057140781),(431,15385052987366054699085),(435,484580867950477526198262923972349360717860),(447,138554371768461),(486,77380403053824954267336861),(544,107598382910851810972704773),(641,2251609938311388875172779078991902),(669,519972560685190730473846523740230540312606),(698,84628570837614138747052050),(705,69825498677279),(714,13245334270803194994789),(716,267426484283635819374929559620),(728,13429788193594314162225),(739,1135039063399170220),(750,13503521126143398363182),(851,170432825442335),(873,3449113),(875,3514649),(878,127243353552982407905656876),(883,3547423),(894,1819512527466643500),(895,1842030525603495980),(899,11252991316006586122306),(922,3547457),(931,38387896273771601955635238),(935,72845344589573134576918664),(945,24093122670),(951,3375124),(955,69822209843208),(981,3383655),(983,3449191),(990,77380587593325485431103688),(996,3481969),(1008,20804157471),(1014,8523726931),(1035,175930384195601),(1048,69826371133527),(1068,1139534415213011092),(1103,279807395833728110513388732462),(1149,18791178269),(1159,8523538463),(1189,12544240880419607224340),(1208,21475328031),(1212,9335137992517186986129),(1218,3416421),(1229,3383607),(1233,3416445),(1238,14093884496544566927422),(1244,27717001310),(1245,188574767759422),(1251,3383679),(1261,1153060609405583580),(1263,13134644792563942072388),(1264,563017030878871612),(1275,3416405),(1295,1720444885033402430),(1296,210015244730462),(1297,210015244755038),(1302,572024230267830320),(1310,262470492037476332793191841836),(1315,14093884491596093440062),(1320,9445872508949925167261),(1322,1878069770868924493),(1328,114860497212371975625351241),(1332,12544348975607361216585),(1343,69827377725500),(1347,56629748187143),(1350,3121509),(1360,170432825540646),(1371,210015244632123),(1372,175930383663135),(1373,3449161),(1377,4686022485557972975654),(1379,1720545490481430559),(1392,1824004582758588422),(1400,8892344072204908527752),(1427,14020097521898996146268),(1436,1711436586065731629),(1445,3547447),(1479,2629913),(1481,4161142804),(1485,38387564236878025916399665),(1490,8523137032),(1501,1031448570488528965),(1503,314470321470415540720478142508),(1509,2924825),(1519,1711436586065633325),(1523,572010485097603134),(1526,20804255763),(1533,50583239639060),(1540,136352931848208),(1541,7261716721353962852079567725461605),(1542,1720545490481061935),(1547,136347965464671),(1549,4686022485557972819994),(1550,194072325898302),(1564,2271892346101135253292025345753104),(1565,8523395679932775022793),(1583,1720444884026376251),(1589,1531274456948449348),(1590,4161241108),(1594,468418346611146760),(1602,1117003218305491076),(1605,9076798002144061571218),(1610,197366498344998),(1611,122408425186410819356295234),(1612,25703202835),(1614,4685909895568832315421),(1625,68916741666347340694356100),(1630,68916741666351189388239046),(1631,69825498636336),(1638,20804427807),(1639,1067478469435760772),(1641,123314344747336099095494722),(1642,157236471259150),(1646,51509735027119074660946957828498800644),(1655,572017632392921147),(1667,13208377720165357969481),(1696,53332018757661),(1703,21475229727),(1708,77380144799411771899830473),(1711,188025011920983),(1731,136905372737751),(1739,18791079953),(1743,1130525566757953671),(1751,8117288054694580748349),(1758,20804788274),(1761,1135039063399170237),(1785,175930383761439),(1789,131957302001805),(1798,9335178530961348853917),(1800,1139534415213011140),(1803,999917878961578119),(1804,1040455223679312073),(1809,193520556818509),(1832,14093884498193834369086),(1838,1441220607819104301),(1845,1139534415213011077),(1856,8302016736648811298949),(1858,13208422760010325221414),(1864,208915598770235),(1867,8892371098751414640836),(1883,626466576952128180762808254664),(1889,1842018981268070406),(1890,14093884496544566591535),(1894,136349911523349),(1897,462804624196584106184806590227570263031828),(1900,1117016417478754461),(1936,2535563671855448907461402672087084),(1948,1010193228122389529720215117890),(1950,508960090515554321),(1954,14093884491596093177907),(1964,9076879075184429351078),(1971,138555176222816),(1994,1153060608063275196),(2018,1026935627428962436),(2031,136352864796681),(2042,102769504914180970155360265),(2067,792366254119457978483499835398),(2085,1842126184927273026),(2092,2293765),(2117,69827176546364),(2122,572025878327058461),(2125,4686036006804967432262),(2130,21542985822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x16747618f390bfd 0x41c03b8e0d1da6 0x2f48138834817b 0x27dc3e486d70e56) (w 0x1c5c38d871d1336 0x1f842808231150e 0x188452385cd12b2 0x195c30f861d0c9e)) (q (w 0x2f64b58289135a 0x2ac47f817f10a6 0x640178913129e 0x3340278003008a) (w 0x29405d8852817f 0x1fcc39a8b4b0f92 0xa2405f87f70fe2 0x253c2e689590006))) (q (q (w 0x6405588ff02fe 0x8146de40bf809e 0x15045dd40c1947a 0xbc46838159064e) (w 0x1fc43d78abb075e 0x5da067c7f30f92 0x298406780c1093a 0x27dc4d187c9014a)) (q (w 0x5940b387351696 0x1d1c3fb87ef0fe6 0x25640018289135a 0x244c00c86510b9a) (w 0x23fc0bf80bf005e 0x32400c80ab129e 0x1cc03240a5809e 0x10401d4073831e)))) (q (q (q (w 0x15e42bd830f029a 0x1ca01dc6450ac6 0x602020c097029a 0xec0208f5903b2) (w 0x1914027896b01e2 0xddc17280310072 0xd401780c90ab6 0x31400c85f3019a)) (q (w 0x1b2018c0a50a8a 0x1fdc29d86691d8a 0x2d2c257849d1346 0x2a8402b8ac30e2e) (w 0x58c48989590512 0x62c0598f5903fa 0x198c32885c71b86 0x3142ce83770062))) (q (q (w 0x191401a80390ab6 0x32402780a50a8a 0x17cc0228003005e 0x6621a80cd0032) (w 0x3a12018cf6712d5 0xd63a38621192a 0x13c0178019029d 0x6a00cc04f12da)) (q (w 0x317a00dc09907ae 0x184004402f8526 0xac08680a111fe 0x160c077905901d6) (w 0x26e439586cf12e2 0x214c14484f5183a 0x24d449289130006 0x1a4035801c8013))))) (q (q (q (q (w 0x29a452a853a803b 0x19740c7402b93ee 0x640cb81ab01ca 0x960128cd48073) (w 0x1464153809301dd 0x26e460e872b0d9e 0x78c516403b8512 0x943494041947a)) (q (w 0xec61c83890716 0x256442982890442 0x2f9c00184a3182e 0x9649a81850512) (w 0x264429808519a9 0x1fdc01c802d0dce 0x3cf4510880f1812 0x26c03b85f30512))) (q (q (w 0x1ec6fd864f182e 0x12944b580770d12 0x61400c85f3092a 0x23fc01285f30d46) (w 0xa2402d4025926a 0x1772016c95910a6 0x271c0c38ab70222 0x1b44367806f130a)) (q (w 0xa9482585b10342 0x1c943dc87bf054e 0x13c464b804319a6 0x256425284a3005a) (w 0x6408382891286 0x7ea016c003030a 0xa24012802d077e 0xb2c6a04025926a)))) (q (q (q (w 0xb61308255147a 0xe639786d311f5 0xe41538c0d0059 0x1dbc4cd89c70066) (w 0x20d47668c9d09e2 0x24d41448be7004a 0xc00489591286 0xde402440098032)) (q (w 0x6400582e71f8a 0x960a6816c8017 0x3ec3f7866503e1 0xb614486511446) (w 0x3c8417883870b31 0x150c12b82630cca 0xaa019c587058a 0x16ac4cd89c70176))) (q (q (w 0x2784395872d0e5e 0xa240168033054a 0xae3288587027a 0x1c1a004c04f0011) (w 0x7b47118d5f0712 0x71c60e89bb0a32 0xa240a8803b0342 0x13b44ac8cbf1062)) (q (w 0xb602780090006 0x13b465f8b9b1061 0x21c144802d0012 0xf940288d588013) (w 0x64011869b08c2 0x142c00b809e8047 0x3e0898023001e 0x2b1a00bc04f1285)))))) (q (q (q (q (q (w 0x6400b402389c6 0x199c5468110802f 0xffc0478c8a805b 0x1a6c00740338032) (w 0x276c025801a801f 0x7409781a70112 0x1ef40418ccf06f2 0x216426781f91d6e)) (q (w 0x28c0568e6b1c22 0x3c34d83ff08b6 0x2f2c6cb401b8032 0x25e44a7880f0222) (w 0x18ac2ce8047028a 0x9c52881bf1f2a 0x1a6c26b8077013a 0xc4027800f11fe))) (q (q (w 0x33344a540278a1e 0x1b4436789f71336 0x244c0138ecd01d6 0x13c00788ff0036) (w 0x13c429850f0062 0x2492007c009002e 0x3e007801b809e 0x306c12880f30245)) (q (w 0x16741bf84e313c2 0xd3c26a81351ab2 0x4c328866302f6 0x6400483e508c2) (w 0x403e80a6804f 0x3a5c0128c85197a 0x191409b83090392 0x11841f2803d0026)))) (q (q (q (w 0x16a40e940018032 0x268c4e380258cce 0xe632886d10d9e 0x3ec60d80f31b5d) (w 0x2427185210a52 0x3ac5c780068077 0x92c144800317f6 0x1ddc0f382f48087)) (q (w 0x214c4ac8003007e 0x2c45468bde807f 0x2b8415e86ed0dfa 0xfc02e805f15e2) (w 0x5440780430196 0x214c12580270076 0xf414489590006 0x4f42a1846107ca))) (q (q (w 0x244c02c8001129e 0xfe32880090026 0x964d187f70049 0x30ec0d78e17021d) (w 0x16ac36e872e8087 0xac09e802d00ce 0x194400b80090a1e 0x31aa015c2890006)) (q (w 0x79c4fb8a3d1e42 0x1b441af83b10382 0x365c63a8ba50eee 0x2564001880f1fbe) (w 0x244c16288530496 0x271c026402d91fe 0x3ac63686cf04c6 0x47a022c6511726))))) (q (q (q (q (w 0x1f40c7801101fa 0x1fc30b85e50bc6 0xfac0d9874f06fe 0x4600c812d0346) (w 0x1b3c4d189c7015d 0x5c07787770da2 0x178c30b40478ca2 0x6cc008837f1db2)) (q (w 0x2e4024c04700ba 0x2441f581a3008a 0x244c015894f005a 0x256433180090146) (w 0xa2400b803f11fe 0x6400788530496 0x16ac0e680d48057 0x422c07d84b50942))) (q (q (w 0x29fc016c9e100aa 0x92c015883504ca 0xc00b865110a6 0x361c144800f12b2) (w 0x2f7c0e9402b8012 0x1cac39689c71346 0xec00a880f000e 0x401e894f004e)) (q (w 0x2564328846107ca 0x12bc125829711ce 0x1e00480a31226 0x1b3c0f381e3006d) (w 0x203c7ef8d970eee 0xde47f88e712b2 0x11402e80b90021 0x253c01b8091008e)))) (q (q (q (w 0x5c00388ff0b0e 0x28c48989590cc6 0x125412582970012 0x1e00788530056) (w 0x465118c9900c5 0x22c17580c300c9 0x2efc02040378032 0x140427d803706ba)) (q (w 0x28c02e83470022 0xa5c00484610496 0x2d2c01240118ca2 0x3a417a86a70e2e) (w 0xec00a880f0022 0xf44a780270072 0x194423083e50002 0x28c48988e712b2))) (q (q (w 0x214c12582970012 0x653f826304a2 0x78c52a813b1371 0x365c3bb86d10d9e) (w 0x239c4ac880f1fbe 0x68c024401191fe 0x2e4008809107d6 0x23fc2c38bfb129e)) (q (w 0x244c4ac86630002 0x92c14b80090146 0x5c53f826310a6 0xac00780070032) (w 0x4254125802c8003 0x1e14b865104ca 0x2564473883510a6 0x12d425085028023))))))) (q (q (q (q (q (w 0xa2453f908b01f6 0x1944004850f04ca 0x5641a88e712b2 0x5c00780010021) (w 0x2d400d80091b0e 0x105a000c04f00f2 0xbd415e85010216 0x8f44fb833f022a)) (q (w 0x1fbc6058cef0dce 0x7a43b187ed0fee 0x353c6f9801f07ce 0x205c429880f1812) (w 0x244c230831b12b2 0x250c2a180090026 0xa242e6803502ca 0x2da007c0190002))) (q (q (w 0x3c39589c71e8a 0x205a007c2890002 0x10c60484e3214a 0x38647408cb30023) (w 0x4c007894f0612 0xc000800908c2 0x14a46cf400f8032 0x333c014800b0d0e)) (q (w 0x39ac708845b003a 0x2e00c8859099e 0x2f400bc6dd0fe1 0x7a4128800b1226) (w 0xc6a78df303c2 0x24287803112b2 0x173401a816511fe 0x440b880f0512)))) (q (q (q (w 0x110466e401b90a6 0x195c1828367113e 0x341c4d68ab70c42 0x271c4c287c917da) (w 0x1cb4398899b0f56 0xd40b2801b0e56 0xc00085cd0a86 0x23fc14489591286)) (q (w 0x3fd4038401b8032 0x17d419780a90aaa 0x1d443ba87a90bf2 0xb1404a823d005e) (w 0x79414486dd0fe2 0x42a00ec00103d2 0x1d437f84b102fa 0x1b8c00e8255018e))) (q (q (w 0x94400589130dba 0x37cc0f081e503d2 0x25644a180031a9e 0xa24004850f0062) (w 0x440b880f11fe 0x2e00788530032 0x116c019802310a5 0x1a9a00ec6450012)) (q (w 0x2044298ec50aea 0x1441a807709ae 0x2fb400e8913058a 0x271c4fb89850da6) (w 0x1cac396872f1336 0x23fc00d894f0016 0x250c0018001001e 0xa24004850f0062))))) (q (q (q (w 0x441a240058032 0x3864230808d1d02 0x162c4a788ff0612 0x400480050b0a) (w 0xf32002c0191286 0x4c4898059025a 0x17cc331869f0012 0x1c00a400b8002)) (q (w 0x250c4ac8003106a 0x5c50f40078032 0xa0455c80e103ca 0x214c14480011cba) (w 0x203c00588ff02aa 0x44a18959102e 0x6400480a31226 0x2c9c74880e08017))) (q (q (w 0x271c4d18a1f1672 0x167c328872b0e5a 0x28c489800b0002 0x250c4ac8289000e) (w 0x640048003000a 0x844924003809e 0xc49240058006 0x45418e89de800f)) (q (w 0x1fbc12b8385130a 0x39440cd805303d2 0x150c84d85950232 0x3448e85cd0b0a) (w 0x14328859f000e 0xc48f891b0002 0x214c48780190512 0x27896d009e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h116 h122 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R Z2881 u64 64)⟩,⟨⟨Z288,(R Z4012 u60 60),Z288,Z288⟩,(R u32 Z1556 32),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4112,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1791,Z2402,Z3540⟩,⟨(R Z1038 u116 116),Z1957,(R Z2645 u116 116),Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1316 92),Z2152,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),(R Z4030 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2339,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,Z1825,Z2464,Z3589⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z2765,Z3776⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3967 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1455 21),(R (R Z2196 u11 11) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,Z1724,Z2356,Z3337⟩,⟨⟨Z883,Z4144,Z883,Z883⟩,(R Z1867 u116 116),Z2488,Z3645⟩,⟨(R u21 Z1130 21),Z2029,Z2797,Z3825⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3989,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u32 Z1514 32),Z2254,(R Z3155 u127 127)⟩,⟨⟨(R Z506 u76 76),Z4093,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1757,Z2379,Z3460⟩,⟨⟨Z934,(R Z4160 u127 127),Z934,Z934⟩,(R u37 Z1907 37),(R (R Z2593 u116 116) u122 122),Z3680⟩,⟨Z1182,Z2052,Z2832,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z2887⟩,⟨⟨Z332,(R Z4016 u127 127),Z332,Z332⟩,(R u32 (R u27 Z1560 27) 32),(R u101 Z2313 101),(R Z3210 u122 122)⟩,⟨⟨Z678,Z4116,Z678,Z678⟩,Z1799,Z2409,Z3563⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2653,Z3747⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1328 92),Z2161,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2343,Z3319⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z4132 u127 127),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,(R Z1840 u44 44),Z2471,Z3613⟩,⟨(R u21 Z1083 21),Z2009,Z2770,Z3783⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3971 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1482 85),Z2211,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z473 12),Z4081,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1728,Z2362,Z3352⟩,⟨⟨(R Z905 u20 20),Z4148,(R Z905 u20 20),(R Z905 u20 20)⟩,(R u37 Z1873 37),Z2541,Z3653⟩,⟨(R u21 Z1140 21),Z2034,Z2804,Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3995,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1519,Z2261,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R Z4098 u60 60),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,Z1762,Z2386,Z3488⟩,⟨⟨(R Z959 u20 20),(R Z4164 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u37 Z1913 37),Z2610,Z3703⟩,⟨(R u32 Z1197 32),Z2056,Z2851,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1288,(R (R Z2138 u44 44) u58 58),Z2905⟩,⟨⟨Z353,(R Z4022 u20 20),Z353,Z353⟩,(R u27 Z1566 27),(R u101 Z2322 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z698,Z4120,Z698,Z698⟩,Z1810,Z2437,Z3569⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2168 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2347,Z3325⟩,⟨⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z4136,(R (R (R Z826 u76 76) u79 79) u96 96),(R (R (R Z826 u76 76) u79 79) u96 96)⟩,Z1845,Z2477,Z3617⟩,⟨(R u85 Z1105 85),Z2018,Z2777,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3977 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1500,Z2218,(R u57 Z3106 57)⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,Z1749,Z2368,Z3433⟩,⟨⟨Z924,Z4152,Z924,Z924⟩,(R u101 Z1890 101),(R Z2565 u58 58),Z3660⟩,⟨(R u21 Z1144 21),Z2044,Z2813,Z3835⟩⟩,⟨⟨⟨Z179,Z3999,Z179,Z179⟩,Z1536,Z2276,Z3186⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4102 u127 127),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1771,Z2390,Z3501⟩,⟨Z981,(R u101 Z1934 101),(R Z2618 u59 59),Z3712⟩,⟨Z1215,Z2064,(R Z2858 u127 127),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R Z2910 u116 116)⟩,⟨⟨Z402,(R Z4026 u20 20),Z402,Z402⟩,Z1573,Z2332,Z3302⟩,⟨⟨Z715,Z4124,Z715,Z715⟩,Z1817,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3575⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3960 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R u101 (R u65 Z1703 65) 101),Z2352,Z3331⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4140 u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1851,Z2484,Z3635⟩,⟨(R u85 Z1111 85),Z2023,Z2792,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3981 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1507,Z2222,(R u57 Z3118 57)⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,Z1753,Z2372,Z3439⟩,⟨⟨Z930,(R Z4156 u60 60),Z930,Z930⟩,(R u101 Z1898 101),(R (R Z2588 u116 116) u122 122),Z3666⟩,⟨(R u85 Z1159 85),Z2048,Z2824,Z3866⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4007,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1546,(R u37 Z2285 37),Z3198⟩,⟨⟨(R Z643 u5 5),Z4107,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1782,Z2395,Z3521⟩,⟨(R u92 Z1023 92),(R u101 Z1938 101),(R Z2641 u116 116),Z3718⟩,⟨(R Z1229 u96 96),(R u57 Z2076 57),Z2869,(R Z3897 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R Z2883 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1557 32),(R u101 Z2307 101),(R Z3206 u122 122)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4113 u127 127),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1796,Z2404,Z3545⟩,⟨(R u21 Z1044 21),Z1958,Z2646,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1317 92),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z415 1),(R (R Z4031 u20 20) u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2340,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z722,Z4129,Z722,Z722⟩,Z1831,Z2465,Z3602⟩,⟨(R u21 Z1079 21),(R u101 Z1998 101),Z2766,Z3778⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3968 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1462 21),Z2198,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z470 12),(R Z4049 u127 127),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1725,Z2358,Z3339⟩,⟨⟨Z901,(R Z4145 u60 60),Z901,Z901⟩,(R Z1868 u116 116),(R u57 Z2490 57),Z3649⟩,⟨(R u21 Z1131 21),Z2030,Z2799,Z3826⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3991,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u32 Z1515 32),Z2255,Z3158⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4095,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1758,Z2382,Z3463⟩,⟨⟨Z936,(R Z4161 u127 127),Z936,Z936⟩,(R u37 Z1908 37),Z2594,Z3689⟩,⟨(R u32 Z1190 32),Z2053,Z2838,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1271 121),Z2112,Z2893⟩,⟨⟨Z333,(R Z4017 u20 20),Z333,Z333⟩,(R u32 Z1561 32),(R u101 Z2316 101),Z3225⟩,⟨⟨Z681,Z4117,Z681,Z681⟩,Z1800,Z2413,Z3564⟩,⟨(R u85 Z1060 85),(R u37 Z1962 37),Z2659,Z3749⟩⟩,⟨⟨⟨Z61,Z3953,Z61,Z61⟩,(R Z1339 u122 122),(R Z2164 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1659,Z2344,Z3321⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4133,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,(R Z1842 u44 44),Z2472,Z3614⟩,⟨(R u21 Z1085 21),Z2011,Z2771,Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3972 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1490 85),Z2214,(R u92 Z3097 92)⟩,⟨⟨(R u12 Z474 12),Z4082,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1729,Z2365,Z3357⟩,⟨⟨(R Z906 u20 20),Z4149,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u37 Z1875 37),Z2560,Z3654⟩,⟨(R u21 Z1141 21),Z2035,Z2806,Z3830⟩⟩,⟨⟨⟨Z173,Z3996,Z173,Z173⟩,Z1525,Z2263,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4099,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1763,Z2387,Z3491⟩,⟨⟨Z968,(R Z4165 u60 60),Z968,Z968⟩,Z1931,Z2613,Z3707⟩,⟨(R u32 Z1202 32),Z2057,(R Z2853 u127 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3917 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1293,(R (R Z2140 u44 44) u58 58),(R Z2906 u116 116)⟩,⟨⟨Z372,(R Z4023 u20 20),Z372,Z372⟩,Z1569,Z2325,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z700,(R Z4121 u60 60),Z700,Z700⟩,Z1811,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3957,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z449 65),Z4041,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2348,Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4137,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1846,Z2479,Z3618⟩,⟨(R u85 Z1106 85),Z2019,Z2778,Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u60 60) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1501 32),Z2219,(R u57 Z3111 57)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1750,Z2369,Z3434⟩,⟨⟨Z925,(R Z4153 u127 127),Z925,Z925⟩,(R u101 Z1891 101),(R Z2566 u58 58),Z3661⟩,⟨(R u21 Z1145 21),Z2045,Z2814,Z3841⟩⟩,⟨⟨⟨Z180,Z4000,Z180,Z180⟩,Z1543,(R u37 Z2278 37),Z3187⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1773,Z2391,Z3505⟩,⟨(R Z983 u91 91),(R u101 Z1935 101),(R Z2620 u59 59),Z3713⟩,⟨Z1220,(R u57 Z2067 57),Z2859,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1311 u28 28) u58 58),Z2145,(R Z2911 u116 116)⟩,⟨⟨Z403,(R Z4027 u20 20),Z403,Z403⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2333,Z3304⟩,⟨⟨Z718,Z4125,Z718,Z718⟩,Z1818,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩,⟨(R u85 Z1073 85),(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3962 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z460 12),Z4045,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u101 (R u65 Z1704 65) 101),Z2353,Z3333⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1855,Z2485,Z3637⟩,⟨(R u85 Z1112 85),Z2025,Z2793,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1511 32),Z2250,(R u121 Z3137 121)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,Z1754,Z2373,Z3445⟩,⟨⟨Z931,(R Z4157 u60 60),Z931,Z931⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z2589 u116 116) u122 122),Z3668⟩,⟨(R u85 Z1167 85),Z2049,Z2826,Z3868⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R Z1547 u96 96),(R u37 Z2287 37),Z3199⟩,⟨⟨Z651,Z4109,Z651,Z651⟩,Z1785,Z2398,Z3522⟩,⟨(R u92 Z1026 92),(R u101 Z1939 101),(R Z2642 u116 116),Z3719⟩,⟨(R Z1230 u96 96),(R u57 Z2080 57),Z2875,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3906,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R u32 (R u27 Z1558 27) 32),(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4114,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1797,Z2406,Z3546⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),Z2648,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1325 92),Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z434 65),(R Z4032 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2341,Z3317⟩,⟨⟨Z723,(R Z4130 u60 60),Z723,Z723⟩,Z1834,Z2469,Z3603⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),Z2767,Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3969 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1470,Z2201,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z471 12),Z4079,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1726,Z2359,Z3341⟩,⟨⟨Z903,Z4146,Z903,Z903⟩,(R Z1869 u116 116),(R u121 Z2516 121),Z3651⟩,⟨(R u21 Z1132 21),Z2031,Z2802,Z3827⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3992,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u32 Z1516 32),Z2257,Z3178⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4096,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1760,Z2383,Z3465⟩,⟨⟨(R u27 Z954 27),(R Z4162 u60 60),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1910 37),Z2601,Z3690⟩,⟨(R u32 Z1191 32),Z2054,Z2839,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),Z2117,Z2899⟩,⟨⟨Z336,(R Z4020 u20 20),Z336,Z336⟩,(R u32 Z1562 32),(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z690,Z4118,Z690,Z690⟩,Z1801,(R (R Z2432 u79 79) u127 127),Z3566⟩,⟨(R u85 Z1061 85),(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2166 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2345,Z3322⟩,⟨⟨Z818,Z4134,Z818,Z818⟩,(R Z1843 u44 44),Z2474,Z3615⟩,⟨(R u21 Z1086 21),Z2016,Z2773,Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3973 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1493 85),Z2215,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u12 Z475 12),Z4083,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1732,Z2366,Z3417⟩,⟨⟨Z922,Z4150,Z922,Z922⟩,(R u37 (R Z1888 u5 5) 37),(R Z2562 u58 58),Z3656⟩,⟨(R u21 Z1142 21),Z2042,Z2811,Z3832⟩⟩,⟨⟨⟨Z174,Z3997,Z174,Z174⟩,Z1532,Z2266,(R Z3183 u58 58)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4100,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1765,Z2388,Z3495⟩,⟨⟨Z969,(R (R Z4166 u60 60) u127 127),Z969,Z969⟩,(R u101 Z1932 101),(R Z2615 u59 59),Z3708⟩,⟨(R Z1205 u20 20),Z2060,(R Z2854 u127 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3940 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1294,(R (R Z2141 u44 44) u58 58),(R Z2907 u116 116)⟩,⟨⟨Z396,(R Z4024 u20 20),Z396,Z396⟩,(R u27 Z1571 27),Z2329,(R Z3237 u59 59)⟩,⟨⟨Z707,Z4122,Z707,Z707⟩,Z1813,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3572⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3958 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2170,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2349,Z3328⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1848,Z2482,Z3619⟩,⟨(R u85 Z1107 85),Z2020,Z2790,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1503 32),Z2220,(R u57 Z3112 57)⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,Z1751,Z2370,Z3436⟩,⟨⟨Z927,Z4154,Z927,Z927⟩,(R u101 Z1894 101),(R Z2567 u58 58),Z3663⟩,⟨Z1154,Z2046,Z2815,Z3854⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,Z1544,(R u37 Z2281 37),Z3188⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,Z1774,Z2392,Z3517⟩,⟨(R u92 Z1017 92),(R u101 Z1936 101),Z2636,Z3715⟩,⟨Z1221,(R u57 Z2070 57),Z2863,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2148,(R u57 Z2923 57)⟩,⟨⟨Z404,(R Z4028 u20 20),Z404,Z404⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z2335,Z3307⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1819,Z2462,Z3578⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2753,Z3764⟩⟩,⟨⟨⟨Z87,(R (R Z3963 u20 20) u79 79),Z87,Z87⟩,(R u21 Z1449 21),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z462 12),Z4046,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1712,Z2354,Z3334⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4142,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1865 u116 116),Z2486,Z3642⟩,⟨Z1128,Z2026,Z2794,Z3823⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R u32 Z1512 32),Z2251,(R u121 Z3138 121)⟩,⟨⟨Z504,Z4091,Z504,Z504⟩,Z1755,Z2374,Z3449⟩,⟨⟨Z932,Z4158,Z932,Z932⟩,Z1905,(R (R Z2591 u116 116) u122 122),Z3670⟩,⟨(R u85 Z1168 85),Z2050,Z2829,Z3873⟩⟩,⟨⟨⟨Z286,Z4010,Z286,Z286⟩,(R Z1550 u96 96),(R u37 Z2291 37),Z3200⟩,⟨⟨Z654,Z4110,Z654,Z654⟩,Z1787,Z2399,Z3524⟩,⟨(R u92 Z1029 92),(R u101 Z1940 101),(R Z2643 u116 116),Z3721⟩,⟨Z1235,Z2086,Z2878,(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3907,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨Z309,(R Z4015 u127 127),Z309,Z309⟩,(R u32 (R u27 Z1559 27) 32),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,Z1798,Z2408,Z3551⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),Z2650,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1326 92),Z2158,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z437 65),(R (R Z4033 u20 20) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2342,Z3318⟩,⟨⟨(R (R Z745 u11 11) u16 16),Z4131,(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,(R Z1839 u44 44),Z2470,Z3604⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),Z2768,Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3970 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1481 85),Z2205,(R u92 Z3085 92)⟩,⟨⟨(R u12 Z472 12),Z4080,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1727,Z2361,Z3351⟩,⟨⟨(R Z904 u20 20),(R Z4147 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,(R Z1870 u116 116),Z2537,Z3652⟩,⟨(R u21 Z1133 21),Z2033,Z2803,Z3828⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3994,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1518,Z2260,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R Z4097 u60 60),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1761,Z2385,Z3467⟩,⟨⟨(R u27 Z956 27),Z4163,(R u27 Z956 27),(R u27 Z956 27)⟩,(R u37 Z1911 37),Z2604,Z3696⟩,⟨(R u32 Z1196 32),Z2055,Z2842,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3915 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1282 u91 91),Z2135,Z2901⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4021 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1563 32),(R u101 Z2320 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4119,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1808,Z2435,Z3568⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2346,Z3323⟩,⟨⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z4135,(R (R (R Z824 u76 76) u79 79) u96 96),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,(R Z1844 u44 44),Z2475,Z3616⟩,⟨(R u85 Z1103 85),Z2017,Z2776,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1496,Z2217,Z3105⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,Z1735,Z2367,Z3432⟩,⟨⟨Z923,(R Z4151 u60 60),Z923,Z923⟩,(R u101 Z1889 101),(R Z2563 u58 58),Z3658⟩,⟨(R u21 Z1143 21),Z2043,Z2812,Z3833⟩⟩,⟨⟨⟨Z177,Z3998,Z177,Z177⟩,Z1533,(R Z2271 u76 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z4101 u127 127),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1770,Z2389,Z3500⟩,⟨⟨Z972,(R Z4167 u127 127),Z972,Z972⟩,(R u101 Z1933 101),(R Z2616 u59 59),Z3710⟩,⟨Z1214,Z2061,(R Z2856 u127 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1296,(R Z2142 u58 58),(R Z2908 u116 116)⟩,⟨⟨Z401,(R Z4025 u20 20),Z401,Z401⟩,(R u27 Z1572 27),Z2330,Z3301⟩,⟨⟨Z709,(R Z4123 u127 127),Z709,Z709⟩,Z1814,(R (R Z2459 u16 16) u64 64),Z3574⟩,⟨(R u85 Z1068 85),Z1983,(R u101 (R u85 Z2742 85) 101),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1435 92),Z2181,(R u121 Z2941 121)⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,(R u101 (R u65 Z1698 65) 101),Z2351,Z3329⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4139,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1849,Z2483,Z3620⟩,⟨(R u85 Z1109 85),Z2022,Z2791,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3980 u79 79) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1504 32),Z2221,(R u57 Z3117 57)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,Z1752,Z2371,Z3437⟩,⟨⟨Z929,Z4155,Z929,Z929⟩,(R u101 Z1895 101),Z2586,Z3665⟩,⟨(R u85 Z1156 85),Z2047,Z2823,Z3861⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,Z1545,(R u37 Z2284 37),Z3192⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,Z1775,Z2394,Z3519⟩,⟨(R u92 Z1020 92),(R u101 Z1937 101),Z2639,Z3716⟩,⟨Z1227,(R u57 Z2074 57),Z2866,Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R (R Z1314 u28 28) u58 58),Z2150,(R u57 Z2924 57)⟩,⟨⟨Z405,(R Z4029 u20 20),Z405,Z405⟩,(R u32 Z1608 32),Z2336,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1822,Z2463,Z3579⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z2764,Z3775⟩⟩,⟨⟨⟨Z88,(R Z3964 u79 79),Z88,Z88⟩,(R u21 Z1452 21),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z463 12),(R Z4047 u60 60),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1723,Z2355,Z3335⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4143,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1866,Z2487,Z3644⟩,⟨Z1129,Z2028,Z2796,Z3824⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3984,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u32 Z1513 32),Z2252,(R u121 Z3150 121)⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,Z1756,Z2375,Z3458⟩,⟨⟨Z933,Z4159,Z933,Z933⟩,(R u37 Z1906 37),(R Z2592 u122 122),Z3672⟩,⟨(R u85 Z1171 85),Z2051,Z2830,Z3874⟩⟩,⟨⟨⟨Z287,(R Z4011 u60 60),Z287,Z287⟩,(R u32 (R u27 Z1554 27) 32),Z2299,Z3204⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4111 u60 60),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1788,Z2401,Z3525⟩,⟨(R u92 Z1032 92),(R u101 Z1941 101),(R Z2644 u116 116),Z3722⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2093 121),(R Z2880 u64 64),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
