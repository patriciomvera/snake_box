import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 16174948557) (lf 136905708437688)) (node (lf 13892706439) (lf 4228276247) (lf 53332555767885) (lf 3162407)) (node (lf 270233571573268492) (lf 17114325167) (lf 134156257886372) (lf 136349106503696)) (node (lf 22542605918217) (lf 118760544960648) (lf 140203773452495) (lf 15436636262))) (node (node (lf 2483200005) (lf 62125695639569) (lf 14698569875) (lf 17114816699)) (node (lf 14161207443) (lf 4094124083) (lf 1008927827197329612) (lf 3277119)) (node (lf 4362346513) (lf 106115288670369) (lf 1071983720075411622) (lf 16912769148)) (node (lf 792726454291169416) (lf 1925339) (lf 508966138500743216) (lf 15772319828))) (node (node (lf 4764803079) (lf 132503030800529) (lf 9003002017000365523092) (lf 2089087)) (node (lf 5704687637) (lf 68723839311925) (lf 140202833862863) (lf 3178833)) (node (lf 1351717) (lf 46734412128261) (lf 2056427) (lf 105565196386356)) (node (lf 1417261) (lf 15906480269) (lf 67076786634802) (lf 131956428636256))) (node (node (lf 2751602697) (lf 32988906012692) (lf 6376087579) (lf 3195139)) (node (lf 1543675913) (lf 1135012671898730668) (lf 123709890961617) (lf 3252619)) (node (lf 56628003282983) (lf 13893165191) (lf 1957999) (lf 12885606464)) (node (lf 15906218125) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 17046683755)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 15101206673) (lf 136905573990584)) (node (lf 7674566190327676371080) (lf 3355754518) (lf 6510321741) (lf 3326247)) (node (lf 999887088542466190) (lf 35738221944865) (lf 57731273252903) (lf 12080930868)) (node (lf 57727649128457) (lf 876621) (lf 8855513644349823500462) (lf 16107044931))) (node (node (lf 10000343173) (lf 106114751783081) (lf 50583239802948) (lf 68726792364093)) (node (lf 3556941843) (lf 12550824091) (lf 53332690034775) (lf 3195205)) (node (lf 12953329809) (lf 869299194305052832) (lf 66528037642343) (lf 11274838056)) (node (lf 385069) (lf 6241787981) (lf 132507124990160) (lf 139652204838996))) (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 51682885648454) (lf 69827176546398)) (node (lf 98966046916740) (lf 4094074925) (lf 17114587343) (lf 3211615)) (node (lf 10773096719422698307588) (lf 1745093) (lf 13429734148749316948012) (lf 12080300084)) (node (lf 4094009381) (lf 7449747535) (lf 2007251) (lf 15435915366))) (node (node (lf 9731907717) (lf 99517816152213) (lf 16846135515) (lf 3293443)) (node (lf 2147663892) (lf 4362592303) (lf 1013431976714698912) (lf 10939924496)) (node (lf 3154436103) (lf 14027382981) (lf 69826572574767) (lf 15772155968)) (node (lf 7449485359) (lf 62128917192781) (lf 16712114357) (lf 139654083887216)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 1728595) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 8389369933) (lf 3260715)) (node (lf 999903581216882830) (lf 35738289045536) (lf 495453140528414758) (lf 704547)) (node (lf 468400752277356552) (lf 1695949) (lf 62129856946257) (lf 16912449603))) (node (node (lf 11074117765) (lf 132503030849681) (lf 119311307530389) (lf 68726725247036)) (node (lf 172037) (lf 35738222026805) (lf 69825498701903) (lf 3260743)) (node (lf 303139) (lf 581699) (lf 1925227) (lf 123156577386536)) (node (lf 1433773) (lf 7315628109) (lf 132507124760752) (lf 1925206))) (node (node (lf 11208417415) (lf 3557187603) (lf 423386199232135190) (lf 1148555360443678942)) (node (lf 5838659603) (lf 106115557187765) (lf 53332690051105) (lf 3178861)) (node (lf 99517145063557) (lf 117111747289221) (lf 16175177901) (lf 15772057652)) (node (lf 12685025453) (lf 14027448519) (lf 2023635) (lf 138553901154406))) (node (node (lf 1140957189) (lf 103915996881045) (lf 16846119067) (lf 3211529)) (node (lf 1270064576834265106) (lf 8523341871) (lf 13060772241828601151522) (lf 13087408144)) (node (lf 96218610196615) (lf 14564253833) (lf 110621361578709332567638062) (lf 139650862661696)) (node (lf 4228243471) (lf 12396716465226540220432) (lf 2007253) (lf 4228243471)))) (node (node (node (lf 872488965) (lf 35737416605713) (lf 6107619411) (lf 17114833147)) (node (lf 10134659219) (lf 136351858458792) (lf 123709890928845) (lf 3211569)) (node (lf 794657) (lf 106115691389105) (lf 131407143297191) (lf 1335403)) (node (lf 101716705222821) (lf 1695939) (lf 508967238281003088) (lf 14227783764))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 9003002018649834406084) (lf 1139548161054572732)) (node (lf 5704425477) (lf 68723570860085) (lf 12913288357932669026382) (lf 3195211)) (node (lf 1351843) (lf 1630403) (lf 1007723) (lf 131952670539816)) (node (lf 1532079) (lf 14832738501) (lf 1007667) (lf 17046683734))) (node (node (lf 1140924423) (lf 12148170899) (lf 16711950553) (lf 1148553160883421374)) (node (lf 5838659603) (lf 139101174472885) (lf 53332622934048) (lf 3244399)) (node (lf 12148056197) (lf 56630687883271) (lf 16980484301) (lf 139650057355316)) (node (lf 11611185293) (lf 16040714439) (lf 2056371) (lf 16643981419))) (node (node (lf 9731956871) (lf 9002839869819446395028) (lf 68725987057755) (lf 3178789)) (node (lf 4093911061) (lf 12953575599) (lf 134156258132132) (lf 126453501706256)) (node (lf 783718705347707014) (lf 14564335753) (lf 132507192058031) (lf 1597526)) (node (lf 12819243183) (lf 132506252353743) (lf 16712130791) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 14027432081) (lf 1121531563521802424)) (node (lf 13892968591) (lf 4228177943) (lf 68725987057749) (lf 3211559)) (node (lf 414364153214615572) (lf 1144019871287689390) (lf 1892455) (lf 138548129792016)) (node (lf 57727112241189) (lf 118761216065672) (lf 140203773452463) (lf 876611))) (node (node (lf 4630683653) (lf 62126769446929) (lf 981901281160872082) (lf 16846119099)) (node (lf 14161240211) (lf 12819341499) (lf 1135030266232520908) (lf 3309887)) (node (lf 6509830161) (lf 7121298999747529801888) (lf 1108012517094375590) (lf 17046986878)) (node (lf 828755251310133384) (lf 1053962173398220994) (lf 132507192107217) (lf 131955623329876))) (node (node (lf 4765048839) (lf 132504104607889) (lf 9003002018649834291348) (lf 69827243663455)) (node (lf 46732801122309) (lf 4362575917) (lf 15101321423) (lf 3244369)) (node (lf 29140078370853) (lf 1459208065340948484) (lf 1941613) (lf 12080144436)) (node (lf 3288703013) (lf 1695823) (lf 2023669) (lf 136354475212896))) (node (node (lf 9740061023700435124228) (lf 29140413874196) (lf 4501428942933745877018) (lf 3227907)) (node (lf 2214780937) (lf 1564735) (lf 1013431976714764496) (lf 3187075)) (node (lf 2751782919) (lf 15503777927) (lf 69826572574823) (lf 123158187999296)) (node (lf 1433647) (lf 1712209) (lf 16980582645) (lf 17047576702)))) (node (node (node (lf 1204359) (lf 1450033) (lf 16174948497) (lf 2056315)) (node (lf 7674638247921714299016) (lf 4161060886) (lf 8389402717) (lf 3162411)) (node (lf 999903581619568790) (lf 35738289143856) (lf 56631493189671) (lf 12886237248)) (node (lf 468400752277372964) (lf 876623) (lf 9372026984762365821102) (lf 16107724912))) (node (node (lf 11074084997) (lf 132503030849705) (lf 50583239802900) (lf 68727664902236)) (node (lf 5704425491) (lf 16845856923) (lf 69825498701915) (lf 3293509)) (node (lf 15100813457) (lf 869299194036617376) (lf 62129454243881) (lf 13087604776)) (node (lf 483373) (lf 7315529805) (lf 132507124990128) (lf 15033172054))) (node (node (lf 13355786375) (lf 1466419) (lf 51682885648406) (lf 69827176546366)) (node (lf 116558232961156) (lf 68723570810925) (lf 1144037465621479630) (lf 3244383)) (node (lf 10773132750418740527108) (lf 14295801989) (lf 13429788191944845393964) (lf 123157382692916)) (node (lf 7315234853) (lf 6375989319) (lf 2007219) (lf 15772467302))) (node (node (lf 11342520453) (lf 103916265447589) (lf 14832853147) (lf 3326211)) (node (lf 1476558856) (lf 8523358271) (lf 1013431976446263456) (lf 92368640737296)) (node (lf 6912598055) (lf 14564253893) (lf 69826438291535) (lf 131954281152576)) (node (lf 4228243495) (lf 53331750395921) (lf 2072821) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 5839167571) (lf 8523833435)) (node (lf 1204243) (lf 136902151184553) (lf 123709890978005) (lf 3309867)) (node (lf 1318945) (lf 35738154827808) (lf 468430992672604198) (lf 1335382)) (node (lf 97318121824421) (lf 1679555) (lf 62129856946225) (lf 16913031292))) (node (node (lf 11074183301) (lf 106114751766697) (lf 121510599237829) (lf 139104127525053)) (node (lf 434197) (lf 4362575931) (lf 69825364451415) (lf 3293511)) (node (lf 319523) (lf 680003) (lf 893035) (lf 126455112319016)) (node (lf 1417379) (lf 14027432133) (lf 132506990543024) (lf 16107044950))) (node (node (lf 13355901063) (lf 483379) (lf 15101272277) (lf 1148555360443678910)) (node (lf 188423) (lf 139101174472891) (lf 53332689952801) (lf 3309933)) (node (lf 12148088997) (lf 14295801989) (lf 139104396091597) (lf 131953475846196)) (node (lf 11879686285) (lf 14966989007) (lf 2023603) (lf 139653412798566))) (node (node (lf 5167521805) (lf 6936804533563976614036) (lf 9224371956933029675162) (lf 3178765)) (node (lf 14698373275) (lf 11732696719620923932718) (lf 1892579) (lf 116557896908816)) (node (lf 127005338443943) (lf 14564335813) (lf 110621361574202983892762670) (lf 14227767363)) (node (lf 7449600047) (lf 15101206735) (lf 2007221) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 62126769446957) (lf 5839151123) (lf 16980599003)) (node (lf 10403094675) (lf 136352328261800) (lf 139103322218709) (lf 3326257)) (node (lf 4362346513) (lf 106115691389089) (lf 135805189808295) (lf 1925283)) (node (lf 97318121808009) (lf 1794255) (lf 508967238281003056) (lf 123159530176596))) (node (node (lf 1105927) (lf 132503030833297) (lf 8117540287063797563540) (lf 1139548160517701820)) (node (lf 5704687637) (lf 8389107771) (lf 12913288357382577635406) (lf 3244363)) (node (lf 1368227) (lf 1728707) (lf 1941739) (lf 136350717116456)) (node (lf 1925295) (lf 15906480325) (lf 811091) (lf 126458870415456))) (node (node (lf 2751537159) (lf 12550824083) (lf 1794139) (lf 9408965512754617893054)) (node (lf 5838659591) (lf 139101174472877) (lf 53332622835744) (lf 3285391)) (node (lf 6641602578041397330052) (lf 12027664488512300269574) (lf 16980484269) (lf 12885450816)) (node (lf 15906218149) (lf 13893165199) (lf 1859795) (lf 16644923512))) (node (node (lf 11745239183) (lf 9002857884217955877012) (lf 6510321755) (lf 3227941)) (node (lf 6241394709) (lf 140200686117039) (lf 129757540286628) (lf 9664552976)) (node (lf 1035923583015338118) (lf 118761216065732) (lf 140203907735759) (lf 15033172035)) (node (lf 11879702671) (lf 123709085573265) (lf 17114783975) (lf 11879702671))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 132506252353741) (lf 1121531563521802424)) (node (lf 927837190414786694) (lf 4161159206) (lf 6510321749) (lf 3227943)) (node (lf 414364153214615564) (lf 1581121) (lf 57731273482279) (lf 139647641436176)) (node (lf 26940786663433) (lf 118761216049288) (lf 131407143362735) (lf 1925187))) (node (node (lf 4630814725) (lf 91880723694654925561987088) (lf 1744981) (lf 9372081034554964132026)) (node (lf 1220629) (lf 12819325107) (lf 1135028616763703500) (lf 3350935)) (node (lf 6510092321) (lf 869299194305118384) (lf 1108016365720617126) (lf 98967321215016)) (node (lf 828759099802173576) (lf 1679437) (lf 132507192107185) (lf 136353669906516))) (node (node (lf 9597689991) (lf 7084346957107568115856) (lf 52232641470535) (lf 69827243532351)) (node (lf 117110136283283) (lf 68723839311917) (lf 17114603743) (lf 3293521)) (node (lf 24741763391493) (lf 14295867589) (lf 68727060930637) (lf 13087703092)) (node (lf 4094042157) (lf 5436465223) (lf 2056437) (lf 138553498501216))) (node (node (lf 9731907719) (lf 32988905898004) (lf 14967087323) (lf 3252619)) (node (lf 2214764553) (lf 4362592315) (lf 8302034753247350751392) (lf 3219847)) (node (lf 6912548903) (lf 127007486173319) (lf 62129856897071) (lf 126456722931776)) (node (lf 3288719399) (lf 62128917192783) (lf 2040053) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 35737416622121) (lf 132506252353681) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 106115288703145) (lf 68725718556749) (lf 3195179)) (node (lf 999903581619568782) (lf 35738289143840) (lf 61029808136231) (lf 1597603)) (node (lf 468396903785332744) (lf 876635) (lf 9372022478413690945710) (lf 16643981379))) (node (node (lf 13221568645) (lf 106114751783057) (lf 46734747664404) (lf 68727664902204)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 53332690001999) (lf 3211591)) (node (lf 15101075617) (lf 869298094524989600) (lf 66527500754985) (lf 116559507521576)) (node (lf 876603) (lf 6241755205) (lf 1085498367919390896) (lf 15435874390))) (node (node (lf 11208351879) (lf 434227) (lf 47834259308566) (lf 69827176415294)) (node (lf 1237015) (lf 8389107765) (lf 1843297) (lf 3318163)) (node (lf 99517413531813) (lf 1613957) (lf 16980517101) (lf 126455917625396)) (node (lf 7315365933) (lf 7449731143) (lf 2056439) (lf 131956831289446))) (node (node (lf 11342585993) (lf 103916265447573) (lf 14967070875) (lf 3350935)) (node (lf 2147663880) (lf 69823350956079) (lf 1013430876934635680) (lf 98965710602256)) (node (lf 6912532487) (lf 14564335815) (lf 69826438291503) (lf 136352327729216)) (node (lf 3154436111) (lf 62128917192721) (lf 16980549845) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 35737416605737) (lf 6107603027) (lf 8523833403)) (node (lf 1543675923) (lf 105565532881064) (lf 139103322218715) (lf 3326251)) (node (lf 270353) (lf 106115691421881) (lf 495453140528185382) (lf 15033720928)) (node (lf 101716168335525) (lf 1794253) (lf 62129856716849) (lf 17046683715))) (node (node (lf 13221666949) (lf 132503030833321) (lf 121510599237781) (lf 1139548161054703836)) (node (lf 696341) (lf 68723839311931) (lf 69825364418639) (lf 3342663)) (node (lf 417827) (lf 811075) (lf 909419) (lf 11275165736)) (node (lf 1925293) (lf 14832771277) (lf 1007715) (lf 16643981398))) (node (node (lf 13356032135) (lf 417811) (lf 136904298930389) (lf 1148555360443547838)) (node (lf 5838659591) (lf 139100906021045) (lf 53332555735073) (lf 3342701)) (node (lf 11342749829) (lf 1630279) (lf 139104396091565) (lf 136351522422836)) (node (lf 15906250925) (lf 16040730831) (lf 2056419) (lf 16107044971))) (node (node (lf 9887797121270329483268) (lf 9002857885867424759972) (lf 1810525) (lf 3277083)) (node (lf 119859250946194) (lf 12953575611) (lf 15906414757) (lf 9664380944)) (node (lf 127004935774343) (lf 14027366537) (lf 140203907735783) (lf 14228676692)) (node (lf 4058562945784431820814) (lf 16174948559) (lf 16443416757) (lf 4058562945784431820814)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 14698586323) (lf 16980598971)) (node (lf 14161191059) (lf 1531963) (lf 139103322218701) (lf 3211583)) (node (lf 6509830161) (lf 106115557171377) (lf 1108016365720846534) (lf 16107462768)) (node (lf 101716705222793) (lf 1925327) (lf 4169459615997977296944) (lf 126458065109076))) (node (node (lf 1543577607) (lf 106114751733905) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (lf 3556941829) (lf 35738221977645) (lf 140202833862875) (lf 3293515)) (node (lf 1466531) (lf 1859779) (lf 1958123) (lf 138549740404776)) (node (lf 1925307) (lf 15906611405) (lf 811059) (lf 15033262176))) (node (node (lf 1140924421) (lf 1482805) (lf 6376104027) (lf 3162371)) (node (lf 10134634630) (lf 139100905971885) (lf 53332488618016) (lf 3309935)) (node (lf 1368103) (lf 12027736546106338197510) (lf 15906480301) (lf 13087801408)) (node (lf 12684992653) (lf 16040845519) (lf 1859763) (lf 16912449643))) (node (node (lf 13892722831) (lf 9002857885867424645268) (lf 68725718605909) (lf 3309861)) (node (lf 6241624097) (lf 17114341567) (lf 134155586797732) (lf 15771762704)) (node (lf 1384489) (lf 972891882010476680) (lf 140203907735727) (lf 15033983072)) (node (lf 16040468655) (lf 132505178595473) (lf 2039929) (lf 16040468655))))) (node (node (node (node (lf 1335429) (lf 16040452239) (lf 16175079633) (lf 136905708208312)) (node (lf 1187857) (lf 4161159190) (lf 68725987057741) (lf 3309863)) (node (lf 414364153214566412) (lf 35738356260897) (lf 61029942616135) (lf 11275624488)) (node (lf 57727649128487) (lf 745549) (lf 140203773255855) (lf 1925315))) (node (node (lf 9463472261) (lf 91882494582086001678942224) (lf 51132995510293) (lf 2072701)) (node (lf 172051) (lf 12819325083) (lf 1826911) (lf 3178821)) (node (lf 53330676293649) (lf 869299194305118368) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 828759099802157192) (lf 5436448837) (lf 132507057660081) (lf 138552693194836))) (node (node (lf 10134560903) (lf 8855301943827497320616) (lf 52232641372183) (lf 69826438225983)) (node (lf 117110136283269) (lf 8389140541) (lf 17114587355) (lf 3162463)) (node (lf 29139809902597) (lf 1679557) (lf 68727060930605) (lf 116560312827956)) (node (lf 7315267629) (lf 6376005711) (lf 2007267) (lf 139653010145376))) (node (node (lf 11342520455) (lf 101716973740197) (lf 14832853203) (lf 3260675)) (node (lf 17593662603272) (lf 69823350956091) (lf 1013431976714764448) (lf 3342715)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 69826572574799) (lf 12885778496)) (node (lf 4228259887) (lf 62127843434513) (lf 16712114389) (lf 138554572243056)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 136902151184565) (lf 8389369941) (lf 3244331)) (node (lf 999903581619536014) (lf 292768064666468384) (lf 495453140528414790) (lf 14228414548)) (node (lf 468400752277372936) (lf 12175328519692063703106) (lf 1974385) (lf 16644595832))) (node (node (lf 10000375941) (lf 132504104607919) (lf 50583239688212) (lf 68727664771132)) (node (lf 46732801122323) (lf 1548349) (lf 69825498701911) (lf 3227975)) (node (lf 123708011454609) (lf 565315) (lf 66528037642281) (lf 11274993704)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 1085498367919390896) (lf 876630))) (node (node (lf 13355835527) (lf 3959857203) (lf 51682885550102) (lf 69826371108926)) (node (lf 188435) (lf 8389107757) (lf 53332690051153) (lf 3309923)) (node (lf 11611218085) (lf 14295867589) (lf 16175177933) (lf 12080472116)) (node (lf 11879686309) (lf 7449862223) (lf 2023651) (lf 136354877866086))) (node (node (lf 756683911430455428) (lf 101716973625493) (lf 14698569883) (lf 3178761)) (node (lf 2147647496) (lf 8523341883) (lf 1859683) (lf 105562780467216)) (node (lf 88859811084653856798556166) (lf 14027382921) (lf 110620845065368920025317422) (lf 138551351017536)) (node (lf 7449468967) (lf 12396644407632502292496) (lf 16980549813) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 62125695672361) (lf 5704933395) (lf 114248139091603012690067514)) (node (lf 3025491222364862709779) (lf 136352328261812) (lf 139103053766869) (lf 3178801)) (node (lf 532513) (lf 106115691421873) (lf 127008828350631) (lf 15436374118)) (node (lf 101716705222823) (lf 1925325) (lf 62129722499121) (lf 17047249022))) (node (node (lf 13221798021) (lf 106114751766673) (lf 121510330671253) (lf 1139548161054703804)) (node (lf 3556941829) (lf 4094124085) (lf 12913153249393756520526) (lf 3162443)) (node (lf 811043) (lf 1614019) (lf 876643) (lf 15771959336)) (node (lf 1433763) (lf 15906513101) (lf 1007699) (lf 16912449622))) (node (node (lf 1122313) (lf 12550840499) (lf 16711885013) (lf 1148555359906676926)) (node (lf 712727) (lf 106115557138605) (lf 53332622934096) (lf 3211631)) (node (lf 12148121765) (lf 56630687948871) (lf 132507057627309) (lf 138550545711156)) (node (lf 12684992677) (lf 14966972615) (lf 2056403) (lf 16108052592))) (node (node (lf 112161729912964) (lf 9002857885867424759956) (lf 53332555817045) (lf 3293467)) (node (lf 4093911067) (lf 140200686117051) (lf 134156258132164) (lf 123154966773776)) (node (lf 127005338427527) (lf 14564237449) (lf 132507192058063) (lf 704579)) (node (lf 11879702695) (lf 14027448465) (lf 17114800375) (lf 11879702695)))) (node (node (node (lf 4630585349) (lf 62126769446953) (lf 14295916691) (lf 17114816731)) (node (lf 10403111059) (lf 4228358203) (lf 139103053717709) (lf 3244351)) (node (lf 6510092321) (lf 106115557171361) (lf 1108016365720846502) (lf 16644333688)) (node (lf 828759099802173604) (lf 1794243) (lf 508967238012370992) (lf 14227955796))) (node (node (lf 2617319431) (lf 132504104607913) (lf 9002984002601856041108) (lf 1139544861982818492)) (node (lf 5704425477) (lf 4362575925) (lf 15101321435) (lf 3342667)) (node (lf 1859747) (lf 1613893) (lf 1925347) (lf 139649252048936)) (node (lf 1053944579064430754) (lf 14832738445) (lf 679987) (lf 15772418144))) (node (node (lf 2751537157) (lf 32988906012708) (lf 6376087635) (lf 3187075)) (node (lf 2214780949) (lf 864795044787683500) (lf 123710025212121) (lf 3342703)) (node (lf 3154452519) (lf 15503843527) (lf 9298240007368015970476) (lf 116561118134336)) (node (lf 15906349229) (lf 16040714383) (lf 1728691) (lf 16913358972))) (node (node (lf 113811198713999) (lf 4228276263) (lf 8389369947) (lf 3326245)) (node (lf 6241624085) (lf 17114325179) (lf 1099008066618687652) (lf 131951059927056)) (node (lf 26940786663461) (lf 114362498449544) (lf 132507191861423) (lf 15435874371)) (node (lf 12819226791) (lf 15101206733) (lf 136905708437720) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112230bc5390c2d 0x9f23f8c357095a 0x1932139c2730b96 0x104c225427d8c1a) (w 0x18ac2db84288b97 0xbdc17d81be8fe7 0x1fd62db864c85ef 0x18ee31f85c50c75)) (q (w 0x93431fc0bb04c1 0x144c2de82888fef 0x13ec2e385008ff3 0xbc40af828489f7) (w 0x19e43478149035e 0x1974331865f0cca 0x35c07445018006 0x1ff62b1864a8ff7))) (q (q (w 0xa1a3ffc15304f5 0x12fc1d148018b72 0x16fc22548038986 0x110c2e4843a900b) (w 0x110e12682868877 0x17b4403c6190c69 0x202e209842a9013 0x2036063834b087d)) (q (w 0x201a407c0b304c1 0x15343ab48118bc6 0x15343d348138ea6 0x173431a48158f46) (w 0x1f14096876e902f 0xbd417c81be9033 0x1d5422b874685eb 0x1db422b875e85f3)))) (q (q (q (w 0x207630c86389037 0x207e3e1812d0ed9 0x181a410c4130891 0x2022303c6090b86) (w 0x1ce439f873d0a9a 0x1b9435c46098e5a 0x20962f7881c9047 0x178c2ff482785b2)) (q (w 0x20ae2f385fe9053 0x20b609684c509cd 0x17fa417c301037d 0x14a42cf48318bf2) (w 0x20d61a483809067 0x10e241bc5b70c91 0x186431b4839868a 0x20f6175864c9077))) (q (q (w 0x9da41fc2910c0d 0x8cc0df48418ba6 0x1e8417b87a89087 0x7b414248458e1e) (w 0x93413141ed83e2 0x211e2fb87b883e3 0x21262f485e30ead 0x1e92425c54d0c75)) (q (w 0x1d1a426c5e30bda 0x9d2427c5ef0bda 0x1b3435e485182a6 0x214e0d7838f0d26) (w 0x14f442ac57d037d 0x17bc2f1875490af 0x31412c827690b3 0x21762be85aa90b7))))) (q (q (q (q (w 0x217e2f782d90c71 0x1a560d7866d0d29 0xc92430c7f50891 0x218e16c814d05ee) (w 0x52432c61d037d 0x136a3c7c71f0f1e 0x17dc3004867895e 0x21ae148860090d3)) (q (w 0x68a436c23f034d 0x10b2437c1390276 0x184c32648718826 0x21d62a685a890e7) (w 0x10b243bc54d0b55 0x1a4c0d748798b7e 0x180e2fb86028d27 0x21ee2f6849b1039))) (q (q (w 0xe8a43ec46b09cd 0x13b41eb84650772 0x8d42d9487f89d6 0x8fc0d248818aaa) (w 0x2216175828a9107 0x221e24582cd0c5d 0xc42444c349087d 0x2236175888b843e)) (q (w 0xc4a447c54309f1 0x15c1c248918226 0x1834317489387c6 0x225e1db84f6912b) (w 0xa1244cc2eb0621 0x1794302489b85d6 0x227e126825e913b 0x1782450c34909f9)))) (q (q (q (w 0x29413248a38c46 0x229e2dc862e914b 0x1122454c5bf04c1 0x208c36b48ab895e) (w 0x20f2456c56f071e 0x22c644d88af8b72 0xafc18948b3895e 0x22de1268284916b)) (q (w 0x198a45cc6190ca1 0xc34788bb8dc2 0x13f40ed855e917b 0x76c0d348bf89ee) (w 0x6fa460c55f03aa 0x150c2d048c385ba 0x230e16a88c2918b 0xe3c00188bb0d75))) (q (q (w 0x231e17182849177 0x442464c48b09b9 0x104c45548cb81ea 0x233e19f8428919b) (w 0x9d2468c55909ed 0x54c27c48d382ae 0x19ae336866a91ab 0x18aa336c0a5085d)) (q (w 0x150c315488f911e 0xd0a46cc60d11af 0x1adc353c65f0d4e 0x27c06e48db871e) (w 0x2376306862a81bb 0x121446fc0c10855 0x238e19f84fc91c3 0xc4a472c5b90509)))))) (q (q (q (q (q (w 0x82c18948e7843e 0x23ae09284d891d3 0x180414882930e82 0x17e42f284a70906) (w 0x15409d81ff02f2 0x10ac2df828491db 0x23be05d82e30906 0x23b2478c5e50bfd)) (q (w 0x98a476c15d11de 0x23be21580bb0b7e 0x2ec24184fd0282 0xa3c410874891e7) (w 0x23ac410876091eb 0x18041b588f311ea 0x23b432985c50bfe 0x14642fc8355094e))) (q (q (w 0x18ba410c4830a2e 0x120c44748ed8582 0xf442ab83a291e7 0x23d619c85b10b56) (w 0x18040bc819511e5 0x19642e2860b03fe 0x4ec2fc88210ca2 0x208628b851900aa)) (q (w 0x23ce2d881d50b51 0xc3247bc5e50c01 0x115c2ff48f9824a 0x1e6447ec5e711f7) (w 0x240606b828a91ff 0x35c481c15d0515 0x1964253844e920b 0xd5406b890505c6)))) (q (q (q (w 0x23fe2fc851911fe 0x24160fb819702f1 0x6fa410c82111fd 0x115c3cc48ff8c42) (w 0x24262fc85ff120f 0x12bc485c0d7089d 0x243e1268288921b 0x17f417c891181ae)) (q (w 0x206a489c15d051e 0x24560ae85fd1166 0x18b248bc4570e59 0x244c48a49198a8e) (w 0x24262fc85ff1212 0x1ea2489c0b301dd 0x17e42ff890908ae 0x24562c9862c9213))) (q (q (w 0x242641085e51211 0x23da48dc3ed09b5 0x2426484891d8bf2 0x223a48fc3e309b9) (w 0x18342f28601032a 0x120c28b85f90eb2 0x21ae2f4886a9243 0x120c28b860d111d)) (q (w 0x1dc416087f69247 0xa4c43589211246 0x24862fc8601032a 0x198e33286630005) (w 0x223a332c5e51241 0x13da490c1410bca 0x248413149238bca 0x10aa490c0bb049a))))) (q (q (q (q (w 0x120c28b89210b6e 0x5e2490c9090176 0x7dc194492583fe 0xcfc3f9492783fe) (w 0x24a627c84fd0a86 0x1d24495c0b51015 0x494446492d8906 0xbac445872e925f)) (q (w 0x22ce09288b31263 0x1132499c06101d9 0x24de209893581ae 0x178405080a30221) (w 0x541ca84cb0c4a 0x16c413381590abe 0xdac1b684f709fa 0x189c266833906be))) (q (q (w 0x6ec10081ff03ee 0x24b40bc81b10372 0x24842f285ff0c02 0x17e441089090cca) (w 0x145c28c80550276 0xe5634a86de8143 0x1522312c3af0c55 0xe3c35b865f0da2)) (q (w 0x1b7e0b981be8ccb 0x6ba410c0bb03e1 0x48c26e48bd917a 0x248605d88ee9213) (w 0x2484217814111c5 0x16e413048e38176 0x23b416080bb125b 0x24e6126826091db)))) (q (q (q (w 0x120c26e493b8582 0x1a3e34781ae927b 0x196a49fc5bd0509 0x16dc315494185c6) (w 0x44c07749438856 0x1aee35d838e928b 0x18ba4a3c2d1037d 0x252e21489498b6e)) (q (w 0x10ba4a6c87904c5 0x98a4a7c485016a 0xa4c30049518176 0x49426d49538bc6) (w 0x255e03080ee92ab 0xa4acc55b09f1 0x10aa32fc65f0cba 0xd5449a495b890a))) (q (q (w 0x257e3db895d8826 0x197600186a70cb9 0x2ec353c4851015 0x258e24284d892c3) (w 0x202a4b2c11909b1 0x23fa4b3c4830176 0x120c26c48ff8a82 0x25ae05a842a92d3)) (q (w 0x1bd24b6c4c70cb5 0x2844af496f80c2 0x257e06980ec8143 0x11324b8c0a501d1) (w 0x2d44ad49738826 0x25de30c865292eb 0x5e40ff88b30f72 0x1540ae813b10d6))))))) (q (q (q (q (q (q (w 0x25e615f87f69167 0x146406b88b30e92 0x2412459c5f90142 0x35c3d949058276) (w 0x15445989050b62 0x17fc1b686010a32 0x22ce2fc80a10bc6 0xa2a442c15d1109)) (q (w 0x1ee44bb890585c6 0x22144b9815d0bf2 0x28428c83551166 0x22ce2dc8648910b) (w 0x1ee44a9892512ed 0x249609d89370ec2 0x238a4a9c1290de9 0xa3c4668749090a))) (q (q (w 0x1d82466c5e30c02 0x221449288cd12ba 0x1542fc83550142 0xe52050c5170a32) (w 0x19340f9856f05ce 0x2dc07743958c92 0x221604d80f48a2f 0x1812466c0d70511)) (q (w 0x16fc14448e388ae 0xd4c27e4925889a 0x25ee06b892492bb 0x13624bec1250625) (w 0xd544bd497f895e 0x286050879902ba 0x982443c60d110d 0xb341304981914e)))) (q (q (q (w 0x261612689838166 0x10e24c3c3490709 0x29422049898692 0x1cbc257873e9317) (w 0x43406e810e931b 0x263e17f865a81bb 0x2844c8c5f911f9 0x264e166863e8143)) (q (w 0x10aa04dc09b0211 0xaa42f04995814a 0x87418942a98556 0xe3c41186c88557) (w 0x263a25dc4bb1047 0x88c187498f8c42 0x265e1118312861f 0x251a4ccc3ed09b9))) (q (q (w 0x56413c494785ae 0x26762a186309337 0x1eaa4cfc0610ded 0x17fc1aa845912f6) (w 0x23c22e2c15d0b8a 0x268e2fc89a188b2 0x129c4d1890b0f55 0x2841aa85c50ca2)) (q (w 0x99228cc5f90a32 0x11642ff45c58282 0x14644d087c69217 0x13e228cc0a10bf2) (w 0x1fea4d2c4fd0776 0x45c18949a7822e 0x26a24d5c2af1353 0x179c47149ad858e))))) (q (q (q (q (w 0x26be247880a91c7 0xedc2d549b18182 0x116430249b38b62 0x11342dd850e936b) (w 0xc9c1168946936f 0x2d44d749b98656 0xcb411b82f6935f 0x73c13a49bb864e)) (q (w 0x26f60ea86370bb2 0x19224dfc48f0855 0x13cc29149c18ac6 0x1f7c4a349c38bf2) (w 0x29413b49c585b2 0x27262628654938f 0x26fa354c6e50d51 0x17e430049cb816a))) (q (q (w 0x15ac2b68852939b 0x27462dd8512939f 0x158c4e9c1650a29 0x275e1ff84ec93ab) (w 0x150c31b49d9893a 0x2776306864893b7 0x200e3a287511005 0x22724efc27109fd)) (q (w 0x7dc19549e18bf2 0x278e16b894705ea 0xc9c196823705e9 0x8b403d820893cb) (w 0xb5c4a389e305ea 0xd54291420993ca 0x274422649e382ba 0x279e247889493a3)))) (q (q (q (w 0x14724f4c4070b61 0x153431b49eb8ac2 0x1e8c2b1879c93db 0x27c62b189dc93df) (w 0x9d24f9c5d50ca5 0x9e24fac5c70bba 0x1da4fbc5c70bba 0x19ac00149f98782)) (q (w 0x27ee2fd851e8cd7 0x27f63f482210e09 0x166a4cdc5f31335 0x277c31e49ff8ac6) (w 0x280647f865293bf 0x280e3e682210df1 0x281637982210f45 0x281e09682f50655))) (q (q (w 0x282600580050195 0x6fa505c49b0879 0x27aa506c2db05a6 0x17ac31b49eb86aa) (w 0x284606089be941f 0x181a509c60d0c95 0xd541be4a1588b2 0x19542be88fe942f)) (q (w 0x151446d4a198cb2 0x263c4178a189437 0xcb2417c5fb0aea 0x13fa50ec2d70472) (w 0x195250fc6350baa 0x288647f81bf05fe 0x195e32b85cd0cb1 0xd9a2c6c53d0b19)))))) (q (q (q (q (q (w 0x14f42c443678672 0x108e19d84228b13 0x5ea0bcc13b02f1 0x14f42c5417b8276) (w 0x157e29d855e8b17 0x152a0adc13902b5 0x14cc2a4454b8a66 0x5be099816e8a93)) (q (w 0xd6a1a1c32f0685 0xcc41ae435b8662 0x15c629a857086bb 0x15ba2b9c5350ae5) (w 0x14dc278456f8a6a 0x526098814889e3 0x22820a5c1310295 0x17ac4ac46598be2))) (q (q (w 0x25662f8895c9143 0x26f24aec5eb143d 0xcdc43f49bd85ba 0x23d60da88f490ff) (w 0x2792460c53b1181 0x14cc50d49e58252 0x273e29a89ce9437 0x218a104c1290411)) (q (w 0x14ac4ea48638272 0x4c6098850093ab 0xa280c6690005 0x199c00146618cc2) (w 0x199e34581ae8007 0x6ba334c68d035d 0x1adc1c741af8d22 0x1a3635c838e8d17)))) (q (q (q (w 0xe3a348c6bd071d 0x1b3c278438f8d7e 0x185e373861689e3 0x1b1a340c6e30d01) (w 0x1b8c33346b78dc6 0x1a2e371868a8ccf 0x19a2330c6e50cc1 0x1b9434646698dca)) (q (w 0x19ee370867a8d1b 0x1aba342c6e10d09 0x1b6c35846af8dc2 0xe36d80028d63) (w 0x19da0d7c6db035d 0x1b3435546778d9a 0x1ace36686b28d57 0x140235cc6cd0d89))) (q (q (w 0x1b3434845018d9a 0x19fe352867e8d23 0x1a6a344c6a50d11 0x1e1c00a469b8d4a) (w 0xe661cc80148d4b 0x5219dc33b0029 0xce400a4337866e 0xcf619e80148673)) (q (w 0x521c9c3930029 0x1cac00a439f873e 0x1afe3ba80148d7b 0x52362c75d0029) (w 0x1e5c00a46c78f26 0x1b3e3c580148d9b 0x5236dc7790029 0x1df400a46e18f02))))) (q (q (q (q (w 0x1b963a280148dc7 0xe8a00ac6f10029 0x1c341d140138026 0x2600483a28dcf) (w 0x1b9a007c00f0745 0x1c6c35243a38e36 0xcf609f833c8d4b 0x1af209bc13709e1)) (q (w 0x1c3c35f44f18e0e 0x1afe38586c48d7b 0x1b32362c7210d8d 0x1c7436746c78e46) (w 0x1b3e38986da8d9b 0x1b8a36dc7170dc1 0x1c2437246e18e2a 0x5637480148dc7))) (q (q (w 0x286a372c5ef1379 0xa3443146e7865e 0x94412788bc8dd3 0x99413081470de3) (w 0x1c6e20389868e1b 0x2400780130f1d 0x10142d4472b8fb6 0x130400747458a9e)) (q (w 0x77c31c475d897a 0x1de620383828eeb 0x1df63a985630e99 0x9e23c0c2230621) (w 0x1840c8415182a2 0xabc18947878442 0x1e4e01982748f17 0x1e5e20b84151175)))) (q (q (q (w 0x2192431c87904c1 0x219631d863903aa 0x21e60b081671179 0x62a45dc6190ca9) (w 0x6fa4c3c14102ba 0x198a4dec237045a 0x12ac4394a1b819e 0xf941f4838e90e7)) (q (w 0x288e05880ee943f 0x289629985350b35 0x1c02513c0650f1d 0x28a638f87db137a) (w 0x28ae34886d30a95 0x28b60678255050d 0x10a2517c0a50859 0x12ac26c4a3188ee))) (q (q (w 0x20ea51ac4771467 0x16fc1434a378a86 0x28ee30e86389473 0x144a519c47b1465) (w 0xd841be4a3d82ca 0x29061de8638947f 0x1402521c0c70879 0x4c35f4a45814e)) (q (w 0xa2235fc009001e 0x3c3634a4782c6 0x10aa524c7e30012 0xbf41944a4b88ea) (w 0x293e1f484dc949b 0x294629985350b31 0x3b250dc0d31435 0x18b43ee4a53830a)))))))) (q (q (q (q (q (q (q (w 0x1a8252ac5330a72 0x295e14f82f3035e 0x18aa52cc2e30651 0x18443174a5b8a72) (w 0x203215dc2bb14bb 0x7a4325480d8bea 0x2940774a5f83ce 0x298e14d827294c3)) (q (w 0x297a532c2f50651 0x23960f381e511ca 0xfc4345c68b0d81 0x29a63ea878914cf) (w 0x4ec29e82031185 0x79c0f2828a94d7 0x296e2998a5a83cb 0x2972536c1c50c61))) (q (q (w 0x4a45264a5d856a 0x17c05c80ee94df 0xf2c1e7850e94e3 0x1c140948a6494e7) (w 0x16c2532c7230fc6 0xb6441d4a758aea 0x29c3314a778bde 0xa0c0c64a798d76)) (q (w 0x9ec2ec863894f7 0x14e429a864894fb 0x2a0630a864c94ff 0x209c3f04a8385ce) (w 0x29f2542c7dd0ece 0x17d43d34a7d8bde 0x136c1e48648950f 0xb9c1864a898962)))) (q (q (q (w 0x2a3601b83369517 0x29b24afc05b12bd 0x6041444a6d838e 0x2a1e2f78a86951f) (w 0x2712548c0c70d89 0x2a324e2c2d90e42 0x1da435f4a8d8272 0x1c1412187e88d7f)) (q (w 0x2a5630a864a9527 0x20ea082c0f10209 0x2a5e2f782dd0aaa 0x1fca54cc337087d) (w 0x147a3f9c3a70756 0xad45454a9b8aea 0x83410a86929517 0x2a7e1768310953b))) (q (q (w 0x4c004800f0d9d 0x175432d4aa18f62 0x17d406288889547 0x22be4578286954b) (w 0x2802553c2f71431 0x280611c822f05ee 0x26ca554c2fd0cad 0x2aae2ba8a010aea)) (q (w 0x2ab61fa84010e55 0x18da557c39b0945 0x15e42924ab18c3a 0x230c2aa86369567) (w 0x3c5464ab5837e 0x2ade24584d8951b 0x15d432885d50a3d 0x19442ea851c9573))))) (q (q (q (q (w 0x2ae655c85750142 0x122c55dc2c70c5d 0x12c42558690957b 0x12c425586ba957f) (w 0x28c620a8a309583 0x29263f180131491 0x251a2b9c5730b35 0x279410489b9040a)) (q (w 0xfac26e42098252 0x8e411781be9587 0x4f409c82748473 0x4c00786cc958b) (w 0x31419c4ac78fae 0x2b2e16283129593 0x5e2457c2eb115d 0x2b36291851d0406))) (q (q (w 0xb61c1802d06f5 0x9da567c0c5087d 0x5940c547938f26 0x1622569c14115a3) (w 0x290441d4ad5840a 0x154c24f88089483 0x15f4180865295af 0x2b6e2fb85fe95b3)) (q (w 0x162a21bc43704f5 0x29cc26d4add87aa 0x2b7e021835a94e7 0x15241a186ab0da5) (w 0xba40b582848da7 0x286c0b6828895c3 0x2b8e349868f0a02 0x29cc1e483c50a1d)))) (q (q (q (w 0x23c013808c94e7 0x2b9e10c831295cb 0x146628e85190a3d 0x18b2574c5f70c82) (w 0x115c3034aeb8582 0x23c013807695db 0xfcc2754027811a 0x1da578c4c315df)) (q (w 0x23c0e9802f077e 0xf5c1b3402f8112 0x2bce2f3843e877f 0x280257ac49b0875) (w 0x13ea500c5fb0aea 0x153c2d94af78a86 0x2bee1f685a095f3 0xdfa57ec5630c9d))) (q (q (w 0x173c27e4aff87c6 0x10742204b018b86 0x15440ab84f89607 0x13d627a8440960b) (w 0x28628e80a10a3d 0x248a583c4f309f1 0x31c4cd4b0989e6 0x2c2e1a4843a9337)) (q (w 0x282586c20b0b35 0x1922587c5f909e6 0x205c3004b118ace 0x22ea40bc5e50a9a) (w 0x178c3004b138bee 0x234e16b88d2962b 0x2c5e09489bd0645 0x2c2a58cc4531311)))))) (q (q (q (q (q (w 0x126c31d4b0b88a6 0x2c7620385b29637 0x2c7e23c84a909b1 0x2c861628a6d0625) (w 0x10aa591c40709d5 0x24d222fc45d08be 0x10b2592c3330662 0x2c9e19783330176)) (q (w 0x1782594c0b50859 0x2cb62f28b2b89e6 0xafc597c0b31271 0x2cce0b282889663) (w 0x279a59ac11901d1 0x46426e4b37858e 0x2cee05980e89673 0x4940744b3d8232))) (q (q (w 0x2d061758780967f 0x170248ac9150c95 0x15f432b4b43849a 0x195c103810e968b) (w 0x2d262f8843c968f 0x13925a5c5eb0c71 0xd7c28e4b4d8256 0x2d462fd8581169f)) (q (w 0x15d43284b5389e6 0xcc44554b558bf6 0x17ac31a4b578666 0x130432b4b598a9a) (w 0x9825aec57b16b7 0x56a5afc0c1057e 0xcc451e4b6183b6 0xa341394a3d866a)))) (q (q (q (w 0x131432b4b6382a6 0x2d9e264865696cb 0xb6c31b4b698af6 0x2dae2ad85eb0c32) (w 0x19625b6c67b0291 0xd2427d4b6f89e6 0x2dce592877696e3 0x2b625bac0a5167d)) (q (w 0xa4c3034b778c32 0x2dee05d87fa96f3 0x18ea593cb270ee5 0x35c2284b7d8ab2) (w 0x2e06175830c96ff 0xc425c1c1190ff5 0x179456d4b85843a 0x2e26306883c970f))) (q (q (w 0x2dfe199833116fd 0x10ea5c5c2eb0ff9 0x153427c4b8d8932 0x2e462fc88f0971f) (w 0x282a5c9c15304f1 0x17342e8863904da 0x126c2f185ff0c0e 0x282e13584f884db)) (q (w 0x2e56002800b0191 0x2b563288ad50ca9 0x129c2284b978bee 0x2e66147860688a3) (w 0x13da5cdc0d7050d 0x9042d84b9d8692 0x2e7e06b80ec8483 0x22225d0c4af1711))))) (q (q (q (q (w 0x11c407a4ba38be2 0x45c18644718c3a 0x21f25d3c2c7174b 0xffc272446d88da) (w 0x2ea62b18a1290fb 0x16ca5d5c4c509d1 0x2d44ab4bad847e 0x2ec608d8312975f)) (q (w 0x157a558c54d1561 0x107c5d14bb383c2 0x2ede27984fc976b 0xc2a4f6c5eb13d9) (w 0x187c2394bb985d6 0xf5432b4bbb897a 0x10745dd4bbd87a6 0x203e157880e9777))) (q (q (w 0xdea5dfc35f06f5 0x175c31a4bc18692 0xecc1db84391787 0x9344c943b38bda) (w 0x2f1e1628918978b 0x2f2612682eb050d 0x77c2af4bcb81ae 0x2cb62fc8b2c979b)) (q (w 0x13725e7c25d0529 0x17445d14bd188ea 0x2f5630c89ec97a7 0x2f5e2f4828f0c01) (w 0x16aa5ecc3f50b61 0x2f762d98bdb87aa 0x13da5efc2af0619 0x2f8e1a48be189e6)))) (q (q (q (w 0x464077889309b9 0x2f962bf85aa9127 0x16ba5f3c11f1169 0x49c3c04be9977a) (w 0x2fae2ed84f68f03 0x176c27e8b6109ed 0x101c1c24bed8b92 0x129c1f184e897df)) (q (w 0x18642a6863497e3 0x17b421c4bf38bd6 0x126c4044bf58936 0x26d62f289b497ef) (w 0x2425fcc1d902b5 0x201414440918252 0x2400986bc97f7 0x22f25fec7a1001e))) (q (q (w 0x2b8414482e5012a 0x95c13a48bd850a 0x8a44214ae182a6 0xf6402583669087) (w 0x14725ffc37b070a 0x11741c74c018bf6 0xbc44294c038762 0x11544154c0585de)) (q (w 0x302606b85ca980f 0x75c605c03702b5 0x18d42ea84f91246 0x2e4a606c54d1096) (w 0x120c4a54b93814a 0x26604c809a981f 0x272204dc2a701e9 0x3a153c5d70ba2))))))) (q (q (q (q (q (q (w 0x277a608c3f307fe 0x277e2ed85c90bae 0x201606b8805050d 0x18d40ef82a3037d) (w 0x245634c138c72 0x1bc41304ac78fae 0x30562ae84fe8de3 0x18c241cc4991071)) (q (w 0xf7c2c44c178396 0x305c12f4c19840e 0x10c2264c178596 0x172a60dc0db0512) (w 0xcfc27d4c1d895e 0x308625789c0983f 0x542611c4751129 0x3ba0a8c5f5018e))) (q (q (w 0x45c0744c2580ae 0x30a61a48440984f 0x1b7241bc8370895 0x2a242b783f10d72) (w 0x136c26c83a90c92 0x9e22b7c4af024a 0xb6442846dd8bbe 0x4d409988cc90a3)) (q (w 0x4d60ab88a08267 0x25da466c5db0cb1 0x30b62ba8c2b8bf6 0x11d42a182af0c79) (w 0x49c26e85a10626 0x195a093c22307da 0x30c62b08c2f894e 0x3082619c0570319)))) (q (q (q (w 0x12bc3244c218c1a 0x35c60e4c358c1a 0x4ce0998710986f 0x1442388c5fb0ca9) (w 0x5cc5594c398a5a 0x2a9620f8aa49567 0xa342f982d115c1 0x30f608a80ee9877)) (q (w 0x30fe1a485f10881 0x2b6a5ecc57b17b1 0x2fea620c5e708ae 0x15d45744c4381ae) (w 0x233e23a88ce988b 0x2292623c481149d 0x15f45064c49855e 0x31361e984ec9897))) (q (q (w 0x13b2627c4af11d5 0x22aa628c40708a6 0x314e54483c50b6e 0x15d430085c715d1) (w 0x16cc1ea858c98ab 0x10142d94c578b56 0x126c58c4c598aa6 0xcd409b4c5b8bda)) (q (w 0xcd61e08bb2826f 0x2f5a1e0c5e31075 0x17ec62a4bb38bee 0x1c6e229871a98ab) (w 0x2ae2537c24314dd 0x17e40504ab98bf6 0x2c662f88b188143 0x19521d9c3b50765))))) (q (q (q (q (w 0x17ac5584c5d8bee 0x290e2fa8a429563 0x2b82601c5331805 0x18645204ae18be6) (w 0x28ae2998a2a9483 0x3032555c5fb1555 0x4845c24c0d8bca 0x2ad62f78ab4970b)) (q (w 0x2b2a557c391155d 0x4644b14c5f8436 0x14842e7852498c3 0x14962fb88f68a43) (w 0x2aaa136c45504d9 0x12343f94aab872e 0x1cec03687008fe7 0x1cec033878e98c7))) (q (q (w 0x11dc240838e98cb 0x4cc0588a4488ef 0x29f42eb84f4948b 0x2a3227ac6390c76) (w 0x4cc32e4a7d8026 0x2a3611d85b28cbb 0x292c31a4c678aaa 0x2a5c5bb8a2098d3)) (q (w 0x129c25787710bee 0x30245bbc7690e16 0x206c3b084590ec6 0x5945fd4c6b8bfa) (w 0x17fc2fc876518db 0x178c2fe87271036 0x9b43b18b77084a 0x2bb2136c76101ae)))) (q (q (q (w 0x2512136c26d0522 0x101c1c184eb00ae 0xd542538b770ec6 0x2d463589350b96) (w 0x9b43af80d70826 0x344226426d8ec2 0x101c27443838836 0xa7c150828496ef)) (q (w 0x79c49f851098d7 0x35c075493f83d2 0x31c630c871098df 0xb762aa82dd0c75) (w 0x31ce203845309c5 0x12e263ac0d10895 0x2b2263bc68d0d92 0xdac21e4ac9818e))) (q (q (w 0x10a263ccac90882 0x19ac32e838f08fa 0x9541444c7b8266 0x18942144c7d81b2) (w 0x70c0a54c7f891a 0x320e33c814a9903 0x196a642c48b0e05 0x4c00a4c878b06)) (q (w 0x5637e800f0012 0x2c42626cc4d09cd 0x13042744b118b6e 0xbf44e44c8987e6) (w 0x2b9e0908ae69393 0x322e30984b30c91 0x192a646c12b0211 0x1ad41ae4c8f9002)))))) (q (q (q (q (q (w 0x12cc25a88528d6b 0x93c31f4c918266 0x171c2ed84409927 0x136c1d484d8992b) (w 0xe560998394992f 0x1c324e7c133139d 0x4cc43c470d8266 0x197e099865e90f3)) (q (w 0x1982001c1330005 0x4cc3cb46618266 0x19ae099866a8f2f 0x1402331c1330cc5) (w 0x4cc34945018266 0x1a5609986948d27 0x199a347c1330d1d 0x4cc33446678266))) (q (q (w 0x6be09981ae8cd3 0x2a72429c13310a5 0x4cc53c4a9d8266 0x295e0998a5694f3) (w 0x2b8a50dc1331435 0x4cc45e4ae38266 0x30160998c04917b 0x5ba099c1330de1)) (q (w 0x1eb2378c5010d0e 0x14043494c9996de 0x1b6633186d89937 0x16b264ec5d11311) (w 0x19ba64fc1db039e 0x19f2337c0630cbe 0x22e2650c1490a02 0x17e43e94ca38bee)))) (q (q (q (w 0x3c3704ca58bee 0x329e3df80130012 0x32a62a984010b51 0x2a72655c66b071d) (w 0x32b6186831305ca 0x1442657c11f156d 0x594658c2890b7a 0x5ac17888b69967)) (q (w 0x32de2a685b2996b 0x1b7a625cc4b12ed 0x11bc07a46df8276 0x846504cb98146) (w 0x22da650c25f04c2 0x30144298a1303de 0xb2c15c848d08fa 0x19241e3859883df))) (q (q (w 0x12a435d4cbb8ace 0x3044c04cbd895a 0xa41be4981891e 0x110265fc34b0876) (w 0x2e6a660c5f5018e 0x8fc39b4b9b849a 0x101c2d44cc38fae 0x283a662c53b0a7a)) (q (w 0x1ec2507c53b0a82 0x120c2154cc79736 0x120c31d87de9993 0x2e72665c53b08ea) (w 0x2e7629f853b0be2 0x1f5a666c4af04f9 0x331a667c6fd0486 0xc5c5074cd185c6))))) (q (q (q (q (w 0x147c02a851c99a7 0x335e29f853d19ab 0x9dc2f0809d0d49 0x17cc29f85410f26) (w 0x1d4418b831919ae 0x2944df409d99a2 0x1aec357835c8d4b 0x1f7c20986a48f27)) (q (w 0x170c31b82770f62 0xc6429d8541013a 0x1e846688751062e 0x57428f409d973a) (w 0xb8c29f853d050a 0x27604e824b0ba6 0x14ec2a085ef0c6d 0x1a960b28284862f))) (q (q (w 0x1a92668c165031d 0x178c31b46a5849a 0x14a42968cc299b3 0x266609189989987) (w 0x63c2b18061199d 0xbf43f181651426 0x2743e582e30416 0x2ea43eb823f0e6e)) (q (w 0x1f2c17182fd0fc6 0x330c66987df013a 0x3362667c09d0f96 0x1d42669c53b0a82) (w 0x14ec27c8153198e 0x1f6c2f282e30a7e 0x50427c4cd9999e 0x179429f853b0316)))) (q (q (q (w 0x248a66dc52b02ca 0x1f5c2d4860706e6 0x1f6c66c873719b6 0xc6404e87cb199e) (w 0x14fc29d853d0416 0xa3c1b98606813b 0x248c27c85a91816 0x14ec29e81b50bca)) (q (w 0x2b4c27c4ccf8a7e 0x1cdc29f853b0416 0x2b4e66787db1986 0x2422667c0bb01d5) (w 0x33141f18ca70906 0xe741cb853d0b52 0x1e843ef853b0742 0x5456985f10bd6))) (q (q (w 0xe841ce83970486 0x1a2e34583ee95a7 0x22541578129064d 0x129c60487b0998b) (w 0x120c66287e30cae 0x18d2662c7a10a7a 0x33143ef85eb0942 0xe841cb8541099a)) (q (w 0x14f45b24cc58a76 0xb643fb875099b3 0xe5c2524cdb855e 0x2fc432444a58742) (w 0x1f8c2b1860d0b3e 0x336c3ef84a519b2 0x33143df812f064e 0x236a5f8c7a10a56))))))))) (q (q (q (q (q (q (q (q (w 0x202c64584290046 0x158c3c285310826 0xf1c27484751542 0x19242a283e3094e) (w 0x158c30689ff0b3e 0xe741cb8cd90fc6 0x1cdc3eb852b0742 0x16c1ad4cc58f42)) (q (w 0x1abc0b0818f0a2a 0xf942558ac110a6 0x19242a28547053e 0x27fc44a8c350b3e) (w 0x14c42b1860d1752 0x31ea0b0c52b0f0a 0x36c1f484290046 0x1fc4405816518fa))) (q (q (w 0x1ec42e584d70826 0x5843f18657094e 0x1f7c6628ca71996 0x2fc4190831d141e) (w 0xe5c29e820b0f42 0x1e1429883a1073a 0x6ec0da8249013a 0x58639b8ad30fae)) (q (w 0x14fc29d834909fd 0x14ac56847f18be2 0x2fc622984ea95a3 0x5843f8814115a1) (w 0x1cdc56987d70416 0x1fc661a87b082c3 0x243a568c54710a5 0x331606b8ad382ca)))) (q (q (q (w 0x33663f185f70ca5 0x334a57fc35515fd 0x336e0dd87df138a 0x10ba66ec6470515) (w 0x1f7c3fb80bb03de 0x1964507833f0f42 0x158c41983e709f6 0x1e1429f853b0a62)) (q (w 0x194c2e184f883df 0x1d443ed81ef0fc6 0x664146831d0526 0x14ec29e85410416) (w 0x8f400a809d0a7e 0x1f5c1cb83a1073a 0xc5a0ccc161047e 0x7be0dd87df138a))) (q (q (w 0x172c18bcb9d0f41 0x195c25387b101ae 0x29461f4cdf8a7a 0x337a671c0e919c3) (w 0xabc5974cdf813a 0x2cc4598260965f 0x18dc15789c50ea2 0x1f7c29d81bb0a82)) (q (w 0x1f5c3ef85630bd6 0x337c3f18161047e 0x1aec02186629167 0x11841f385110a1e) (w 0x16f4128807300e2 0x98408381031066 0x11d43a880b3022a 0x18dc31a82af138a))))) (q (q (q (q (w 0x14ec29881bb0a82 0x22cc2f587df0f0a 0xe7411e80150416 0x1f7c2b183970742) (w 0x58411f87d71986 0x1282038ccdf0fc6 0xe841cb845908ae 0x178c31a860700e7)) (q (w 0x15043ef80710fb6 0x329a038c1990a76 0xe5c30384590fe2 0x40e2b183a1073a) (w 0x2e7409684a509d1 0x129c1f183ed0f7e 0x189c2b189c11066 0x1f8c08187db0c1a))) (q (q (w 0x8fc3eb819919be 0xe841ce823d002a 0x1c41058161072e 0x1c61f6859e802b) (w 0x40e06b8973062d 0x3720b0c5fb0ca5 0x6ec0bc823d010a 0x43a042c09d073a)) (q (w 0x4b4042804d00a2 0x14840ae8bfb094e 0x1ec406b810306aa 0x14f404e80150f96) (w 0x3761aa8520810b 0x35c5fd844f02ba 0x21465384af0333 0xe5c1ce83a10f62)))) (q (q (q (w 0x543e581610fc6 0x562a0853d013a 0x63a042c141183d 0x19ac35a409d80c2) (w 0x11f4241868a872f 0x40a1f3c7850a62 0x335c0bc410386aa 0x1ec4081851c88c3)) (q (w 0x13da081c53d0a7e 0x6d4252c4f91816 0x1702345c53f0a76 0x13446546b58c8a) (w 0x16a23f8c00b00a2 0x20ce3df840d881a 0x147a459c42b0f41 0x14f429f846188c2))) (q (q (w 0xb1c18548cb8376 0x103260fc2eb12e7 0x91c206c53d0a76 0x6ec0da8015048a) (w 0x1fd4176856e9987 0x1ec425788ab0b6e 0x232c2fd87e306aa 0x91c2c780870a06)) (q (w 0x1da40dd81b5048a 0x21e66187bf002a 0xc0c0bc84cb0fe1 0x6f429e85211802) (w 0x330c29f83a1073a 0x22ba1cec0150376 0xe72265c4af01ae 0xf1c6554087810e)))))) (q (q (q (q (q (w 0x15042f68634873b 0x14ec46a456f8a76 0x47c18847f18a7e 0x25ca465c2eb1157) (w 0x22e432d87df05c6 0x82c29e85410bf6 0x42a46ac0150ed2 0x44c0668273110a)) (q (w 0x2ee4188828b055e 0x23543f1830305d6 0x6ec0ae81970326 0x21c10583a1037a) (w 0x24d2085c0150ed2 0x1fc20c9c0d71472 0x14f4085851f0b86 0xc2a043c0870a7e))) (q (q (w 0x543b4820b057e 0x1f8c2fd865a8217 0x14f42a082e305d6 0x21c0858750832f) (w 0x21e00a8769032e 0x2182085c0770111 0x65e2fd87e305d6 0x14820dec8b10fc5)) (q (w 0x30040de43038a7a 0x14fc29e830302ba 0x21c25380150ed2 0x6f428d8102837b) (w 0x40c0cb851e8207 0x129c0de83550f62 0x1da429f853d010e 0x50444f4087802a)))) (q (q (q (w 0x1e844c087de8207 0x40c27c85f10bd6 0x1da429f853b057e 0x17cc3f84103802a) (w 0x40e0818751032f 0x20ca0dec4c50ca1 0x91c122853b0a7a 0x5408181bb036a)) (q (w 0x1da410588ca8607 0x2742181c303002a 0xc4a1d0c35901b6 0x1a3c28dc1250392) (w 0xb9417483a10cc6 0x14c43d88c7d1156 0x21c3e5820b0f0a 0x63c00e80150ed2))) (q (q (w 0x1cdc296820b0316 0x10343df80870f96 0x6d40818245048e 0x1f2c0b280150376) (w 0x21e0818737010e 0x16a425383e312a9 0x21c3ed85f70ca2 0xc0c3f1840d0f7e)) (q (w 0x6d40818245048e 0x14ec0dd853d0a82 0x18aa00ac0150ed2 0x2d92043c60f08fa) (w 0x45c188410385c6 0x170c2e98274836b 0xc0e1a4837c848b 0x1da2206c5e50d15))))) (q (q (q (q (w 0x137c18a87bf11d6 0x22e432985ff094e 0x11d4669853d0bee 0x178c2a0853b0c6a) (w 0x11862fc84608fe3 0x178c66d82930d15 0x2f7c669468b8fbe 0x1f8c345876905d6)) (q (w 0x1da408b87df0fe2 0x14f4230468b8d16 0x10320ddc53f0376 0x3362206c28f0526) (w 0x14f42a082e305d6 0xa443a88cc708c3 0x22aa3f8c40d0ed2 0x17dc0de4833843e))) (q (q (w 0x1f8a0dec53d0a82 0x20cc3df81bd1752 0x1fc439b81bb0f96 0x1a2c206876908c2) (w 0x14f400a85ab0fae 0x183431641bb8a76 0x178c0398634837b 0x181c29d85410fbe)) (q (w 0x30843d840738376 0x1f2c47b85f70fc6 0x16ac3eb853f0142 0x6ec29d853d002a) (w 0x6ec50a407380e6 0x10a2039c0730f7e 0xb0444f41bb8826 0x118614f8852881b)))) (q (q (q (w 0x14ec29e80150b55 0x1fc61718b9a8d17 0x1a3a345c68b0fad 0xcc0ad47d79436) (w 0x218615782609067 0x22160a088210f41 0x1922458c0cf01d1 0x23222b5c4b10ad6)) (q (w 0xb9c54a48c9824a 0x235608b88989197 0x1a2c39b8955843e 0x11d424d88b292e7) (w 0x16fc05985eb0c6a 0x7bc3a88a0f101e 0x7be29d85410c4e 0x203e429829f1425))) (q (q (w 0x18a4429841512d5 0x1841f348b3853e 0x11f442981c90322 0xf9e1d487850a62) (w 0x50443880e50321 0x13dc27c87b1067e 0x1e844c0c53f0a76 0xae464949d1973a)) (q (w 0x1d4405d845f10a6 0x159c3d089d10be6 0x2e742a385450ad2 0x1e1429885a10b3e) (w 0x1cc3ed868b0a5e 0x7bc4f387de93a3 0x28e612a85c0941f 0x18b423e848d08c1))))))) (q (q (q (q (q (q (w 0x19242b385930c56 0x18343c2853104fa 0x214c05a845e88c3 0x1e14298829f1843) (w 0x330e25a87b09927 0x331e2a2848d0c55 0x283a4f3cc9313cd 0x1e1429885471166)) (q (w 0x19242b3856904fa 0x1a2c0f787df0c1a 0x168414f83e69167 0x1a2c297862b0c5a) (w 0x22ca1f3c0730fb6 0x15a42b383e70a8a 0x1f7c306827d0c92 0x1efa1f3c68b03de))) (q (q (w 0xaec61048b3941e 0x151c2b488b30c52 0x1e1429885a10b3e 0x1a2c29781ef0fbe) (w 0x1da41f380730fb6 0x14c461046298f7e 0x22cc14f82f10f0a 0x1f7c2a385911426)) (q (w 0x1a2c3df876903de 0x283e247862a9167 0x1f7c30686291166 0x1efc3b483e703de) (w 0xf1c2b3859e8c53 0x22cc66386289167 0x7bc3ef860d07ce 0x1f6c29787bf0ed2)))) (q (q (q (w 0x25cc18b868b00e6 0x2ac32e43e78e6e 0x284c66189e68c53 0x83c23085930a8a) (w 0x1da40f787df042e 0x1f7c3068a0f0d16 0xc5c3df876903de 0x7be39b897307ce)) (q (w 0xbb426e8695143d 0xabc0e68ccb05ce 0x4941898311146a 0xf9e34587850a62) (w 0x10a421580b911b5 0x164432485b70c26 0x14c426b83e907ca 0x62a230c68b0f0a))) (q (q (w 0x198a3dfc191007e 0x15ba459c68f02c6 0x15be08c84d908ea 0x26024b9c4af0f61) (w 0x14bc4b187df0bd6 0x25cc34580730fb6 0x184c30a885280e7 0xfa41f285950c92)) (q (w 0x136a2cac7850a62 0x85c10785950232 0x2a52039c68b00e6 0x25cc039459585de) (w 0x1cc2b787a080e7 0x1cdc0f789730fbe 0x15be4e884dc80e7 0x1bf4509812914b1))))) (q (q (q (q (w 0x1da42b783ed0b22 0x2254157801507ce 0x56345848308c2 0x541078593101d) (w 0x225423084ab0962 0x151c3c285310906 0x5618b868b0a8a 0x183400a848b0c55)) (q (w 0x5639b81ef00e6 0xb8c0b281610f95 0x1ec406b880517f6 0x1f2a039c53d0a82) (w 0x1f8a0f7c28b02ca 0x1ce39b801500e6 0x1f8c29e82e30cad 0xf9e03984a7002a))) (q (q (w 0x1186307845d0c55 0x1ec42fd80d703dd 0x14f42a083e70ca2 0x1cc25380150fc6) (w 0x11e450f40158e6e 0x19aa039c4d909b6 0x214a0f7c0d101aa 0x86c18543e7838a)) (q (w 0x287c26d4531858a 0x150619f88708a7b 0x1d422b7c1411041 0x17ac5ce84f9110a) (w 0x5429f853b032e 0x122c4b240158fbe 0x14ee50d8286832f 0x35c020803f1249)))) (q (q (q (w 0x185620484e88a7f 0xc5c3d889af0029 0x18ac1d48598802b 0xb9c34943178a8a) (w 0x104c63f468b85da 0x1cde2da85108dfb 0x2b0a3a8c5631382 0xb8c6174769890e)) (q (w 0x1e8606d86628f0b 0xe823d8cb6d0d1d 0x7cc28843a182da 0x5fc12f47cb83d6) (w 0x23823edc30b116e 0x4223efcb5f0b7e 0x35407547e3809e 0xf1c2cf480f80b6))) (q (q (w 0xb0c3454885879e 0x940c849738626 0x27461e689dc9303 0xd9a4f3c4b50892) (w 0xdfc04783db00f2 0x3a40f7847680f3 0x104c21584d1095a 0x11de02d80ea87b7)) (q (w 0x16c22680430319 0x1a741794a0f81aa 0x2a5617e8c7094b3 0xdfa561c32f0cb9) (w 0x236c3de86fb0812 0x15c02f806109a2 0x3ac07483550796 0xcbc1d680d7089a)))))) (q (q (q (q (q (w 0x10ac216845f067e 0x1702197cc090826 0xbac32546fb8a16 0x634640818e96db) (w 0xcbe05a832e973b 0x3ac1e5801f11b5 0x7c07748db889a 0x10b421583db09a2)) (q (w 0x117c46d43db8826 0x10ac21683ad0b96 0x308606b88db8826 0x323c617c50d0515) (w 0x1b2425c82eb18e3 0x1b261e58661072e 0x25ce54e89730621 0x1d0c3a780b507b5))) (q (q (w 0xc044bb43db9812 0xdea640c5fb0b06 0x52c0c54c93880e 0xb644254cc383d6) (w 0x332e16c832c998f 0x2602669c21f1449 0x840c84981803e 0x14dc2e04cd78036)) (q (w 0x19f45ce4cd98a72 0xbbc5404b9d8a02 0x9340a1813099b7 0x15d42798c0099bf) (w 0x4de09b85c099cb 0x339e10b820f0d1d 0x13fa674c54d09f5 0x7c2675c5eb0c66)))) (q (q (q (w 0x17ec4e44ced828e 0x1d2c41387c499df 0x2a143a74cf18f8e 0x33ce2dc862a950b) (w 0x33d615785c512b9 0x212a2e2c2af0b89 0x215267ac54d19ea 0x173c50c88b90546)) (q (w 0x33a427b813903ae 0x18644f6854d0bd6 0xc45fc4855802a 0x21e643c85108063) (w 0x2fe60a182c904c9 0x58204bc0d9012d 0x13cc54d4cf78aea 0x158c09b4a9b8bf6))) (q (q (w 0x1aac33e41378c86 0x19f62ea84f68c87 0x1aae2fd85831171 0x1d643a68a9b0ea5) (w 0x33ee10f85a099f3 0x195a67ec16506b9 0x144c2b085bd118e 0x2a6a463c16513a6)) (q (w 0x17ac5f04cff82ba 0xbda680c74d1026 0x540df42f7802a 0x21fe00a887e837f) (w 0x1ba217ac01505e9 0x5445f46e9802a 0x251e00a8946917f 0x2792417c015105d))))) (q (q (q (q (w 0x5450349e5802a 0x283600a8a0c940f 0x2882461c0151185 0x544dc4a21802a) (w 0x2600a80089373 0x21924ddc0151375 0x544de4865802a 0x3e00a800e937b)) (q (w 0x1d72009c0150025 0x5455a475d802a 0x2a9e00a8aa6956b 0x8e2104c0150411) (w 0x545004239802a 0x2c5e00a8b169403 0x210a609c0151825 0x546084843802a))) (q (q (w 0x29f600a8a7c9823 0x312a36fc0150dbd 0x2a543a64015802a 0x170254ac7410eb2) (w 0x296c3ee427f84fe 0xc8e10583229897 0x31da681c0090dc5 0x123c52d4d058796)) (q (w 0x342617486929a0f 0x2a746568311058a 0x34366028c769a17 0x1d8a687ca950ead) (w 0x4c3624cf199e2 0xfcc60880091a23 0x3c36d4d1387fe 0x210a68ac0090026)))) (q (q (q (w 0xbf4195832705a2 0x8fc50e8a069a2f 0x346616b82f6940f 0x340a68dc55105ed) (w 0x13ea68ec013001e 0x210a68fc14f0aa2 0x9cc13b86e904ae 0x1ba62f782d9158a)) (q (w 0x3486004801309e1 0x348e6658c3b1085 0x2d12692cad91441 0x34a64618d278602) (w 0x20ea695c301037d 0x170c4204d2d8ab6 0x95c42b865a9083 0x3c68848578bb2))) (q (q (w 0xaf43494d118012 0x4e413c42b18562 0x5c40d14d2f827a 0x195c60c810e9a63) (w 0x28840df85fb05fe 0x2d1e1808b469a67 0x1d4a69ac3010cad 0xc046434d378176)) (q (w 0x1f45634c878bf6 0x2d1e5a38d329a73 0xc32412cd291049 0x54c5db4d29856a) (w 0x236a69dc5f31a67 0x16407648db816a 0x8ac11a81be80b3 0x194269fc1a11a7b)))))))) (q (q (q (q (q (q (q (w 0x35061b383d707b2 0x18dc2d981fd1185 0x17bc2a984011952 0x131c26486be9a87) (w 0x351e2ac86be9a8b 0x35262f788c30c71 0x1f026a5c3b706fd 0x34826a6c61916b2)) (q (w 0x8441884d21801e 0x7ac0b74d4f85d2 0x7bc1e2838e9aa3 0x2e426d8a35192e) (w 0x37e19884af01be 0x308251ac0a516c5 0x2ffc4f44b6396e6 0x2d45b14d53847e))) (q (q (w 0x30ec42181a696c7 0x18740df4d5582a6 0x8ce11982f49aaf 0x35662f78ac51a45) (w 0x356e05580b90cd5 0x13a26aec5690c95 0x17ac33e4d5f87f2 0x5226b0cb590a9a)) (q (w 0xc8c5124d638392 0x281c52a87d5055e 0x1d9c146812d1a46 0x12bc17182eb0f7a) (w 0x14e438c86490c96 0xcbc5b187350a6a 0x10b2191cb630e9e 0x8c32e4a559726)))) (q (q (q (w 0x12e435b86c08cbb 0x166411184cf07de 0x14cc41287d5144a 0xe341c4838b0e32) (w 0x11d425387e10a6a 0x197425cc80b0717 0x26bc3ee85ef14aa 0xcbc39a87830712)) (q (w 0x95412583230e9e 0x2d8c29b85390b82 0x17cc52a465d8826 0x18ac2138c6e8d6f) (w 0x109e5b185390a66 0x321c21588c3138d 0x1f7430c85ef0716 0xd6402087c9084e))) (q (q (w 0x1c6432e80db089a 0x1adc25383230fc2 0x14dc29c85c10496 0x1d3c209832f0e6a) (w 0x2654374438b96c6 0x2a143ee842788ea 0x104c1c587671a0e 0x1f843a7832f0e6a)) (q (w 0x1ffa1c5cb630646 0x1b2232ec0a50be6 0x10b4075853f003e 0x18ac15784830cba) (w 0x1e0c1c685330c5a 0x24dc06b828d0ece 0x92c19787350e9e 0x14e41c585c104aa))))) (q (q (q (q (w 0xe365b185370826 0xe343ee80b50971 0xe2c14687670646 0x2d8c19787350e9e) (w 0x104c5a143239812 0x2d8c29b8539065f 0x93466c43238646 0x172c06f84488717)) (q (w 0x120c4bf40df8826 0x12e660c810c871b 0x22822e0cc1d0e95 0x15e428f465d829e) (w 0x1b06261872a8d6f 0x16ba3ffc4c31abd 0x230c319822b0afe 0x25d620989749017))) (q (q (w 0x2b844fa88a1037d 0x68c0d381f71186 0x6fc6328d30932b 0x228412c8035066e) (w 0x9cc4fa827509fa 0x54c38f817d15c2 0x271e3318cbc806b 0x21be0a9886f1329)) (q (w 0x18124cac1fd0a41 0x70c2cd4a258bf2 0x2b862fb886a94ab 0x3b25c9c12512d1) (w 0xd5c2274c198a7e 0xd1c5e64c87895a 0x5ac2884d0789f2 0x15145684d238aca)))) (q (q (q (w 0x6ee24181ba95a3 0x129c62ec2fd18b9 0x357e2f188689a63 0x1f8a57ec2eb15f9) (w 0xf242cd405380a6 0x44c3fd47e38b42 0x359e1fc880a9acb 0x35a62c085fb1171)) (q (w 0x35ae2a7834709f5 0x9126b6c4650941 0x127468e4d6f82a6 0x156c17a4d71892a) (w 0x2baa6b9c637064e 0xd9a496c2c1125a 0xf461c0838507a2 0x218a575c5610a41))) (q (q (w 0x7dc0bd4d75804a 0x35e60f58a569aef 0x12e26bdc121132d 0x101427644b98bf6) (w 0x35fe15787f69afb 0x27226c0c4010b65 0x1cac30f846d0972 0x139c27583b5177a)) (q (w 0xbf42628657025a 0x272622c8b228973 0x2c8e02b835506fd 0x35e26c1c3070ff5) (w 0x4ec0cf4d858596 0x44c1934d878272 0x72452b4d8985c6 0x32aa6c5c28903d6)))))) (q (q (q (q (q (w 0x2baa655c35906ae 0x184c4e04aeb86aa 0x88c57d4d8d8966 0x34261728d089b1f) (w 0x15641a3867d0c69 0x74132467d8bd6 0x1c0408a8b7a9b23 0x1f0c09684a70c2a)) (q (w 0x292e05d84131496 0x20726c9c06d034d 0x8cc1934d95855e 0x129c3f886548467) (w 0x365e30c85f70b96 0x237c23a8d7f0c71 0x8cc1964d998826 0xabc6c48b9a8467))) (q (q (w 0x4b41194d898ff6 0x337e0a38cde8467 0xbda6cdc1f910c9 0x132445c4d9d96d6) (w 0x194c1ee88ba9b3f 0xa942f04da18c32 0x6fc23284670caa 0x290431c855b0d7e)) (q (w 0x186438585e31076 0x1b9417a42a58bee 0x24ca372cccb064e 0x48c4ab49338246) (w 0x20840c080ea9997 0x2ec06b824d0512 0x369622c87309b47 0x248c27c82db1815)))) (q (q (q (w 0x44c6b94da793da 0x35ce06b80a501d2 0x200c5788d7109cd 0x4b422c8d7193b2) (w 0x57c0a18a569b53 0xa2414387f71042 0x1c326d5c0d7049a 0x35c6cb470d97f2)) (q (w 0x28526d6c73f1b2f 0x34b45104daf851e 0x36c645d83011186 0xbda6d9c5770a41) (w 0x36ac6d64db58aaa 0x178c3008293186e 0x35c69885ca9b57 0x30dc6d587590c32))) (q (q (w 0x23843a04d3197ae 0x16042c182a51186 0x1c2c20984f3161e 0x21ac6cb8740854b) (w 0x1d0405d8c6891c3 0x14ac3b5826d0a9a 0xa943b288e10e4e 0x34c461b87710c32)) (q (w 0xa9619185e30826 0x36946d184590e95 0x18041498bd70bfe 0x2082470c5e3054a) (w 0x1d8a0c1c9110306 0xa942ff88e108b2 0x155417a42a58bc6 0x1d2a2aac637064a))))) (q (q (q (q (w 0x30dc65248e1942a 0x1d346d187329223 0x1eec50a828f0526 0x369a488c5f91222) (w 0x14ac0c187531026 0x173c2e685e30c4e 0x31a6149828f1222 0xa2432285051685)) (q (w 0x35c12685cb1736 0xa4c634873f0e4a 0x24442fb8413051e 0xf6e1ed88e08a0b) (w 0x302422c84af0f81 0xf6c16c89ed0fd2 0x60c30385f70b9a 0x60e28289110a56))) (q (q (w 0x2ec1268d8904c1 0xf6e19182a50a0a 0x1c9416c8d7304ed 0x174c2e685e30e0e) (w 0x1d6422c85c09223 0x214406b86070bee 0x17062e985e31222 0xc8c282818307b6)) (q (w 0x9b43b54183854a 0x9b60be852b052a 0x1c9c1488d990e81 0x173419185e304da) (w 0xa940c185f90eca 0x285460e876284db 0x60c3b880d704da 0x1d3a0c1c2a50bee)))) (q (q (q (w 0x17e45eb826d8716 0xa3c13642a58826 0x27b43ea43db8826 0x1d3c2e082d90a56) (w 0xf6c30085cd065e 0x14dc3b382a50f92 0x178c19181830a72 0xef4232872a8307)) (q (w 0x160c506883b103a 0xbdc45d8c2b1b42 0x17ec2f5871f16d6 0xcbe0fb8520854b) (w 0x15d46168db50b55 0xa943f643db9402 0xd340ac84fc854b 0xd1c5ee8a7c8a0b))) (q (q (w 0x13e427b861b0472 0x214655882388b83 0x4fc488c5eb171d 0x15e443b4a7d8272) (w 0x17542e048778472 0x15342f589ed1562 0x1cfc29787e88b83 0x28342c18c2a9687)) (q (w 0x160c28f4b8f9b3a 0x283411c885c97bb 0x1f342a689ed05a6 0x217630c87170a5e) (w 0x30763a9852f0e49 0x197442186df033d 0x30ae2798c3b02a6 0x1c5c29785c10f99))))))) (q (q (q (q (q (q (w 0x1f4c42e873298d3 0x1ccc29787cc90bb 0x14ac2e087e49a63 0x5943a84d738e3e) (w 0x1c1c2e087389b13 0x36664b0881e9b2f 0xc9a6d2c25d0531 0x292a6cccd990fe2)) (q (w 0x369e06b85cb095e 0x256c5254dab8306 0x1f3c6d582a49497 0x249c4ca42a58306) (w 0x22404f8a26932b 0x92403e810f021a 0x1dc1af83f3132a 0xca424a849d0e56))) (q (q (w 0x186c1f9872a944f 0x289c42f867d09d2 0x2e0c3e18c09094e 0x4d438f85c102fa) (w 0xbd42798505016a 0x13cc09a80b51aca 0x21643e781830e3e 0x19f60c182a50eaa)) (q (w 0x1cec01ac28d0069 0xa9442c87550cfa 0x18461e42a58306 0x2e3c6d387ec8cfb) (w 0x1c7c15282d90eaa 0x3662152c1830f9e 0x60c3aa817d0532 0x1f942b18cb0944f)))) (q (q (q (w 0x1c7c06b81650b82 0x24aa6b9c1831ae6 0x35cc3f6882708ea 0x1d52513c183144e) (w 0x302201ac859006a 0xd420980bb1496 0xa940c18a270e76 0xa962038cb6806b)) (q (w 0x1d5242cc0d50e19 0xd40c182d91afe 0x289e2e087c0806b 0x14bc525ca7d0e39) (w 0x14bc2e0875294fb 0x29f42e04cb794fa 0x125469c4d738646 0x7ec4328249093a))) (q (q (w 0x92456e810a83f7 0x217c4ca8521093a 0x11c41b1804700a2 0x434087809f0d9a) (w 0x141417a832903f6 0x35cc2798135025a 0x129c296817d18d2 0x19046d18cb70bde)) (q (w 0x29f460484af144e 0x22ea028c3230a5e 0x1fa4085c5fb1b3a 0x129c028885d0b82) (w 0x14b4297817d1812 0x1d4a028c32314fa 0x28346bf874d10ee 0x29f402882d305b2))))) (q (q (q (q (w 0x146191852f0a5a 0x7ee4108d630fed 0x9261468c2b0fa5 0xca417a84071101) (w 0x365c513823f025a 0x11c660484af00a2 0x21c41a0867903f5 0xbc41778d0d0cce)) (q (w 0x1fdc4108b9b0392 0x8cc1468d370ea6 0x1f5439c87890f82 0x12d4257805108e2) (w 0x3082119cc090966 0x9b62098b2504da 0x1cd446d4341816a 0x308461587c888e3))) (q (q (w 0x2c94238828d146a 0x8cc294834101ae 0x13f2119c0510646 0x4e405a85eb0a82) (w 0xa345624471827e 0x8ce23882328a83 0x1fdc4108d8b1735 0x1f82238c24d01ae)) (q (w 0x343a085c7c90216 0x129c313810b08e2 0x1f5423887528217 0xc8c2e0810b0a52) (w 0x42e01a82331812 0x42c38c84710e11 0x34c2085c0350466 0x163c2948d9d0e22)))) (q (q (q (w 0x11c639f8d970c32 0x9263f485290491 0x17041248427104d 0xc8c2098471051a) (w 0x15043834249894e 0x8cc08585ef0492 0xd601a80511812 0xd601a82d90681)) (q (w 0x33d2028c0bb04d9 0xd7c6d9410b88ea 0xd402887408467 0x446066811080a3) (w 0x17ec0df86df17b9 0x9b61a388d08493 0x1afc2bc83f50b51 0x27b4558861b037e))) (q (q (w 0xcba1a0c54d0e16 0x15e42d485ab06d2 0x13dc1a383411186 0x14b43b284f3026a) (w 0xcbe2a685ef0e16 0x16cc53583751a7d 0x230c16a822b0b56 0x33a427c85d513da)) (q (w 0x1534197872702a6 0xd43b683230e16 0x8ae02885ef0306 0x1d94699833f1651) (w 0x1dac29785290e4e 0x104c02885ef0456 0x60c01a876d0646 0x14617f81be806b)))))) (q (q (q (q (q (w 0x16aa0c1c577169d 0x15fc2d4422b83ee 0x8ae101822a865f 0x13e41b981cf0b65) (w 0x75c27c4341894a 0x17342e789ed094a 0x248a1b4c54d0bd6 0x73c27c43418682)) (q (w 0x5745754375894a 0x192417389ce884f 0xbfc69544718c9a 0x19361fb80888a83) (w 0x242a36fc58912ed 0x130c27147198bf2 0x1404158485d87e6 0x21c63c586388563))) (q (q (w 0x129243bc4c71a41 0x97a440c6350baa 0x16c07648d199be 0x1a9617186a491b7) (w 0x97a36fcda10dbd 0x11bc211490b8286 0x178c52040a38146 0x11be2978cd28847)) (q (w 0x1412374c28d0dd1 0xccc3cb45058be6 0x273e29489fe8f2f 0x34024ffc52d19a1) (w 0xcc41cb4a358c4e 0x25e12a8096872f 0x345a520c28d1aa9 0xa346ac4a6b851a)))) (q (q (q (w 0x2b162fa8c7894fb 0x215a3c9c3310f25 0xa3450348578ba6 0x2b462998ad0940f) (w 0x24fa56ec3311955 0x17941a0493f82d6 0xe5653f83948683 0x1b22575c79718f5)) (q (w 0x106c04b43318662 0x1b2616c8a7c812f 0x215a53ec2911429 0x4b4503413d827a) (w 0x281e1468c2a90af 0x1c62594c5f91629 0x1aac6094b4f8bc6 0x269c01a46ab9176))) (q (q (w 0x2f7617f8ab4806b 0x30262a68a0b13d9 0x2b6a615c0fd085d 0xd841bf4c6988b2) (w 0x31ee0a9891098f3 0x1b02655cbff0b51 0x7342cd46c1897e 0x33460b18792996f)) (q (w 0x1f0a669c0f30559 0x51c1314d01967e 0x343e2bf81be9a1b 0x3b268bc11f1701) (w 0xd2695c0610242 0x15c1bf4035816a 0xe9c5614d3381da 0x17dc2f78db09a6f))))) (q (q (q (q (w 0x7e423286569a73 0x15346a185ab0942 0x27b4461857d16b2 0x1f432645ab8c32) (w 0x13cc2c08ae88c9b 0x34fe10f818a95d3 0x340a6a1c5e315b5 0x1d7625e875d0026)) (q (w 0x340e398852d0f75 0x3556294852d0e71 0x3566398852f0f81 0x358e39f852d0fa5) (w 0x101c461857d0b51 0x153430c85ab13da 0x125425f84e68b57 0x2c1c0eb84a49ae7))) (q (q (w 0x23d412444a589e6 0x247c2d942499a7a 0x47c47ac3130416 0x14fc1cb4d7f855e) (w 0x28ec0df4397895a 0x27ea51dc5ef1186 0x4ec09f87230aea 0x4c004833c8277)) (q (w 0x171c31c49fb801e 0x14a43a645c78baa 0x5040f84d8b8ea6 0x366625e8ac69b2f) (w 0x3a21e6c3cd0f25 0x3540744da381a2 0x1e945a7879a9b4f 0x139c1d98802969f)))) (q (q (q (w 0x36ae24d811309da 0x13cc418854d0681 0x125c24f8d208683 0x129c2578a949b5b) (w 0x213447d8b4e9b67 0x2e3c40e4b4f8bf2 0x36de019843a9b6b 0x139a6dcc35312b2)) (q (w 0x1f0c40f89d90d82 0xca411688649b77 0x126c2298dba90cb 0x20226dec7c31b77) (w 0x1dd62f686190eea 0x2a7a6dfcc5309b5 0x45c3934a9f841a 0x130c03e810e9b83))) (q (q (w 0x125424e8bfc9b87 0x371e0a08b6e9b8b 0xcb26b8c4531ae1 0x1caa6cdc3271b36) (w 0x6fa6e4c497093e 0x158441b4dcb83f2 0x373e2fc8c069b9b 0x25626e8c2931399)) (q (w 0x37562798dd382aa 0x1a4a6ebc1d7037d 0x118a6ecc2b30586 0x118e25984190c26) (w 0x18642fd84c50d55 0x158406e81928c27 0x35c48180d7191e 0x1aae4d3874081bb)))))))))) (q (q (q (q (q (q (w 0x1d04481c2eb01b9 0x57402b81a29bb7 0x7c40a0828918de 0xa5c35580d7049a) (w 0x106c37842978bfa 0x106c66c86688d57 0xa7c0b786f10d06 0x7ac00e853f0392)) (q (w 0x2e6c1448c6f1272 0x35c5b9824d03e2 0x109e21388368d07 0x36cc66cc90d17f6) (w 0x3a40898d710e96 0x1d1c18280d70a06 0x107c0644ddd806a 0x114c24d8b190876))) (q (q (w 0x377414b4ddf8692 0x3786281817d0d06 0x34746f1c2fd1b41 0x17ec6da8497093e) (w 0x1c244278de10eb2 0x5f414b86830e8e 0x1a0a14bc503006a 0x35c12681f1151e)) (q (w 0x2a3c6ee8740951f 0x26ea6eec50318de 0x1d046ee8759171e 0x1c2403086ed134e) (w 0x3a40898a8f0e4a 0x17f414b829918de 0x1db214bc0d70a06 0x2a3e14b89a71b9e)))) (q (q (q (w 0x35c5478c270ebd 0xbc43554a8f806a 0x2dcc4028bfb0896 0x4643b146ab81ae) (w 0x2a3c06b80e9134e 0x1c7c30987ec951f 0x9940e183129b9f 0x35c66c4ddd857a)) (q (w 0x36ec3d24cd9895e 0xd442684cd1ba2 0x2e0c3e14dbb860a 0x21345478dd11b76) (w 0x373a547c035052e 0x1e9424d884d1792 0x1db468080d7006a 0x21344e64d0181ae))) (q (q (w 0xa5c54782951a02 0x1840754d01806a 0x366c19582d31452 0x35c5cd82e3103e) (w 0x126c266873b060a 0x1c7c01a884d0f4a 0x207c59a87c2903f 0x2a3c14b80d70532)) (q (w 0x17e447d42999a02 0x35c59a8b4e903f 0xa6614c8035052e 0xa643aa881f0e8d) (w 0xa5e01a8297109a 0xcda14cc043089d 0xd3c1d1800f0026 0x104461f435386a6))))) (q (q (q (q (w 0x2a3e208844a9453 0x376a46dc0d511b5 0xa5a59ac2970166 0xa643554b4f8166) (w 0x35c214cc0d717f6 0x1aae01a8747025a 0x2d3c3558cd90e95 0x126c30946ab966a)) (q (w 0xba429f86f0966b 0x2e6c378c0ed0512 0x112c1cb844c9a03 0x2dcc29f866e872f) (w 0xd7c1fb83e09ae3 0x13246514d9b80fa 0x347420e8c3e9947 0x325427b4b5396a6))) (q (q (w 0x1d1c5a983450ab2 0xa5c0528035109e 0xa5e5a786ab0eb2 0xb8c3c08d9b0dd9) (w 0x1604264865b152a 0xa5c24b849f1a3a 0x17ec30c85030ea6 0x1aac3ac8b350e96)) (q (w 0xd43a38709109e 0x127c68e4297969e 0x2b6460984c70992 0x18643848c2d16aa) (w 0x213c3a382970bf6 0x2d3c3558759006a 0x1aae20c844a852f 0x106c63a47818966)))) (q (q (q (w 0x2b6610f8be6952b 0x2cd6178815f116d 0x13b42a183e319f5 0x88c3754b538c6a) (w 0x36c5234be7843e 0x4de280813681b7 0x2e8a523c5eb160d 0x17b42a6834917d6)) (q (w 0x125c20e8438960f 0xb2452b4beb8bda 0x31d605987fa8593 0x32454c4d9b8232) (w 0x15342524a998676 0x36ee39185c0894b 0x16ba42cc0b310b1 0x3a26e7c70507fa))) (q (q (w 0x46442cc0b310b2 0x1c8c1578a0d03c6 0xc926edc7950fc2 0x349a6f0c23f051a) (w 0x1c2468e81bf098e 0x2da416c82db05a6 0x379656b8bd505fa 0x379e0b280d71961)) (q (w 0x6fc61d87391aaa 0x15842c387cd16d6 0x13246d086570bf6 0x209c24b849f158e) (w 0xbf46f287530e3a 0x37a606b89329bcb 0x536146814d04e9 0x36ea21bc43709fd)))))) (q (q (q (q (w 0x5326ddc75905b2 0x37842aa82f50bb2 0x53616c823f051a 0x2da22aacde51b75) (w 0xbfe55a86bf05fe 0x5255ac28d1add 0x178200ac2db05ee 0xa4c47b4d6f883a)) (q (w 0x328e2bd8ca29b77 0x3c19d80c90881 0xd4c1d180130012 0x304a6f0c5ed0ab2) (w 0xd4a6f5c6190602 0x35865ac8d610c36 0x37b609f8c450e2d 0x1c326f7c583161d))) (q (q (w 0x203e059870d901e 0x22026f8c5d70871 0x22062f682db0a9a 0x125c24f8be5194d) (w 0x153418e8a0d1102 0x1a943dd48818e2a 0x163c4408a268d4b 0x44c42c48818e2a)) (q (w 0x1ef43bd82f50656 0xb6c157874b0e62 0x28340f182d30472 0x1fc41924df38e2a) (w 0x1c544408df310a2 0x29467a47f18e96 0x1102440c5ed0882 0x2d5267ac4ff1066)))) (q (q (q (w 0xb645134df3897a 0x349a513c7150b1e 0xff437b4df58992 0x37de105821d0b5e) (w 0x329a6fcc2fd16d1 0x35846fdc497093e 0x34f45f281be9bfb 0x15342ea861d0cba)) (q (w 0x8fc5f28a0c8cbb 0x37fe17d8b5a97cb 0x292c5ac865d1ac1 0x2943864e018936) (w 0xabc3de877b187e 0x17b440e8a0d03c6 0x329c20e87630e2a 0x37ec67888090ab2))) (q (w 0x1c3639887c70c4e 0x32c4678c56116cd 0x1eec0b28d5901ae 0x1c343988da10bf6) (w 0x1d8c3e387151b3a 0x2ad616c8ab48e1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,77078356160951919358484642),(19,62871669684270893737582734),(22,118761216065669),(23,66800826099900788803485832),(24,98967322140813),(26,16979255381),(40,1148522920018280610),(41,999908529421893767),(44,17593662578695),(56,4169459613798484017169),(57,1010196855158174857030877593632),(60,69520909356178135445545096),(66,15838257189),(67,68726725238869),(72,7674714826158011154568),(75,47830500802579),(76,999887088206897294),(77,119859586490514),(78,468400752277372945),(80,1121527164602957921),(81,14228807835),(109,47832111587335),(110,127002116546622),(111,38387305919408949462474773),(129,140203706294335),(130,698225990771489792647470661644),(133,9335137976565610487828),(136,999903581216817175),(147,626473226744648405331644784657),(152,21103644531929143014340069997037010948),(153,2150098844208105591415719610859524),(154,139103388999853),(155,21103786620222155856239404744622260228),(157,132506654630014),(158,77077913330979720920457388),(164,1315075283132653572),(165,1315079681447600132),(166,76473561187206890777813154),(168,7859141737249454235781),(173,810742502202318980),(176,1148555359906750654),(183,10847144907794660253702),(188,95668787273862),(189,126455515504774),(193,1108018014988288207),(201,5839044670),(203,8389402718),(204,130857386623063),(215,1806001728584532012),(218,4362584112),(221,563003285574426692),(222,69827377856572),(223,102266259734690),(242,3288719382),(246,3355828239),(247,1842020080779714564),(248,3557064724),(253,1315097823993462788),(260,869295895300292753),(277,132506990272679),(281,132506654990502),(284,1085473625552068770),(288,1085498366040023185),(290,1112492474403037348),(292,42374031015687956006214992470193021090),(310,139104597328077),(313,846777897163456660),(318,69827377741886),(319,549493036112404519),(331,139103724535895),(332,4685932413567103205380),(338,139104395993264),(339,140202833764542),(340,9076897086833086128283),(341,292766963879641105),(344,2150098845719558045365482201071620),(349,8389361723),(356,38085074315869460290248750),(366,1139543211641315501),(378,106115691282594),(379,1148524020670759074),(380,977380083239649332),(383,347130056165923084602960147128008595226688),(385,972894631460651144),(391,4169256928723025002513),(395,4612235519711716900941),(401,6980034645),(407,1085497266528706735),(408,1947346557761475254684861759275012),(410,138554573168781),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(416,76473745668184818390040744),(417,178125984538628),(425,119861063303365),(429,1468220762757849094),(430,1468229558850871302),(435,126457663250566),(436,1139546511585476776),(442,9003074081739215610024),(449,5839044627),(453,7181320245),(454,4686035998007800537120),(455,15053020595190753755202),(457,923326993851793540),(458,314473646348514927369418973228),(459,252569087675446006927650267140),(460,932334193106534532),(462,2150170653798360943369593620054020),(463,986377388634980484),(464,57181517570055),(465,119860593524899),(473,1139529467276435661),(479,126458804101254),(480,1148557009912430780),(486,33551602663466231138934790),(488,1035946674705465478),(493,9408979020804250935458),(499,2150158270771006118243477641109550),(518,68723839246372),(529,1148557009912176828),(531,69820151979125755559075862),(539,4949492319302013511410096564224164),(541,990910679573102740),(545,4161183766),(552,1004350551162929174),(559,52232909922324),(560,68726725271643),(561,572007736318550042),(566,1013430327178428571),(567,544997684499980329),(568,2576168108166656024956687278940204),(571,22541464928263),(594,76473561187227782035701928),(604,77078171666480789949259896),(605,311992929939422362203222278210),(613,69825498636353),(632,756685010740740136),(634,76473561092642294189170836),(637,15839297700),(640,1823994134176776196),(642,15168086149),(651,29139205685253),(652,9187586565073077551230),(653,436884901204434981),(656,130857387475110),(658,17114800312),(664,563012080190865453),(669,1787965340110962692),(670,1010193228122421062065237540896),(671,5838544903),(672,140200551743650),(676,1639371844329504812),(677,1639378441399271468),(682,5132046381205229075762692412334132),(687,1135039063399170220),(693,572024229798355023),(695,11073658933),(696,13503584177088541343790),(697,7423673909982550660257605573017646),(708,1080995317645164718),(709,1144046262788145326),(710,1144045712428351662),(714,8523726907),(725,9408979020802975768738),(736,1139543209829433506),(738,103914922221588),(739,139103456428220),(741,51682885672982),(769,1148554810553467064),(771,16711876792),(772,66497118752335101304668200),(777,77078356151939224693342370),(778,1013431976714305681),(779,15053110685878018850874),(786,563017029805252677),(788,25692477882694733395968004),(797,139104060407996),(799,46733271146546),(801,2662693),(806,932333093527847048),(811,140203706269886),(812,15168348324),(814,9335183037308547178658),(815,1751936540138848260),(816,1769950938648330244),(817,1787965337157812228),(818,277331515939624790701357154348),(819,1751958533056086060),(820,1769972931565568044),(821,1842008532686258180),(822,81919790981188),(823,19948751844240868136501252),(827,3318043),(829,3252517),(830,2751627281),(831,3350821),(832,3186983),(833,459414994304696340),(834,3252519),(836,3350823),(837,14905541226988472623148),(838,14499618272979467206722),(839,1783483730447679532),(840,14942340130748496445506),(841,1819512527466643500),(842,1842030525603495980),(845,3350833),(850,8486511185232728072233),(851,53332153114644),(852,3219781),(853,51683154124822),(855,3252551),(856,3285319),(857,3318087),(858,4685914399718014181426),(859,9076883578784056729766),(860,3318097),(861,14610298737421724516418),(862,954843394345042004),(863,981897982156210240),(864,1117016417612955768),(866,1134987379439861884),(867,1143994578694602878),(868,1139516820744904864),(870,1080944183911415920),(871,80273342496854),(873,4132561606656395673604),(876,1652857348336697348),(877,1035908187637710950),(878,9002961468658854166676),(879,77078356160951372085706926),(880,1008886589873487968),(881,810728206269186100),(882,76471679380615644350529696),(883,37783101318059662709923844),(884,9408978994412616229012),(888,138849662396997039141718529649556664238084),(893,4501469469831491633191),(894,563017029469773901),(902,42041703699664359979903016626389966912),(904,1148555359436914878),(908,136905574113505),(909,132506252386440),(917,1117012568181407864),(923,554003234286264358),(930,132507124900045),(936,4685981958661636603942),(942,77077323039681759478710324),(948,563003284902903825),(954,1148557007966085293),(956,1085491219751551112),(958,8855473082259450224692),(960,69825095983126),(962,140203705229375),(963,508963935249268753),(965,103908211294240),(967,1116972980930379896),(969,32040297760945562395926534),(971,32039670540121858879045636),(976,14647106643978392584196),(984,32038674249289998237212676),(991,468400752277356551),(997,468430992672546863),(1003,32038969451239472898433028),(1005,2398355985748044693545),(1007,53332018733109),(1009,508966138500735024),(1016,5132046384530513251239485409853527),(1017,68725181653069),(1018,69825297276990),(1019,5704745013),(1020,468430990793293846),(1021,5838733332),(1022,572024230469492798),(1023,1085491220020060320),(1024,8254898198),(1025,1013432525396541492),(1026,6308945982),(1027,1148557009576886492),(1028,1148557009039884501),(1029,5132046383623634482143119891832994),(1030,972894631594729605),(1031,32039744250527062904127529),(1032,1148557009912430812),(1033,1067452076055724084),(1034,1067469668241768532),(1035,1139547611097432248),(1036,1134995625105686592),(1037,977386680309416000),(1038,1148557009576755388),(1039,136905574113493),(1040,5704687652),(1041,12950091770787864870978),(1042,77078356138423477673042082),(1043,1148557007965921461),(1044,139104933036248),(1045,136905708208341),(1046,1148541614803321025),(1047,9408924972110560198818),(1048,136905574113496),(1049,810742502202318997),(1050,118761551609992),(1051,572017632124526614),(1052,9003024536647971258573),(1053,1148557009576886460),(1054,69827176415297),(1055,136903694655657),(1056,1112492474403037332),(1057,869296994543542434),(1058,7822288786995836600404),(1059,136905774579798),(1060,136905640345652),(1061,139104395952316),(1062,139104663568468),(1063,139104663273524),(1064,9335137974922719404194),(1065,262470492037476332793191841836),(1066,1148557009375445188),(1067,8892344059559182409890),(1068,262469584900317699310612717600),(1069,9002970478057333629075),(1070,123709823844559),(1071,1139548159443738805),(1072,103907406004244),(1073,382843355748802580),(1074,5132053810961085260637156010098833),(1075,572010484829126688),(1076,140204444647608),(1077,136905707921577),(1078,8892199939422498881672),(1079,1139511872942579848),(1080,76473782561661409795899424),(1081,69825498669118),(1082,139104396099792),(1083,9408843893572164190248),(1084,149741855825782718108185127149784916967428),(1085,1148557008301629628),(1086,8302034753247350726816),(1087,8302007725051375820960),(1088,76473450412177853408378933),(1089,8892199939422498898056),(1090,508963938873499696),(1091,69827377766453),(1092,1098997070630109332),(1093,508942496181854240),(1094,572019279445434400),(1095,9003029011654390005852),(1096,88515048603696),(1097,972885278161862676),(1098,69827377725500),(1099,1099002567919771844),(1100,69823350833184),(1101,69823350849574),(1102,136905708208312),(1103,4026966052),(1104,139103388934308),(1105,74357940935341590908985522),(1106,81917643235364),(1107,68725651243059),(1108,45633759518740),(1109,53330676531248),(1110,2271904730338006202848682145497134),(1111,69825297129494),(1112,2147647507),(1113,2150098843603384418182525842767876),(1114,35737685065760),(1115,4161183782),(1116,1148557009711120606),(1117,1148557009710989502),(1118,17614360195767043513140630773060124676),(1119,9298258023415256023236),(1120,76171182140342292813521032),(1121,1139514621721690274),(1122,1067415241073754160),(1123,9408839333890665005097),(1124,68725986951233),(1125,69826370871355),(1126,14295916708),(1127,121509256011858),(1128,21103644531929747772438322035992707078),(1129,9002880403865561612461),(1130,8523358256),(1131,130300517498972),(1132,130300651741276),(1133,47831507533831),(1134,69827377856604),(1135,50583239802933),(1136,1121497474365390900),(1137,136905708183736),(1138,8523227183),(1139,508942496047636512),(1140,97311141625888),(1141,53332622934081),(1142,563000536660975669),(1143,414377898519330836),(1144,16712122584),(1145,132507124760749),(1146,72846487931883944436793376),(1147,16712122552),(1148,53330676531260),(1149,136905708437717),(1150,16712122581),(1151,1148555905367113890),(1152,5838979110),(1153,127002116546625),(1154,12818104342),(1155,136903760986196),(1156,53332488618001),(1157,270245118056177705),(1158,69825498636358),(1159,3557081110),(1160,139104396001444),(1161,3557031944),(1162,38388007008284184792236081),(1163,1121515615501844520),(1164,563017031214399533),(1165,508960090515308561),(1166,16711999672),(1167,114905475416096),(1168,50583239565348),(1169,136905037201604),(1170,47833453740054),(1171,869298093920936096),(1172,9003029011654389760085),(1173,6174728277),(1174,563009331411722260),(1175,572019281593114665),(1176,6198678028047264260128),(1177,53329065590801),(1178,5839142982),(1179,5839167558),(1180,4026966036),(1181,68723839246356),(1182,563003285440167968),(1183,57181517258799),(1184,9408965512754617892927),(1185,563009333223923732),(1186,10804690952),(1187,869298644079460514),(1188,68725651431484),(1189,563000536661000252),(1190,382843355278901268),(1191,6510256196),(1192,46732801359908),(1193,106113677312016),(1194,69826572197929),(1195,22542136016913),(1196,124259109470341),(1197,53332018872340),(1198,1139540462862368932),(1199,2751725575),(1200,53332153114677),(1201,53332622876704),(1202,6510329948),(1203,563003285574426677),(1204,563003286044188704),(1205,6174711890),(1206,9408965512754617868478),(1207,79170608898057),(1208,9999482902),(1209,122106193731489567393259552),(1210,6510272597),(1211,1148557009711120574),(1212,5704785973),(1213,5839044646),(1214,53330676514864),(1215,572010485164728352),(1216,468412297619251205),(1217,8389042226),(1218,1024053),(1219,752191854459879465),(1220,1098999269854716114),(1221,9003002017000365522965),(1222,1144006670839177256),(1223,1148553160883421371),(1224,16711999701),(1225,68725181423666),(1226,69822771862696117876940960),(1227,508942496047562769),(1228,62128917282833),(1229,959367887847833733),(1230,130300517253180),(1231,1008885487810977801),(1232,16712122593),(1233,16711999713),(1234,134155586871460),(1235,5839003668),(1236,4362567728),(1237,12684107824),(1238,8389140528),(1239,8389320789),(1240,68725315903541),(1241,132507124736176),(1242,136905708282040),(1243,4058752127208035762198),(1244,58337681387915715420618897),(1245,77076142290422957662797969),(1246,869296994543485073),(1247,68725181661204),(1248,572024230469492830),(1249,136904701427878),(1250,869298644079460476),(1251,2150175607069896720337864199553028),(1252,1121528813467713696),(1253,8389304402),(1254,136905574113464),(1255,4686017992406793510960),(1256,572025878461669447),(1257,495453140528185385),(1258,572019281995808809),(1259,1013430876934611104),(1260,1139534415280054432),(1261,1139548161054310509),(1262,69827377872990),(1263,76473265944736015861588117),(1264,136904701575352),(1265,1108012517093335079),(1266,869298094524874897),(1267,572025877991931983),(1268,132507124900016),(1269,1108012517093662791),(1270,139105000104124),(1271,8855473099851636269140),(1272,572025879736934494),(1273,1148553160883462334),(1274,1022420481855627428),(1275,1022418282630906004),(1276,130303671771268),(1277,124809201172684),(1278,9372026932528314458153),(1279,544992182982221832),(1280,9408924972108614082722),(1281,8855473062466562695209),(1282,8855391997672062066729),(1283,9335092938925975871650),(1284,14228299911),(1285,9003074081739819655349),(1286,1139516821281816738),(1287,3837314625581896466439),(1288,68725181661237),(1289,69827377872958),(1290,16711950520),(1291,972891881875767367),(1292,77078097884006443725979810),(1293,218257487486980),(1294,8892199939423304261792),(1295,123314603042287727034376258),(1296,9408947485157673500834),(1297,2147549189),(1298,1121530463137759416),(1299,9335137991965485211744),(1300,120960574455891),(1301,37480722203628425615786028),(1302,507923),(1303,81919321194564),(1304,53332421550148),(1305,69825498669088),(1306,9334935305787561263156),(1307,1148557009576493165),(1308,67076786634771),(1309,9335043392732535292066),(1310,57181517406249),(1311,7969930302377627287687),(1312,869294245227544712),(1313,8117540287063797440645),(1314,222655533981702),(1315,139104060498084),(1316,1144034165945630846),(1317,16979878000),(1318,1148524020469465248),(1319,508960090381459488),(1320,62129588469840),(1321,220698924347031574),(1322,4169459615997977010213),(1323,38085074315869460290191404),(1324,14462814842529937571886),(1325,8389484636),(1326,68725651284027),(1327,69827176046639),(1328,9999482888),(1329,74960485212607560323203220),(1330,76773910835514902993420304),(1331,277330608654923736974124138512),(1332,72539681652918763341316112),(1333,9408708771837098868896),(1334,68725651152941),(1335,1148550409084174481),(1336,46731995906053),(1337,3837386691975785865248),(1338,1148550411634475184),(1339,1148557009039663285),(1340,262470492037476332790708486148),(1341,3837206516650515554312),(1342,136904298635433),(1343,8523702366),(1344,69825297104955),(1345,69825297129531),(1346,8117134914162153488436),(1347,134702322122836),(1348,572024229395554336),(1349,572025876515348512),(1350,1085497266528428177),(1351,116004785676310),(1352,76170185763930494244798588),(1353,9371815281487770419216),(1354,6308945939),(1355,1148557009375109293),(1356,604180029024648476529643274372),(1357,140203907670182),(1358,14905446628855839596585),(1359,571992889958408224),(1360,119860593524822),(1361,9408947493957323702462),(1362,118761551470739),(1363,77078097884006443927306402),(1364,140203706269889),(1365,9408924972109419520162),(1366,1117025213370474616),(1367,138553499295951),(1368,139104395690171),(1369,9076883578782177681577),(1370,1139546508364259497),(1371,68725987065888),(1372,9408961006405741690977),(1373,68727664771137),(1374,68727664812097),(1375,122408425186410819356295234),(1376,119688342092277903713206338),(1377,342311506039324676),(1378,66498779337645340180627590),(1379,1080983771162443888),(1380,7859209291242790887558),(1381,562985690770808864),(1382,9076838540037124849798),(1383,73752444949314404689027219),(1384,309519165997544756919495245870),(1385,56628405936150),(1386,77078245480486929828659406),(1387,1148557009375371469),(1388,508960088569323561),(1389,140204444647640),(1390,262474421489161483201370275844),(1391,1468220762757849127),(1392,140204444131497),(1393,2150190453584585924434242635448324),(1394,7674638256168252850309),(1395,35738154803217),(1396,140204444541135),(1397,2535563669437339004807910449528836),(1398,16711852216),(1399,1013431976446255264),(1400,123709555335328),(1401,9187451443338951557268),(1402,9335065929974743072916),(1403,13154680941),(1404,132505111470256),(1405,4169450606599229276177),(1406,572019281996005441),(1407,107761266991175),(1408,16577495204),(1409,9003002020299101733012),(1410,1099010815397634221),(1411,1139543211373142164),(1412,136905037242564),(1413,123709823819924),(1414,797199263834407016),(1415,136905171460193),(1416,572019281391935567),(1417,1148557009912316094),(1418,139104933036216),(1419,58337681405932864185581713),(1420,123709823819986),(1421,1139540463198052540),(1422,132506990682288),(1423,563003285842878496),(1424,563000535318634528),(1425,114362363207689),(1426,712771),(1427,14227628085),(1428,139104932913336),(1429,9224480056519031406770),(1430,1126036811544150194),(1431,1548341),(1432,532533),(1433,56628204609558),(1434,69822545518633),(1435,69827377668161),(1436,6510313552),(1437,3557031958),(1438,6509994006),(1439,53330676203540),(1440,572019279445360657),(1441,9372026945722454581353),(1442,1148550411030347951),(1443,77077876437481676621480086),(1444,990910679573217428),(1445,139104999932092),(1446,8302034753247350751377),(1447,1139537711398051893),(1448,140203236540623),(1449,344407298648323086453539144140934011691049),(1450,1148555360108077278),(1451,69825498636355),(1452,139105000104156),(1453,1148548761964372158),(1454,1148550411231813822),(1455,46733606690866),(1456,1067452079008948356),(1457,7114252373),(1458,140203706294462),(1459,140203706147006),(1460,140203907473598),(1461,140204712665261),(1462,69827176546369),(1463,15503892644),(1464,15839436964),(1465,67),(1466,81920126361622),(1467,1085491220154384544),(1468,136903694753961),(1469,47834460495904),(1470,139102986543292),(1471,6308945987),(1472,69823350931488),(1473,6510272532),(1474,35738288988177),(1475,17114800344),(1476,69827377741889),(1477,572024230469492801),(1478,8302007727800557535380),(1479,9408979015304142626978),(1480,16711999704),(1481,563003286044188737),(1482,12080816263),(1483,77078245493997728710770894),(1484,136903694753973),(1485,5838979125),(1486,2109534022582507853437706254204932),(1487,5838733320),(1488,572025878663061569),(1489,118761551708308),(1490,4362584124),(1491,8389140542),(1492,572025879736934462),(1493,1148541614803255456),(1494,1085497266528592041),(1495,46731995906065),(1496,35738154827793),(1497,140204444229813),(1498,118761551200403),(1499,134155922342052),(1500,69823350931504),(1501,9408852908469007327386),(1502,140201759989950),(1503,1040450275138724036),(1504,118761551691974),(1505,1139544861982818515),(1506,8389304373),(1507,563017031214440493),(1508,69823350874134),(1509,69824827367477),(1510,1135039063399170237),(1511,105565532782645),(1512,121502545084448),(1513,135804183290004),(1514,140204713058492),(1515,136905708019893),(1516,140203907473584),(1517,1085497266595815600),(1518,631425893818092074874334199970),(1519,103908211408928),(1520,134156258173124),(1521,134156258173141),(1522,626470506366829754536064000162),(1523,756683909819277361),(1524,77077913403062605470744752),(1525,1139531116745236676),(1526,950367285595668612),(1527,1085491219751534728),(1528,1013431976244936864),(1529,140204713058524),(1530,9335065929974743187652),(1531,1148557009039925461),(1532,29140078370836),(1533,51682885287958),(1534,981901280825409620),(1535,1076486769275961540),(1536,1148548762367180998),(1537,15053034108739421585474),(1538,314468809833471633322033012780),(1539,136905708282069),(1540,76473782561672965473640629),(1541,887308094182588581),(1542,9335174030110164943016),(1543,563003285440069692),(1544,123709689569415),(1545,76473782561661418252648610),(1546,9003029034199143522468),(1547,563000534513369133),(1548,47830903472135),(1549,47834259144711),(1550,8855247895680609230900),(1551,69827377504304),(1552,477429394961874964),(1553,121504558719036),(1554,9194176532),(1555,4362256404),(1556,1098999269653364884),(1557,382843355815747604),(1558,1148557009375518910),(1559,499956188252192790),(1560,140200484135007),(1561,617050326306177060),(1562,572025879535558743),(1563,69825498636373),(1564,4464607518428148080678),(1565,106115422920873),(1566,1342316552),(1567,120960574963860),(1568,17114800341),(1569,6308945958),(1570,1148554810352263394),(1571,508960089911697440),(1572,103913848479780),(1573,16912310364),(1574,1013430876934627488),(1575,572010485164728385),(1576,1085491220020109472),(1577,4685909891720273322016),(1578,1148554810352263352),(1579,9372031486712457068718),(1580,1139543211977056432),(1581,139103322153170),(1582,1148555360644874433),(1583,563012080190726176),(1584,6510329941),(1585,1116968032187777040),(1586,9150242661430939549736),(1587,1139543210835943569),(1588,140204444647649),(1589,4094124070),(1590,463922444504473622),(1591,5838635016),(1592,572013782290120726),(1593,1085491220154384597),(1594,5838905376),(1595,311992929976338370547801489474),(1596,936862535100989575),(1597,1139543212043968681),(1598,5838782483),(1599,563017029335531597),(1600,140204712976559),(1601,1747425245675167748),(1602,1134986277444886544),(1603,463924093772226582),(1604,1148541614803247264),(1605,69826371084375),(1606,8302034716959037333646),(1607,69826370846742),(1608,2576128491667288936085707345477676),(1609,1085491219751551172),(1610,1022438075987951764),(1611,53332622811168),(1612,117108995047510),(1613,262463237744553761983627837444),(1614,1112523263144820949),(1615,1085498366040055973),(1616,163426221028544491710826299398),(1617,1148557009912471759),(1618,136905774579814),(1619,1008926177124515936),(1620,139104396099789),(1621,8892393619498397728964),(1622,14905446628855973748768),(1623,68725987065921),(1624,495453140527923222),(1625,495453140527947798),(1626,69825901010991),(1627,4169459613796068098093),(1628,14161494171),(1629,4686022496006420889679),(1630,119687567288493311217205314),(1631,8117540287063663362181),(1632,8117526774614708363397),(1633,5922721114836959459402475278508036),(1634,56630687735849),(1635,1139543211641413813),(1636,563003285440184340),(1637,53329065574417),(1638,572025878663061566),(1639,46732801130504),(1640,262474119257666047147430453287),(1641,9224358429639392583858),(1642,1108016365720846471),(1643,468400752277233669),(1644,127002116628567),(1645,8523595835),(1646,572018181947047958),(1647,2576128482901506729126833940480006),(1648,120960574963733),(1649,990909030102990870),(1650,140203907670214),(1651,14610330271413866733609),(1652,139104395755684),(1653,9335070436322008604836),(1654,29139809763333),(1655,1148555359436939457),(1656,140201625632879),(1657,68726725247027),(1658,40546241079721792454115694835104317608),(1659,1148555360108077246),(1660,6641575533350331662388),(1661,4169450606598088564777),(1662,12027628455864977121286),(1663,140203907670055),(1664,138849662396997036119403980612983727472644),(1665,8486511172590022500448),(1666,311992929976338370547667230786),(1667,76171329727817776872530084),(1668,1819512527936544812),(1669,122106119944513272555053088),(1670,238718270792957957),(1671,8892407117650882560162),(1672,1135026966690889852),(1673,1135030815786934396),(1674,1035947774888738918),(1675,69825498456124),(1676,9408708777335999340706),(1677,9408924975407149080738),(1678,981897982156111924),(1679,132504305901737),(1680,981897982156013608),(1681,508963939410526255),(1682,77078245480487479047192738),(1683,140203907596463),(1684,562985691710447648),(1685,35736879546385),(1686,1148557009576493229),(1687,1098979476296196244),(1688,8855473075661977755750),(1689,936857587297812502),(1690,140203706269871),(1691,364829504176177156),(1692,9408979025201693368482),(1693,127006747828393),(1694,1085469776657326242),(1695,4169432570756484874276),(1696,9408965512754080833670),(1697,140204713124056),(1698,1148540514217754688),(1699,9335119974269313351744),(1700,9335178522162302927010),(1701,1067465824917815432),(1702,9408979011457663238240),(1703,62126769430560),(1704,10847144917140509089798),(1705,596756620472188858730097942697),(1706,1080956277666685031),(1707,1139548706112372898),(1708,8855446054064213532768),(1709,1842018981268070406),(1710,572024230469156911),(1711,140204713124024),(1712,1139543211641577678),(1713,9371981909726180876393),(1714,10805239828),(1715,5132046384833039917103665514881186),(1716,1148557008704356559),(1717,16174915748),(1718,1008928926910283980),(1719,75566940623001157109457074),(1720,3209913622707235266564),(1721,1139534415481471136),(1722,3136216737647807332357),(1723,126455716831366),(1724,38085074315869460290175015),(1725,62126769537041),(1726,8892344074404938490016),(1727,8892393596950422454337),(1728,132506990518448),(1729,391848905937494036),(1730,311998672742776795077575876647),(1731,101166882300067),(1732,4685981958661636603945),(1733,8855473082259047522356),(1734,572019281995980887),(1735,4169450606599229415441),(1736,270245116042616837),(1737,828759099802157201),(1738,1148557009576755261),(1739,11073396756),(1740,77077876451020516003250288),(1741,6510272565),(1742,1148557006153965730),(1743,1148557009711120591),(1744,1148557009710866622),(1745,47830903455763),(1746,136351858360373),(1747,47830903455751),(1748,9335174021312259981364),(1749,76472860098353094178799649),(1750,9335047913926496157736),(1751,136904298733749),(1752,77078356160953570572017826),(1753,626452065303857769845063417908),(1754,77078356151939224357576866),(1755,8117540287062857785477),(1756,1017934476562047109),(1757,136905708019881),(1758,9335169511110663209024),(1759,4685909895568966672416),(1760,105564390883361),(1761,8301967182756507205777),(1762,9335065932723455115348),(1763,15503892517),(1764,9335169515514951745656),(1765,860289795288826018),(1766,1076430136238858262),(1767,628946386519318103465602826256),(1768,1121530463137570985),(1769,124259109511301),(1770,127007888580741),(1771,851282595832701090),(1772,1819512527936528430),(1773,5152358495325046923274305875124265),(1774,292763115857379348),(1775,1139534415078523012),(1776,76473302838228012712444084),(1777,1148557009710866625),(1778,631425892452816802150175399988),(1779,495453140528324649),(1780,53332152754193),(1781,9408979022452780163234),(1782,1148554810351706214),(1783,1148554809680715873),(1784,9261364524272049627332),(1785,9408965510005369086171),(1786,140203907473583),(1787,4888650045273640844088186516152361),(1788,140203907473601),(1789,9335061429123894853728),(1790,9335137991966827593824),(1791,9408911458012136743087),(1792,9335137992516583104624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ea701ccc50f99 0x107458c4e0582ca 0x126c4138bf71bc2 0x203e0f1880e9c0f) (w 0x217c1578a0d0ea6 0x126c2f6861b0c72 0x1c743ea87890e72 0x17542eb8cf49c13)) (q (w 0x2c6c31a82db05b2 0x382456383530ab2 0x1d62704c49b0bda 0x217c1578a0d101e) (w 0x1f8424d85ed0c72 0x37fa407c7230f2a 0x331438b4dff8b0e 0x37fc50687070e12))) (q (q (w 0x17b424d881d104e 0x3d238bc4c11ad2 0x20c087810d013e 0x283409684c305ea) (w 0x1c741cd82db05a6 0x5dc1b2852681eb 0x175c58c43658b0a 0x126c2f680f50c72)) (q (w 0x54c2ec827481eb 0x382e16c828d10be 0x383622983f309c5 0x383e22983ff09c5) (w 0x212c60685d51415 0x205e2a68b59102e 0x282e5fb84c11a8d 0xd4c6f08bc317e9)))) (q (q (q (w 0xcea5e1c49b0bda 0x130c2754c0d8746 0x35a26f0c3f91a8f 0xb7451d4d698982) (w 0x15dc2bc8dc505bb 0x154c5fe4e118e1e 0x2da46fa80508aa7 0x15562c7855480a3)) (q (w 0x6c4709c231004d 0x32b66ec8cac9c2b 0xc4270bc48909b9 0x32b665682e9041a) (w 0x25ce519869112e5 0xe3c533805d0cd5 0x2cc0778da31b4e 0x12bc26d8c971466))) (q (q (w 0x1c2c6a2882494cf 0x37926d3cad7104e 0x349c17f4e198b1e 0x18646d384971a8a) (w 0x97470c870b15ae 0x369e03e802e85ff 0x18645b48df517b9 0x2416482865697bb)) (q (w 0x1d6267ac34919e9 0x37d66cd87411c32 0x97417f85550ee1 0xbbc46842ff9bea) (w 0x155612680db152a 0x2d642eb83491101 0x23461f185a89103 0x19242b0811909b6))))) (q (q (q (q (w 0x12bc2a68b590c16 0x2a0466f4df585fe 0x2a542aa825f01b6 0x9a2aaca7f049a) (w 0x25920eec08d03ba 0xbfc2578df508ea 0xf8c10585ae85ff 0x494540c4db0626)) (q (w 0x192625786490ac2 0x17b44ae82710881 0x82c10e8dce9beb 0x37d41a9857f0626) (w 0x1d6439182dd023e 0x15342c786270c12 0x2d6430d85d717e6 0x2204324884b055e))) (q (q (w 0x2d64425860b055e 0x23d216ec54d006a 0x15346bf4609855e 0x2162324c2dd08ea) (w 0x47c15f8313041a 0x20ec39f87e10f2a 0x313c2a685ed0c92 0x2fa2324c2dd08ea)) (q (w 0xc4c186820b05c6 0x15343ac8d1d0af6 0x1e1454048f5855e 0xe8c461857d061a) (w 0xe8e157854d1492 0x15fc2bd87231185 0x82c48f85ae8f0b 0x23d41d187850626)))) (q (q (q (w 0x127c24b84750a9a 0xe8e16e8649055e 0x6fc2bf88d109b9 0x29243ac843702ae) (w 0x20ec2ea85d90e46 0x47c1d189ed1562 0x125c23a854d0bda 0x313c32482dd093e)) (q (w 0xb7617f82dd08ea 0xbfe16e8a270fe1 0x2da21d1c71517b9 0xe8c3a584a50d4a) (w 0x17b46a6883b1bf6 0xb74398854d0b1e 0x8c611881be8747 0xd4c2bf8df71351))) (q (q (w 0x22043a588c31bea 0x15345ac85d70c36 0xbfc3b187310e2a 0x2162252c2af05ba) (w 0xabc3de877b153e 0x1d8c398874b022e 0x1bdc1fe8e148c93 0x20c18981130236)) (q (w 0x1924461857f1bee 0xabc252849f1bf6 0x1d8c39887150a9a 0xb741d187c705fe) (w 0x37dc1ea85b2894b 0x6fa324c3130416 0xff403e8e1518ce 0x1924089811b0dee)))))) (q (q (q (q (q (w 0x192638a854d057e 0x46c37b83fd1c25 0x20c17583110226 0x55c0df857f1bee) (w 0x37ec324874b086e 0x212c2ea85d9093e 0x1f1c25289ed1562 0x1cc417f87630746)) (q (w 0x17b42a682dd0e2a 0x3a40588a788237 0x34d216ec0d712be 0x161c5b342ff894e) (w 0x1fc01343a385f6 0x4741f186eb137a 0x263426c84d70226 0xb4c16d8a0d0746))) (q (q (w 0x11d438387271b5a 0x161c32b4027893e 0x47616d8a0d05ee 0xbde2c38d451a69) (w 0x2e7a1d1c1131499 0x1bbc03e808b00ae 0xff626e83e307da 0x214a252c5ed1851)) (q (w 0x1ce410d83e905ca 0x19260f387290e6a 0x11d431c860b1079 0x7cc2cd46a589b2) (w 0x24e2377ca2b10a6 0x17b44bb85d11316 0x70c45284408f0b 0x166c6908225083a)))) (q (q (q (w 0x1a6c3c285610b0e 0x11ec1f68a1f0692 0x1ca42f684d909b6 0x1c9c3838d9d0e6a) (w 0x20242ac854303c6 0x2b452a8ca0844b 0x24e41d0856104be 0x8942538657049a)) (q (w 0x355401388090a86 0x36745c787250e66 0x1c9c39f8a0d05b2 0xabc39487070e72) (w 0xb646cd8752844b 0x19aa34dc11b0ed6 0x93449c80db017a 0x28a41c54785952a))) (q (q (w 0x24e43c280a5143e 0xa744294785964a 0x1e123f8c76705be 0x136423d84db055e) (w 0x189c54282dc8f0b 0x216609481dc907b 0x136423d87851079 0x2dfc26d83e5192e)) (q (w 0xb646ed87588f0b 0x2aa43f8483d8ee2 0x12242b081e9042e 0x14bc26e85990b42) (w 0x6b408241e996e6 0x19cc33a8a1f00ea 0x50c32f80030cd6 0x97c06d80bd015a))))) (q (q (q (q (w 0xfb41f4824d1272 0x1d64de88588007 0xabc0f484cf0005 0x129c5b984a9095a) (w 0x274c2238cb0820b 0x59432b8561035b 0x1d043848db31b3a 0x416253852f020a)) (q (w 0x1d942b081650359 0x1c2c0df8c8105fe 0x150c08282d905aa 0x20f429787751012) (w 0x46c112869b0f0a 0xabc5928002820b 0xe26c84a909ba 0xb64384811d1a39))) (q (q (w 0x1afc17b88c2823b 0xc08e870b0e82 0x1d2001c4d9094e 0x292438282d300fa) (w 0xfb400187710e46 0x125c24f84dd07c6 0x89434d810508ea 0x33aa001c1190236)) (q (w 0x241a98013067a 0x1d624f8497001e 0x4a42b08b0d0651 0xfb425386eb0cae) (w 0x166a082c4dd09b2 0x4141d1820b19e2 0x36842fd87331aaa 0x20742a184751b5a)))) (q (q (q (w 0x1c9c39f8d9d1076 0x4162f687070e72 0x366c08d8de50ed5 0x4a46f38a02823b) (w 0x15842cd820b0652 0xbf445d86570bf6 0x20ec2a184d9094e 0x17b430c863908ea)) (q (w 0xc082811d0a5e 0x56453141ad8236 0x91c1fe8077018e 0x6b43a086bf05ee) (w 0x20ec2ac855b0bfa 0x186431c849708ea 0xc08e8d9b0bda 0x1c1208ec1190236))) (q (q (w 0x6b63f489fd15f6 0xbd40d6812910c9 0x1c8c31d85430ab6 0x144c0b38662835b) (w 0x1f4c00b85bb0836 0xd7c1b08339089a 0x166c2b083e106aa 0x27c30e86370a86)) (q (w 0x43410589bd019a 0x1c8c17a8a65021e 0x1c1403e81290f2a 0x17540ec84fe813f) (w 0x156c11b8637011a 0xd24094807d013e 0xfb42538cbd0e0a 0x136452483e307d2))))))) (q (q (q (q (q (q (w 0x11d424b849f09ba 0x1f845a185ed035a 0x1dc408287e90f2a 0x46c001811d0232) (w 0x15640ad895c8007 0x1ec09481dd15ca 0x1bac1a4809f845a 0x12bc26d891b07c6)) (q (w 0x9c16d8707141a 0x1ce408c872705b2 0x12bc5ab8554804f 0x27c3764105855e) (w 0x136c48d847507c6 0x1c24506834909b2 0x9c25781050ea6 0xc08c82d905b6))) (q (q (w 0x28cc16e409f8236 0x12bc26d8c9707ca 0x1dac08c87670eb6 0xc08d8027013e) (w 0x129405287fa804f 0x136423a86390bae 0x9c00184af0bda 0x17b46f886388007)) (q (w 0xe08c8002804f 0x35c5fd8a530625 0xc157811f0e72 0xa5c701409f8236) (w 0x355465941058ea6 0x320432b87cd0ac2 0x35c08288c30602 0x1c743f4809f094e)))) (q (q (q (w 0xfc204fc11b0e72 0x325c3458c530d72 0x85410e830d09b6 0x1f5415784af0626) (w 0x46c04f811f0e72 0x10c522409f8006 0x34245fd8b83089e 0x35c189830d0436)) (q (w 0x47639a8729055e 0xba4172821b15c5 0x1ccc18980b70152 0xa5c074824d1736) (w 0x35c39a87290e4a 0xb9470b8852835b 0xc4c186821b0c92 0x12a40d688c303c6))) (q (q (w 0x1c1c39a811d095a 0xabc001811b0e52 0xabc00188e7013e 0x27e0018125013e) (w 0x2e0c6d880a51081 0x1364253829b020a 0x1ce438e83050bfa 0x186431c811f08ea)) (q (w 0x25ca082c5ed0fd2 0x325c54187d50f12 0x1ce425784db18a6 0xc08d809f020a) (w 0x35c2082c003023e 0x2e0c07680b1014e 0x1864093811f01ae 0x136208ec5ed0e7e))))) (q (q (q (q (w 0x150c23a859b1862 0x6b630c883b0c72 0x1bba0f4c5ed09e9 0x137425684a907d2) (w 0x2e0a112c47509b2 0x8940f48247814a 0x189c56c82c30eb2 0x239c3ca829f08de)) (q (w 0x87c18882e3035a 0xc08e811f0bda 0x36b208ec105013e 0x34c431c84f316a2) (w 0x14bc5a18d550c32 0x27c08d85ed023a 0x17b43524105820a 0x27c082811f095e))) (q (q (w 0x87c4d540038006 0x1c3439887c1013f 0x33d2082c0030236 0x150c31a85d50bae) (w 0x338208ec5ed139e 0x16f408682611972 0x5fc3a88511094e 0xbd403d8129113e)) (q (w 0x158c08e82210dee 0x1d2c16982970f76 0xb6c38a8a0d05b2 0x35643e082af020a) (w 0x43600187310236 0x2b405e81670cd5 0x28ac0a18bf90316 0x322c2cf83ab071e)))) (q (q (q (w 0x772056c563139e 0x1bdc03f812907ee 0x1eec056820b0442 0x127c6fd83c3052e) (w 0xb64506874b021a 0x1c543de877b0c4e 0xc3e08d590e62 0x1d8a03fc1050236)) (q (w 0x46c3e0807f013e 0x2d9a03fc0030e62 0xc2c2b0809f85c6 0x1c3410f82bf0b36) (w 0x46c3e08d590e62 0x18e46fd883b0a86 0x1fc2f687c70c32 0x27c18540ad8006))) (q (q (w 0x19ec00e814a813f 0x5944ff868f0316 0x17ec6cf40bd8aca 0xb0c15980bd0f76) (w 0x1ef42cd8561013e 0xd841c0409f843e 0x2b404f870c817b 0x46c3e08d590e62)) (q (w 0x18e46fd883b0a86 0x1fc2f687c70c32 0x267c076409f8006 0x1eea056c1130252) (w 0x1cc412e8297198a 0x273c3dd41058006 0x28ec65386e106ca 0x173430d80c5018e)))))) (q (q (q (q (q (w 0x7a42a1855b0ab2 0x17b431d86390b8e 0x158c659410d8e2a 0x66432380dc823b) (w 0x1eec2a1859b0ac2 0x1bda0a5c0d7023a 0x6fc0308329045a 0x5040ab819105ea)) (q (w 0x18dc2ec861d086e 0x4743dd84f30296 0x1c542f680d7015a 0x4363b1874b021a) (w 0x55c12584370c75 0xb8c17a82870ab6 0x1eec05684f30652 0x1c542f680d7023a))) (q (q (w 0x4143a5810d0416 0x46c3e08d590e62 0xc3b1809f00fe 0x87c46a809e80ff) (w 0x1cc408d87c100fe 0x86c68440038006 0x40203fc313061a 0x27e05880ef0032)) (q (w 0x7ba056c3e91c2d 0x17c511410180be 0x43653f87e0820b 0x113208dc46f0fa9) (w 0x52e0f7866b0836 0x29220b3c4cd0005 0x13fa0bfc40307ee 0x11ec26c41998bb6)))) (q (q (q (w 0x111c69941ad8952 0x291465641e986aa 0x8966ec807e8437 0xb4e2f08269187d) (w 0x136c26c847b143d 0x1fc6a78dd885ab 0x3643d042dd8d22 0x27b423a860881b3)) (q (w 0xbde2a6861917e6 0xb7217fcdeb0cad 0x1ba43a74365815a 0x11ec53c43a38ece) (w 0x136464b844f078a 0xfac70b43c589b6 0x19c403183c5197a 0x6c05386630cc2))) (q (q (w 0x29429f83a300c7 0x2dcc0be80e901da 0x59c6cd811901ae 0xff608f8c748747) (w 0x5f403182f70fa9 0x14fc5b980ed02ce 0xe8c06b8b3f01da 0x111e053866e886f)) (q (w 0x14fc21b81270036 0x17b406b8b3f01da 0x18645b9816702fa 0x49e1d181250746) (w 0x18a1d1c10d0789 0x6c1d184af0fc2 0x35c07480ed0a7e 0x49c5b9816702fa))))) (q (q (q (q (w 0xd241bf40638232 0x2dba1d1c06d024f 0x366c70c43c582a6 0x8ae1158882886f) (w 0x10dc237cd9b1b15 0x1d6221bc29700c6 0x125c68e447b9b36 0x2eb45f284011ac2)) (q (w 0x189c38488130b82 0x43453344898a52 0x11ec24484af1b7e 0x11bc031852902ce) (w 0x10dc14b8b7300c6 0x10de0598682821b 0x59c0be810d0e9a 0x366c3a0410d852e))) (q (q (w 0xbde17b810d821a 0xbdc63a84cb0eb1 0x2a437842f7821a 0x9343418443016e) (w 0x11be5b9874d01ae 0x14a417b83fd0ea5 0x5f4086829708de 0x33a2086c06302ce)) (q (w 0xbde0b381530692 0x202c2bd83d31171 0x2fcc4f680750b9e 0x163c0a98c7b1496) (w 0xbdc08640758c32 0xa344fa865885ef 0x1dac1fec15305b2 0xff43b2446f8a52)))) (q (q (q (w 0x18c0b383c508de 0x14f21e2c2f7021a 0x10c0b784190d12 0x2fec227844b05d2) (w 0x113a237c0d7100a 0x35c23dcbfb0a12 0x12bc6d887e88913 0x17b42948489094e)) (q (w 0x196409f83491602 0x18e031816702a6 0x129c2578db10fa5 0x18c3e487cd08de) (w 0xd2432c8b01027e 0x59c0a9817d0bda 0xf140b3815316de 0x4645b9810d05ee))) (q (q (w 0x436004833a80c7 0x17b464a8c490c79 0x4fc32c41678baa 0x1e0c33342f78272) (w 0x3540a486790cbe 0x9940f3824f04a2 0xc3413080e91bba 0x94615f80b30626)) (q (w 0x9441e2cd9101dd 0x59a128c2bf0166 0x54c14b41678282 0x4b4393446f96de) (w 0x15341a48caa8913 0x12960018453080e 0x3822267c7171c0d 0x158408140f581ea)))))))) (q (q (q (q (q (q (q (w 0x14f65228dd889eb 0x9c16c885d1785 0x1c9c2aac34917d6 0x18c39884530936) (w 0xa9e6f582a68bb3 0x13fc31e85c50e49 0x2942ed85d713be 0x2f9c0958c4c8b8b)) (q (w 0x150c2ac89cf1a42 0x2fac153873f0b8a 0x17641a48b191616 0x1c1c39c849b08a6) (w 0x129403185ed0e62 0x17162538d88854f 0x17661c2804b06f5 0x16641f185c509c5))) (q (q (w 0x3d43b545c58ac6 0x282c70686be81eb 0x114c1a48beb099e 0x175c2f686350ab2) (w 0x1dc2267c49b1632 0x3d426785c5101e 0x35542f686350a86 0x126c58c85d708a6)) (q (w 0x133e42e8ac681eb 0x133c10f889116a5 0x9c31a82af0ab2 0xd245f58d550bda) (w 0x126c58c85d708a6 0x1294153800301ea 0x156442e8d14804f 0xd245f585ed0c6a)))) (q (q (q (w 0x126c58c85d708a6 0x9e03180270f76 0x190405982c91271 0x3d65cd80630f7a) (w 0x9fe647864504fd 0x273a153c2af1075 0x31c40c941c38386 0x22252c0d705d6)) (q (w 0x892267c3f50802 0x171608b8c27148a 0x3802128c11704a1 0xa0c28a45d78b1e) (w 0x233458c4609936e 0x2eb45ed8dfc8c93 0x19c63b1854d047e 0x20dc28584450d69))) (q (q (w 0x3d43e385630c12 0x2e6c126828902d6 0x19c43e0806301ae 0xff43a540f580c6) (w 0x3d6031876301ea 0xff65cd8d831271 0x3d4339c17d04a1 0x13bc69185c48ceb)) (q (w 0x1f0406b83a10cb2 0x3d43de877b00ea 0x18c33a874b02a6 0x1d425287c680eb) (w 0x1d2a03ac06301ea 0xd24674815304a2 0x1d429487c10ce2 0x192203ac17d00c6))))) (q (q (q (q (w 0x126c07acddf02aa 0x19220aac07504ba 0x12963a0825182a6 0x26dc338c647089d) (w 0x3d233ac0d70326 0x17b40aa84a51c16 0x3d601380750936 0x2c2a0aac4c11b31)) (q (w 0x1d424d83fd014a 0x1fea07ac02701ea 0x192405281531b56 0x1d424d84531616) (w 0x10da03ac02701ea 0x17b4705874d02fa 0x18c03a87bb0936 0x19cc01340f5804e))) (q (q (w 0x3d603a80f50eca 0x1d321fecc190b89 0x126c01380f504a2 0x9e03180750f76) (w 0xc4c18881eb1bb1 0x18e08b8c27148a 0x1d60d0826b0349 0xa07ac297004d)) (q (w 0xdea001c02708de 0x31419d8c1106c6 0x114c5858b1917d6 0x3d40ac80030936) (w 0x9c5b783490272 0x14dc29a8c388007 0x3d6454842a804f 0x22ca128cad10c59)))) (q (q (q (w 0x3ec318446f82be 0x12fc24984e4894b 0x1f1438d87a68c93 0x1a261d785488ce7) (w 0x5e234dca1b0511 0x1a9628f851d00aa 0x2c62168c2d10471 0x1e9420e86b5892a)) (q (w 0x1ba601a87b48d7f 0x2d0437a46bf8d7e 0x268442387610f66 0xbac18746ef880e) (w 0x1d7c37987a30f52 0x2e5c4d085d10d6a 0x1bbc01a8719080e 0x1afc2f18639055e))) (q (q (w 0x138c089861b0736 0x1254273812b025a 0x21c445a884e861f 0x1bcc20387a30446) (w 0x186c01a80030ebe 0x265c3d946b5892a 0x1ad420387610dea 0x138c0958113061e)) (q (w 0x18e4273812d055e 0xc3e2f5861b092a 0x1d8235fc61b1695 0x1e62377c75f0006) (w 0x1bca378c30f08a6 0x1c2e08981150c2a 0xc3a3849518ea 0x7f403a470d8de2)))))) (q (q (q (q (q (w 0x2e043d482ff0406 0xabc02b80610e5a 0x2a1c31c870f1186 0x1bcc30d84950c4e) (w 0x1d65cf80030256 0x1d427486150d69 0x217c37780030e16 0x1bc430d84950e1a)) (q (w 0x7f6095861480eb 0x1d1c17fc0350e91 0x1ed401a884c8c2b 0xc01a86bc8d6b) (w 0x1d625f80748de3 0x36d2385c7370c95 0x14bc3d1470d8bd6 0x2a8401a8bfc8e2b))) (q (q (w 0xb1c1678a568e2f 0x12c42b3864e8e33 0x3b400d80e88c9f 0x5b41ac897a8037) (w 0x1d4610a8aca8e6f 0x1d6e67280551535 0x1dd61a984990871 0x25623c1c2cb1215)) (q (w 0xe3a3c2c15913ee 0x7c3cb47a188f2 0x3bc217842b007a 0x79418847f181d2) (w 0x94c01f8c9a9013 0xa1c145801b01da 0x1d82405ca2d1012 0x204e377880f8646)))) (q (q (q (w 0x152e34a86d50a95 0xaaa41ec60d1579 0x2cc61342ab8242 0xd4001879a909b) (w 0x1d240018614909f 0x13f45b0892290b3 0x8fc6c3485d8bca 0x1b7e2fb86de90cb)) (q (w 0x291a438c4870c55 0x208c25b48818a9a 0x22461758c8e9047 0x10aa452c4750c61) (w 0x275a454c0af082e 0x252421548b38932 0x4fc09c89a4916b 0x4e40d984f90abe))) (q (q (w 0x2b7c28741b3827e 0x17cc0d948d18a22 0x6ce2f281b291ab 0x196438780350d9d) (w 0x6ce2c781b291eb 0x34003801111e9 0x285209fc13f0272 0x4fc0d948f58526)) (q (w 0x1e3c37886ce8367 0x3400880070366 0x246e05a88b49217 0x23524aec49309cd) (w 0x22d246ac58f1216 0x24545dc48b5891e 0x1c82485c60d05d6 0x4400686f1130a))))) (q (q (q (q (w 0x1e3c46a86e3000e 0x3400880070366 0x23560968baa8367 0x1c00681b30d9d) (w 0x34c22141b38022 0x25ce2a2862a922b 0x25de05580b90a01 0x148c28e82030b15)) (q (w 0x148e2c788be8407 0x14ac6c4458b867a 0x265e2fa84389317 0x22fa291c5f30a45) (w 0x115c38b899f8bca 0xe04036840e934b 0x97454c49a986f6 0x22fa4d5c1b30be2))) (q (q (w 0x26ac22b878f0de2 0xcdc19e858f0be2 0xe4c1cc839f1542 0x2f1435e49ab8366) (w 0xe7c4d587170d8a 0x26ae0d983990726 0xcdc2c78a7d1351 0x6cc1c983990672)) (q (w 0x163c4d289ab0dc6 0xe641cf8337067a 0x1b8a4d2c1b30726 0xcf419b89ab0a46) (w 0x26943c78aa10de2 0x6cc1c98399073e 0xe4c313858a8a47 0x2b322c5c1b3066e)))) (q (q (q (w 0x115c21c49a58bf2 0x2945c18ca69353 0x1cac22b8af317ea 0x162c36286f10e2e) (w 0xe7c550833b066e 0x162e0d983930732 0x162c2fa83230d79 0xe7c1c983991542)) (q (w 0x162e4d586e30366 0x14ac39589a50db5 0x148c278858b0a5e 0xe6419c839f067a) (w 0x3002291c1b30726 0x175430f86210492 0x1132124cb550aea 0x187c6b7458b8b6e))) (q (q (w 0x1b6e2fa8b028c43 0xa8c0d882fb05c1 0x1bc6201837e85f7 0xdec44bc897117d) (w 0x56c015837e934b 0x22fc27b81db076e 0x2b44167862c9357 0x2a433049b78d2a)) (q (w 0x274e0a98758939f 0x18124ebc45713c1 0xd242f3843f0ba2 0x1fb422b826b04e2) (w 0x27863058abc93bf 0x3812501c48709b9 0x102c3824a0b86aa 0x288e02b8061070a))))))) (q (q (q (q (q (q (w 0x6c40e781db18ad 0x20ac2e88888839f 0x34fa415c26f0bce 0x20aa444c1650a56) (w 0x20ae3d4875908ae 0x25c42f388410c09 0x1ea43f6875901ae 0x277c41584570f72)) (q (w 0x4643d487ed0eb2 0x9bc5e98c068c0b 0x18143e38457142a 0x18163d487ed0eb2) (w 0x992415c12d15e1 0x36da420c0b3059a 0xd245f64037806e 0xdc2f3898912e3))) (q (q (w 0x277e2a784f69313 0x365a4b8c9711745 0x75c17a4a278166 0x4a44f2823d0656) (w 0x1816513860483af 0xdc24c84930011 0x28ae2fa8ace9453 0xc4a519c4991af9)) (q (w 0x334a523c1cd038e 0x107c5154a498c46 0xa246c2889e9497 0x35c18287e11736) (w 0x50400187ef049a 0x1ee43d481530eb2 0xae42374a4d8c0a 0x1e0c05480b714a7)))) (q (q (q (w 0x93414481f1113e 0x1e543f0875914ab 0x35c00187ef0282 0x3e42524a578e7e) (w 0x114c51180ed18de 0x129606b80030fde 0x288e1b1806506fd 0x4a417a82af0651)) (q (w 0x1c14549848b0c62 0x150c25287c71266 0x55c279834909ee 0x1c8c6b18b430a5e) (w 0x1cfc06b80030fde 0x2992391ca570bea 0x2f842a18631055e 0x30ca531c58f1526))) (q (q (w 0x298c3e9807902ca 0x1c14549840b0252 0x11d422987c71266 0x107c0628c3f1456) (w 0x1ee406b80030fde 0x1e61a4858f0bea 0x79402f86d90ae1 0x31f40c5818d1962)) (q (w 0x35c702816506ae 0x1b662058a228ae3 0x1c1425289330f8d 0x1f4c5f085430db2) (w 0x1e4363803b0ae2 0x1e540ab81590692 0x17d43dc80d70282 0x114c64940798b1e))))) (q (q (q (q (w 0x1b6438289330f8e 0xf2c3c944a586c6 0x295c03c873e8ae3 0x1a4a03cc7b90e46) (w 0x58c52280fb0576 0x6440c681e5042e 0x1e543f080ed18de 0x1fa400180d70fde)) (q (w 0x7960a087230e7e 0x6146738c7d0cc5 0xb3c2a386308fa7 0x1a741798a2c9457) (w 0x57c515866908de 0x16c15d87d30316 0x2a3c58c47d380be 0x1f4c23a84e5094e))) (q (q (w 0x2e0c3e384530812 0x35c3f787950fc2 0x1fa43c387050006 0x1cfc18280e50226) (w 0x3960f281410e46 0xc0a515c4111745 0x1024515844d06aa 0x122c3e94a6388a6)) (q (w 0x3a40528a630f8e 0x1c140f2805701ca 0x1c8c03c87e90f0e 0xc1406b8a4d0e7e) (w 0x1fbc0a087950fc2 0x18143dc87a90006 0x4944af821a80f3 0x1f843ca80790ee2)))) (q (q (q (w 0x114c1a48c9281cb 0x87c031818a83cb 0x283c1aa81e50fd2 0x1f1c2298a2b089a) (w 0x1e43b880a501ca 0x1f843ca814101ae 0x1dc461387a90f72 0x18e3dc80d700f2)) (q (w 0x216c61f82af1149 0x150c363841f018a 0x5641a48be1094a 0x1fbc0318d631686) (w 0x17f414d80d70006 0x5f452b85f500f2 0x18e3d486050f72 0x274a072c6951805))) (q (q (w 0x504031873f081a 0x1ee43d480030fde 0x18e30280790ee2 0x1a6406a8059044d) (w 0x79c34986690a02 0xfc202cc313061a 0x1e626e84d9078e 0x42a0f2c2c71761)) (q (w 0x42e216842b067e 0x10f210dc5e5176d 0xfc62fa841f018a 0x1462252c2d91799) (w 0x2e0228cc4f3194a 0x1fcc26e4605858e 0x155c6c046998906 0x310c4f1844e8aaf)))))) (q (q (q (q (q (w 0xd3c5c6472381ae 0x20e41a4899e869f 0x1dc62e885cf0bca 0x18542fb884911f5) (w 0x8140df46158eae 0xbfe17f87568f2b 0x1d2c3e9c4af18d9 0x1d3430a87591b52)) (q (w 0x212417f8747103e 0x1d2406b87570e4a 0xbfc3a38aed052a 0x301c2e88b188fe7) (w 0x1d1c3ab881f8936 0x132c3a0484985fe 0x18543ac86070526 0x1fcc3a485fd05f2))) (q (q (w 0xbfe424874b05fe 0x10161fc84051a39 0x200c30ac34713bd 0x26842e7812d1392) (w 0x269446784e68fe7 0x31b41aa812d094e 0x1dc43a38e050826 0x189c4d085cf0fe6)) (q (w 0x179422c80d705fe 0x23d43a4874d0e4a 0x16c40ef87948ee3 0x9fa0efc2a30b66) (w 0x9fe65884450a16 0x25a23cac8e30e8d 0x31043a347f38232 0x27cc05048038eaa)))) (q (q (q (w 0x28c15440a18bee 0xaa6129846e8147 0x21263a4892b0e8d 0x119424c84c11a39) (w 0x23ee110809c919f 0x1d544cfc5f71341 0x109440149d38e96 0xbfc4e9848b1092)) (q (w 0x33643a648038eaa 0x12bc149872518da 0x1d5406b88030eb2 0x2b4431548498e92) (w 0x2124303875493a7 0x277e3be8c349093 0xbe43a484af0fe5 0x1fce17f88030eb2))) (q (q (w 0x1d52401c4af08f5 0x1dc23f9c8490fe6 0x1fcc3a587551346 0xd44d787568ee3) (w 0x27744f584488fe7 0x278e2008af89093 0x21423f9c7f30e91 0x3472117c22f141a)) (q (w 0x2f823bac5f10eea 0xcc220454f8a9e 0x154446e815b08ea 0x2f8427e87570a86) (w 0x13cc28185f1146a 0x45407444418b1e 0x102c48486ec90a3 0x27ae59c874a9213))))) (q (q (q (q (w 0x1d220f2c22303c9 0x1d1c42c8757135e 0x124c1f98d1c93e7 0x22fa515c9f3076a) (w 0x28d61a485f109e6 0xed423a83e31212 0x27cc515874b10b2 0x27cc4848d8a93e7)) (q (w 0x28ac3a5847507c6 0x34741f984a29213 0x27aa4f9c859076a 0x11d41f189f30926) (w 0x1d1c191874893d7 0x242648489eb13e7 0x11d41f1811f09b9 0x183423a8aba93d7))) (q (q (w 0x1dc43a0875505fe 0x267c3ac4a2b9212 0x1d2c48487551456 0x24243b8874113d6) (w 0x27ae5d087589213 0x18c2515c55117c1 0xb1c48d4a4d95ee 0x21643aa491b891e)) (q (w 0x1d6252bc62705fe 0x1ec0ee4a6385d6 0x90203dc22d0252 0x242427341dd8816) (w 0xd84093424189d6 0x126468e412780ce 0x345c0e2831094cb 0x299e09282eb1016)))) (q (q (q (w 0x26a2540c61f15a9 0x81445c45e78bce 0x81630c86551826 0x299245cca570ead) (w 0x158c38549a98926 0x273e05b89ce94cb 0x74615181d11b95 0x145c05b801d03e1)) (q (w 0x2a0e05987488a2f 0x1d7a210c4211145 0x220438e48a3858e 0x1c84542c1390366) (w 0x2a4e2f98b04951f 0x256627e8959066d 0x564291c5230d99 0x1c72366c5f312b2))) (q (q (w 0x87c4d649598366 0x17cc0ab8c149533 0x1604310800e9577 0x22d605a88b48c43) (w 0x2af639680350e5d 0x1eda1a9c35309ed 0x264e3cc87491326 0x1e8c3f389b10f65)) (q (w 0xd4e2f883529597 0x10fa374c6e90f49 0x3482567c41d172a 0x28aa56ac4930932) (w 0x214a515c5f10692 0xc3431881e70756 0x2b665908a5d0626 0x2b7e44c820b0549))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c2e04af9822e 0xd414b82d915f7 0x154c31a4b038006 0x35a43288dc5097a) (w 0x2be43d486190bf6 0x38445438b030ebe 0xc01a8627052e 0x4b416c86e48aa7)) (q (w 0x1b960598c3c8c6b 0x2be608288db0cc5 0x4ee0d9813b0e39 0x29d45aa81f911fd) (w 0x7e62f88b2a8367 0x1c761438d510511 0xb1418581c70c59 0x9f40f989dc9607))) (q (q (w 0x124c24c872a960b 0x1341008178961b 0x2562026c52107c2 0x178c35a42019bda) (w 0x2c866aa8d308d6b 0x3712592c5e31ba1 0x21944ac4b2b8936 0x1466281851890cb)) (q (w 0xc3a42dc5f510b5 0x2a145034b43897a 0x9b62f5826c940f 0x383a542c12b1b85) (w 0x31c3c24b4b8932 0x20e622988388f0b 0x2f02436c29310d9 0x4fc32e4b5388ae)))) (q (q (q (w 0x205e2f288168cbb 0x75a2a5c5330a95 0x115c4c441398272 0x77e0e881de83af) (w 0xd024c4c959168d 0xafc16443418bc6 0x2d1e2f58c088593 0xb4a404c2e91011)) (q (w 0x14ac08e42d38be6 0xd9608f8364823b 0x1f9a56cca5b15b1 0x1f425aac73d0a5e) (w 0x15c6374b578a52 0x2d5e5ab87e696c3 0x37ca2a7c3470a9d 0x26bc3f74b678c3e))) (q (q (w 0x1f745b14b7f806a 0xb145734b63806a 0x2e364d78b629703 0x175447f81f70a3d) (w 0x48418841f78bf6 0x2e5e00485228623 0x62c0e381c50379 0x18344db4145828a)) (q (w 0xb3c0de49b7871e 0x1e74296872c859f 0x183c22e862e9763 0x1d7c5c6876088bb) (w 0xd361a684fc9773 0x2f06150829f050d 0x35c49a85710895 0x28961488a248ae3))))) (q (q (q (q (w 0x236c3fd89771a15 0x17c05c80ea9787 0xd4001879c97a7 0x27461e589d097b7) (w 0x3ee07c80fb1129 0x1cb25eec23d1b25 0x25725f2c73d0006 0x35c3db495d897e)) (q (w 0x29f45e4875697cf 0x23d4292876f0fde 0x2d025f4cbe70e7a 0x21343b74b418242) (w 0x35c14887570526 0x213639e8be90f6e 0x240247fc58311fd 0x1edc1758be982ca))) (q (q (w 0x2b6c41887ef0fa2 0x300e42684590bca 0xa241268daf05fd 0x21340b28c030ede) (w 0x268c3e8484d97ce 0x5943fc484d909a 0x14143ab47f98a5a 0x34441b080b30d8a)) (q (w 0x2ed45d184930bb6 0x114c0528b0b069e 0x268e3db8b8d0f4e 0x2f9e20e84931631) (w 0x344c1a484530709 0x2d845c687a717ce 0xdea4d1c7b71346 0x268c1a48be71a26)))) (q (q (q (w 0x1edc5c687a708a6 0x30ec421819e9347 0x1c0a5b0c28d02a6 0x143441b4c038246) (w 0x35c33a84af180f 0x22ac0e288f89813 0x1dba60ac1251016 0x29143494c198586)) (q (w 0xba43c887dd1832 0x1bea60cc76f05ca 0x614254816f0c2e 0x31f454a8255089a) (w 0x1a5428086850836 0xb9417486930d1e 0x3b429f8c190626 0x30540748a670036))) (q (q (w 0x4943ee879101ae 0x2b9c22346178ede 0x30641898617042a 0x3a4076801b0a7e) (w 0x1f743b78125182a 0x1f4a10ac0d70f22 0xd1c378461781ae 0x2862ba80a08d0b)) (q (w 0x1bc630f84c70ca9 0x1f146728cd90fdd 0x2ed422983710f6e 0x1a4362815b018a) (w 0xd2436c8a2b16de 0x1cf429687d116aa 0x17ec48687ee86e3 0x1b14234825903f2)))))) (q (q (q (q (q (w 0x1c842828ac90db6 0x10741aa834909e6 0x7e46cd875683f3 0xdfc1af87b71a22) (w 0x153c36c83710ce6 0x1f4421285f10692 0x1cf45aa840b0a5a 0x11a65c687b686e3)) (q (w 0xdc61b886738f4e 0x1c0c2038de90f89 0x1b665aa873d06e2 0x1cf41b88de90e05) (w 0x114c5df8d1086e3 0x1b641b887c517ce 0x1e9c2f883490a9e 0x14b43e88b5516c6))) (q (q (w 0x2fea1b8c7b70e7a 0x15dc026815d094e 0x1f12119c23307ea 0x8cc6888be719b2) (w 0x1e9c2f8854f01ae 0x33943f787b716c6 0x7e459e87568467 0x344406b8be70f8a)) (q (w 0x2d8c3d385f10a9e 0x8cc1af83630f6e 0x30fc562883283f3 0x283c06889c68467) (w 0x2c2c3e2844d0892 0x107c36280170066 0xef41d282330822 0x13dc45f814103b6)))) (q (q (q (w 0x1e9c2f88b6f0692 0xd541b187b716c6 0x1cf439087910fba 0x5e0fc84f306e2) (w 0x13cc5b783491355 0x7e433982338be2 0x352c27b46d9802e 0x17ec56646fb868e)) (q (w 0x1c0c66c80650fde 0x114c3e287b70f0e 0x50445f89a50df6 0x11a43d38b6f0692) (w 0x1f9c00b86d90be6 0xdc439e84f303f2 0x11a665e82d4802f 0x23e236cc6630cd6))) (q (q (w 0x172436e47d385c6 0x20ce24287a68b93 0x32b42808a451161 0xd92458c117020a) (w 0x3bc02e82270c9e 0x199c2808a450d2e 0x226443988e51bb2 0xacc16180d3019e)) (q (w 0xbac0928d1714ce 0x2dcc53380d31162 0x10a41d3893c844f 0x1d245b18413024a) (w 0x236c31442b38e8e 0x10a415981250e86 0x1d1c209842b0172 0x40407742b38e92))))) (q (q (q (q (w 0x287c501410181d2 0x1cc25684a9071e 0x136407b889480e7 0xd96257847908c6) (w 0x2662231c4af1609 0x1d5c37686298916 0xdd2327c77110b2 0x166c2a184f30be2)) (q (w 0x261c28f43758416 0x27cc2fd84f316de 0x40466b866a8d2f 0x168426a8a1f11b6) (w 0x12bc5688965152a 0x1d642b4856706ca 0x27cc1ba85610d2e 0x193c11e8725183a))) (q (q (w 0x163c3a1874f053a 0x1dc442c87570e92 0x335c36c43758416 0x48c3b480d501a2) (w 0x307437689331996 0xdd442189bd0e4a 0x163c3a1874f0e12 0x1dc442c87570e92)) (q (w 0x23cc0d940d58416 0x15d45b38657080a 0x10245a641b38e12 0xdd622981e50dda) (w 0xaca202c1170c09 0x24f2159c4250906 0x2e8447044d5824a 0x1dc40be82950e82)))) (q (q (q (w 0x1d2a302c2ff0bfa 0xacc3ca464f936a 0x18143ac85f70c9e 0x1d0417f817d052a) (w 0x3472302c5fd0ee2 0x286437882350aae 0x155e2fb870916d2 0x317c327c69500e5)) (q (w 0xb9417485570ea6 0x1c945d0875905c6 0x4944b484a70c0a 0x17f43b8874105fe) (w 0x22aa302c7430e9e 0x14c432742118422 0x1d0410881251a52 0x1d0c17f85fd0ee2))) (q (q (w 0xb1c17f45318e9e 0xc342fe87710e82 0x45c2fe87710e82 0x193e2fe87710e82) (w 0x298a1a8c3510875 0x17f43b8874115b6 0x193e32784590bca 0x2332118c23b0461)) (q (w 0x19620ebc5e703ae 0x8ee2ed8bed0056 0xbfc2f28adb13d5 0x1d2c2fe87710e82) (w 0x2a3234bc7490c9e 0x152404347958aa2 0x1d02043c6d5071e 0x1d2c17f87711726))))))) (q (q (q (q (q (q (w 0x1a5c2fe82f90c9e 0x1b560928c468a93 0x1b541c78d5b1991 0x240236ac4a90826) (w 0x1b543a9855705c6 0xd5c2848549094e 0xe343ac874306b2 0x1d3c15987250646)) (q (w 0x1a5c17c8749024a 0x1dc43a0864f0e96 0x104c49a82ff0bfa 0x1a5c2fe82f90e92) (w 0x1d2c30285308567 0x1d242fe82f90c9e 0x129c55c43598d2e 0x2e8447587530eb2))) (q (q (w 0x120c3b8874106b2 0xbe4327874b05fe 0x1d3434b87490bfa 0x291c0de42b38566) (w 0xbfe0968c5085f3 0x1d1a1acc4111631 0x2fb217fcb8d05fe 0x22fc1c888391452)) (q (w 0x17c42798b6f0692 0x242284c4530b1e 0x3540ad86ed00d2 0x1d2c0ed83b70f0e) (w 0x13dc45f81410062 0x1c941a48b6f0a12 0x17c43a984f310b2 0x246159875513e6)))) (q (q (q (w 0x347206ac48b1671 0x14262ba8b670e8a 0x2362298c3bd117d 0x2e9c3ab454988ea) (w 0x155e159875510b2 0x122c1638ad909b9 0x193e1e38c768c0b 0x121c26b83ab0c55)) (q (w 0xe8e20583a289af 0x114c68e89a910f9 0x1b563f987468d2f 0xda3b8c2e90ccd) (w 0x29d40ad890906da 0x28ac5b78ce51402 0x30c465847f38e12 0x59406b8c4305fa))) (q (q (w 0x1fce39287f30e9a 0x1a7431584870d19 0x94c2b282f315a2 0x32c414584a90b72) (w 0x5941ab8c430512 0x8cc3a6487381ae 0x1d0c3a7835510e6 0x1fcc3a983050c4e)) (q (w 0x8ce39287590e92 0x8cc70280910e99 0x1c943ac87490fe6 0x22c2119c74b0daa) (w 0x1d0c3a7812511b6 0x8cc3a087250e92 0x11043a642338e96 0x18344f3856b0822))))) (q (q (q (q (w 0x514335456b8e92 0x22b41c781650742 0x1d0c3a9856b180a 0x9f454a8c3508c6) (w 0xd2430684af09ae 0x1c943a7874906ca 0x163c04889de828b 0x1d245d08741028a)) (q (w 0x24636a874b0466 0x7fc30f84c70e21 0x33e45a881791a3a 0x153c279852f0eb2) (w 0x2dbc0ad80050be2 0x3074296874d1456 0x295c3ab80910e4a 0x51636a82b30eaa))) (q (q (w 0x12bc2e884111091 0x13cc3a481450882 0x14b460e874d0692 0x1b5452b87570122) (w 0xacc3aa874b0e4a 0x1d2c66c87488123 0x11ec6048bfa828b 0x12bc0a2874d01ae)) (q (w 0x1c8a0a2c74b0e92 0xd5c3a685fb09e6 0x1d6425680d7089e 0x111a0a2c74b028a) (w 0x3a4048817d0e86 0x35c076853f0036 0x2441f58a788123 0x3b4074801b0a7e)))) (q (q (q (w 0x5143a1874f163e 0x21643ab874b01ae 0x1d2c08c82b30eaa 0x1d5c245874b1672) (w 0x1d2c159875510b2 0x51608f86048123 0x27e2048c0910e91 0x10745a441e183c2)) (q (w 0x1d0417585568467 0x129c402874886af 0xd5c3ac80910366 0x40e08180908367) (w 0xd5c3ac85750366 0xd9606b87488367 0xe3e0b281030516 0xe3c2b083651961))) (q (q (w 0xacc3aa852d02ca 0xd5c3ac81b30e9a 0x1240bd41b38e4a 0x8d40a7819f034e) (w 0x31cc1a2875c829f 0x26a4203845317fe 0x15ec3a48b8d0e8e 0xc44376417b8122)) (q (w 0x6cc4f481dd0416 0x1d040bd80910206 0x284c61781928207 0x1d2442c80d70eae) (w 0x1d6417582b30eaa 0x40e3a0874d0206 0x1d0417580dd0e91 0x1304284417b8206)))))) (q (q (q (q (q (w 0x40c0bd87590492 0x40e04887090366 0x1d2408182ff0121 0x114c41589a882f7) (w 0x2440818b8d0e8e 0x8ca081c74902f6 0x1d245c687471212 0x6ce416874082f7)) (q (w 0x776484882d0121 0xffc1f9817b1a39 0x24409087fb014a 0x5ee0ee87410e92) (w 0x2440bd84090dd9 0x90446784ec82f7 0x2420eec091025e 0x45c16e4233898a))) (q (q (w 0x18c41e1860f0a8a 0xdd423a89a90c5e 0x7743a08233058e 0x2e343a387430e9e) (w 0x21643ab80910e92 0xacc3aa81030ea6 0x7943ab41dd82f6 0x1d54081875310b2)) (q (w 0x7760ee86ed0566 0x13aa0d9c0910366 0x6cc4d484c1025a 0x1d1c0bd81dd0e82) (w 0x114c0488749171a 0x2443a48b8d0e8e 0xe6c540417b8eb2 0x114c1a2837a8367)))) (q (q (q (w 0x310a0eec09107fe 0x28d2119c0d719ba 0x40c45c862703ba 0x151c16741dd8daa) (w 0x1d0c3a787491922 0xbbc30683170483 0x362c4ee8a1305e2 0x5ec081877d0ea6)) (q (w 0x22e40ee82b30eaa 0x5ec163890a83bb 0x1a5a124c1030ea6 0x2440ee835f17ce) (w 0x27cc1248741025a 0x5ec13e84a70122 0x26a41ac84488493 0x2441af874913e6))) (q (q (w 0x92432381dd06aa 0x107c371424982f6 0x114c6ea8be70eea 0xd8c3a48b8d0e8e) (w 0x924167cc1d06be 0x40c04882b30eaa 0xb3c3aa424983ba 0x77408180910566)) (q (w 0x1d4c12089dc8123 0xbbc178817b0206 0x18341248a13062e 0x244081875302f6) (w 0x18243a440919172 0xd5428785b50c96 0x362c3a6877d03ba 0xacc3aa81030122))))) (q (q (q (q (w 0x31843d5409182f6 0x2c5c12b8a488207 0xc9c168832a82f7 0x90611782a483bb) (w 0x31341db8b431541 0x126c5fb845309da 0x1ab41d3868c8493 0x158410588d10b3a)) (q (w 0x1ddc3d786570652 0xacc2e18a368567 0x16ec20a82fd1b42 0x14a405a842f0856) (w 0x35a423a8a0d0f5a 0xf0c64484c11bfe 0xace12487990e26 0x6cc13085c31b29))) (q (q (w 0x6ce24a84bd0a06 0x2ec0d9870d0f59 0x12544138091049a 0x1ecc38982b31542) (w 0x2eaa0d9c2490f32 0x1eac0d9849d07fe 0x195c0e885ae8367 0x2a84260857b07f2)) (q (w 0x15344f68495093a 0x74630c871316b2 0x17ec2ba84f30d49 0x90c4b789fe8493) (w 0x251c04842b38416 0xb4661687ac859f 0x354a17fcc3b0121 0x12745504311880e)))) (q (q (q (w 0xb640484357892a 0xd961d6862486b3 0x251c0488a831271 0x2a821bac2af0e26) (w 0xe021c7c4bd0982 0x1c845b043ad80aa 0x3140b886c487d7 0x9d413c8151138a)) (q (w 0xfac0ae82890496 0xa3400180d70bea 0x314548415182a6 0xfae0678ae284eb) (w 0x110612c87850d89 0x94c14444479336 0x12bc0b2890105e6 0x17c06b844b072e))) (q (q (w 0x291462186a3088a 0x381407680e9088b 0x5c3e881650e6e 0x1f143db811901ae) (w 0x1cf43c88aa508a6 0xc1422386c50126 0x110413b89c503c6 0x1112049c5f504ea)) (q (w 0x3b407481f3014e 0x59470289011962 0x1f1408c80d70f22 0x5e00b87d083c7) (w 0x268c1b8873d03c6 0xc14049803b0f6e 0x7ce2798a928127 0x1edc39b89a303c5)))))))) (q (q (q (q (q (q (w 0x8dc1944017802e 0x187c32a41e385ae 0xdc400b42378bf6 0x1fba00bc73d060a) (w 0x275c30187d10c2e 0xa3c39e85f508ae 0x5c3f5884d0f8a 0x357433240178f6e)) (q (w 0x9f432583cf10a6 0x1fd45888c0485af 0xd4624c83508883 0x77212ac2550551) (w 0x7761478a1d05ea 0x34bc30384570195 0xa3c0ee8011000e 0x25d43d940cb8bd2))) (q (q (w 0x1f020eec4590f82 0x77430342a9942a 0x65a0eec091051e 0xa3c5764445895e) (w 0x32c0ee87a3088f 0x2d3c56540cb8122 0x97466287cd1322 0x77647a87390196)) (q (w 0x5560aa8aef158d 0x1ce20eec1dd0f65 0x118e06b824d1666 0x1ecc2318b910f99) (w 0x25843d1446396f2 0x1f0423184570f66 0x375a0eec0cb03ba 0xde4441886d03fe)))) (q (q (q (w 0xcac19682a303be 0xa4c11f88650c0e 0xca468d85b28547 0x1bd2196c2430816) (w 0x1cbc389832d1996 0x1a6c347432d8546 0x13cc3d68165196a 0xcb43dc860d111e)) (q (w 0xae40a081470bca 0x24e44108783055e 0x1cbc3d784830176 0x2dcc4b3824d0546) (w 0xd438985c0865b 0xcb4339824d10c2 0x5943ce432d8176 0x12bc06b8bfb19b2))) (q (q (w 0x1e72284c79908c7 0xbf406b80a11666 0x1ea412682a30e5a 0xcb43cc872d0a12) (w 0xcc42e432d8546 0x115c1a48ba30cb2 0x23f42e785d10a13 0x774151825d065a)) (q (w 0x15d428c432d8196 0x155e50d8ac08a33 0x21fc1df804b17dd 0x28443e2456b880e) (w 0x15ac5a9459d8826 0x272422c84071322 0x180e5788bfc8ad7 0x13b423284a70b96))))) (q (q (q (q (w 0x35c4e48459080e 0x260c426456b8ad6 0x9342b585cb93b2 0x11642e5456b88b2) (w 0x172c5788aa08b97 0x13b4232824d0ad6 0x13b64e48459080e 0x1eea2b5ccc50e61)) (q (w 0x15ae3d5856b1722 0x1eac3cd80350b39 0xa8c276856b08ae 0x32e06581dd065a) (w 0xda42e0831f1629 0x1cb209fc25d027e 0x776398872f12ce 0x1ea45ec86f117f9))) (q (q (w 0x278c18d896708c6 0x1e6a151c8fd0642 0x23f408982a316f6 0x332c4a942a39342) (w 0xc6e3cc87ab0176 0x268433981dd0546 0x2f143cc42a391fa 0x26c4096879a8643)) (q (w 0x259c23187a8865b 0x17dc190832d865a 0xc8424481dc8643 0x173c2e885090ce6) (w 0xa8e12e83050546 0x77418d832d0195 0x2bb450a85250ce6 0x4fe065813f0546)))) (q (q (q (w 0x221c3d589af0f35 0x7761498aed11ea 0x16cc62b83790455 0x2c942a6822b847e) (w 0x2bb432081dd0ce6 0x77609f82930c0e 0x357c42380350f51 0x259c3e342a3962a)) (q (w 0x19cc47a87b90f52 0x14941498aed0546 0x4fe09f829303ba 0xa3c57689af0ce5) (w 0x774222879a83bb 0xa3c5768673142a 0x7744d787a883bb 0xa3c5d98aed0ce6))) (q (q (w 0x1ea44bf879a83bb 0x77442f803508ea 0x28545d98bd70b9a 0x44c048828f15da) (w 0x332a0eec13f0196 0x1c4c10486f5016a 0x2372151c799051e 0x1c4c0a68673090a)) (q (w 0x1cbc11585430f32 0x2ecc3d587b90546 0x7745768607142a 0x24414785e9139a) (w 0x25d43d1413f827e 0xa3c09f82a9088e 0x2420a6c13f0f66 0x32c0a6811318ea)))))) (q (q (q (q (q (w 0x632065c13f0f66 0x34c66f81f101c2 0x22dc56982ef019e 0x26143f340e182ca) (w 0x12bc6048c42829b 0x5ac49f81f483bb 0x8ae17881ed0ada 0x286a151c0b303e1)) (q (w 0x23940fa42a98a2e 0xbc40f6856d02d6 0xc01a87a283db 0x1f940a687b303eb) (w 0x2e343d1414d8196 0xc8622987b30637 0x552196c3af0da5 0x285a0aac7c11166))) (q (q (w 0xabc13d89350056 0xfcc3f4860d0c5e 0x10ec563815508ea 0xd442ef8411083a) (w 0x1334063880d0696 0x1e8c2fa81f50fce 0x2a94291434b971a 0x2445c687a30696)) (q (w 0x1ecc06587e5029a 0x11b42498bba8697 0xc0a0aac4cd02aa 0x192c171810f008e) (w 0x130c04083e10ac2 0x1e8c5638c1106c2 0x7d43f3860d171a 0x29442886fe8103)))) (q (q (q (w 0x124c324843d0812 0x17d406b88390102 0x1392087cb8d0f46 0x304404084a70932) (w 0x43c208841d0896 0x2e343d181550fd2 0x2441a587b301ae 0x20606587e5029a)) (q (w 0x202087c36106f5 0x2692040c321025a 0x536590834909e6 0x200414481eb0e31) (w 0xeac3158cf30c62 0x2c7c25684af14d2 0x122c08c819709ba 0x7d43f380d70faa))) (q (q (w 0x1f0406587e50f66 0x29c4e341558102 0x3a400d853f032e 0x554091876901da) (w 0x1f9c06b87890faa 0x32c3f287b303ea 0xe72040c0810f82 0x105400f83a701a6)) (q (w 0x3a426e80ef082e 0x2d44ad894f12c6 0x1aea0aac119090a 0x1a6403c41f58ed2) (w 0xb3424588a680f3 0x2ebc37a43039306 0x1ea2190c7990e5e 0x2121a5c7b9171a))))) (q (q (q (w 0x2e3438940858a86 0x2ff21b4c70f06a3 0xd3a1cecaa1171a 0x2e343ce43a788a6) (w 0x8bc2d943af8f5a 0x544049422f8a9a 0x1eb2049c7b70ce6 0x213c3d5415197b6)) (q (w 0x10862108012887b 0x8da223c84d0f89 0x11643d54463897a 0x12f601a87aa88db) (w 0x119e31184671659 0x1ca276c2c50d29 0x40403945098cd6 0x15d42ea81608203))) (q (q (w 0x2dfc3dc456b988a 0x16762f48a248adb 0x9ea22ec45d0c09 0x2dba2e5c259018a) (w 0x18262b687a900c6 0x1aaa312c2c111d1 0x25d440d44a98952 0x366c048466b8bfa)) (q (w 0x1676335859d0d1b 0x49406b8b731a01 0x167405b80a9049a 0x35c59f850302fa) (w 0xba4108459d8b3a 0x4945b980730d2a 0x19ae1728d288423 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,77078356160951919358484642),(11,9298118385985264091260),(13,2147663877),(19,544994385696464934),(22,118761216065669),(23,66800826099900788803485832),(24,98967322140813),(26,16979255381),(27,990910679572848773),(38,71939609662745970086559912),(40,1148550410023567522),(41,999908529421893767),(44,1248986025297982627979650956592889713989402628),(49,139649050722388),(56,4169459613798484017169),(57,1010196855158174857030407831584),(58,1139534415480692820),(60,831933489464146074151954939920),(61,7674764375102714142865),(63,14905478176593689411616),(64,16107708528),(66,7315431461),(67,8275532637153536919841301003255852),(72,1474612),(73,9298028309044913995897),(75,47830500802579),(76,999887088206897294),(77,119859586490514),(78,468400752277372945),(79,32987496529925),(80,9408961006405741428833),(81,9076897086833220346011),(86,62128917159968),(94,972891332119953543),(101,16711688304),(106,8389402704),(108,1787976885251268612),(109,47832111587335),(110,127002116546622),(111,38387305919408949462474773),(112,38387305950939093246844969),(114,2211045118801780238390740591689772),(122,414377898989232148),(125,69827377242133),(128,2535581006945450578922960612229140),(129,123151611248725),(130,2751725573),(133,9335137915541976948756),(134,65894242622850079749456006),(135,972891882614456455),(136,999903581216817175),(141,1080930438203580457),(142,572019281995571222),(147,959381083732123783),(152,21103644531929143014340069997037010948),(153,2150098844208105591415719610859524),(154,139103388999853),(155,21103786620222155856239404744622260228),(156,869295894495010961),(157,15503483006),(158,77077913330979720920457388),(159,136905372475504),(162,4612122917074501124161),(164,1315075283132653572),(165,15089828503949330661380),(166,5111771407402911342102034661711977),(167,8892366572609047208105),(168,139103656943718),(170,58280626528322),(173,810742502202318980),(176,1148555359906750654),(179,626468994877572400713565511733),(183,10847144907794660253702),(188,95668787273862),(189,542276074888402492170289037457),(191,1144034166146474110),(193,1108018014988288207),(201,5839044670),(203,8389402718),(204,1099008065612054692),(214,53332421566496),(215,1806001728584532012),(217,631425893448941003571571982422),(218,4362584112),(221,563003285574426692),(222,69827377856572),(223,102266259734690),(225,38387859393796452441759781),(231,1144046811939709093),(232,1148557009375469654),(235,9187469457736521384104),(238,572014334193705047),(239,1085481872224919714),(240,15905955972),(241,7121298995898500776081),(242,68727060570129),(244,7674728292422779461664),(246,69825900986415),(247,1842020080779714564),(248,3557064724),(249,132506654777517),(250,8032143720095996126456660919320593),(251,77078282337941328869294242),(252,1135039612752035964),(253,1315097823993462788),(254,123709958094993),(256,140204443983974),(257,76775866424604137023455430),(258,77078356160953570572337314),(260,869295895300292753),(264,309519165886895822622364745772),(266,1135012667535925335),(269,136904701411492),(274,14905478176593689296928),(275,69826102698049),(277,572014334193319983),(279,1139543210836107426),(280,1085469776657268881),(281,69826438160422),(283,1148544913472446654),(284,1085473625552068770),(285,7859263342685864657033),(288,1139543211976958114),(290,1112492474403037348),(291,10000015447),(292,1148550411634196648),(296,2535603291981519605144082547425326),(298,32038969419713175794016260),(310,16980394189),(313,846777897163456660),(314,9298118379386046562428),(318,69827377741886),(319,314470019275912682452529242134),(331,139103724535895),(332,4685932413567103205380),(337,434212),(338,139104395993264),(339,1148557009576886333),(340,1787965339506835479),(341,35738154770449),(344,2150098845719558045365482201071620),(345,72844901872197521073946665),(349,8389361723),(356,4649056922774018629678),(359,869298643609600052),(360,9408979020801498726486),(361,619044376919515667490628083877),(362,123314603042287727302688800),(363,172884214057994753363831403212948371882028),(366,279806488733480985624857550880),(378,106115691282594),(379,1745059),(380,4686035980413802225696),(381,1148556456263917743),(383,106115422822452),(385,8389402677),(391,1139534415682822360),(392,72846267147483990738870441),(395,4612235519711716900941),(397,131955623329879),(400,954855489643659296),(401,6980034645),(406,504463086280081412),(407,1085497266528706735),(408,1947346557761475254684861759275012),(410,138554573168781),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(416,9335174030110903140520),(417,178125984538628),(421,17047388286),(422,134155586535557),(423,1013428677710028948),(424,1335381),(425,1062973771504853198),(427,1139534415615606870),(428,139101174472756),(429,1468220762757849094),(430,1468229558850871302),(434,68727664648261),(435,126457663250566),(436,1736867),(440,1134999473396588649),(442,106115557081174),(449,5839044627),(453,7181320245),(454,4686035998007800537120),(455,1148541615004549206),(457,923326993851793540),(458,314473646348514927369418973228),(459,252569087675446006927650267140),(460,932334193106534532),(462,119860996194508),(463,986377388634980484),(464,57181517570055),(465,1085484621473587345),(467,123709353992340),(470,972885282859843719),(471,15436775526),(473,1139529467276435661),(479,126458804101254),(480,1148557009912430780),(482,270245116848013317),(486,33551602663466231138934790),(488,1035946674705465478),(493,9408979020804250935458),(499,2150158270771006118243477641109550),(501,2150190453584585924434242635489284),(504,990910679572979859),(510,279806488622746471938415394838),(514,8523849793),(518,68723839246372),(528,609140252142259762632718696595),(529,1148557009912176828),(531,69820151979125755559075862),(539,56080931921960),(541,990910679573102740),(542,139103254290528),(544,2576145826152643252826559937527852),(545,4161183766),(546,69827377766487),(547,138555176222816),(552,1004350551162929174),(558,309514329777703414546263670816),(559,52232909922324),(560,68726725271643),(561,1148544913673773246),(563,9187519001732012531890),(564,8276203600957061104902096953032736),(566,136903761068118),(567,262463237744544753136515039236),(568,2576168108166656024956687278940204),(571,22541464928263),(573,472934592031678486),(580,1013402285940146216),(594,8855504620655411175605),(596,53332421566486),(604,77078171666480789949259896),(605,311992929939422362203222278210),(606,139103254085717),(613,69825498636353),(615,132505782591621),(618,563003285440168001),(619,563017030140936269),(630,123617277219031559224901678),(632,756685010740740136),(634,140202832945215),(637,15839297700),(640,1823994134176776196),(642,15168086149),(644,20771479608897131142536888386639151108),(651,3557031941),(652,1148554810352263294),(653,436884901204434981),(656,130857387475110),(657,131951194325124),(658,17114800312),(664,76171329727823826132902084),(669,1787965340110962692),(670,32038969482772916761436166),(671,5838544903),(672,140200551743650),(676,130306959990909),(677,4575283464424686731308),(679,134156593717453),(681,9335137995815922901079),(682,9335065932173967794369),(683,314468810091802611547631706116),(687,1135039063399170220),(693,1148554810352263358),(694,17046683733),(695,11073658933),(696,32040297760950510600945670),(697,7423673909982550660257605573017646),(708,1080995317645164718),(709,67625804152854),(710,1144045712428351662),(714,8523726907),(718,75264155531556763636260917),(725,9408979020802975768738),(736,1139543209829433506),(738,34156065411130213231935494),(739,139103456428220),(740,950360688592978068),(741,9002970478057132163219),(747,1139543211977121961),(748,118761216049287),(755,1121517267790217412),(769,68010121106633109877817428),(770,37782510936674313209126944),(771,16711876792),(772,17047543934),(777,77078356151939224693342370),(778,134156593676493),(779,572013784035156009),(784,42374132442593672772134381995492262023),(786,797205857883824160),(788,68727060832273),(794,9335065917328413073570),(797,139104060407996),(799,46733271146546),(801,2662693),(804,8302021240249244057760),(806,932333093527847048),(807,311992929976338370548002816066),(811,140203706269886),(812,15168348324),(814,1139548710608953513),(815,1751936540138848260),(816,1769950938648330244),(817,1787965337157812228),(818,277331515939624790701357154348),(819,1751958533056086060),(820,1769972931565568044),(821,68723839295520),(822,81919790981188),(823,19948751844240868136501252),(824,4685972942114318180374),(825,16913170556),(826,572014334193623110),(827,3318043),(829,3252517),(830,2751627281),(831,3350821),(832,3186983),(833,459414994304696340),(834,112713230590088),(836,1639371844329447468),(837,14905541226988472623148),(838,12080390231),(839,1783483730447679532),(840,14942340130748496445506),(841,1819512527466643500),(842,1842030525603495980),(844,563003285440143392),(851,53332153114644),(852,3219781),(855,3252551),(856,3285319),(857,3318087),(858,16980549752),(859,9076883578784056729766),(860,3318097),(861,14610298737421724516418),(862,954843394345042004),(863,139102986657980),(864,1117016417612955768),(867,1143994578694602878),(868,1139516820744904864),(870,72543888064565304504762502),(871,80273342496854),(876,18777495616066588343973959022728495108),(877,8117553797861740028052),(878,9002961468658854166676),(879,77078356174462170967818414),(880,1008886589873487968),(882,3556909064),(883,37783101318059662709923844),(884,139104865648760),(887,1139516266961862720),(888,140204243116222),(893,1099002567651278984),(894,563017029469773901),(901,4685968447862754230310),(906,8855391985029087920169),(907,1139530566720929996),(908,4649142514806572949550),(909,132506252386440),(910,10847144909993683369990),(913,1108012517093523543),(917,1117012568181407864),(923,6912925703),(930,132507124900045),(936,562985690569449504),(941,140203907670151),(952,14352044306644888666156),(956,1085491219751551112),(960,69825095983126),(962,117110337872005),(963,508963935249268753),(965,103908211294240),(967,1116972980930379896),(969,32040297760945562395926534),(970,132505111208081),(971,32039670540121858879045636),(976,1010196854899879905402200621122),(984,32038674249289998237212676),(991,468400752277356551),(997,468430992672546863),(1001,105009870544956),(1003,32038969451239472898433028),(1005,2398355985748044693545),(1007,53332018733109),(1009,508966138500735024),(1016,32039928803546090067722260),(1019,5704745013),(1020,544992184458616854),(1021,5838733332),(1022,572024230469492798),(1023,1085491220020060320),(1025,4685945929314459115542),(1026,6308945982),(1027,1148557009576886492),(1028,35737282281494),(1029,32038969482773466383122454),(1030,972894631594729605),(1031,105560096284736),(1032,1148557009912430812),(1033,1139516266962026560),(1034,1067469668241768532),(1035,1139547611097432232),(1036,1134995625105686592),(1037,977386680309416000),(1038,1148557009576755388),(1039,139104932864213),(1040,5704687652),(1041,262472306053458114634320543810),(1042,77078356138423477673042082),(1043,1148557007965921461),(1044,139104933036248),(1046,1148541614803321025),(1047,9408924972110560198818),(1048,136905574113496),(1049,1135023662652203101),(1050,118761551609992),(1051,572017632124526614),(1052,1099002018432434381),(1053,1148557009576886460),(1054,69827377766465),(1055,136903694655657),(1056,8389042212),(1057,869296994543542434),(1058,7822288786995836600404),(1059,136905774579798),(1061,139104395952316),(1062,138555177050236),(1063,1139533859148005463),(1066,1148557009375445188),(1067,8892344059559182409890),(1069,959370087072440467),(1071,1139548159443738805),(1073,382843355748802580),(1075,572010484829126688),(1076,140204444647608),(1077,136905707921577),(1079,1139511872942579848),(1080,563017030879158349),(1082,139104396099792),(1083,9408843893572164190248),(1084,149741855825782718108185127149784916967428),(1085,1148557008301629628),(1088,139104396042404),(1090,508963938873499696),(1092,508963387104108580),(1093,508942496181854240),(1094,572019279445434400),(1095,9003029011654390005852),(1096,69826370871318),(1097,972885278161862676),(1098,69827377725500),(1099,9298258023415256064196),(1101,69823350849574),(1102,136905708208312),(1103,4026966052),(1104,139103388934308),(1105,954868682508107837),(1106,121504424362044),(1108,50583239565331),(1109,53330676531248),(1110,2271904730338006202848682145497134),(1111,69825297129494),(1112,477417848747401222),(1113,1013428677710028960),(1114,8389304380),(1115,4161183782),(1117,1148557009710989502),(1118,17614360195767043513140630773060124676),(1119,9298258023415256023236),(1120,76171182140342292813521032),(1121,1139514621721690274),(1122,1067415241073754160),(1123,9408839333890665005097),(1124,68725986951233),(1125,69826370871355),(1129,9002880403865561612461),(1130,1148541614803255489),(1131,130300517498972),(1133,47831507533831),(1134,69827377856604),(1135,50583239802933),(1137,136905708183736),(1139,508942496047636512),(1141,53332622934081),(1142,563000536660975669),(1143,414377898519330836),(1144,16712122584),(1145,132507124760749),(1146,136904298733737),(1147,16712122552),(1148,53330676531260),(1149,508963935249285137),(1150,16712122581),(1151,9408970012505484394658),(1153,127002116546625),(1154,1148548761761660950),(1155,136903760986196),(1158,69825498636358),(1159,3557081110),(1160,139104396001444),(1161,3557031944),(1162,4161183751),(1163,1121515615501844520),(1164,563017031214399533),(1165,8389304385),(1166,16711999672),(1167,114905475416096),(1168,50583239565348),(1169,136905037201604),(1170,47833453740054),(1171,869298093920936096),(1172,9003029011654389760085),(1173,6174728277),(1174,563009331411722260),(1175,572019281593114665),(1176,6198678028047264260128),(1177,53329065590801),(1178,5839142982),(1179,5839167558),(1180,4026966036),(1181,68723839246356),(1184,9408965512754617892927),(1185,563009333223923732),(1186,10804690952),(1188,68725651431484),(1189,563000536661000252),(1190,382843355278901268),(1191,6510256196),(1192,46732801359908),(1193,106113677312016),(1194,69826572197929),(1195,22542136016913),(1196,1966243),(1197,53332018872340),(1198,1013430327178862752),(1199,2751725575),(1202,6510329948),(1204,563003286044188704),(1205,6174711890),(1206,9408965512754617868478),(1207,79170608898057),(1208,7969952805530478215300),(1209,563017031214661709),(1210,6510272597),(1211,1824004582758588422),(1212,5704785973),(1213,5839044646),(1214,53330676514864),(1215,572010485164728352),(1216,468412297619251205),(1217,8389042226),(1218,1024053),(1220,9408920463559774961814),(1221,572019281996005417),(1222,1144006670839177256),(1223,1148553160883421371),(1225,1135023666410209330),(1226,69822771862696117876940960),(1227,8117540287063797563573),(1228,62128917282833),(1230,130300517253180),(1231,17114800353),(1232,16712122593),(1235,5839003668),(1238,8389140528),(1239,8389320789),(1241,132507124736176),(1243,21104030014092484674631916113218715694),(1244,58337681387915715420618897),(1245,77076142290422957662797969),(1247,68725181661204),(1248,572024230469492830),(1249,136904701427878),(1253,8389304402),(1255,1769950940997263366),(1256,69827377619015),(1257,2535603291981593446170170386497582),(1258,572019281995808809),(1261,1139548161054310509),(1262,69827377872990),(1264,137997098688577),(1265,16174915760),(1266,869298094524874897),(1267,572025877991931983),(1268,132507124900016),(1270,139105000104124),(1271,8855473099851636269140),(1272,572025879736934494),(1274,1022420481855627428),(1275,1022418282630906004),(1277,124809201172684),(1278,9372026932528314458153),(1279,544992182982221832),(1280,9408924972108614082722),(1282,8855391997672062066729),(1283,1139537712271237289),(1284,14228299911),(1285,109408319889449),(1286,1139516821281816738),(1289,69827377872958),(1290,16711950520),(1292,77078097884006443725979810),(1293,218257487486980),(1295,123314603042287727034376258),(1296,9408947485157673500834),(1297,1040445876286398599),(1299,1351733),(1302,507923),(1303,81919321194564),(1304,53332421550148),(1305,8892344072205713907872),(1308,67076786634771),(1309,9335043392732535292066),(1310,57181517406249),(1311,7969930302377627287687),(1312,869294245227544712),(1313,8117540287063797440645),(1314,222655533981702),(1315,59927746158624),(1317,972894630655205523),(1318,882795695307456572),(1319,508960090381459488),(1320,62129588469840),(1321,20771337532983820851159295846537904132),(1322,37782842869967503350857750),(1324,14462814842529937571886),(1325,8389484636),(1326,68725651284027),(1327,69827176046639),(1328,9999482888),(1330,4685981958661636341798),(1333,9408708771837098868896),(1334,68725651152941),(1335,1148550409084174481),(1336,46731995906053),(1337,3837386691975785865248),(1338,1148550411634475184),(1339,1148557009039663285),(1341,3837206516650515554312),(1342,136904298635433),(1343,8523702366),(1346,1013423728363749521),(1347,134702322122836),(1348,572024229395554336),(1349,572025876515348512),(1351,15503483004),(1353,132506319233197),(1354,6308945939),(1355,1148557009375109293),(1356,68727060570153),(1357,140203907670182),(1358,14905446628855839596585),(1359,571992889958408224),(1360,119860593524822),(1361,9408947493957323702462),(1363,77078097884006443927306402),(1364,140203706269889),(1365,9408924972109419520162),(1366,1117025213370474616),(1367,138553499295951),(1368,139104395690171),(1369,9076883578782177681577),(1370,1139546508364259497),(1371,68725987065888),(1372,9408961006405741690977),(1373,1017926228882399405),(1374,139102449369128),(1375,122408425186410819356295234),(1376,119688342092277903713206338),(1377,342311506039324676),(1380,7859209291242790887558),(1383,73752555643291295095881863),(1384,309519165997544756919495245870),(1385,56628405936150),(1386,8302030245798761267240),(1387,1148557009375371469),(1389,140204444647640),(1390,262474421489161483201370275844),(1391,9335137992510810890272),(1392,140204444131497),(1393,2150190453584585924434242635448324),(1394,7674638256168252850309),(1395,35738154803217),(1396,140204444541135),(1397,2535563669437339004807910449528836),(1400,123709555335328),(1401,9187451443338951557268),(1402,9335065929974743072916),(1403,13154680941),(1404,14647106643979600658450),(1405,9335137985368415502420),(1406,572019281996005441),(1407,107761266991175),(1408,16577495204),(1409,563017027993190445),(1411,1139543211373142164),(1412,136905037242564),(1413,123709823819924),(1414,9150598491986426708088),(1415,136905171460193),(1417,1148557009912316094),(1418,139104933036216),(1420,123709823819986),(1421,1139540463198052540),(1422,132506990682288),(1423,563003285842878496),(1424,1080990365681393769),(1425,114362363207689),(1426,1139547610426122409),(1427,14227628085),(1428,139104932913336),(1429,1139534415615606868),(1431,1548341),(1432,532533),(1434,69822545518633),(1435,69827377668161),(1436,6510313552),(1437,3557031958),(1438,6509994006),(1440,69826572197905),(1441,1148557008301678808),(1442,1148550411030347951),(1443,9335178533710195007669),(1445,123709958037709),(1447,1139537711398051893),(1448,140203236540623),(1451,9298240003512342618217),(1452,139105000104156),(1453,1148548761964372158),(1454,1148550411231813822),(1455,46733606690866),(1457,8322211925),(1458,140203706294462),(1459,1148550411634614491),(1461,140204712665261),(1462,69827176546369),(1463,15503892644),(1464,15839436964),(1465,67),(1466,81920126361622),(1467,1085491220154384544),(1470,139102986543292),(1471,139646433157205),(1472,68723839180817),(1473,6510272532),(1474,35738288988177),(1475,17114800344),(1476,69827377741889),(1477,572024230469492801),(1478,712789),(1479,9408979015304142626978),(1480,16711999704),(1482,12080816263),(1483,8855419053362740609158),(1484,136903694753973),(1485,5838979125),(1486,2109534022582507853437706254204932),(1487,5838733320),(1488,572025878663061569),(1489,118761551708308),(1490,4362584124),(1491,8389140542),(1492,572025879736934462),(1494,1085497266528592041),(1496,8486457129394494054484),(1497,140204444229813),(1498,118761551200403),(1499,134155922342052),(1500,14228652096),(1502,140201759989950),(1504,4094124054),(1505,2535563670042060123995713625727008),(1506,8389304373),(1507,563017031214440493),(1508,69823350874134),(1509,69824827367477),(1510,1135039063399170237),(1511,105565532782645),(1512,121502545084448),(1513,46731995824133),(1514,140204713058492),(1515,136905708019893),(1516,140203907473584),(1517,1139537157682937943),(1518,869295894495002769),(1519,103908211408928),(1520,134156258173124),(1521,134156258173141),(1522,6198664521646495924264),(1523,15101288661),(1524,56630687809577),(1525,1139531116745236676),(1526,950367285595668612),(1527,1085491219751534728),(1528,1013431976244936864),(1529,140204713058524),(1530,9335065929974743187652),(1532,29140078370836),(1533,51682885287958),(1534,981901280825409620),(1536,1148548762367180998),(1537,1134986279256858657),(1538,314468809833471633322033012780),(1539,38387195225429858958237718),(1541,887308094182588581),(1542,65894242622850078675615876),(1543,563003285440069692),(1544,123709689569415),(1545,76473782561661418252648610),(1547,563000534513369133),(1549,47834259144711),(1551,69827377504304),(1552,477429394961874964),(1553,121504558719036),(1554,9194176532),(1555,4362256404),(1557,382843355815747604),(1560,140200484135007),(1562,572025879535558743),(1563,69825498636373),(1567,120960574963860),(1569,6308945958),(1570,1148554810352263394),(1573,16912310364),(1575,572010485164728385),(1578,1148554810352263352),(1580,1139543211977056432),(1581,139103322153170),(1582,1148555360644874433),(1585,1116968032187777040),(1586,9150242661430939549736),(1588,140204444647649),(1589,4094124070),(1591,5838635016),(1593,1085491220154384597),(1594,5838905376),(1595,311992929976338370547801489474),(1596,936862535100989575),(1598,5838782483),(1599,563017029335531597),(1600,140204712976559),(1601,1747425245675167748),(1602,1134986277444886544),(1603,463924093772226582),(1605,69826371084375),(1606,8302034716959037333646),(1607,69826370846742),(1610,1022438075987951764),(1612,117108995047510),(1613,262463237744553761983627837444),(1614,1112523263144820949),(1615,1085498366040055973),(1617,1148557009912471759),(1618,136905774579814),(1619,1008926177124515936),(1620,139104396099789),(1623,68725987065921),(1624,495453140527923222),(1625,495453140527947798),(1626,69825901010991),(1627,4169459613796068098093),(1629,4686022496006420889679),(1630,119687567288493311217205314),(1631,8117540287063663362181),(1632,8117526774614708363397),(1633,5922721114836959459402475278508036),(1634,56630687735849),(1635,1139543211641413813),(1636,563003285440184340),(1637,53329065574417),(1638,572025878663061566),(1639,46732801130504),(1640,262474119257666047147430453287),(1641,9224358429639392583858),(1642,1108016365720846471),(1643,468400752277233669),(1644,127002116628567),(1645,8523595835),(1647,2576128482901506729126833940480006),(1649,990909030102990870),(1650,140203907670214),(1651,14610330271413866733609),(1652,139104395755684),(1654,29139809763333),(1655,1148555359436939457),(1657,68726725247027),(1659,1148555360108077246),(1661,4169450606598088564777),(1662,12027628455864977121286),(1663,140203907670055),(1665,8486511172590022500448),(1666,311992929976338370547667230786),(1667,76171329727817776872530084),(1668,1819512527936544812),(1670,238718270792957957),(1671,8892407117650882560162),(1672,1135026966690889852),(1675,69825498456124),(1676,9408708777335999340706),(1679,132504305901737),(1680,981897982156013608),(1682,77078245480487479047192738),(1683,140203907596463),(1685,35736879546385),(1686,1148557009576493229),(1691,364829504176177156),(1692,9408979025201693368482),(1693,127006747828393),(1694,1085469776657326242),(1696,9408965512754080833670),(1697,140204713124056),(1699,1013428677374501024),(1700,9335178522162302927010),(1703,62126769430560),(1707,1139548706112372898),(1709,1842018981268070406),(1711,140204713124024),(1713,9371981909726180876393),(1714,10805239828),(1715,5132046384833039917103665514881186),(1716,1148557008704381135),(1717,16174915748),(1718,1008928926910283980),(1721,1139534415481471136),(1722,3136216737647807332357),(1723,126455716831366),(1724,38085074315869460290175015),(1725,62126769537041),(1734,572019281995980887),(1735,4169450606599229415441),(1741,6510272565),(1742,1148557006153965730),(1744,1148557009710866622),(1745,47830903455763),(1746,136351858360373),(1747,66800826311576018872311944),(1750,9335047913926496157736),(1754,77078356151939224357576866),(1756,1017934476562047109),(1757,136905708019881),(1758,9335169511110663209024),(1760,105564390883361),(1763,15503892517),(1764,9335169515514951745656),(1766,1076430136238858262),(1769,124259109511301),(1774,292763115857379348),(1776,1085491219751624864),(1777,1148557009710866625),(1780,53332152754193),(1783,1148554809680715873),(1788,140203907473601),(1791,1148541613930717359),(1794,56630687875113),(1798,1013431976714739919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167434bcae10121 0x2ecc346459d8c12 0x1e6a2cec6090b3a 0x95414544bd897a) (w 0x2d6a12acb73050e 0x9343ed468d8b02 0x127424d87168d37 0x2dcc1658a528d4b)) (q (w 0x26ec68c89b88597 0x17e45eb82968d57 0x2bc06182ca8d8b 0xb2e28c8608815f) (w 0x239a28cc5e91061 0x4943358211058a 0x17a610f8c1e8423 0x43228cc5190121))) (q (q (w 0x4361ff83f31822 0x1cf2369c0091819 0x1f5454e46d5858e 0x1ce2371c31311ce) (w 0x1b8e371873500fe 0xe041da8065081d 0xdc36e440f86f6 0x1c9a01bca43018e)) (q (w 0xb1c3b046dd8daa 0x2240e980768ddb 0x3c5cb408f811e 0x49407641d38026) (w 0x1d7c01a87608dff 0x1c365c6879a8e13 0x11643d5851908b2 0x29c464d47118a32)))) (q (q (q (w 0x2a2c54f8a2d12be 0x1822390c2eb16e6 0x15ae17182eb0ad6 0x1c42392c5f910d5) (w 0x1822388c51908ae 0x3c369474199b2 0x18243068b6c8da7 0x1d1e43580908e87)) (q (w 0x115c3d147498bf2 0x1d3622b85188e97 0x1e9c3a7cba10f31 0x315458a86090e9a) (w 0x1c4404885f90522 0x16c410588aa8e9b 0x102c3a087110aea 0x35c2b58d2b0de6))) (q (q (w 0x1d34388872d0f32 0x17f4065881b0e96 0x15ae28c84570a32 0x7cc5a385791aad) (w 0x2ca42798b0f151e 0x24431380350f66 0x1d0a2bcc56b0e22 0x13cc5878c450ac2)) (q (w 0x15ac21285790ce6 0x2f0a3a0c7b30e22 0x129c55c87390faa 0x19ac47586090b3a) (w 0x4942418b73186e 0x15ac21285790ce6 0xb2a2b5c7410e22 0x15ac3b5876119b2))))) (q (q (q (q (w 0x1c42165c7110196 0x1e7c108456b92ea 0x17f42b5881b0e5a 0x2ecc38882cb0a32) (w 0x146422b80910c12 0x8463a4871119b2 0x25a425880ad0fe1 0x2a643b08bb30c12)) (q (w 0x1ebc39780b50232 0xb2c048848b0f32 0x8443a4851908ae 0x49449842118e22) (w 0x2445eb856b8ec2 0x109433980350bf2 0x15e638882cb0422 0x6fc0e9825708cd))) (q (q (w 0x9b457485831476 0x13cc5878609026a 0x109433987250af2 0x163c4ac87110122) (w 0x2882233c2110596 0x2ba42ad8bfd098e 0x108c1e08c810bf2 0x24422b8c811186)) (q (w 0x119c165858f12b2 0x1e9a1e0c6090a32 0x119c1e0857988ae 0x206a1e0c5190422) (w 0x15e41e08c4f0d8a 0x14642fe8467120e 0x24721e0c2110e22 0x206a233c091051e)))) (q (q (q (w 0x35c01a84af115e 0xb2c28c85fd0ad6 0x34ea233c4670e22 0x119c148886f06ee) (w 0x19ca233c0910a32 0x37bc6a4456b88ae 0x15ac23386090c32 0x256410883c108ea)) (q (w 0x146438882cb0b1e 0x119462e42118122 0x36d45c7842303a6 0x2c3c2c08d5f052a) (w 0x804108825d0bc6 0x163c30486190a06 0xf064bc82108597 0x108c31c846503a5))) (q (q (w 0x1d82233c6190bc6 0x84412e8b4f0782 0x2d3c48382cb164a 0x2aca165c21104ba) (w 0x207460981df06da 0x328c38b436d8c32 0xa54654836d08ca 0x2ca42ba80a11572)) (q (w 0x17e416580cb0f66 0x9745a784570bc6 0x182428182010422 0x9745a7846c8143) (w 0x28605082018422 0x80c1b5856f0435 0x1904101c9070bf2 0x80458783dd0142)))))) (q (q (q (q (q (w 0x84412e84f3169e 0x2a8430d846516b2 0x8045878b4f07ba 0x84412e84f304da) (w 0x6541b589c28437 0xd042a688811612 0x656108825d1652 0x2843208b4f0405)) (q (w 0x84412e819509e6 0xa2417181108143 0x6fc051824d116e 0x5744a881411142) (w 0xd7c1ef85851386 0x13cc587821b0142 0x115c2f1824d0bf2 0x8045a78713120e))) (q (q (w 0x20c2050c21104ba 0x74a050c0a10bc6 0x1d82051c497093e 0x2b0466d41119662) (w 0x80612d8420832b 0x74a101c7f70f31 0x260c2b5421b87fe 0x284108824d1722)) (q (w 0x84605480e88143 0x24212dc2910121 0x2134148ca7d130a 0xb2e53e8090852b) (w 0x1ecc3dc8afd0f59 0x1ea21a0c4a70ec2 0xd462d875f1796 0x17fc04885d10682)))) (q (q (q (w 0x178c47a8459107e 0xa564cf80a1052a 0x2fbc1a384bf001d 0xd0614a845900ce) (w 0x6dc19b84bf0025 0x27a458e858d0776 0x1de41bd802d033a 0x267c0508341077e)) (q (w 0x116414a8a15080e 0x1de40ce89e8805b 0x285401683d707ba 0x2132016c29508b2) (w 0x2cc447a8709130a 0x107c086419d8596 0xd245f38b19070a 0x383463981d2821b))) (q (q (w 0x6de24d830f1696 0x13340ce8291088e 0x1dc2016c459005a 0x79439c419d85ca) (w 0xa4620484070dd6 0x24214ac58f027d 0x3784690428f851e 0xc14244895d1466)) (q (w 0xd44d7873c861f 0x14e0298366866f 0x139c23a892b0e5d 0xd06396812d08b2) (w 0x1cfc55e89f10e79 0x1ccc1a084a7098a 0xa5614a87390142 0xa544ae88b31a41))))) (q (q (q (q (w 0xa56096845915e2 0x245a1a0cd41197d 0x25921b6c72f066e 0x366c39743c1895e) (w 0x1cc41b68b990122 0x1ca40aa4295852a 0x7d4337436d8e6a 0x29c29f84ad0cc6)) (q (w 0x3b40cb8b1f0036 0x1ca406b81191706 0xa5439d8be50e6a 0x35e20fac72f06da) (w 0x122c39e436d982e 0x1026264887687bf 0x10865c68bf10e59 0x7d439884c50e7d))) (q (q (w 0x7d4398872f0842 0x11b65c6872e8843 0x1cb40fa84530e61 0x2b5441644bf88da) (w 0x7d439882fd177a 0x11b439684bf0842 0x2f9c69044218e7e 0x10821ffc3ff07e6)) (q (w 0x7d439883050912 0x1cb4229830e83eb 0x1a9a210c72f171a 0x65c5f240df81be) (w 0x1cd4397898d01be 0x1cec21087310c82 0x1cba06fc1f5052a 0x10c1e6442197ca)))) (q (q (q (w 0x30d44f884d70952 0x263406b8c43121a 0x1ce432087350e5e 0x11b60fa860d01be) (w 0x2c2a244cdc71081 0x9fc33a44bf95aa 0x9fe06b85631382 0xc5c25a82f1136d)) (q (w 0x322c4ee8a130b2a 0x19c40c945198c1a 0x5bc34386b306ba 0x14642b485670466) (w 0x5be06b860d04fe 0x2c842f883630299 0x1cd4394803b02de 0x1ce40fa82950e76))) (q (q (w 0x1cc4229862701be 0x56a01dc72f08da 0x157424c84f107e2 0xe1427b88bf0056) (w 0x17c41a48b6f09e6 0x114c39d8b2107fe 0xa643238192829b 0x5bc11980010086)) (q (w 0xec0a6827f0a32 0x183423687310e5e 0xa5439a87290c4e 0x108406f873903ea) (w 0x621282950e76 0xee39683230e5d 0x1a2a06fc3e3045d 0x1ca40a2414d85f2))))))) (q (q (q (q (q (q (w 0x5be1f28125163e 0x4117c11f0e4d 0x150c2f88be285f3 0xffe42389a087e3) (w 0x8ba210c6270db9 0x70450c422f852a 0x2e9437182e31a12 0x17dc348866b0dba)) (q (w 0x65c253898d095a 0x1cd43948125163e 0x1cbc14a87270e0e 0x242236c73d074a) (w 0x8bc55b425984b2 0x1942278c73d094e 0x26342fb857b13c2 0x146614a872709b2))) (q (q (w 0x17dc30f87d30ca9 0x1cfa2aec2950e4e 0x1464690855d12fe 0x137228cc7390e5e) (w 0x8bc36e851902de 0x11b439784f107be 0x5be14a87270e7a 0x8be3ee80030f3d)) (q (w 0x1c3c14b828d0c69 0xa5c595882687bf 0xf7c21e446d9ad2 0x37c26d43df8006) (w 0xc8c001870f0232 0x1c3c12040df895e 0x77601a81dd087a 0x323c41b864504fd)))) (q (q (q (w 0x35c0ee87a313de 0x8ca0eec0350f3a 0x77438488910a1a 0xd43ce80d70cea) (w 0x16a42b0889083bb 0x35c265843d080e 0x90440184bc89e3 0x1e8c40a84f10e12)) (q (w 0x189c3ce81dd0a52 0x77606b80350e1e 0x281c2e087150e59 0xa5c01a870f05b2) (w 0x240c384424183ba 0x276a120c1dd0482 0x15840df859b0c3a 0x130c1af804d132a))) (q (q (w 0xca45fe820b07e6 0xb8c21e812d00ea 0x37466c826d026a 0x189c543870f09e6) (w 0xd4481881305b2 0x1360ee82970482 0x1d601a8cd907bd 0x1e8c06f85530879)) (q (w 0x240c4098075009a 0x13601a81dd0482 0x1d608b80b31bb9 0x37e0d0826f0349) (w 0x34c06780190a01 0x1fc07480ef020e 0x24200cc2c7022e 0x9dc048407f84f2))))) (q (q (q (q (w 0x69613d8090820f 0x3220eec2730121 0x17cc04840c984ba 0x31606280908483) (w 0x242063c0c70121 0x17bc048426f84de 0x9de2fa809084e7 0xb7a13cc28d0121)) (q (w 0x99c048427b84ba 0x9a6134809084cf 0x24212bc2570121 0x55c048415382a6) (w 0x5660ac809082af 0x2420adc25d02b5 0x9c4048426b84d6 0xa36461809084e3))) (q (q (w 0x24214bc9f50121 0x2a1c04842d993ee 0xf7e54b809085bf 0x24225ec80d0121) (w 0x82404844f1904e 0x146642f80908413 0x2fb22a9cbd70121 0x974605455d84ba)) (q (w 0x15be56480908ad3 0x2422bccbb30121 0x91404845819982 0x4f609e8090848b) (w 0x2422c1c8250121 0x29ac04845859482 0x167636480908b1b 0x2422f7c8570121)))) (q (q (q (w 0x359c04845f390de 0x17e669c80908beb 0x24209ac1350121 0x2ad404845058a0a) (w 0x18e65cc80908c13 0x242322c25d169d 0x28ec04845ab8b56 0xb4e16980908ca3)) (q (w 0x242338c7850121 0x12940484675932e 0x1a1e5258090894b 0xc2345c85b0121) (w 0x1b6c048403184ba 0x18d631a80908d8b 0x242364c6cd0121 0x2a4c04846cd9576))) (q (q (w 0x1b8e12e89928db7 0x2e52388c25d159d 0x9740eb471584ba 0x8ee12e823a83af) (w 0x2422e4c5c90121 0x5ec04840938126 0x78e0f1809082f7 0x2422e5c5cb0121)) (q (w 0x331c048427584ea 0x1d0653b80908e4b 0x24212ec25d12e1 0x7cc0484017802e) (w 0x1aae355809083e7 0x24201bc0370121 0x37c048474391a6 0x1e94050879c8123)))))) (q (q (q (q (q (w 0x92612487ac81bf 0x11da3a4caf106ad 0x369c37a447781a6 0x3a4075811500ae) (w 0x38c6d383208e97 0x26404d40e380ae 0x1bd4542807d191a 0x33407180ef022a)) (q (w 0x38e3cc80b50e96 0x2340ec82590349 0x323418c82f50136 0xc82046ca8500fa) (w 0xd3204dc6f5022a 0x1eb40ac81d989e6 0xa2402b8165011e 0x1f404680cd01d6))) (q (q (w 0x18d42df80e30136 0xd6439780b50856 0x1e64389859d04e6 0xd5c24e849508ea) (w 0x2363a484e109be 0xcfc4778141176d 0x11d404680c1085e 0x37e40d940e38f32)) (q (w 0x1eb45718cb50696 0x1ddc3d784cd01c6 0x940e4824d06ae 0x1fdc15b842f11de) (w 0x234060842b082e 0x2362f5879908ea 0x38e1f984c309d1 0xabc5be86bf0e2d)))) (q (q (q (w 0x1e6404680e30fee 0x262c29387ac81c7 0x13a425383d707ba 0x1c5c32883f3124e) (w 0x1cbc38985590ab6 0xd642e3863b0b3a 0x1ecc28c861b0b9a 0x38c278834b0e4a)) (q (w 0x1b8a046c12d011a 0x2622071c08d049a 0x13fa066c0cd098a 0xcfc1208153052e) (w 0x237421782af0a86 0x208a0d9c48f116a 0x1834325827d079e 0xd2c05a81b28633))) (q (q (w 0x1c4c071858d04f2 0x1e64096808d0ce6 0x234247867281c7 0x2e429d41b38f32) (w 0x12dc21785bf0d96 0xd361c3836518fe 0x9540698d5b010d 0xd3418c845f0172)) (q (w 0x1cbc3bb87af099a 0x18bc46e81cd01c6 0x192c13e83cf0366 0x234339860d0f32) (w 0xca4121809a8173 0x4b43d980b905c6 0x6cc31782af01c6 0x2e604686730c1a))))) (q (q (q (q (w 0x2f4c02f802514f5 0x10bc23b84170a02 0x1ddc1a6c0b51396 0x2e4071872f0a5e) (w 0x7343d782ef0d26 0x18340d9862f11ba 0xbc43cc808d0ce6 0xb5c20a89ca86cb)) (q (w 0x73430687770f5e 0x2543cb813685af 0x1b9a04ac56719ae 0x254217845f1302) (w 0x2f041508c6b02c6 0x9f42c9856705ae 0x14bc2a283650c96 0x6cc31788dd0172))) (q (q (w 0x19cc3bb87af0c1a 0x38c3978799011a 0x13fc0ab80cc812b 0xcfc1208a9b09e6) (w 0x150c04a834b025a 0x23415d86728173 0x105c05f846e826f 0x1ebc05c8429085e)) (q (w 0x73409b87990eee 0x1cbc0b287ad02ba 0x51c50d40b981c6 0x1ddc05c80af03e2) (w 0x1a3c3cc808d0ce6 0x1ebc071872f02be 0x26fa057c137039a 0xa1c12a85bf017e)))) (q (q (q (w 0x23433987af015e 0x734071872f0f32 0xa142df896a815f 0x1eb2057c799015e) (w 0x182c142816519de 0x19cc057862b19e6 0xd2c071872f011a 0x234339848f012a)) (q (w 0x22d43cc40af8f32 0x2be057808d0ce6 0x1ecc4bb85470d25 0x7ac3d681610aea) (w 0xa24215816302ca 0x16e430585b70c22 0x1ebc0d9862f0c62 0x1e6404686730eee))) (q (q (w 0x2541a580e30e5e 0x2baa05cc0af05c6 0x16842cd80ab0792 0x2ae29781cd1286) (w 0x6cc055834d0d25 0x1ecc1d2852f17a6 0x1a342318a011542 0x58c0b281eb0f5a)) (q (w 0x19cc3bb87130f5e 0x38c3978799011a 0xabc194820b053e 0x4b405782e30172) (w 0x272a055c0950696 0x19cc05582890b7e 0x25ba055c799011a 0x14bc066818f03c6)))))))) (q (q (q (q (q (q (q (w 0xa0c071872f0b1e 0xb8c194820b0156 0x2541a5812d015e 0x280415987ac8173) (w 0xca405c87b3017f 0x38c397812d0e26 0x2bc17180950696 0x25415788b4812b)) (q (w 0x1b8c3cc808d0ce6 0x23405780ab0502 0x30c6ba8264811b 0x2ae5e28672812b) (w 0x3b2057c9830f6d 0x28c10140b981f6 0x20ec6d08811055e 0x33621985fe8187))) (q (q (w 0x9341448b350fad 0x27b4233865481c7 0x211c30c8d9d1b42 0xa3a07dc7130f72) (w 0x4de149872f19da 0x27b42a685d51245 0x1ebc15b80e28367 0x2843d681650eee)) (q (w 0x1cbc14780fb17f2 0x30a09bc1370526 0x2a8421180150ab2 0x1c4c17e8da10de2) (w 0x211c2fe86b5051e 0xabc09b40158f72 0xbbc66f80b304ca 0x1ebc0678015116e)))) (q (q (q (w 0x93414480d30eee 0xa4c3978165051e 0x93405780a10f5a 0x2dc6864015851e) (w 0x22dc17780e28187 0x211c071c1470286 0x1eb40b287770f5e 0x5430041378142)) (q (w 0x4de15181370bca 0x2f720f1c8f50e5e 0x266437a41398272 0x181c48384850272) (w 0x32c09b872f002a 0x4e40f187aa8273 0xa7c52f83e68273 0x6f465d859b08c2))) (q (q (w 0x183418b89dd1426 0x37c01a87ac8407 0x2e8c2ed88be84fb 0xa0e473873a8503) (w 0x69210dc3f30435 0xd8c3644287855e 0xa8634384f306f6 0x15bc36485db1745)) (q (w 0x1a1c1bd83850096 0x66619a81988547 0x5640638039087e 0xb3a01cc6870f1e) (w 0xb6427e407b80f6 0xad615a84ec8567 0x98c0b5801d0f61 0x368a0b5c24d0512))))) (q (q (q (q (w 0x8fc58e4263814e 0xc5e040876a85af 0x1c3c17585ef0ebd 0xc144518ba4866b) (w 0xcd63d18335069b 0x140429e8ae71a11 0xd960c9838305d2 0x113c41b850d0f39)) (q (w 0x12bc06b8bfb19b2 0x109c22743858f32 0x95c669438797f6 0x36941d28bfd0c46) (w 0xc9c60285770472 0xabc0e685a90b66 0x11d446e862f0a86 0x129c25a84b309d2))) (q (q (w 0xb8c3af812d070e 0x1c3c3cf80dd1206 0x101c2fe80d70ee6 0x8e602687a70c1a) (w 0xf260b282331961 0x5f406b879d1762 0x1e6c3cc817d0472 0x15245bb4239870a)) (q (w 0x2f2c19a42d785ae 0x27a42538dcc866b 0x1d7c096823f05ae 0x163c1c2879b066a) (w 0x1e6402687a701ae 0x9fe294827e85af 0x26dc19ac49111b9 0xbbc25a84b315a2)))) (q (q (q (w 0x1e7c06e838705e2 0x9fc3ce80d70ee6 0x163c3cc87a30c1a 0x8e416b872c81bb) (w 0x1ea206ec0dd0f46 0x37c3ce846d009a 0x2dac42283248473 0xd6413c804d0f52)) (q (w 0x1c3c17f88430f32 0xb5e304874684ff 0x9fe16b827f0f49 0x170216bc35915f5) (w 0xbac1a6438586b2 0x170c2e9807e870f 0xf5e0ed815a879f 0x2c044918af30066))) (q (q (w 0x13ea1f3c5cf0ba2 0xbac38543f382a6 0xf3e05283ce882b 0x1c2211c0150a49) (w 0x9243d940718442 0x886397852f0a5a 0x6be0d786a105e5 0xabc3768bd50f6d)) (q (w 0xdd45ea80ae8493 0x6fa057c24d0f66 0x2bc13c82ff029e 0x1d8438985750afa) (w 0x131c550414f8f66 0x195c2d889b3177a 0x8fc0a782ff85fa 0x2fa0a7c7b30ec2)))))) (q (q (q (q (q (w 0xbfc05fc72f0e26 0x4140308b9c85ff 0xca453781130dea 0x33c17e80af059e) (w 0x8840b28cb101a6 0x15842ba857d0f5a 0x53c39780bf05fe 0x1ecc3b087770e26)) (q (w 0x2bc21187b4815f 0xafc3b040af8ec2 0x1364256845c817f 0x53e39787310dba) (w 0x14a110c3f7147d 0xd4a029c4dd0226 0xbfe25189fb0a9a 0x1bda1a9c6e50e05))) (q (q (w 0xc0c1a943758dca 0xbfc24b837500ae 0xed4203840b07ea 0xd241c0837b00ae) (w 0xd24059889286a7 0x126c21e437588ea 0x108e0a08840876b 0x1f14557848906cd)) (q (w 0xdd61ba83b506a6 0x4c0cd83d90b61 0xac0ed80c902b6 0x174458084f71746) (w 0x101c1a485f10b9e 0xed638d849917ce 0x4bc5d1802900dd 0xefc18884eb0476)))) (q (q (q (w 0x1be38d84070692 0x60c01580130671 0xae17b84f316de 0x15c203894509d5) (w 0xbdc19c8bb5014a 0x12641da802b077e 0xd4c1ba871b17ce 0xa411d8ba28057)) (q (w 0x1c6c015834900d6 0x66c0ad402986ea 0xa421187ea8057 0x327c01585ac82b7) (w 0x2ab401983d907a2 0x2c1c2a68dc90c8a 0xd4c1a4815b17d6 0x16c2015c0290f6a))) (q (q (w 0x1bc3b681170c4a 0x1fac1b78aaf07b2 0x2dbc67483d106ce 0xa41a983490056) (w 0xb41f388fc8053 0x21d4557402b8692 0xd9c1b783d90056 0xd4c01480a107a2)) (q (w 0x1c6c25140298692 0x9742ed80670c2a 0x1c543888ba3160e 0xd242f88029000a) (w 0x107c6dc80c88053 0xa421c843b0bb6 0x49a014c3490be2 0x1b4c2ae833b07ea))))) (q (q (q (q (w 0xae1a482f7083e 0xce00783f5021d 0xdec33a840705fd 0xce41c983990676) (w 0xd24014868705ee 0xcc20085d880df 0x14142ed84bc8067 0xd24019806e821f)) (q (w 0x1cc2019c029021e 0x14c037c6f70cfa 0x2945f3839b07c6 0x102c23584751746) (w 0x43c1cf84f30bb2 0x19d4232868705ee 0xcc20e83490052 0x49e59c87c280a7))) (q (q (w 0x14c1f985a70121 0xe7c2ec804b00aa 0x2e8c34382f7021e 0xd240148033083a) (w 0x3bc08981088097 0xe0402b8047008a 0x11945d180a50096 0xe7c20e867508d6)) (q (w 0x1a1c17b810f0066 0x1ba022c3490052 0x11432c81531672 0x11d42ec83e30816) (w 0xe7c5d18675014a 0x43c0198be7083a 0xd2417b80290d0e 0xce4ab873c8053)))) (q (q (q (w 0x30fc05283030e06 0x2ce408c8475083a 0x13da022c3e30816 0x133c4fd865907ae) (w 0x10041a485f1008a 0x122c688404587ea 0xca023c3f50802 0x1b140528c850916)) (q (w 0x11d408c8045008e 0x102c1f183491672 0x48c5308c3e8067 0x1bd42ed8061092e) (w 0xc27b872f1542 0xd242f880330a9a 0xce1fa84010816 0x237426e81230e09))) (q (q (w 0x11e1f180d4808b 0x1bd2025c49705fd 0x14e60180030246 0x33a41f9816709ed) (w 0x1be1a485f10a9a 0x11cc0798b45037d 0x12bc3f7861f0a82 0x129c03787b71a22)) (q (w 0xbdc26e84db08ea 0x347c1fa840107c6 0x11c02983490066 0x107436940338816) (w 0xae40b54047883e 0x24e40f88c6f0392 0x1ef405980d70d06 0x1eac21e87c502fa))))))) (q (q (q (q (q (q (w 0x10041fa80470066 0xd92029c02908a6 0x3b400d853f0662 0x31f462180d70ff6) (w 0x169c09081a102ba 0x54c2c283f30ec6 0xde41a482f700a6 0x102c37b87bd0ef6)) (q (w 0xcc653845b0f56 0x114c20083f5008e 0x4545cf40538052 0x102c37b87ab00c2) (w 0xfd402380330e62 0x14c01484530802 0x50457b862c8067 0xb344c188410b72))) (q (q (w 0x114c21e87c50692 0x82c4d640538052 0x161402a87630122 0x314370806706fe) (w 0xd2417b8c3f0b02 0x18c2084c02908a6 0x42423a8435050e 0x10f43e280330be2)) (q (w 0xfcc2a1802908a6 0x54c32c85dd0692 0x19c63c410980a6 0xac0a9410f8732) (w 0x107432c86151ba6 0x4262f881090bb6 0xf844c78083037d 0x329a090c57b0992)))) (q (q (q (w 0x56e2ea861f0c2a 0xd541af87f90f75 0x1cc401982f70242 0x114c3d580d70212) (w 0x250414541678052 0x32c46218561094e 0x1cc43dd8d0302ca 0x9642f0416b81ae)) (q (w 0x339428280470672 0x5ac279854f0eb6 0x17c417b816702b6 0x42401484530f56) (w 0x55c27d415b80a6 0x2c8c0c641678aa2 0x340c06b81650ff2 0x2c042fd81410f76))) (q (q (w 0x1cc43d5803302b6 0x59c01484530212 0x1fea0adc34900a6 0x11d461f80a501fa) (w 0x13dc2a188dd0c5a 0xd242f885cf0ba2 0x56c3e3860d0f56 0xa4229843d0f8a)) (q (w 0x1eec68183c881fb 0x1ada0b5c0d70e62 0x3140df86e102ee 0x11d41698c3f0c46) (w 0x150c653804711ba 0x153c5f081830a0a 0x3f40b584f316de 0x14c0b3815b0f8e))))) (q (q (q (q (w 0x1eac21e87c50212 0x114c1a485f105ee 0x143445640538052 0x243453f883713a2) (w 0xbc424384791886 0x12bc5b98ccd11ba 0x122c46e40fd81ae 0x15342a180530f6e)) (q (w 0x150c2c780fc8213 0x1f4207ec0530212 0x310c48688370a1a 0x12bc07e80d719b2) (w 0x3f6029854d0212 0x310c4868c070531 0x2fa084c4af01ae 0x2dc08440bf975a))) (q (q (w 0x7c412f817d017e 0x14c01983f3049a 0xd2407e84fb0282 0x6345918512817f) (w 0x1eb4296810982ca 0x14b41e4415b8e5e 0x58c1e6416b81ae 0x135c48684a9106e)) (q (w 0x1f243e8860d17f6 0x5de06b84af02d6 0x5dc00084cb0e4d 0x50405f815b0006) (w 0x13dc5f084fb09de 0xcc1a485f101fa 0x16fc1cb40bf80a6 0x63463e828900be)))) (q (q (q (w 0x73423740fd81ae 0x121c317862b1782 0xe0c2c58663197a 0x17c1bf8355089e) (w 0x58c06b8b7300ae 0x5de08c80ec82b7 0x1f4407e815b82b6 0xcc1a481090f92)) (q (w 0x3f606b800300a6 0x1cf43938a730c09 0x3f400082f90e66 0xc5b980530952) (w 0x12b430240fd81ae 0xbe4399872708f6 0xdc42548b730002 0x26b2084c0d70006))) (q (q (w 0x35c09280ed0312 0x90c4f1807a8307 0x29540c1876514de 0x37a429687c90df2) (w 0x3f41b88d630212 0x14c01982f701ae 0x1ee00180bf16e6 0x142c2b888710fa1)) (q (w 0x35c49a82890952 0x14dc2dd85b50b7a 0x13bc60d84f70a86 0x17c403d85bd0b76) (w 0x1ee00180530692 0x33cc49a84d103d1 0x35c62182890b7e 0x1cfc2048d2481fb)))))) (q (q (q (q (q (w 0x150c07e80d702b6 0x1f240b287348213 0x4262a180fd0212 0x8543e88ad3002d) (w 0x154406b81090e7a 0x35ac32c84fb0baa 0xbdc03d81411602 0x2fc02980330692)) (q (w 0x57407e40178006 0x7e403185431536 0x109400b8b6f17c2 0x14c01983490be2) (w 0x12a00bc003017e 0x21545f985a907ba 0x114c1a4854d15ae 0x173c551404b8052))) (q (q (w 0x4944af88b080f7 0x2bc3d7872f00a6 0x2dcc2c780bf0f72 0x10340a94017802e) (w 0x132403d40fd8282 0x1bc455081098af6 0x3f45808d6b0cb2 0x2bc02587b70a82)) (q (w 0xcc2c782f70f72 0xd2400b8d1f017e 0x347c17b854082b7 0x4260848349002e) (w 0x35ac08486f113f5 0x5c68f85410b9e 0xdb2084c2f70692 0x9340a0825f01fa)))) (q (q (q (w 0x289c0a940fd82a6 0x112084c0170212 0xd540f484d30746 0x18ac2db858b0896) (w 0x150c06b80530066 0xd24212806309f6 0x56c00180bf0fde 0x4243f7848b002e)) (q (w 0x56c00180bf00a6 0xae20e802a8067 0x5b415e89cf14b1 0x312c07e87d115c6) (w 0x57454d8c3f08ea 0x243c12f81eb053e 0x29405480b71736 0x5040018b7303e2))) (q (q (w 0x93421280bf00c6 0x374c32c81530056 0x17c40198615002e 0x128a00bc15b01ae) (w 0xb3c30a82ad01e6 0x349c2e685cf037e 0x17c417b8aa7027a 0xd240b3802908a6)) (q (w 0x9bc2d283248057 0xefc2bd807a8067 0x15043f6404586ce 0xbd43b640639742) (w 0x1f0c17b807b80c6 0x1ed41a4816708a6 0x2de014801708ae 0x22a05fc0670b09))))) (q (q (q (q (w 0x1941bf804f03c2 0x1cec6f487010486 0x114c3e182f7017e 0x141a484fb0f6a) (w 0x13e00b802908ae 0x22e2f88b750565 0xa6c08786f1001d 0x206c5d087ed0116)) (q (w 0x1406b80b7009e 0x1f0c21282f70016 0x115c00b87b508a6 0xd246b58b010052) (w 0x1bc4090872a8017 0x2e8403187ed008a 0x109417b881b0f6a 0x35ac5b78b0102ce))) (q (q (w 0x115c00b87c30016 0x19641a4802908a6 0x13e1e087ec808b 0x128c18a84651432) (w 0x172c0628c9500fe 0x1c02031c5dd0f86 0x16c46f4820715ca 0x1cec167831f063a)) (q (w 0x19c40638279034a 0x122c02280630f1e 0x1f0c2f882f70016 0x2c04313816708a6) (w 0x5c3da8d6b0692 0x19642ee802908ae 0x194c43387ec8017 0x17543da8b01016e)))) (q (q (q (w 0x48c27d85a307c6 0x115c00b87c30e02 0x1964005840b08a6 0x1f0a005c0290692) (w 0xa422b84530916 0x282c1bf4045802e 0x13cc3e786ff00ae 0x267427b406381ae)) (q (w 0x17c402282c700c6 0xd2400581530e76 0x5c22987c30f6a 0xca022c02908ae) (w 0x195c27b8c3f059e 0x2a9c2e785d11a4e 0x129c25787ed0056 0x2c03d86270be2))) (q (q (w 0x1f0c3da834902ce 0xa422b801708a6 0x1143b6819705ee 0x115c00b84530f86) (w 0x24cc380402b8052 0x54c39d802b0816 0x1f0c3da80d70016 0xa400b845308ae)) (q (w 0x30fc138863c8017 0xcbc146402b8be2 0xfd4025804e8067 0x176c01584751b92) (w 0x153467484f70baa 0xd242f8800b0fd6 0x5c3da84530f86 0x1f0a005c02908ae))))))))) (q (q (q (q (q (q (q (q (w 0x2c3da84531b36 0x2e0148457002e 0x275200bc1170ed9 0x1f3c39d837d06aa) (w 0x1e3c15080bf00ca 0x1f941a482f70192 0x12e43f68be70436 0x107c6dc800b08a6)) (q (w 0x17c421c843b0bb6 0x5c3e184530692 0x662014c1150e02 0x22411e8ba30062) (w 0x1a45728039005e 0x44c1a485f1000a 0x114c00b83051b7a 0x1f40058be70436))) (q (q (w 0x1c043e18029161a 0x2645da4005822a 0x1404780650a46 0x126458686c100fa) (w 0x86c08a87010052 0x2c3e1845317ce 0x244c002c1190226 0x1e2c2e5401780ae)) (q (w 0x1ac0a9822318ca 0x1f942f8873b18c6 0x2662014c0050016 0xae6bd80ef01fe) (w 0xbe0be829b0d15 0xbc018c2af11cd 0x1c0403480650f1e 0x143b680290056)))) (q (q (q (w 0x5c00587e500ae 0x2b446d86d88053 0x1f9400287d90f1a 0x3bc05880a70016) (w 0xaca015c057000a 0x54c13c878f018a 0xac00080bf00d6 0x17c417b80170052)) (q (w 0x39a00bc7b50692 0x14052802981ae 0xa02015c7b500ae 0x17c4015834f15ea) (w 0x1f0c00584530692 0x29c36c4017802e 0x291402f80288057 0xbcc34e86a30cc2))) (q (q (w 0x31f42de82530f96 0x594295828b0512 0x1292014c7370c2e 0x1a2c0628c3f077a) (w 0x3722017c00b083e 0x1fb2022c4f116a2 0x1bec45f804519b2 0x13dc017878f06c6)) (q (w 0xd242f884f30a0a 0x1f3a017c00b002e 0x1f9406b802f0052 0xc14002878d0016) (w 0x5c17b85850e76 0xd8401c402f8f6a 0xdf42f8849b161a 0xd240058be70436))))) (q (q (q (q (w 0x2d2a01cc453002e 0xcec1b0800f08a2 0xe458c80370822 0x1ed41be80d706aa) (w 0x114c5f3821b0d0e 0x17c417b802f0f86 0xbe00b800b0692 0x2f9c01bc21b0545)) (q (w 0x1161a482f708a6 0x104449a404b8016 0x1ed400280d719c6 0xabc141404f86aa) (w 0x10c42e4810702a6 0x1f9400285f10bbe 0x18e017876d0016 0x1fac3c588c50c75))) (q (q (w 0x1f9410f852b1192 0x2302032c7c30eda 0xd241f985f3076e 0x188460040698016) (w 0x9a426587ed0bf6 0x1f3c2798b6f0df6 0xf8c034873b00ca 0x30fc062878f06fe)) (q (w 0xd242f880630b02 0x1db400b80050016 0x1ed402587c3005e 0xd240278381009e) (w 0x504444404f802e 0x18e47382af03ba 0x2d4427b80a30a61 0x132c3e787ed09e6)))) (q (q (q (w 0x141a485f100c6 0x1f94017876d009e 0x18e02587c30016 0x88405189ad0fd5) (w 0x10d4665878f0e02 0x18c05280c7018a 0x12c3e180170692 0xbc3b6821f009e)) (q (w 0xbe3da800b0fca 0xfcc2f983bd1181 0xd24027802f0e76 0x1e3a017c0170016) (w 0x2440638435075a 0x2f340ea81a50b96 0x1e3a025c3bd0abe 0x172c0638435017a))) (q (q (w 0x13e3198dc9034a 0xfcc32c85dd0096 0x2c1a485f102a6 0xf8c093404b802e) (w 0x2f340d284350546 0xd242f882f7009e 0xe423a80170016 0x247c1bf404f877a)) (q (w 0x11d4002891e80c7 0x1f3a032c0390f86 0xdfc1aa835f1c0a 0x157c6e487b500ca) (w 0x2c1a4804f02ae 0xef4025873b002e 0x17741338658809f 0x11d4505806280cb)))))) (q (q (q (q (q (w 0x13cc3e787b50f86 0x17c4032804f09ee 0xbc00b80050692 0xe6025873b0072) (w 0xa2025c08307c1 0x1e3414d80d7060a 0x91c3da40298e76 0x7bc57c8468809f)) (q (w 0x18e056810501a2 0x2b4031802b184d 0xa2031c10511b6 0x1f3c3da802f000a) (w 0x11a014c00b0fca 0x33541bf86fb07aa 0x17c417b86c906c6 0x107c2e8800b0692))) (q (q (w 0xa40a98658805f 0x13c61f8c95005e 0xa601c80170692 0xa43e184530219) (w 0x5e00b82f70072 0x5a014c01b0a11 0x20da002c00518ea 0x143da402f895e)) (q (w 0x1ca40a7873c800b 0xe63988727023e 0xb8c18682bf0bf1 0x1c9c08f87071626) (w 0x11e001873b052a 0x1c9c02384cb0e7d 0x11e001873b052a 0x133439e848b0071)))) (q (q (q (w 0x11c40e389ac8073 0x18bc0de83b10e52 0x2d8c5f2404f8c1a 0x1ce4005803a80cb) (w 0x39201dc5630a0e 0x45c31781bd148e 0x189c39487350daa 0x1a617382ed0c1a)) (q (w 0x1ee03289dd096a 0x112420c8421009d 0xc1403d86470076 0xee0328ba700ca) (w 0x351a027c14d0619 0xe5203dc3fb0256 0x194306803b00d2 0xec5ae873e8077))) (q (q (w 0x2e9c5c0873905c6 0xf0c000872703ca 0x1ec375872f00ca 0x164078809e8077) (w 0xc4c33b82191516 0x4ac3758263009e 0x1ca439a845b0c92 0xc36e858f00ca)) (q (w 0x16618787270e5e 0x16fc20882610ce9 0x13c23f869113ce 0xd14052860d0c5e) (w 0x16469083a5074e 0x2b5403287290e6a 0x1cbc00186dd0076 0x13e203830f0e4e))))) (q (q (q (q (w 0x13e027830f1b81 0x13c39f84c518e5 0x3592027c03b15aa 0x1cbc01d84bf014a) (w 0x16426284e480b3 0x1cca02cc03b15aa 0x138c1f884a713e2 0x2b5402c873f037a)) (q (w 0xec02787390842 0xa4439780650002 0x1cbc03280010e4e 0x1114032400188a6) (w 0xe201dc0010e62 0x1cc4001803b03ea 0xf1c65740018002 0x18bc30784dd028a))) (q (q (w 0x1cba01dc48b0073 0xbb412840018002 0x232c3258d8d096a 0xa5439387291382) (w 0x1ccc2b1860d0e5e 0x13e000873b0142 0x13c39c8c2318e5 0x439d82950dba)) (q (w 0x11545c3404f8c4e 0x13c000873b0e7e 0x13c0db884c809f 0x13e000873b08aa) (w 0x439d804702dd 0x11e02787310e5e 0x132c5e580370e61 0xd246a18beb0e7e)))) (q (q (q (w 0x1cbc14a87270e0e 0x439d84570b1e 0xf4c1ee85a8806f 0x11c2a688171b5a) (w 0x439d80370e72 0xa545c48726806f 0xdc39e8047094e 0x131439f80010e76)) (q (w 0xdc0b78731008e 0x21a000c0010e76 0x5044a64037878e 0x2ec27b84f9067e) (w 0x13e20b8a38808f 0x3045af85bf0215 0x419b872c80b3 0xbc40b488b68003))) (q (q (w 0x1a633681a480cb 0x1a92000c0010e5d 0xd240eb407b892a 0x114c3f6802d0c72) (w 0xd43d4849b0006 0xd0419d407d8f72 0x20e438a85d1083e 0x37fc39583b3074e)) (q (w 0x13c46da8a0d1686 0x1c7c24d887b08a6 0x31a435a86190dd2 0xd404640838d6a) (w 0x2cbc2784087884a 0x23424d887b0113 0x226044881c8117 0x243c49c81eb0591))))))) (q (q (q (q (q (q (w 0x2412047c0b30886 0x2c840b28cb10ac2 0x23c16b827f0002 0x189c1178b2b0982) (w 0xc11c850301ae 0x1f4041808b010e 0x20c2f580888107 0x134046407d80fa)) (q (w 0x35cc301407d80fa 0x26842e7826d025a 0x1f43748459006a 0x18e403e86e903c6) (w 0x1f603e86e908b2 0x1f424d84530aa9 0x20e071882080fb 0x21e6b48b2b1039))) (q (q (w 0x197a044c4831285 0x1c72045c0cf01a6 0x22c4878ccf007e 0xfe0fd86790d02) (w 0x1ee2045c48b1065 0xfa047c7a9006a 0xd437a403f849a 0x4945ef40918de6)) (q (w 0x15fc025409985d6 0x1c5c1b58373094e 0x6fc1a388f109b2 0x6cc23a85cd0c36) (w 0x1ecc40b89ed1562 0x1c4c0a081571112 0x17f409280a104fa 0x175431b404b82fa)))) (q (q (q (w 0x26404fc54d09f2 0x2f3c50a40b784e6 0xca05ec17d060a 0x27c40b835707f2) (w 0x2f42f187130a9a 0x14ac53240bf82fa 0xbac05087ad0f66 0x21d45588d0e818f)) (q (w 0x2fc1fc8033039e 0x153440b8357017a 0x1f43b087130c82 0x1ee2019c0a102fa) (w 0x2019c03303a2 0xce019802d805a 0x15a205ecbcf0c0d 0x2f5404f81b3039e))) (q (q (w 0x5f415785e30142 0x2fe0598265013f 0x11d421980f50f31 0x5042a6881709f6) (w 0x2f404f80b3017e 0x1ee204fc17d060a 0x17fc21980b70b56 0x1c4c27d84f90b9e)) (q (w 0x1eac40b854d0bc6 0x2de04f817d0066 0x16ac3dc80990095 0xcc3d587130016) (w 0x2025c0b7013e 0x2de025809f82a6 0x50405b889f057e 0x33a42e780cc816f))))) (q (q (q (q (w 0x1bc05b85e31222 0x2a82037c04b0002 0x186c32e80b78c2a 0x178c15789ed0baa) (w 0x1d1a05ec04b0002 0x345c42340bf8fee 0xcc3cc87ab017e 0x2f4037804b0002)) (q (w 0xe441cd84a08067 0xcc09f87608097 0x1c437a40338b1e 0xd6407d85630412) (w 0x42958713026e 0x2843d680330f66 0x1be03e87ab002a 0x1802038c1170ec1))) (q (q (w 0x31c42385e3179e 0x405087ad02ca 0x2f603787610066 0x15641a3826b09f5) (w 0x2c4c37881d308ce 0x2fe2f186011b42 0xc042a0828d1a59 0x211c05e85e3017e)) (q (w 0x1d840b280c70f72 0x1eb4389800100de 0x119a037c0330142 0x2c4c0d881b904f6) (w 0x17dc05086df1b42 0x18fc2ad82a6817b 0x9342f180bd0a82 0x180434b8799002a)))) (q (q (q (w 0xcc2f1871311fa 0x1eaa00ac5f700de 0x543dc82cb0132 0x1d1c037401580de) (w 0x2660a982448067 0x2641ac80150ec1 0x56037825b0066 0x5600a81110272)) (q (w 0xbf44cc8953064d 0x17b440e84751b4a 0x1f43d585fd02fa 0xce5978305015e) (w 0x8dc2b0887902a1 0xef46b684a10cae 0x17ac6ce883b103a 0x16ec20b8147056e))) (q (q (w 0x256c5fc88ef01ea 0x1c4c3bb87af090a 0xcc3cc8b2f0f56 0xc14057852f00fa) (w 0xce01987990182 0x25b432d84c91541 0x4ac15586f480df 0x26624d884b055e)) (q (w 0xa32038c07d00e1 0x82c2d780590afe 0x1c4c1ab83f90626 0xabc2a6807d0ec2) (w 0x186c3ff80b680b3 0x1e6402c8b590baa 0x1ed426680530bd6 0x17d2029c071002a)))))) (q (q (q (q (q (w 0x4ac05a832101ea 0x11d408982af0e26 0x14c24d879906ae 0x175c04c800080b3) (w 0x2a82038c07d0ec2 0xc8432e8d3d18b2 0x186c30e80710256 0x14c089805916b2)) (q (w 0x8c415240538e26 0x197455887130136 0x2c6c4f6884b06ae 0x2029c54d00a6) (w 0xef441d4059834e 0x1c6139835909e2 0x2d8a04cc25900fd 0x14bc191409b8376))) (q (q (w 0x2f62948322816f 0x2fe00085f71b75 0x2492063c1a30001 0x147428f835502ba) (w 0x14c3d940c981ae 0x1d40f38132819b 0x3a4189803d061a 0x1d605982bf01de)) (q (w 0x34623e848d0631 0x38e37a8b8d0de5 0x86a072cb63045d 0xe345b140e7880e) (w 0x3d622988b281e3 0x2d8a07dc2410e85 0x2c2d540fd8dfa 0x41e001804c81ff)))) (q (q (q (w 0x1b22084c2410565 0x14cc332410b92b2 0x43e1998440821b 0x2088c2350001) (w 0x8f400041218452 0x49e11f80008247 0x2095c2930001 0x1b4000413384f2)) (q (w 0x19e033800080db 0x209bc1710001 0x5d4000413982e6 0x1ae0358000827b) (w 0x209fc25b0001 0x6840004145833e 0x51e0be81788003 0x33ca0a6c0cf0421))) (q (q (w 0x27c27e414f8a86 0x2c35e41538482 0x51e0ff814682b7 0x15d409d83390a39) (w 0x4ee363833d0a46 0x4ea0b4c5f109fd 0x19ac5e1413b8bf6 0x2e34367416d824a)) (q (w 0x4ee09d86c682df 0x56e291816f02b5 0x24a06ec0dd0f4d 0xf1403a416f8266) (w 0x1d608b80b3057e 0x19520b8c1330649 0x3720b9c65711fe 0x19145ed4175971a))))) (q (q (q (q (w 0x14bc67287c082f3 0x14820bec0a10f86 0x1f0209ec363027a 0x173c44b41838016) (w 0x9dc1a4889d0546 0x96404f807e8313 0x1646bb80c6831b 0x66e1d48c768333)) (q (w 0x67e012802303e1 0x68622683cb0895 0x5c609382fd02e1 0x1e720d1c43d0f89) (w 0x15d409e41a79966 0x6c609c86b6827b 0x16ca0d9c07d0ebd 0x7da088c5510222))) (q (q (w 0x3ea0dbca7511e6 0x4bc35540fb8266 0x1a3423181d28373 0x3c004815a8377) (w 0x257426180098026 0x139c24980e6801f 0x1314009c45309d6 0x71e0058316837b)) (q (w 0x73e0ea81db00b1 0x5520e8c80f0ebd 0x228c01c41d38fba 0xe608f87730916) (w 0x24840448085085d 0x19ca042c4830176 0x1bc4004408980a6 0x75e3b3815483ab)))) (q (q (q (w 0x3a65b982a901d1 0x72c1a186430291 0x2541328863091a 0x2ec16088ed125a) (w 0x76e598875e812b 0x1f7c21e80950f89 0x25604a867283c3 0x2ae4bc87090155)) (q (w 0x76a01cc0390ebd 0xb8c37840ab8156 0x24442e784a111f2 0xabc44f81411ad6) (w 0x76e3cd8bd517e6 0x55201cc0390f4d 0x1f240aa41e396e6 0x79e3d7815483cb))) (q (q (w 0x1eac19181e98eee 0x123c31841eb8646 0xcfc2ee806883df 0x1a612084fb09f2) (w 0x1bb40f741f58a86 0x10bc23a81fc83df 0x140402e801f01c6 0x131411280d3019e)) (q (w 0x2d46a78c2701de 0xc8c3bb87af022e 0x160c0288356803f 0x246c33983df098a) (w 0xda40e8801f0f66 0x7e055832303d6 0x1763e4877f02a9 0x38e5b981d30f89)))))))) (q (q (q (q (q (q (w 0x74624189491991 0x74e4a5833f1499 0x74a0f5c35101fd 0x27c3398249091e) (w 0xebc29487b303d6 0x7e055801f171a 0x202a0d6c11f0359 0xe842e281a905d2)) (q (w 0x7ae08b852901ae 0x1dcc3cf875f0f46 0x7de00f87990f3a 0x6620fcc0ff0071) (w 0x7e202ac0c700aa 0x150c45241f98e1e 0x3cc27c88a308e6 0x17342e785d1037e))) (q (q (w 0x150450c8b45073a 0x1e9c6b584c500a2 0x3fc04f82410222 0x7e43cd84070e1e) (w 0x7e055801f03ee 0xfc4908025085d 0x79a055c4830176 0x2f43d540f38646)) (q (w 0x2e3404640bd8f76 0x48c03680588223 0x79e52d81548247 0x7920fac2af03e9) (w 0x2f45b980f30a52 0x7c088801f0102 0x1e6c6cd8798817b 0x1e9a0fbc0bd01e7)))) (q (q (q (w 0x7ee0d981f9930a 0x2f400f830503ee 0x2b400d802a83ef 0x35c39b81191706) (w 0x1dcc3cf879b0f32 0x2f400f80810f3a 0x31c09b82ce8057 0x4cc04f819903ba)) (q (w 0x1fec07680a500ae 0x1bcc08a879901ae 0x4cc4ac802b0372 0xae05e801f03ee) (w 0x3082040c1190159 0x2ec05784130716 0x163c00f830516e6 0x7ec07980bd8056))) (q (q (w 0x2f605e801f060a 0x2d144d984c70011 0x2f6416782fb0afa 0x2f4093817106b2) (w 0x7e1b4801f0056 0x1d8c38480850edd 0xe3c102402b83c2 0x2542f5807b04da)) (q (w 0x2e342fd84f316a2 0x2ee40158369003e 0x2160f487aa8057 0x2dcc055409596c6) (w 0x30434187aa8157 0x7c28180950156 0x24a2015c02b0222 0x256279809f0482))))) (q (q (q (q (w 0x2ae033806b0275 0x25205ec4830129 0x306015801f091e 0x7c05e8b6303d1) (w 0x341439140bd8056 0x25423e848d126a 0x10f43e2841309e6 0x2f43bd87bd0f56)) (q (w 0xac00f85fb0c82 0x6fc100813a812b 0x153c0ec81b116a2 0x13cc0f9809f0482) (w 0x2f609e85fb0c82 0x3ec0e782590155 0x13e427e83bb0abe 0x4cc279809f0482))) (q (q (w 0x8142ac838e8157 0x9cc6b48357100e 0xac00f85fb06d2 0x19ca015c095171a) (w 0x136a015c02b0182 0x2b416e83e5095a 0x5e204ac11f035a 0xac3cc801f0a06)) (q (w 0x252060c02b03f2 0x1e6c3d187730f3e 0x22ea063c02b0f32 0x1c427882fd1ada) (w 0x7c2fd80c70ebe 0x1d7a09bc02b0182 0x190409b80c70156 0x31e060802b003e)))) (q (q (q (w 0x4de3478a1b0b89 0x9cc6b4807b0c25 0x31c060801f06d2 0x45c17483fc80f7) (w 0x1ec3d380d7069a 0x1e643d187730f3e 0x6cc055407b8056 0x1904063807b0ebe)) (q (w 0x2f4060802b003e 0x7e1b4801f0182 0x7c2015c0330ec1 0x13cc13640338302) (w 0x2ae5c687b280f7 0x21205ec2fd02e5 0x152a042c01f016e 0x166c44483ab0396))) (q (q (w 0x17ec2b083af0b3e 0xb9417488bb16ca 0x7c10f852f05c6 0x87c0da84c50ce6) (w 0x4443b0891b003e 0x2ac00f80b7010a 0x2ae2438a4e810b 0x18a05bc08501e5)) (q (w 0x4943cc879f0ee6 0x2143cd87a3003e 0x2aa411b858880c7 0x35b402584a1045a) (w 0xd6417e81290652 0x18c3af807109e2 0x1e643d38de90de6 0x7c04280b70f36)))))) (q (q (q (q (w 0xad466b8cc28097 0x1cc08082c50cfe 0x87c455812512fa 0x13444b940638a5e) (w 0x17c0148add0b72 0x38146218c7d0512 0x12a40b283a113fe 0x31f2038c52f01ae)) (q (w 0x236c07680290302 0x1e7c00f811901ae 0x1e6c3cc87a30ee6 0x52a014c0850096) (w 0xf941f48a1f0f26 0x95415d81ae80e7 0x1cc2d085470916 0x6443df815f00be))) (q (q (w 0x190403880290316 0x12c03180d70952 0x14bc3cf8773016e 0x7c3cd87990f46) (w 0x94c0d74029810a 0x5da038c28b0512 0x83c10b8071030a 0x12c03180d70052)) (q (w 0x1e7c320879b016e 0x1e6400f87a30ee6 0x33140bc4029810a 0x12e042801f0f32) (w 0xabc04381eb075d 0x12c16f811711ce 0x6cc3cc87730f3e 0x2143d180290f4e)))) (q (q (w 0x18e4c2804b803e 0x1f8c318819b0895 0x151c2db860f19f6 0x1ce10f82c5178e) (w 0x21e02f8cd718dd 0x2a541c1888506b9 0x87c0b2816308de 0x1cc68486b305ca)) (w 0xb781ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,792724804889280552),(1,139102516093015),(2,16644743288),(4,14631420108),(5,1974485),(7,8302039254647753506976),(9,123709958037664),(10,16980582486),(11,136353737015348),(12,37783101304549962534101012),(13,2147663877),(15,140201960611880),(19,544994385696464934),(20,1148549861408931961),(21,77078355597916745127862313),(22,16711950376),(23,572017632325853206),(24,851242456342405152),(25,238713322856415241),(26,16979255381),(27,67793163363561774816306347239704903724),(28,1135023667215605844),(29,4612122903879489126432),(31,3763518633292515835908),(34,131956496572468),(35,1099008066617778229),(37,1148549860602904697),(38,1139527262481096791),(39,67076786659347),(40,1148550410023567522),(41,139104395993174),(42,8486398591398317195304),(44,828759099466383400),(46,126450683093077),(49,1148549860602880053),(50,69822545518599),(51,9195020328),(52,8707709969686982205492),(53,9195003944),(54,9731907624),(55,77078245480485828571938902),(56,38085074315860113300439062),(57,1405117107468385360548951321372366211306037270),(58,58278545989685),(60,831933489464146074151954939920),(61,16980435149),(62,16980385985),(63,9002839868169239298100),(64,7584096333),(65,38387305865350358489178150),(66,1148549860602880085),(67,468422193223901189),(68,1085491219482509398),(69,138552692973661),(70,1013426477343907926),(71,139654957006974),(72,139102449172496),(73,9298028309041088766004),(74,4169441595551012896833),(75,47830500802579),(76,9002839860471584153652),(77,53332153114692),(78,468400752277372945),(79,11073388584),(80,2040039),(81,1139542661952872654),(85,563012082338471968),(86,62128917159968),(87,140195249438784),(91,11510719344381012873617009224682424012914662105092),(92,572025873629356040),(94,77078097838970447653601442),(95,140204444229672),(97,29140413915141),(98,117107988783156),(100,1108016365720846423),(101,16711688304),(102,139103321325654),(104,2576175536713659902441901108248638),(106,8389402704),(108,1787976885251268612),(109,47832111587335),(110,1135023662853726292),(111,116556286443604),(112,38387305950939093246844969),(113,138553498501205),(114,68177841971287),(115,15101280465),(116,218256615145492),(120,572010484829167648),(122,123709353992352),(125,869292596227637288),(126,67076048461901),(127,1148557009374953524),(129,123151611248725),(130,2751725573),(131,139096744730711),(132,882806693041438772),(133,8855455086004157857844),(134,33853944744784538091667500),(135,314470926044023834573554679852),(136,1013426477343907925),(141,1080930438203580457),(142,572019281995571222),(144,106114751782952),(145,869295894159302696),(147,132504104607784),(149,136902151184424),(152,21103644531929143014340069997037010948),(153,106115287646248),(154,139103388934196),(155,2292174748450641620129351741784068),(156,127005338427432),(159,136901613223976),(162,828759099600830504),(163,105014568730665),(164,1315075283132653572),(166,3557031955),(167,130300517253171),(168,139103656943718),(169,124257967702056),(170,58280626528322),(171,11611185204),(172,11074052148),(173,9798992004),(176,1148555359906750654),(179,132504305901620),(180,1062973771169169572),(181,572023680042459177),(182,309517049934625066598818914345),(183,9298028276055538040872),(186,1135023662853726295),(189,542276074888402492169013829684),(190,77077544405109838929723433),(191,1144034166146474110),(193,123159597416544),(196,623997044287512719225718587444),(198,9002839851675423244328),(201,5839044670),(202,119688342092277902438055995),(203,8389402718),(204,8486331026406911295528),(206,1751958533525987372),(207,4630945797),(208,47834259382294),(209,123153624801376),(210,9002857882567748780084),(211,69521056542781569648369686),(215,38085074315869460088864812),(217,1139534415010627648),(218,4362584112),(219,77078282351455979666276514),(221,9408920468511134417086),(222,140202833780896),(223,102266259734690),(225,38387859393796452441759781),(227,14295105600),(231,1067454278367510568),(232,563003285440004116),(233,738659064540209212),(234,1148553158735790270),(235,864744460473876544),(237,631425893485974131892258611253),(238,846777896022474804),(239,1085481872224919714),(241,7114334293),(242,1035883995898486850),(243,563003285909971010),(244,6510264405),(245,36574175484941382082641985),(246,69825900986415),(247,864759855180333141),(248,3557064724),(250,6051022999119355945012),(254,123709958094993),(257,314474553079809162984198832194),(275,69826102698049),(277,572014334193319983),(281,69826438160422),(288,2007092),(290,1112492474402897972),(298,3910988990995329368068),(299,12550823988),(311,101715899752500),(314,9298118361792853803060),(315,16443416628),(326,1139514621251829812),(327,136902151184436),(331,1022420481855488052),(337,72543519129698676002537524),(341,35738154770449),(344,2150098845719558045365482201071620),(346,15089999660526313381934),(349,8389361723),(360,9408979020801498726486),(362,123314603042287727302688800),(363,9335137985368414650420),(364,1022418281489924148),(378,106115691282594),(395,16107044928),(397,131955623329879),(401,6980034645),(406,504463086280081412),(410,69827377856589),(417,178125984538628),(421,17047388286),(428,139101174472756),(429,1468220762757849094),(430,1468229558850871302),(436,1736867),(449,5839044627),(450,1139543209829220404),(451,954832948380205121),(464,57181517570055),(471,15436775526),(480,69825498677335),(487,1112490274036547605),(493,9408979020804250935458),(501,2150190453584585924434242635489284),(511,136904298184790),(514,8523849793),(519,594278926857314722547483836551),(522,4685968447862754254886),(539,56080931921960),(542,139103254290528),(547,138555176222816),(560,68726725271643),(605,311992929939422362203222278210),(606,972894631594336308),(613,69825498636353),(618,563003285440168001),(619,563017030140936269),(632,1148557007965921332),(634,140202832945215),(640,1823994134176776196),(651,3557031941),(653,436884901204434981),(671,5838544903),(672,140200551743650),(681,136905708019764),(683,314468810091802611547631706116),(687,1135039063399170220),(693,138555176984700),(694,17046683733),(697,7423673909982550660257605573017646),(700,140204444229684),(714,8523726907),(755,1121517267790217412),(756,572025879736623145),(771,16711876792),(778,134156593676493),(779,572013784035156009),(788,68727060832273),(802,139103723774005),(806,932333093527847048),(807,311992929976338370548002816066),(811,140203706269886),(812,15168348324),(816,1769950938648330244),(817,1787965337157812228),(819,1751958533056086060),(820,1769972931565568044),(821,68723839295520),(823,19948751844240868136501252),(824,117110337478708),(825,16913170556),(829,3252517),(834,112713230590088),(835,972894630654926900),(836,1639371844329447468),(839,1783483730447679532),(841,1819512527466643500),(842,1842030525603495980),(844,563003285440143392),(845,292768064666509353),(851,53332153114644),(852,3219781),(855,3252551),(856,3285319),(860,3318097),(861,14610298737421724516418),(866,8117553797861739757620),(870,1017926228882333748),(876,18777495616066588343973959022728495108),(877,132506319167540),(884,139104865648760),(886,105561505579069),(887,1139516266961862720),(888,140204243116222),(902,123159530176599),(908,4649142514806572949550),(912,314474552821442132317919584288),(913,1108012517093523543),(914,1139543211641413684),(923,6912925703),(928,1148557009039663156),(930,132507124900045),(935,7821991513131512922177),(936,562985690569449504),(941,140203907670151),(960,69825095983126),(963,508963935249268753),(970,132505111208081),(976,1010196854899879905402200621122),(1019,5704745013),(1021,5838733332),(1022,572024230469492798),(1026,6308945982),(1028,35737282281494),(1036,1134995625105686592),(1037,977386680309416000),(1039,139104932864213),(1040,5704687652),(1044,139104933036248),(1047,9408924972110560198818),(1050,118761551609992),(1054,69827377766465),(1062,138555177050236),(1063,1139533859148005463),(1076,140204444647608),(1085,1148557008301629628),(1093,508942496181854240),(1094,572019279445434400),(1095,9003029011654390005852),(1098,69827377725500),(1099,9298258023415256064196),(1101,69823350849574),(1102,136905708208312),(1103,4026966052),(1105,954868682508107837),(1108,50583239565331),(1109,53330676531248),(1115,4161183782),(1118,17614360195767043513140630773060124676),(1119,9298258023415256023236),(1123,9408839333890665005097),(1130,1148541614803255489),(1131,130300517498972),(1133,47831507533831),(1134,69827377856604),(1135,50583239802933),(1137,136905708183736),(1139,508942496047636512),(1141,53332622934081),(1143,414377898519330836),(1147,16712122552),(1148,53330676531260),(1149,508963935249285137),(1150,16712122581),(1158,69825498636358),(1159,3557081110),(1162,4161183751),(1164,563017031214399533),(1165,8389304385),(1175,572019281593114665),(1177,53329065590801),(1179,5839167558),(1180,4026966036),(1181,68723839246356),(1191,6510256196),(1194,69826572197929),(1199,2751725575),(1204,563003286044188704),(1210,6510272597),(1212,5704785973),(1213,5839044646),(1214,53330676514864),(1217,8389042226),(1218,1024053),(1221,572019281996005417),(1228,62128917282833),(1231,17114800353),(1235,5839003668),(1239,8389320789),(1256,69827377619015),(1257,2535603291981593446170170386497582),(1262,69827377872990),(1266,869298094524874897),(1278,9372026932528314458153),(1279,544992182982221832),(1282,8855391997672062066729),(1284,14228299911),(1286,1139516821281816738),(1289,69827377872958),(1293,218257487486980),(1295,123314603042287727034376258),(1296,9408947485157673500834),(1297,1040445876286398599),(1302,507923),(1303,81919321194564),(1304,53332421550148),(1310,57181517406249),(1320,62129588469840),(1325,8389484636),(1326,68725651284027),(1334,68725651152941),(1343,8523702366),(1348,572024229395554336),(1356,68727060570153),(1357,140203907670182),(1365,9408924972109419520162),(1367,138553499295951),(1375,122408425186410819356295234),(1377,342311506039324676),(1384,309519165997544756919495245870),(1385,56628405936150),(1389,140204444647640),(1391,9335137992510810890272),(1393,2150190453584585924434242635448324),(1407,107761266991175),(1408,16577495204),(1409,563017027993190445),(1423,563003285842878496),(1427,14227628085),(1432,532533),(1434,69822545518633),(1435,69827377668161),(1437,3557031958),(1438,6509994006),(1440,69826572197905),(1442,1148550411030347951),(1451,9298240003512342618217),(1457,8322211925),(1458,140203706294462),(1459,1148550411634614491),(1461,140204712665261),(1462,69827176546369),(1463,15503892644),(1464,15839436964),(1465,67),(1471,139646433157205),(1473,6510272532),(1474,35738288988177),(1475,17114800344),(1477,572024230469492801),(1478,712789),(1492,572025879736934462),(1500,14228652096),(1508,69823350874134),(1509,69824827367477),(1512,121502545084448),(1514,140204713058492),(1520,134156258173124),(1523,15101288661),(1524,56630687809577),(1525,1139531116745236676),(1530,9335065929974743187652),(1543,563003285440069692),(1554,9194176532),(1557,382843355815747604),(1560,140200484135007),(1562,572025879535558743),(1563,69825498636373),(1567,120960574963860),(1569,6308945958),(1573,16912310364),(1581,139103322153170),(1591,5838635016),(1594,5838905376),(1598,5838782483),(1601,1747425245675167748),(1603,463924093772226582),(1612,117108995047510),(1614,1112523263144820949),(1618,136905774579814),(1625,495453140527947798),(1627,4169459613796068098093),(1636,563003285440184340),(1640,262474119257666047147430453287),(1644,127002116628567),(1650,140203907670214),(1651,14610330271413866733609),(1657,68726725247027),(1659,1148555360108077246),(1662,12027628455864977121286),(1663,140203907670055),(1667,76171329727817776872530084),(1668,1819512527936544812),(1682,77078245480487479047192738),(1683,140203907596463),(1691,364829504176177156),(1697,140204713124056),(1711,140204713124024),(1724,38085074315869460290175015),(1735,4169450606599229415441),(1741,6510272565),(1744,1148557009710866622),(1754,77078356151939224357576866),(1763,15503892517),(1777,1148557009710866625),(1788,140203907473601),(1794,56630687875113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x31f40c7853f0a01 0x35c0398d09016e 0x954297821f010e 0x14bc10f8073010e) (w 0xee4366407381ae 0x6ec27988d5017a 0x167c0d383e30bf6 0xda42628b650ac2)) (q (w 0x1d7c06b80630a5e 0x1e64266804b00e6 0x7c3cf87730f46 0xb8c01480850c82) (w 0x59436b857280c7 0x10c33081a90a8e 0x28b412a828b0796 0x21c0318193100a))) (q (q (w 0x14bc3b9879f0c82 0x35c00f87a30096 0xaea021c0850f32 0x6bc26281fd08ea) (w 0x10c5028217041e 0x1e64266804b00e6 0x7c3cf87730f46 0xa601480850c82)) (q (w 0x95402f80b118dd 0x35c02182170052 0x2143d187990f3e 0xb443394029803e) (w 0x12e0ce8c828087 0x120c60786890c61 0x136401b84dc80c7 0x1b4403183070d32)))) (q (q (q (w 0xb945b9819d0d2a 0x189c2418c4b05d2 0xdc162897c806f 0x2b4c0a183ea806f) (w 0xba41728b73049a 0x14b40b2818b003a 0x146c025407393fe 0x5940c5801d00e6)) (q (w 0x10c3d7852d13fe 0x7c171802916c6 0xde014858f006e 0xa42c78b63015d) (w 0x8c1964073806e 0x120c0e88c0f0c62 0x2b0c07c8698810b 0xcb463e8cf301b6))) (q (q (w 0x163c32080851af2 0x189c2418c4b0052 0x7c353809b0046 0xd742dc80da810b) (w 0xd0c0d0844d01fa 0x1a7c35486b101b2 0x6a4179869d0d42 0x14b401180850356)) (q (w 0xc8c20986a70136 0x190401b8073015e 0x7c5b980290b1e 0xd5449b87aa806f) (w 0x7c29687bb02fa 0x1cc19187aa80e7 0x6dc67b4037806e 0x19ca05bc4070aea))))) (q (q (q (q (w 0x22f4029804b1276 0x62c02085bd003a 0x27fc0b288c70a22 0x2d942b08575075e) (w 0xa417187af098a 0x2ba020c01f16e6 0xa45c6804b8b1e 0x10601b8b8d0082)) (q (w 0xda429680b7075d 0x19ca05bc029003e 0x62c02981cb03de 0x131441783af02ca) (w 0x2dc02081c10222 0xda41718037171a 0x22ac01bc029003e 0x2a6c3ad81468083))) (q (q (w 0xc2c16381a2817b 0x1eaa020c041006e 0xa42c780af1156 0xa2060c323006e) (w 0xa2025c3230096 0x1bb433940c780a6 0xc14191830b018e 0x163c05780370182)) (q (w 0x792060c0290646 0x2dcc06080730a5a 0x33fc45b40c7803e 0x36601480c7006e) (w 0x5745f0814f0509 0x120c19f8a9b0482 0x3640578b630136 0x163c0398041018e)))) (q (q (q (w 0xde06080370052 0x30400f852d075d 0x30401b80b7017a 0x1e201bc029003e) (w 0x1ae436880630612 0x120c52e86930cce 0x129c1718b448083 0x25e4146810311f2)) (q (w 0xc8c1b48bd5055e 0x12c0d186730052 0x87410680408097 0x120c62581e28083) (w 0xc8c02587ab0c4e 0x120c53680408097 0x7c296805c8083 0xcb4679828480bb))) (q (q (w 0x1a9c04d80850046 0x1740394023815e 0x2f4021405d8096 0x1740148b630a06) (w 0x1040114043803e 0x189c2418c4b14da 0x61c014858f0086 0x1cc00f80370096)) (q (w 0x2e3404440238096 0x2bc48d80230052 0x8e5c680290b1e 0x3fc01181db0051) (w 0xc1401c802906d2 0xe601180378f36 0xa2a020c7450011 0x1e6406b8cb309ea)))))) (q (q (q (q (q (w 0x7c01c802302ca 0x15d405e8b648087 0x7c01180430f3a 0x10201cc0290072) (w 0xd7c01b857516ce 0xe4296879d19ca 0xde0118029003e 0x310c65982fd1861)) (q (w 0x14b40b2879901ae 0x7c01b875f0f3a 0x2aac004401f8046 0x58430f83691bf2) (w 0x15d401b875f05fa 0x7e0118029003e 0xea011c4970011 0x340ad4029858e))) (q (q (w 0x632003c011000e 0xa2006c277018a 0x14d45b64011823e 0x245415840298a72) (w 0xde59a82eb0d36 0xe6279854d008d 0x167a01dc1650105 0x123c3d240418426)) (q (w 0x11e00381be8087 0x2792025c00705e9 0x1c506405d800e 0x1ce003828c80c7) (w 0x349203cc0071441 0x1c1ed4083800e 0x22600380fe810b 0x77a04dc0071b69)))) (q (q (q (w 0x1c2a040b7800e 0x306003817a817b 0xa8a063c0070709 0x1c02840d9800e) (w 0x1e003818880a3 0x1ba2069c0d306b5 0x277206dc7eb000a 0x10a079c567096a)) (q (w 0x104c46f80db000a 0x163da80050f4a 0x18a021cb8d0f69 0x18e193832b0242) (w 0x18c02e82db0095 0x26143db405d8256 0x23f2031c005002a 0x18a06dc5e3193a))) (q (q (w 0xd5441a40639b36 0x1e6c02e84571c0a 0x2843dd8b63088e 0x15c37b89830ec6) (w 0x31d40758113022a 0x269c059824d01ae 0x1403187ab0166 0x6cc24d80da80bb)) (q (w 0x111c00a803508b2 0x18e02e8005099a 0x174462d8bcb011d 0x5422c882915b6) (w 0x133422380050bc6 0x2614031800500ba 0x5600a87b6800b 0x56a02ec3f70011))))) (q (q (q (q (w 0x1ea2031c06b00ce 0x72c0e14067933e 0x98401080a915c6 0x2dcc002824d113e) (w 0x1ae0e28cb68043 0xaa054c1510fa1 0x1d82015c0050006 0x33c01b40db80fa)) (q (w 0x6cc3d340379792 0x36e06d87b681d7 0xe2057c0af0f71 0x30d43de40398bd6) (w 0x213c3e240f98a6a 0x59401380e081fb 0x7240f840e1800a 0x127c01140ff9272))) (q (q (w 0x93c15b82608047 0x1a4c55f82d48203 0x46404081010d2a 0xf407741038166) (w 0x1eaa01ec0b31676 0xfb402040db81b6 0x22a40128d368083 0x253c01e88ef09ba)) (q (w 0x9605d8119090a 0x43a01cc039062d 0x10b4217848109a2 0xfc0cf85171462) (w 0x194098403f8176 0x4040f88517029a 0x93405981190206 0x67c615851680cb)))) (q (q (q (w 0x2c0328316821f 0xe2032c7af16e6 0x2dcc0328799007e 0x1d43db87ad0f5e) (w 0x36a01cc7af16e6 0x28a01cc0391662 0x1d84042809b1bc6 0x1ee400f85ed0bf6)) (q (w 0xfc3d78074807f 0x1eb43db8039000a 0x3fa01cc43716e6 0xda01cc0390166) (w 0xde5b9824d0186 0x7c201fc40300b9 0x1e6202ec0b31b8e 0xdc06d805d02aa))) (q (q (w 0x19143d787770072 0x7a01bc0050152 0x1432287b900ba 0xde00280a9006e) (w 0x35c487803318dd 0xe401b87b70166 0xde40c81bc8067 0x1654010806b0205)) (q (w 0x86126822b0ac6 0x19bc34785650081 0x3bc07480cf0a2e 0x46401e810101fe) (w 0x14a45b980b3167a 0x14a40104039800a 0x1ddc002800b062e 0xe405740218f5e))))))) (q (q (q (q (q (q (w 0x8601987af0042 0x8601081e90f31 0xc00f8107011d 0x1ee2010c0050042) (w 0xc2968a3d01c2 0xcc010802b000a 0x38401287a88057 0x14593801f0a5a)) (q (w 0x2cc401980210056 0x9607287ae8043 0x1a3c33d810f0291 0x20843fb80bb0202) (w 0x2ec12680ff03da 0x2e3400180ea8057 0x2cc4002843d01b6 0x25c33740218042))) (q (q (w 0xe8407b8115003a 0x7c449c87fb18de 0x2d5a00ec7910166 0x743db40398016) (w 0x7600285030072 0x114c00980f5001d 0x140c01c80e0801f 0x1e9c002801d0f22)) (q (w 0xaa009c0210066 0x1f7401d401d8fba 0xcc009801d0f22 0x366c3db40138042) (w 0xdc00f401d8042 0x7403a87c5000a 0x4c3f787dd0f22 0x5040b440058042)))) (q (q (q (w 0x7600f87a88027 0x3a010c4870f41 0x2614002400f825a 0xae0468760800b) (w 0x62a019c12f0379 0x7aa009c4ef0026 0x25201bc7dd0f22 0x1f9c3db87dd0f22)) (q (w 0x225c06c40398016 0x13cc120834908a6 0xdc054803b800a 0xe43e2800b0fce) (w 0x2640ad40378f6e 0x51402c804904ea 0x27c12081270ce2 0x3f201cc0050266))) (q (q (w 0x5ac054803b19b2 0xdc3b7816f0016 0x198201ec0050f6e 0xbcc10b869d010e) (w 0xa2c2b2825300e2 0x5946598c7d0512 0x35c3ee87910e6e 0x143b7816f0a5e)) (q (w 0x288c20f815a8083 0x1e1c1de8703187e 0x56427b8897117e 0x13cc5b7814104de) (w 0xd2401e80410152 0x1f9c29780930482 0xdc3b7816f0016 0x2fd201bc0050f6e))))) (q (q (q (q (w 0x2bfc2cc403d88a6 0x1b403785610a1e 0x1ee46c786f5017a 0x1ecc2948025044e) (w 0x4cc14b40418006 0x1eac02086ef06b2 0x17542ed84ef007a 0x19642a1855b0ab2)) (q (w 0xd245b88b011932 0xc04f84250016 0x262a01ec005006e 0x1065b9811d0aae) (w 0x1ecc212892f0ddd 0x65467340498006 0x16607681911436 0x24362826f0181))) (q (q (w 0x16402b864d0046 0x1e1c03b86f50252 0x4d40a081590096 0x2a42798b6f00f6) (w 0x46405681050082 0x1ddc012804906b2 0xf400587b30a5e 0x141a480370006)) (q (w 0xba408281368083 0x257c455829f0586 0x1bbc092821f11ce 0x1260018777084a) (w 0x11c50d829d19cd 0x15842c38cb30b36 0x129c2fd86570152 0x46408284d91b42)))) (q (q (q (w 0x2dac2a184750046 0x1243a084f105fa 0x1ecc2978777004a 0x1043dc803d0016) (w 0x8e00280370006 0xf408b888d0199 0xc01180db0f56 0xc443d4025806e)) (q (w 0x36c08b80250f72 0xc01187ab019a 0x2272001c03d006e 0x5a011c005027e) (w 0x8a001c0050006 0x132c3f785f70ad6 0x15ac0034025888e 0x4fc012876f0072))) (q (q (w 0x960028003002a 0xd5413a8aaf081d 0x176c702843f0bce 0x15ac1a480d9112e) (w 0x1f4400a884d0482 0x1401280030142 0x2c0447140258016 0x1409f809f0692)) (q (w 0x1be201bc0030063 0x2fac01f80d71266 0x185c22b834901b2 0x1bda01cc0050142) (w 0x2fac01f816511f6 0x14ac22b834901b2 0x28401c87c10f76 0xdc0058005103e)))))) (q (q (q (q (q (w 0xde0128003002a 0x27f4382852b0139 0x2fac6a1817f0fd2 0x1422b834901b2) (w 0xe6018800b02ca 0xe601c8ca511f9 0xf6002813f11ed 0xc01280370071)) (q (w 0xd6412285528007 0x140224025800a 0xe600587b2806f 0x1bd201fc0110005) (w 0x1d8409981230c52 0x2dcc01c87ab007e 0xfe0028003013e 0x71c0018b730021))) (q (q (w 0x14fc36c40118306 0x2c40768c4b014e 0x46424580811706 0x10606b8b730c4e) (w 0x116008803f0006 0x18c1db805506fd 0x4cc07d800d0abe 0x1eec2ee81eb0ec6)) (q (w 0xd245b88b6f0cb2 0x27c5b980030c4e 0x11400287bd0b1e 0xda006c03f0022) (w 0x1400b800d0016 0xc54c8038801b 0x68467e4011801a 0x198c20d8c7d0706)))) (q (q (q (w 0xde06b8b730d5e 0xdc347800b0235 0x19ac00d88db0ea2 0x45c00180d71012) (w 0x432008c00d0022 0x1ab4069401b8756 0x27442de86690512 0x80c28a85110a8e)) (q (w 0x2ea42b182ef05e2 0x2dcc3d787ad02ca 0xe600181c70a5e 0x16442cb80130a21) (w 0xf9425d84610a86 0x2dcc055819701aa 0xc0b283490f5e 0xcc3d540138a5e))) (q (q (w 0x23ec3dc86f50026 0x1eaa009c52f02ca 0x44c3dc81bd0232 0xe43b087ad0026) (w 0x31461f4013838e 0x1bd4511810b083e 0x13dc44b8787077a 0xd245b78141117e)) (q (w 0x189c120801309e6 0x440e3852f0b1e 0x4e002800d0006 0xce06b80b918dd) (w 0x3e411984d719a1 0x1334017890d095e 0xcd2017c60d01ae 0xfbc52840398a8a))))) (q (q (q (q (w 0xdc36180390d76 0xcc030805b00be 0x1e040b58b73005e 0x71c079852f01ae) (w 0x4c008800d0006 0xce00881c6805f 0xcc00180410025 0x1c6448c8070806f)) (q (w 0xa2c14485650b72 0x35c0b28cb3004e 0x3c3dd40278a5e 0x193c2cc400f8eca) (w 0xe942a1856108c2 0x1c8c45f84f70192 0x1f1c3de83490bf6 0x2dcc00186270482))) (q (q (w 0xec00284f30b1e 0x189c01b8027001e 0xbc00180130022 0x34019852f0b1e) (w 0x1ee2006c005002e 0x340018b87080a 0x1a007c00d08ae 0x3414780030c4e)) (q (w 0x2c3b08457000a 0x32007c00d001e 0x2f9c07340118062 0x4e002834901b2) (w 0x225c2ed8bd10bcd 0x9041a480d907c6 0x1400680030c4e 0x8415a8312802f)))) (q (q (q (w 0x137415a8a1e8043 0x8656880210c62 0x56c5578355081d 0x176c25e85e71c0a) (w 0x3640098687112e 0xc31382410692 0x3c0058005001a 0x3e00684570022)) (q (w 0x3c3e68a990021 0xc005800d0142 0x115c08c8016801f 0x1a008c00b001a) (w 0x34001862708ae 0x1d8a001c28f000a 0x17f4212881b0026 0x2c0068003001a))) (q (q (w 0xe002800f0022 0x140e981f511b9 0x2e0148154800f 0x89a006c7e102a9) (w 0xc00f87a90f3e 0x7c005800c801f 0x2e5b98003001e 0x11d439280030115)) (q (w 0x3e00280030ebe 0x136426e84ab0035 0x23740e681191512 0x1ea42c7860d112a) (w 0xb5a008c003003e 0x42009c0050006 0x1d7c00987a7001e 0x2c242800f8006)))))))) (q (q (q (q (q (q (w 0x312c0aa401196e6 0x445b9800b001e 0x2c0eb800e8023 0x1400880c716e6) (w 0x7c06e87a8801f 0x41c3cc40118006 0xc00f80110f52 0x38c24581e68023)) (q (w 0x4e00884cd16e6 0x294217833f02a5 0xd6409981dd052e 0x1404f848503ae) (w 0x2dcc0aa8010802f 0x253c4af8ac28037 0x29fc02784d3020a 0x14e41c4853714a2))) (q (q (w 0x5c18b852f0036 0x2c00780110026 0x2dcc008800d16e6 0x1a2005c003003e) (w 0x2254157800511ae 0x36002860d013e 0x1c82007c297111d 0x460928895058a)) (q (w 0x3e0028241001d 0x1e92009c4850031 0x2c00bc0030086 0x2f402881d48017) (w 0x1412086150db6 0x54265808e8033 0xc3af87a70112 0x5200dc0050196)))) (q (q (q (w 0x2c00d802796c6 0x21a43a787a88037 0x140018241027e 0x20c25388ea8053) (w 0x6420585d50f2a 0x122c45182ab0de6 0xa441e87a90bee 0x32014c0030ebe)) (q (w 0x4fc434856d0906 0x1406580290482 0x120c52d8010801b 0x1f840b687b88023) (w 0x32c014800d0022 0x1bd41718b848023 0x1e42ea87950caa 0xf8c2538d270032))) (q (q (w 0x32c01484d512d2 0x442fb800d024a 0x6941b980b6801b 0x1e432a815702ce) (w 0x6469385d50bba 0x23ac21584a7014a 0x17dc5c3800d0826 0xa424182410022)) (q (w 0x1d82006c0050196 0xa4006801192ea 0xabc007400d8196 0x2c5b9800c801f) (w 0x3c44a400d8036 0x9c3d1400f8c1a 0x341c08440198006 0x10ac05281dd05b2))))) (q (q (q (q (w 0x27c09f87b30826 0x1400187a30482 0x6c0b687b28037 0xc5c00c86270906) (w 0x2dcc00187a30faa 0xb82006c00b001a 0x95c27c8377039e 0x1fc0ee82d90212)) (q (w 0x66002809f0482 0x662009c0b50025 0x266450486f300da 0x22743d3848b0032) (w 0x132c3d485f71abe 0xc1405080030f32 0x2c09f809f001a 0x120c007401b800a))) (q (q (w 0x3322007cc37002a 0x19cc209803d079e 0x27c001808f0f72 0x66200ac005027e) (w 0x640528a09184a 0x542fb8d5f113a 0x27c09f801b001e 0x49418280a10006)) (q (w 0x22007c0050016 0x262fb86f11b42 0x243d38b1f0041 0x15c03086f30d0a) (w 0xd5417182e905ca 0x321c4bd888b031e 0x1e7c3cc87a901ae 0x14ac0b2821f0006)))) (q (q (q (w 0x5b2004c125111a 0x4a00ac48314b6 0x2401380150f5e 0x2dcc005800d001e) (w 0x2c0508003075e 0x1e6404583c08013 0x1ea4147809f004a 0x3e0028003017e)) (q (w 0x15e43cc86170f51 0x3c2fe800301be 0x3e001875f000a 0x136425884ab13a5) (w 0x192c08c82ef05e2 0x4e30684830ac6 0x4c08c80f10f59 0x4e00780a1004e))) (q (q (w 0x4c00885790ad9 0x2c5b98005001e 0xa3a004c009001a 0x140d2400b800a) (w 0x3e0028240801b 0x912008c00500e5 0x140a94013800a 0x66002813e802b)) (q (w 0x2c02002c005013d 0x1c32009c0131a0e 0x243d580030012 0x14d406880068037) (w 0x2dcc00183871426 0x1e92003c2eb0012 0x1340294009966e 0x86001801f0696)))))) (q (q (q (q (w 0x1c00281170e41 0x2c0c29a80dd171a 0x843398a130c1a 0xc00f834b05d6) (w 0x2b7c03340258036 0x14c3748035022e 0x22014c0030ce6 0x940148003005a)) (q (w 0x2fa43cc40098036 0x2459b82eb01be 0x6c01280290006 0x19c56d8b7e8013) (w 0x3c00b845907fe 0x6c01280090006 0x840ba802a8013 0x5e001801f0696))) (q (q (w 0x1e92010c0031771 0x5c06587b5135e 0x84001807d0ce6 0xc6a004c01b0012) (w 0x2600487b30006 0xc3cc810701b9 0x410581b4802f 0x24403682eb000a)) (q (w 0xc5c6802b1682 0xcfc517800c8003 0x13cc09c80150022 0x16e42df87fd0f5a) (w 0x40ae889b0496 0xac17580070ce6 0xc0078017171a 0x6002801b0012)))) (q (q (q (w 0x1e001802d0f49 0x6401185cf0025 0x1ba2002c005001e 0x1a006c673004e) (w 0x3e00d80010086 0x189c00784590009 0xc0008007001a 0x600d80090b1e)) (q (w 0x24001802b12aa 0x1600d8017171a 0x181a003c41501d5 0x2e2c3af800b8016) (w 0x158c29580070c1a 0x1e9406f845902ca 0x17a400640078006 0xc00d8001000e))) (q (q (w 0x1a006c0050012 0x6c00480010086 0x2c5dc4001800a 0xc00d800108b2) (w 0x743d24001801a 0x1e00f834a800b 0xc00380430009 0xc1a540058002)) (w 0x1400d899f0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h107 h114 h116 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u100 Z2049 100),(R (R Z3100 u116 116) u128 128)⟩,⟨(R u79 Z344 79),(R u27 Z1353 27),Z2340,Z3498⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1599 79),(R (R u114 Z2593 114) u116 116),Z3915⟩,⟨Z992,(R (R u100 Z1868 100) u116 116),Z2849,Z4090⟩⟩,⟨⟨(R u1 Z43 1),Z1201,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R u65 Z447 65),(R u21 Z1452 21),(R Z2377 u78 78),Z3610⟩,⟨(R u12 Z794 12),Z1649,(R Z2643 u116 116),Z4014⟩,⟨(R Z1038 u116 116),(R u101 Z1901 101),(R (R Z2885 u64 64) u184 184),Z4119⟩⟩,⟨⟨(R u1 Z92 1),Z1227,Z2168,Z3211⟩,⟨(R u14 Z478 14),Z1513,Z2416,Z3689⟩,⟨Z883,Z1730,(R u101 (R u85 Z2746 85) 101),Z4035⟩,⟨Z1076,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3319⟩,⟨(R u12 Z567 12),(R Z1550 u78 78),Z2472,Z3854⟩,⟨Z943,(R u100 Z1798 100),Z2806,(R Z4069 u107 107)⟩,⟨(R u85 Z1112 85),Z2009,(R u121 Z2945 121),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,(R u100 Z2055 100),(R (R Z3104 u116 116) u128 128)⟩,⟨Z401,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3506⟩,⟨(R u79 Z772 79),Z1620,Z2604,Z3984⟩,⟨Z1008,(R u37 Z1876 37),Z2855,Z4095⟩⟩,⟨⟨(R u65 Z63 65),Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),Z2383,Z3633⟩,⟨(R u79 Z811 79),(R Z1656 u128 128),Z2652,Z4020⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R (R Z2906 u116 116) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z117 65),Z1231,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),(R u14 Z1517 14),(R u79 Z2428 79),Z3752⟩,⟨(R Z906 u50 50),(R u114 (R u100 Z1752 100) 114),(R Z2776 u50 50),(R Z4040 u107 107)⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),(R u121 Z2933 121),Z4148⟩⟩,⟨⟨(R u100 Z180 100),Z1322,(R u101 Z2310 101),Z3325⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u27 Z1558 27),(R Z2485 u128 128),Z3899⟩,⟨(R u27 Z953 27),(R u100 Z1845 100),Z2815,Z4074⟩,⟨(R u21 Z1133 21),Z2025,(R u121 Z2976 121),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,Z2064,(R u57 Z3112 57)⟩,⟨Z405,Z1435,(R u14 Z2349 14),Z3522⟩,⟨(R u79 Z776 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R Z3997 u107 107)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1889 101),Z2862,Z4099⟩⟩,⟨⟨(R u65 Z67 65),Z1218,Z2147,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1501,Z2390,Z3647⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2700,Z4025⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R (R Z2910 u116 116) u128 128),(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),(R (R Z2196 u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R u12 Z516 12),Z1527,Z2439,Z3810⟩,⟨Z923,Z1756,(R u114 Z2792 114),Z4045⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2937 121),Z4152⟩⟩,⟨⟨(R u14 Z258 14),Z1331,(R u101 Z2322 101),Z3352⟩,⟨(R (R Z644 u5 5) u15 15),(R u27 Z1571 27),(R Z2511 u50 50),Z3905⟩,⟨Z968,(R u100 Z1853 100),Z2830,Z4078⟩,⟨(R u21 Z1143 21),(R Z2034 u36 36),(R u121 (R u114 Z2980 114) 121),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1196,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R (R Z1444 u76 76) u91 91),Z2366,Z3546⟩,⟨(R u14 (R u12 Z790 12) 14),Z1637,Z2639,Z4007⟩,⟨Z1026,(R u101 Z1894 101),(R (R Z2880 u64 64) u184 184),(R Z4114 u107 107)⟩⟩,⟨⟨Z87,Z1223,Z2164,(R Z3207 u128 128)⟩,⟨(R u12 Z474 12),Z1507,(R Z2406 u15 15),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z4030⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),(R u57 Z2925 57),(R Z4132 u107 107)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1271 121),(R u100 Z2266 100),(R Z3262 u128 128)⟩,⟨(R u27 Z528 27),Z1539,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u114 Z929 114),Z1785,(R u114 Z2796 114),Z4049⟩,⟨(R u85 Z1108 85),(R u101 Z1996 101),(R u121 Z2941 121),Z4156⟩⟩,⟨⟨(R u79 Z331 79),Z1338,Z2332,Z3488⟩,⟨(R u14 Z683 14),(R u79 Z1587 79),(R (R u114 Z2589 114) u116 116),Z3911⟩,⟨(R Z983 u91 91),(R u100 Z1862 100),Z2839,(R Z4084 u107 107)⟩,⟨(R u85 Z1157 85),Z2045,(R u121 Z3027 121),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),(R u100 Z2050 100),(R Z3101 u128 128)⟩,⟨(R u79 Z346 79),(R u27 Z1358 27),Z2341,Z3500⟩,⟨(R (R u14 Z694 14) u142 142),(R Z1601 u91 91),Z2594,Z3916⟩,⟨Z993,(R (R u100 Z1869 100) u116 116),Z2850,Z4091⟩⟩,⟨⟨(R u1 Z44 1),Z1202,(R Z2112 u107 107),(R u121 Z3150 121)⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R Z2379 u78 78),Z3611⟩,⟨(R u12 Z795 12),Z1653,(R Z2644 u116 116),Z4016⟩,⟨(R Z1039 u116 116),(R u101 (R Z1904 u69 69) 101),Z2888,Z4120⟩⟩,⟨⟨(R u1 Z104 1),Z1228,Z2169,Z3225⟩,⟨Z479,(R u14 Z1514 14),(R u79 Z2417 79),Z3691⟩,⟨Z894,(R (R Z1735 u36 36) u50 50),Z2753,Z4036⟩,⟨(R u21 Z1077 21),Z1958,(R u121 Z2930 121),Z4138⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3321⟩,⟨(R u12 Z570 12),Z1553,(R Z2482 u128 128),Z3866⟩,⟨(R u27 Z944 27),(R u100 Z1801 100),Z2811,Z4070⟩,⟨Z1129,Z2011,(R u121 Z2973 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R u100 Z2056 100),Z3105⟩,⟨Z402,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2345 14),Z3517⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3988⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1880 37),Z2856,Z4096⟩⟩,⟨⟨(R u65 Z64 65),Z1215,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),Z2385,Z3639⟩,⟨(R u79 Z812 79),(R Z1657 u128 128),Z2654,Z4021⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R (R Z2907 u116 116) u128 128),(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z507 u76 76) u78 78),Z1518,(R Z2429 u107 107),Z3753⟩,⟨(R Z908 u50 50),(R u100 Z1753 100),(R Z2778 u50 50),Z4041⟩,⟨(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2934 121),Z4149⟩⟩,⟨⟨(R u100 Z183 100),Z1325,(R u101 Z2311 101),Z3327⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u27 Z1560 27),(R Z2486 u128 128),Z3900⟩,⟨(R u27 Z954 27),(R u100 Z1846 100),Z2823,Z4075⟩,⟨(R u21 Z1140 21),Z2026,(R u121 (R u114 Z2977 114) 121),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z406,Z1438,Z2356,Z3524⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),(R Z3998 u107 107)⟩,⟨Z1016,(R u101 Z1890 101),Z2863,Z4100⟩⟩,⟨⟨(R u65 Z69 65),Z1219,Z2154,Z3204⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1503 14),Z2394,Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),(R (R Z2911 u116 116) u128 128),(R Z4129 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),(R Z3259 u128 128)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1530,Z2444,Z3816⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),Z2793,Z4046⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),(R u121 Z2938 121),Z4153⟩⟩,⟨⟨(R u14 Z262 14),Z1335,Z2325,Z3372⟩,⟨(R u79 Z660 79),(R Z1577 u15 15),(R u121 (R u114 Z2516 114) 121),Z3907⟩,⟨Z969,(R u100 Z1855 100),Z2832,Z4081⟩,⟨(R u21 Z1144 21),(R u100 Z2042 100),(R u121 (R u114 Z2981 114) 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1197,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),(R (R Z1445 u76 76) u91 91),Z2367,Z3551⟩,⟨(R u14 Z791 14),Z1638,Z2640,Z4008⟩,⟨Z1027,(R u101 Z1895 101),(R (R Z2881 u64 64) u184 184),Z4115⟩⟩,⟨⟨Z88,Z1224,Z2165,(R Z3208 u128 128)⟩,⟨(R u12 Z475 12),(R u14 Z1510 14),(R Z2408 u15 15),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z4031⟩,⟨(R u85 Z1068 85),(R u101 Z1937 101),(R u57 Z2926 57),Z4134⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1280 121),Z2276,Z3263⟩,⟨(R u27 Z532 27),Z1541,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z930,(R Z1787 u36 36),(R u114 Z2797 114),Z4065⟩,⟨(R u85 Z1109 85),(R u101 Z1997 101),(R u121 Z2942 121),Z4157⟩⟩,⟨⟨(R u79 Z334 79),Z1339,(R u14 Z2333 14),Z3491⟩,⟨(R u14 Z684 14),Z1588,(R (R u114 Z2590 114) u116 116),Z3912⟩,⟨(R Z988 u91 91),(R (R u100 Z1865 100) u116 116),Z2840,Z4085⟩,⟨(R u85 Z1158 85),Z2046,(R u121 Z3036 121),(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2051,(R Z3102 u116 116)⟩,⟨(R Z349 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3501⟩,⟨(R (R u14 Z695 14) u142 142),Z1606,Z2598,Z3917⟩,⟨Z995,(R (R u100 Z1870 100) u116 116),Z2851,Z4092⟩⟩,⟨⟨(R u1 Z45 1),Z1203,Z2117,Z3155⟩,⟨Z459,(R u85 Z1484 85),(R Z2380 u78 78),Z3613⟩,⟨(R u12 Z796 12),(R Z1654 u128 128),(R Z2645 u116 116),Z4017⟩,⟨(R Z1040 u116 116),Z1905,Z2889,Z4121⟩⟩,⟨⟨(R u65 Z115 65),Z1229,Z2181,Z3227⟩,⟨Z495,Z1515,(R u79 Z2418 79),Z3694⟩,⟨Z895,(R u100 Z1749 100),Z2767,Z4037⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R u121 Z2931 121),Z4139⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3322⟩,⟨(R u12 Z576 12),(R u27 Z1554 27),Z2483,Z3868⟩,⟨(R u27 Z945 27),Z1810,Z2813,Z4072⟩,⟨(R u21 Z1130 21),Z2019,(R u121 (R u114 Z2974 114) 121),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1187,Z2057,(R u57 Z3106 57)⟩,⟨Z403,Z1431,Z2346,Z3519⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3992⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1885 37),Z2858,Z4097⟩⟩,⟨⟨(R u65 Z65 65),Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z465 14),Z1496,Z2387,Z3644⟩,⟨(R u79 Z813 79),(R Z1658 u128 128),Z2656,Z4023⟩,⟨(R u21 Z1057 21),(R u37 Z1910 37),(R Z2908 u116 116),(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u14 Z1519 14),Z2435,Z3756⟩,⟨Z920,(R u114 (R u100 Z1754 100) 114),(R u114 Z2790 114),Z4043⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2935 121),Z4150⟩⟩,⟨⟨(R u100 Z186 100),Z1326,(R u101 Z2317 101),Z3328⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1562,(R Z2487 u128 128),Z3901⟩,⟨(R u27 Z956 27),(R u100 Z1849 100),Z2824,Z4076⟩,⟨(R u21 Z1141 21),Z2031,(R u121 Z2978 121),Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1193,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),(R (R Z1441 u76 76) u91 91),Z2358,Z3525⟩,⟨(R u14 (R u12 Z788 12) 14),Z1633,(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨Z1017,(R u101 Z1891 101),Z2869,Z4101⟩⟩,⟨⟨(R u65 Z70 65),Z1221,Z2156,(R Z3205 u128 128)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1504,Z2399,Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),(R u57 Z2923 57),(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1251 27) 57),Z2261,(R Z3260 u128 128)⟩,⟨(R u12 Z521 12),Z1533,Z2450,Z3817⟩,⟨(R u114 Z925 114),Z1765,Z2794,Z4047⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2939 121),Z4154⟩⟩,⟨⟨(R Z270 u5 5),Z1336,Z2329,Z3446⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1582 79),(R u114 Z2586 114),(R Z3908 u107 107)⟩,⟨Z972,(R u100 Z1857 100),Z2837,Z4082⟩,⟨(R Z1154 u151 151),(R u100 Z2043 100),(R u121 Z2982 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨(R u65 Z441 65),Z1447,Z2369,Z3608⟩,⟨(R u14 Z792 14),Z1643,(R Z2641 u116 116),Z4010⟩,⟨Z1032,(R u101 Z1896 101),(R Z2882 u184 184),Z4117⟩⟩,⟨⟨(R u1 Z90 1),Z1225,Z2166,Z3209⟩,⟨(R u14 Z476 14),Z1511,Z2411,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨(R u85 Z1073 85),(R u101 Z1939 101),(R u57 Z2927 57),Z4135⟩⟩,⟨⟨(R u12 Z152 12),Z1288,(R u37 Z2278 37),Z3317⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨Z936,(R Z1788 u36 36),(R u114 Z2798 114),Z4066⟩,⟨(R u85 Z1110 85),(R u101 Z1998 101),(R u121 Z2943 121),Z4158⟩⟩,⟨⟨(R u79 Z335 79),Z1340,Z2335,Z3495⟩,⟨(R u14 Z687 14),(R u79 Z1589 79),(R (R u114 Z2591 114) u116 116),Z3913⟩,⟨Z989,(R u100 Z1866 100),Z2841,Z4086⟩,⟨(R u85 Z1159 85),Z2047,Z3052,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1171 85),(R u100 Z2054 100),(R (R Z3103 u116 116) u128 128)⟩,⟨Z353,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2343,Z3505⟩,⟨(R (R u14 Z697 14) u142 142),Z1609,Z2600,Z3982⟩,⟨Z996,(R u37 Z1875 37),Z2852,Z4094⟩⟩,⟨⟨(R u65 Z62 65),Z1205,Z2135,Z3158⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1487 85),Z2382,Z3632⟩,⟨Z797,(R Z1655 u128 128),Z2646,Z4019⟩,⟨(R Z1041 u116 116),(R u37 Z1906 37),Z2901,Z4122⟩⟩,⟨⟨(R u65 Z116 65),Z1230,Z2188,Z3231⟩,⟨Z505,(R u14 Z1516 14),(R u79 Z2424 79),Z3750⟩,⟨Z897,(R u114 (R u100 Z1750 100) 114),Z2768,Z4039⟩,⟨(R u21 Z1080 21),(R u37 Z1960 37),(R u121 Z2932 121),Z4140⟩⟩,⟨⟨(R u100 Z177 100),Z1316,(R u101 Z2307 101),Z3323⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1557,(R Z2484 u128 128),Z3872⟩,⟨Z946,(R Z1817 u107 107),Z2814,Z4073⟩,⟨(R u21 Z1131 21),Z2021,(R u121 Z2975 121),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,Z2061,(R u57 Z3111 57)⟩,⟨Z404,Z1433,(R u14 Z2348 14),Z3521⟩,⟨(R u79 Z775 79),(R (R Z1630 u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3996⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2859,Z4098⟩⟩,⟨⟨(R u65 Z66 65),Z1217,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1500,Z2388,Z3645⟩,⟨Z823,(R u37 (R u1 Z1666 1) 37),Z2665,(R Z4024 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R Z2909 u128 128),(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u14 Z1520 14),Z2437,Z3773⟩,⟨(R u114 Z922 114),(R u114 Z1755 114),(R u114 Z2791 114),Z4044⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),(R u121 Z2936 121),Z4151⟩⟩,⟨⟨(R Z188 u76 76),Z1328,(R u101 Z2320 101),Z3351⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u27 Z1566 27),Z2488,Z3903⟩,⟨Z959,(R u100 Z1851 100),Z2829,Z4077⟩,⟨(R u21 Z1142 21),(R Z2033 u36 36),(R u121 Z2979 121),Z4167⟩⟩⟩,⟨⟨⟨Z35,Z1195,(R u57 Z2074 57),Z3129⟩,⟨(R Z429 u137 137),(R (R Z1443 u76 76) u91 91),Z2361,Z3545⟩,⟨(R u14 (R u12 Z789 12) 14),Z1634,Z2636,Z4004⟩,⟨Z1020,(R u101 Z1892 101),Z2875,Z4102⟩⟩,⟨⟨(R u65 Z71 65),Z1222,Z2161,(R Z3206 u128 128)⟩,⟨(R u12 Z473 12),(R u14 Z1506 14),(R Z2404 u15 15),Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨(R u85 Z1065 85),(R u101 Z1934 101),(R u57 Z2924 57),(R Z4131 u107 107)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R u100 Z2263 100),(R Z3261 u128 128)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u114 Z927 114),Z1782,Z2795,Z4048⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R u121 Z2940 121),Z4155⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1337,Z2330,Z3447⟩,⟨(R u14 Z674 14),Z1583,(R (R u114 Z2588 114) u116 116),Z3909⟩,⟨Z981,(R u100 Z1859 100),Z2838,(R Z4083 u107 107)⟩,⟨(R u85 Z1156 85),(R u100 Z2044 100),(R u121 Z3026 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1200,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2372,Z3609⟩,⟨(R u14 Z793 14),Z1644,(R Z2642 u116 116),Z4012⟩,⟨(R Z1037 u116 116),(R u101 Z1898 101),(R (R Z2884 u64 64) u184 184),Z4118⟩⟩,⟨⟨(R u1 Z91 1),Z1226,Z2167,(R Z3210 u128 128)⟩,⟨(R u14 Z477 14),(R u14 Z1512 14),(R u79 Z2412 79),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R u101 (R u85 Z2745 85) 101),Z4033⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u57 Z2928 57),Z4136⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3318⟩,⟨(R u12 Z566 12),(R Z1547 u78 78),Z2462,Z3825⟩,⟨(R u27 Z941 27),(R u100 Z1797 100),Z2803,Z4068⟩,⟨(R u85 Z1111 85),(R u101 Z2000 101),(R u121 Z2944 121),Z4159⟩⟩,⟨⟨Z336,(R u27 Z1352 27),(R u14 Z2339 14),Z3496⟩,⟨(R u14 Z690 14),(R u79 Z1595 79),(R u114 Z2592 114),Z3914⟩,⟨Z990,(R (R u100 Z1867 100) u116 116),Z2842,Z4089⟩,⟨(R u85 Z1166 85),(R u100 Z2048 100),(R (R Z3099 u116 116) u128 128),(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
