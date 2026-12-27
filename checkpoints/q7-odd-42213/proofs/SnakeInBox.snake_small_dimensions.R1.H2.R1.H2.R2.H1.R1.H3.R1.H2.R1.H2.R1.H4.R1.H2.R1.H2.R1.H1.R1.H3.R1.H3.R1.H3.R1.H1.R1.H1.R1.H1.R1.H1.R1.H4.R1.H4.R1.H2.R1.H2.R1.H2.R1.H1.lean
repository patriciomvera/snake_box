import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428636256) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 132505178579089) (lf 9445854497302812229816)) (node (lf 11611021453) (lf 7010591510958326464662) (lf 14967070875) (lf 3178785)) (node (lf 14429905047) (lf 12953575611) (lf 59380406698020) (lf 3309923)) (node (lf 56628540137479) (lf 876623) (lf 62129856897103) (lf 116560312827956))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 14430134419) (lf 68727664902236)) (node (lf 44533509529617) (lf 1116998273120780456) (lf 139103322218715) (lf 3326251)) (node (lf 14698111123) (lf 141300197728433) (lf 15504023721) (lf 100065222246416)) (node (lf 11342749833) (lf 6241755205) (lf 62129856946225) (lf 126456051843126))) (node (node (lf 7231862348606289805445) (lf 92484965266054652776169490) (lf 9002984002601856041108) (lf 141304224751841)) (node (lf 10403111059) (lf 68723839311925) (lf 15101321435) (lf 3326271)) (node (lf 122058542629014) (lf 1459212463857246212) (lf 893035) (lf 12215148598)) (node (lf 1532079) (lf 5302181903) (lf 2023669) (lf 138551351017536))) (node (node (lf 13356032135) (lf 6936804533563976614036) (lf 9076798002144061472918) (lf 3260675)) (node (lf 14295670933) (lf 139101174472877) (lf 9445746397716005191888) (lf 3178833)) (node (lf 1351717) (lf 1468229558850871302) (lf 110016824881924623630630988) (lf 12215189558)) (node (lf 15906218149) (lf 62128917192721) (lf 16712114389) (lf 15772319828)))) (node (node (node (node (lf 1106053) (lf 15301697636) (lf 1106053) (lf 1106053)) (lf 35737416605713) (lf 132506252353681) (lf 8389615675)) (node (lf 918828891648401540) (lf 9076653869361651826838) (lf 68725987057755) (lf 3309861)) (node (lf 1543675913) (lf 12819325111) (lf 15906676901) (lf 3342701)) (node (lf 100616656707719) (lf 1794253) (lf 7449927759) (lf 126455917625396))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 46734814781461) (lf 9445872513900345131228)) (node (lf 792713258540826760) (lf 4094124059) (lf 16980353243) (lf 3227955)) (node (lf 103364428988556) (lf 1153027620231151800) (lf 1892521) (lf 117657408552976)) (node (lf 385069) (lf 14832771277) (lf 62129789599792) (lf 136351656640566))) (node (node (lf 4764803079) (lf 12550856883) (lf 47834326425623) (lf 141304224555201)) (node (lf 5704425491) (lf 11658900736126696767532) (lf 14967070935) (lf 3342661)) (node (lf 6509830161) (lf 13758931077) (lf 1941739) (lf 14362632278)) (node (lf 1417261) (lf 14027448463) (lf 2007219) (lf 15302418532))) (node (node (lf 1140924421) (lf 9002857884217955877012) (lf 15101272279) (lf 3350935)) (node (lf 3691175955) (lf 16980091061) (lf 1153045214564909264) (lf 3293521)) (node (lf 55528894275589) (lf 15503777927) (lf 110016824868412175078228012) (lf 14362673238)) (node (lf 3288719399) (lf 12396716473473078771728) (lf 16980549813) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 138553766936676) (lf 1335431) (lf 1335431)) (lf 11216124826914795126800) (lf 5704933395) (lf 16980598971)) (node (lf 11745239183) (lf 136901614297269) (lf 68725987057741) (lf 3260711)) (node (lf 1476558856) (lf 35738356260897) (lf 61029808365639) (lf 3309935)) (node (lf 127005875364007) (lf 1925327) (lf 132507191861423) (lf 136351522422836))) (node (node (lf 10000343173) (lf 8855234388183685070992) (lf 46734747664404) (lf 9335178535360133824700)) (node (lf 936845489248239752) (lf 16845873339) (lf 139103322218701) (lf 3178813)) (node (lf 120958896734348) (lf 1614019) (lf 2040037) (lf 9664552976)) (node (lf 876591) (lf 15906611405) (lf 9445818464107209818288) (lf 117660629778496))) (node (node (lf 2582715319200744800263) (lf 33538661834789) (lf 5839044630) (lf 1157563659344281824)) (node (lf 5704687637) (lf 139101174472891) (lf 53332555735073) (lf 3293511)) (node (lf 303139) (lf 125908377247941) (lf 1941613) (lf 15436374118)) (node (lf 4094009381) (lf 14966972559) (lf 2056419) (lf 16107724912))) (node (node (lf 11342520455) (lf 34638307680279) (lf 16711885013) (lf 3293449)) (node (lf 5838921751) (lf 4362592315) (lf 13060772241828668530722) (lf 3342675)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 132507057627309) (lf 1376363)) (node (lf 7449468967) (lf 132506252353743) (lf 9298276040562678857908) (lf 15772336214)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607919) (lf 14430150867) (lf 68727732019293)) (node (lf 927837190414786694) (lf 106115288703145) (lf 12839492374438441861196) (lf 3195179)) (node (lf 155037179789339) (lf 35738289143840) (lf 56631426072614) (lf 3219847)) (node (lf 11342766245) (lf 1679437) (lf 1080995317913600174) (lf 116560447045686))) (node (node (lf 13221601413) (lf 3959857203) (lf 121510330671253) (lf 8188182590)) (node (lf 5570224147) (lf 35738222026805) (lf 14832804045) (lf 3211583)) (node (lf 14966546575) (lf 1613893) (lf 1974441) (lf 138548129792016)) (node (lf 1417379) (lf 1695823) (lf 811091) (lf 12885778496))) (node (node (lf 11208351879) (lf 32988906012692) (lf 9076798002144061571270) (lf 3187075)) (node (lf 14295408787) (lf 106115557138605) (lf 53332488618016) (lf 3244363)) (node (lf 1351843) (lf 56630687948871) (lf 68727060930637) (lf 16107462768)) (node (lf 11879686309) (lf 53331750412305) (lf 1859763) (lf 123159530176596))) (node (node (lf 11342585993) (lf 30239925518358) (lf 6241869907) (lf 3277079)) (node (lf 14429642899) (lf 4228341815) (lf 59930162520101) (lf 3342685)) (node (lf 125906229436549) (lf 647245) (lf 8855504637150434525356) (lf 16912810108)) (node (lf 12819243183) (lf 16174948557) (lf 16577781943) (lf 125359358771296))))) (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (lf 1450033) (lf 16175079633) (lf 2056315)) (node (lf 13758505101) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 3293473)) (node (lf 118209782145159) (lf 106115691372719) (lf 55531914428452) (lf 3342691)) (node (lf 10846928735012479320070) (lf 1486246157188972620) (lf 62129856897071) (lf 117659824472116))) (node (node (node (lf 1409392645) (lf 16644923512) (lf 1409392645) (lf 1409392645)) (lf 132504104607917) (lf 14698569875) (lf 68727664902204)) (node (lf 1771031555610981269512) (lf 1116998273120764072) (lf 15101305051) (lf 3211569)) (node (lf 12550627475) (lf 141300197695665) (lf 1974503) (lf 105562780467216)) (node (lf 12416589993) (lf 7315497029) (lf 62129856716849) (lf 12214689846))) (node (node (lf 1105927) (lf 12282405043) (lf 9003002017000365523092) (lf 141304224751809)) (node (lf 7748434236364146507923) (lf 68723839311917) (lf 123710025162959) (lf 3350935)) (node (lf 122058542629006) (lf 1459221259950268420) (lf 909419) (lf 12886237248)) (node (lf 1925295) (lf 7449731087) (lf 2056437) (lf 14228676692))) (node (node (lf 7305658333200028598407) (lf 9002857885867424759972) (lf 9076798001593970114710) (lf 3293443)) (node (lf 117110136283269) (lf 16980123837) (lf 1013431976714764496) (lf 3211601)) (node (lf 29140078338053) (lf 14430101703) (lf 110016824881924623630630956) (lf 12886278208)) (node (lf 15906349229) (lf 12396716473473078771788) (lf 16712114357) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 15772450916) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 1728595) (lf 1007707)) (node (lf 1216014783430647814) (lf 9076653868811560468630) (lf 68725718605909) (lf 3162407)) (node (lf 2214780937) (lf 12819292335) (lf 130307497435301) (lf 3211631)) (node (lf 127005875314855) (lf 1925325) (lf 7449927727) (lf 12080472116))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 51132995510293) (lf 9445872513900345131196)) (node (lf 936828446616682632) (lf 8254890043) (lf 123709890928845) (lf 3277107)) (node (lf 120956615032972) (lf 1153027620231151792) (lf 16712081637) (lf 123154966773776)) (node (lf 483373) (lf 15906513101) (lf 62129655382064) (lf 138550679928886))) (node (node (lf 2617434119) (lf 12282388627) (lf 5839142982) (lf 141303956250849)) (node (lf 46732801122323) (lf 11658900734477227950124) (lf 14967038159) (lf 3162439)) (node (lf 6510092321) (lf 15369674949) (lf 1958123) (lf 15033720928)) (node (lf 3288703013) (lf 14966972615) (lf 2056439) (lf 15436636262))) (node (node (lf 1188959098322862084) (lf 9002857885867424645268) (lf 16711885015) (lf 3178761)) (node (lf 5838659603) (lf 16980091053) (lf 1153045214430691536) (lf 3342673)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 139104396091621) (lf 15033761888)) (node (lf 4228259887) (lf 15101206735) (lf 16443547861) (lf 125358687682646)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 6107619411) (lf 16846119099)) (node (lf 13892722831) (lf 106115288719529) (lf 68725718556749) (lf 3309863)) (node (lf 2147663880) (lf 35738356162593) (lf 61029808136231) (lf 3342703)) (node (lf 127005338427527) (lf 1794243) (lf 131407143362735) (lf 138550545711156))) (node (node (lf 11074084997) (lf 8855301943827497320592) (lf 50583239688212) (lf 9445872510601273245884)) (node (lf 1543675923) (lf 16845889723) (lf 15101305037) (lf 3277117)) (node (lf 10403111055) (lf 1630403) (lf 1876137) (lf 15771762704)) (node (lf 876603) (lf 14832738445) (lf 1007715) (lf 123158187999296))) (node (node (lf 10134560903) (lf 29140480991253) (lf 122610110882003) (lf 1157563659344281792)) (node (lf 46732801122309) (lf 12685107381) (lf 6510313552) (lf 3342663)) (node (lf 319523) (lf 117111747289221) (lf 68727060930661) (lf 1335403)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 2056403) (lf 16644595832))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 16711950553) (lf 3326217)) (node (lf 47832446984211) (lf 35738356211759) (lf 8634112179769926238370) (lf 3178845)) (node (lf 125906229469349) (lf 1777861) (lf 139104127590605) (lf 1925288)) (node (lf 4228243471) (lf 123709085573265) (lf 16712130775) (lf 131955757547606)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 14698586323) (lf 68727732019261)) (node (lf 1187857) (lf 136902151184565) (lf 12839492372788973043788) (lf 3244331)) (node (lf 1269907) (lf 35738289045536) (lf 60480052314150) (lf 10939924496)) (node (lf 11879653543) (lf 5436448837) (lf 1076488969238724782) (lf 117659958689846))) (node (node (lf 11074183301) (lf 3557187603) (lf 9003002018649834406084) (lf 999486)) (node (lf 3025491222364862709779) (lf 68723839311931) (lf 16980353237) (lf 3244351)) (node (lf 14966841499) (lf 55531042086981) (lf 2039977) (lf 1376291)) (node (lf 1532077) (lf 5436465223) (lf 811059) (lf 15772155968))) (node (node (lf 13355835527) (lf 29140413874196) (lf 8191327264458147414166) (lf 3195139)) (node (lf 117110136283283) (lf 12953559221) (lf 141302345490653) (lf 3260747)) (node (lf 1368227) (lf 56630687883271) (lf 68727060930605) (lf 16644333688)) (node (lf 15906250925) (lf 62127843434513) (lf 1728691) (lf 125358553464916))) (node (node (lf 756683911430455428) (lf 34088551759894) (lf 8255152219) (lf 3293463)) (node (lf 118209782145171) (lf 4228309039) (lf 55531981545509) (lf 3318163)) (node (lf 8412490009117514285188) (lf 745549) (lf 9298240007368015970476) (lf 100067638165556)) (node (lf 16040468655) (lf 14027432081) (lf 16577650871) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 138553498501216) (lf 155655) (lf 155655)) (lf 35737416622097) (lf 15101206673) (lf 1024123)) (node (lf 13758472325) (lf 9076653869361651925142) (lf 1810525) (lf 3178789)) (node (lf 963870385950048390) (lf 12953575607) (lf 59380406452260) (lf 3178861)) (node (lf 10847144907794593103878) (lf 1695949) (lf 7584211023) (lf 123157382692916))) (node (node (node (lf 2483134469) (lf 16912449643) (lf 2483134469) (lf 2483134469)) (lf 132503030833297) (lf 1744981) (lf 68727664771132)) (node (lf 2951623176328392572936) (lf 4228358203) (lf 139103053766869) (lf 3326257)) (node (lf 10403094669) (lf 869299194305118384) (lf 16175128745) (lf 13087408144)) (node (lf 12416524425) (lf 7315628109) (lf 62129789829200) (lf 15772074038))) (node (node (lf 1543577607) (lf 12550840499) (lf 9003002018649834291348) (lf 141304224686305)) (node (lf 1220629) (lf 68723570810925) (lf 15101321431) (lf 3178821)) (node (lf 122058542596238) (lf 14295867589) (lf 876643) (lf 1597603)) (node (lf 1532067) (lf 495439944778039310) (lf 2007267) (lf 14362894422))) (node (node (lf 1122313) (lf 9002857885867424759956) (lf 123709622509781) (lf 3318163)) (node (lf 954862087049461892) (lf 12685058221) (lf 1153045214564942040) (lf 3244369)) (node (lf 55528894341157) (lf 15503909063) (lf 110016382146554406048989228) (lf 1597608)) (node (lf 15906218125) (lf 12396644407632502292496) (lf 16980549861) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 131956697071716) (lf 1335429) (lf 1335429)) (lf 62126769446929) (lf 5839167571) (lf 1007675)) (node (lf 9731956871) (lf 106115288719541) (lf 53332555767885) (lf 3211559)) (node (lf 2214764553) (lf 1581121) (lf 9003074083391570215076) (lf 3244399)) (node (lf 127004935774343) (lf 1695939) (lf 7449731119) (lf 15772057652))) (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 50583239802948) (lf 9445872513900345000124)) (node (lf 936845489248256140) (lf 4228341811) (lf 139103322218709) (lf 3309875)) (node (lf 120958896783508) (lf 1153027620231119024) (lf 1974501) (lf 125353990062096)) (node (lf 876589) (lf 14832738501) (lf 17248952557) (lf 13087801408))) (node (node (lf 4764917767) (lf 12550824083) (lf 5839142934) (lf 141303956119745)) (node (lf 3556941829) (lf 106115557187765) (lf 1008928926708973774) (lf 3211591)) (node (lf 53330676293649) (lf 14295801989) (lf 1925347) (lf 15302156388)) (node (lf 4094042157) (lf 13893165199) (lf 2023635) (lf 1597547))) (node (node (lf 92918464454791) (lf 1499191) (lf 15101272277) (lf 3211529)) (node (lf 3691175943) (lf 1564735) (lf 1859683) (lf 3162451)) (node (lf 10773348923200854310916) (lf 127007486173319) (lf 139104396091597) (lf 15302197348)) (node (lf 7449485359) (lf 16174948559) (lf 16443547829) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 5839151123) (lf 1135045110511911098)) (node (lf 11745222791) (lf 136902151184567) (lf 12839366271999406669900) (lf 3326247)) (node (lf 2147647496) (lf 35738221944865) (lf 60480052543558) (lf 3252619)) (node (lf 127005875298439) (lf 1925339) (lf 1080995317913796814) (lf 105565330604086))) (node (node (lf 10000375941) (lf 1466419) (lf 121510599237829) (lf 8255299647)) (node (lf 1812111379) (lf 9224227824150620029082) (lf 16980386013) (lf 3309885)) (node (lf 12819062935) (lf 1728707) (lf 2040049) (lf 131951059927056)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 1007699) (lf 125357211287616))) (node (node (lf 11208302727) (lf 33538661720085) (lf 119311441748119) (lf 1157561459784024256)) (node (lf 10182981059645083369476) (lf 139100906021045) (lf 6510313504) (lf 3162443)) (node (lf 417827) (lf 125908377182341) (lf 62129722662989) (lf 1925283)) (node (lf 7315365933) (lf 1712209) (lf 2056371) (lf 16913031292))) (node (node (lf 9731907717) (lf 34088551858214) (lf 1117015867454570708) (lf 3293455)) (node (lf 10256777044238822162438) (lf 4362592311) (lf 1876069) (lf 3277149)) (node (lf 99517413499013) (lf 1777873) (lf 139104127590573) (lf 16107503728)) (node (lf 7449600047) (lf 132505178595473) (lf 16712130743) (lf 136353804124246)))) (node (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 106114751766697) (lf 14295916691) (lf 68727731888189)) (node (lf 26940249612297) (lf 136901614280873) (lf 12839492374438441812044) (lf 3260715)) (node (lf 1532059) (lf 35738154827808) (lf 9076870067985174806694) (lf 11275468816)) (node (lf 12416524455) (lf 6241787981) (lf 1974385) (lf 123157516910646))) (node (node (lf 13221666949) (lf 3959873587) (lf 8117540287063797563540) (lf 901182)) (node (lf 10134659219) (lf 68723570860085) (lf 16980353229) (lf 3277119)) (node (lf 104463940632718) (lf 46734412128261) (lf 1117024664420122792) (lf 1376419)) (node (lf 1925293) (lf 7449747535) (lf 679987) (lf 131954281152576))) (node (node (lf 11208417415) (lf 32988905898004) (lf 9076798002144061571222) (lf 3227907)) (node (lf 12147925125) (lf 139101174472885) (lf 141302345474265) (lf 3293515)) (node (lf 1466531) (lf 1468229559387799623) (lf 68726792429645) (lf 16912769148)) (node (lf 12684992677) (lf 62128917192781) (lf 9224480056518695862450) (lf 126458065109076))) (node (node (lf 1155085) (lf 135802102669463) (lf 549489738181656602) (lf 3244315)) (node (lf 12282159239) (lf 11732417495893935570990) (lf 59930162274341) (lf 3162467)) (node (lf 1368103) (lf 876621) (lf 1957999) (lf 105565196386356)) (node (lf 12819226791) (lf 132506252353741) (lf 2039929) (lf 15033262176))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126459138850916) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 62126769446959) (lf 16174948497) (lf 8389615707)) (node (lf 13758734477) (lf 9076626847213796245654) (lf 53332555817045) (lf 3227941)) (node (lf 2214780949) (lf 12953575599) (lf 15906676933) (lf 3309933)) (node (lf 100617059377319) (lf 1679555) (lf 7584210991) (lf 125356405981236))) (node (node (node (lf 4630618117) (lf 16913358972) (lf 4630618117) (lf 4630618117)) (lf 106114751733905) (lf 51132995624981) (lf 68726725247036)) (node (lf 2951695233922430500872) (lf 4094124083) (lf 14832853205) (lf 3162419)) (node (lf 12684845197) (lf 9445602264933595545776) (lf 2040039) (lf 116557896908816)) (node (lf 6789194545579406164104) (lf 3984911095072614285324) (lf 62129789829168) (lf 131953610063926))) (node (node (lf 2617319431) (lf 12148170899) (lf 1761367) (lf 141304224686273)) (node (lf 3556941843) (lf 11658630518499585720364) (lf 15101321423) (lf 3293509)) (node (lf 4362346513) (lf 15369609413) (lf 1007723) (lf 14228414548)) (node (lf 1053944579064430754) (lf 14966989007) (lf 2007251) (lf 15033983072))) (node (node (lf 1140924423) (lf 9002839869819446395028) (lf 14564384981) (lf 3326211)) (node (lf 1237015) (lf 139100905971885) (lf 1153045214564942032) (lf 3260753)) (node (lf 55528357404677) (lf 14430036103) (lf 110016824881924623630434348) (lf 14228455508)) (node (lf 1433647) (lf 12396716465226540220432) (lf 16980549845) (lf 138552693194836)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 6107603027) (lf 16980599003)) (node (lf 113809185431687) (lf 101717107974313) (lf 68725987057749) (lf 3227943)) (node (lf 2147663892) (lf 35738356260913) (lf 1892455) (lf 3285391)) (node (lf 100617059360903) (lf 1794255) (lf 110620845065368920025317422) (lf 131953475846196))) (node (node (lf 9463472261) (lf 8855301943827497320616) (lf 50583239802900) (lf 9445872513899808129212)) (node (lf 936845489248256136) (lf 8254906427) (lf 15101305045) (lf 3326259)) (node (lf 120958896783500) (lf 1153027620096901296) (lf 16175112361) (lf 126453501706256)) (node (lf 483375) (lf 15906480325) (lf 141303419347153) (lf 116561118134336))) (node (node (lf 4765048839) (lf 1482805) (lf 47834259308566) (lf 141303419248833)) (node (lf 5704425477) (lf 12953559227) (lf 1843297) (lf 3227975)) (node (lf 1297089473536073744) (lf 15369543813) (lf 2056427) (lf 15435874339)) (node (lf 7315267629) (lf 16040845519) (lf 2023603) (lf 1925315))) (node (node (lf 9731907719) (lf 34638307680295) (lf 136904298930389) (lf 3227913)) (node (lf 5838659591) (lf 35738356244535) (lf 6913040483) (lf 3227987)) (node (lf 99517413531813) (lf 127008023044231) (lf 139104396091565) (lf 15436415078)) (node (lf 4228243495) (lf 14027448465) (lf 16443416757) (lf 14362173526)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 106114751783057) (lf 12470404365078758055954) (lf 2072701)) (node (lf 13892968591) (lf 136901614297257) (lf 12839492374438441861204) (lf 3162411)) (node (lf 155035032051730) (lf 35738289143856) (lf 60480052543526) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 1080995317913796782) (lf 13087719478))) (node (node (lf 11074117765) (lf 3691421747) (lf 119311307415701) (lf 999534)) (node (lf 3422740499) (lf 1548349) (lf 139103053717709) (lf 3326269)) (node (lf 14966546583) (lf 1859779) (lf 16712081577) (lf 136349106503696)) (node (lf 1433773) (lf 8707854109071898083468) (lf 1007667) (lf 126456722931776))) (node (node (lf 13355786375) (lf 32988906012708) (lf 122609976631495) (lf 3162371)) (node (lf 12147925139) (lf 16980091067) (lf 6510215200) (lf 3195211)) (node (lf 811043) (lf 1630279) (lf 62129722662957) (lf 16107044899)) (node (lf 3984766962290204639244) (lf 62128917192783) (lf 1859795) (lf 117661971955796))) (node (node (lf 11342520453) (lf 34088551858198) (lf 1794139) (lf 3277077)) (node (lf 12282159251) (lf 4362592303) (lf 59930162520133) (lf 3293533)) (node (lf 125906229502117) (lf 972891882010476680) (lf 139104127393965) (lf 16644374648)) (node (lf 11879702695) (lf 15101206733) (lf 16577781975) (lf 138552827412566)))) (node (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 97318390276241) (lf 14698602707) (lf 68726792364093)) (node (lf 44532435656713) (lf 1116994424628740264) (lf 123709890978005) (lf 3309867)) (node (lf 1794203) (lf 141300197744817) (lf 1892581) (lf 98965710602256)) (node (lf 12416524453) (lf 7315529805) (lf 62129856946257) (lf 125356540198966))) (node (node (lf 13221798021) (lf 3691405331) (lf 9003002018649834406036) (lf 141304224751857)) (node (lf 10403094675) (lf 35738221977645) (lf 123710025195735) (lf 3309887)) (node (lf 122056126677134) (lf 55531042021381) (lf 1925227) (lf 12080930868)) (node (lf 1433763) (lf 7449731143) (lf 67076786634802) (lf 136352327729216))) (node (node (lf 13355901063) (lf 103915996881045) (lf 9076770979996205891734) (lf 3252619)) (node (lf 14295408773) (lf 12953559213) (lf 141302345474257) (lf 3342667)) (node (lf 1859747) (lf 1468220762757849094) (lf 68726792429613) (lf 12080971828)) (node (lf 11611185293) (lf 53331750395921) (lf 16980582645) (lf 14227955796))) (node (node (lf 9731940485) (lf 135802505322663) (lf 14967087323) (lf 3293467)) (node (lf 14429642887) (lf 106115691405495) (lf 59380406698052) (lf 3228003)) (node (lf 56628540203047) (lf 745551) (lf 7584211047) (lf 13087703092)) (node (lf 11745419407) (lf 123709085556881) (lf 141303956054201) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa22417c3590895 0x9aa140c2810b9e 0xb94130c2610b92 0xa120bac0dd02ea) (w 0x5c413042898486 0x181431d483181ba 0x20d6206844c9067 0x18ba41bc5b50c75)) (q (w 0x962317c6330b86 0x20e611b863381a2 0x5b241dc0d1021d 0x1c32b86590d0a) (w 0x20fe078810e907b 0x9da420c57f0c71 0x13041cb48438b6e 0x16f42264845898e))) (q (q (w 0x11142e3843c908f 0x11162e9843e887b 0x10ba424c23704ed 0x35c094484b881a) (w 0x1734230484d8236 0x130c1b1845b88b6 0x170413e826488c3 0x21461a68440909f)) (q (w 0x1c3c348485381c6 0x21562dc85148d23 0x19043d948578896 0x19343e048598c86) (w 0x71a42cc859100a 0x145242dc301060e 0x1c6436b485d89de 0x218629d879090bf)))) (q (q (q (w 0x218e3b3853b0fc9 0x21963b185330f69 0x1eda433c5fb0509 0x117a434c7630a52) (w 0x181431b486b86ca 0x21be11b825a90db 0x18da438c5df0c01 0x21d622588738b6a)) (q (w 0x18e243bc3450875 0xd9c22d48798c0a 0x21f617a863a90f7 0x14ec401487f8c0a) (w 0xad2441c76b1103 0x173c13248858c22 0x222610e81c6910f 0xcba445c3450879))) (q (q (w 0xed4318488d8452 0x12142a88630911f 0x224e2db86369123 0x19ea44ac56b0c5d) (w 0x175431546658cca 0x179c3f2467b8b92 0x179c3c048978bbe 0x15fc2d448998bd2)) (q (w 0x1a7c37d86dc9137 0xa1a44ec1b50706 0x91c132489f8312 0x21d2451c0db1143) (w 0x621e0c3c10786 0x5bc13043c386ce 0x2296176828490eb 0x17a4453c2dd0c59))))) (q (q (q (q (w 0x6d433486a09153 0x22ae20c843e8d43 0x22b618281890501 0x22be17485e90c59) (w 0x18f2458c611038d 0x179c21f48b38afe 0x7640e348b58976 0x1d6c3e98018916f)) (q (w 0x22e600f886e8fa7 0x22ee25e856d0c5d 0xc6a45ec11b0031 0x46c06148bf85ea) (w 0x364461c24b1183 0x231e1748264918b 0x110a464c1870501 0x5cc1a582690bb6))) (q (q (w 0xc1414248cb8bde 0xf0e19983c2919b 0x233e1148647065d 0xa1a468c60b0c75) (w 0x10c2469c5cd0bb6 0x1a7c0da48d58b7a 0x235e2e486288d3f 0x48621181210905)) (q (w 0x108e277857f0a29 0xa1a46cc8370899 0x5743a088db8bf6 0x17a446348dd82b6) (w 0x154c31348c78486 0x238625c888a91bf 0x1332471c6050c49 0x4f41e584818902)))) (q (q (q (w 0x16f412c43cb828a 0xe0c42f870a899b 0x1c5432e485f8b1e 0x239e003869b11cb) (w 0xb5616a82e7038d 0xe0c00388e50db1 0x23a611b825691cb 0x99a475c5b30a01)) (q (w 0x12a424148ed8486 0x8dc13a48ef823e 0x23ce04180aa91e3 0xb5e16b82eb038d) (w 0x199a47ac03d076d 0x16e427f46678cd2 0x7740e34669885a 0xa2413382650612))) (q (q (w 0x35c45048f78486 0x23e612481c69143 0x45a47dc0dd118d 0x181431040b5816a) (w 0x23fe30785dc91fb 0x1352480c2ff0651 0x154c3d349038296 0x156c31149058f3e)) (q (w 0x24262d08622920f 0xcbc19682df10b5 0x24361f084d69217 0x197632f865d000d) (w 0x197e12d85bd085d 0x243e0fe81f70655 0x1892488c11d0281 0xb043124913856e)))))) (q (q (q (q (q (w 0x245e1d18620922b 0x56c0c888f90509 0x2466121826291f3 0x21ba48dc11d025d) (w 0x89c192491d81a2 0x239e47381b4923f 0x23b2490c1771231 0x16dc12c48ed8522)) (q (w 0xb04492c0d11247 0x1a6c0da4915922a 0x10bc2da86208d37 0x24a62d984fe924f) (w 0x71a36cc6d90705 0xb4c0e3492b859a 0x24b63dd82d385ca 0x24be21685b50c49))) (q (q (w 0x992498c5d504d1 0x34412d41dd83ba 0x24d62db887c9267 0xad249bc2911231) (w 0xa441444939823a 0x24f62db863a9277 0x195e32c8657000d 0x114232cc3050649)) (q (w 0x92415a493f81ce 0x250e062810e9283 0x135a4a2c23704f1 0x16f413c49478b46) (w 0x154c3104949889e 0x253606681149297 0x2b24a7c11b0259 0x16dc31249518102)))) (q (q (q (w 0x1fc45e495384b2 0x10dc21a8131025a 0x10de11280ac886b 0x230245ec3550879) (w 0x107446248c181b2 0x255608f812c918b 0x11724abc0bf027d 0xb1431149598832)) (q (w 0x7fc04c495b8ab6 0x2576073844e8133 0x138a495c2d91255 0x16ec280495f898a) (w 0x215642a844e92c3 0x173c315850904c5 0x14262f186010b96 0x18ac2ea81d904c5))) (q (q (w 0xec427496383b6 0x213e2e082431232 0x18da4b2c091015d 0x11bc30049678afe) (w 0x12fc22c49698bc2 0x108422f496b883e 0x24aa4b6c5fb01f6 0x71a4b7c2dd104e)) (q (w 0x145a4b8c2cf05be 0x5ec131497389de 0xa1a4bac1bb048a 0x22724bbc05f00c2) (w 0x25ca4bcc5890b16 0xc0c4b8497b8afe 0x24024bec32d065e 0x88c10c81c712e2))))) (q (q (q (q (w 0x16cc28a490192fa 0x26061fb84ea92ff 0x1e3442249838962 0x97c28648458efe) (w 0xcbc111885a930b 0x131427449878652 0x12fc25184e49313 0x26362a986229317)) (q (w 0x15f44c7c3570a39 0xcbc110885a9323 0x24410049938652 0xc0c11181c6932b) (w 0x265e194832f05fe 0x18b24ccc1910505 0xce41bb499b896a 0x25662328958933b))) (q (q (w 0x267e018803304c1 0x209a4d0c11d0259 0x15fc3ee49a38c56 0x7e445b49a58fc6) (w 0x994135824503f3 0x1764131426b865e 0x17dc28e48b78b8a 0x199e3338006934f)) (q (w 0xa1a4d4c2191255 0x65414349ab80aa 0xcb4181892a935b 0x2440a249af865e) (w 0x26ce04680ae9363 0x26d62f6817904cd 0x90c14481fd050d 0x172c30881c703fb)))) (q (q (q (w 0x26e62fc8288936f 0xa020eec1dd04cd 0x18f44ddc17d05da 0x26fe2bf85a6937b) (w 0xc2c14081ff0289 0x270e0fb82809383 0x18c24e2c4ef0a31 0x8ba4e3c5510c06)) (q (w 0x7f447b41d983b2 0xf4e04983d291ef 0x272602a80590151 0xa0a4e5c85b0659) (w 0x12b421f49cd80ba 0xb8416881c6939f 0xc0c4e1832c93a3 0x274e18282809387))) (q (q (w 0x265a4eac35706ed 0xcba4d4c9af1352 0x143216cc2d90446 0x18aa4d7c6290ba2) (w 0x99413585d50a92 0x5ea135c2dd0652 0x2620efc03703be 0x5640ef409980b2)) (q (w 0x18562a7861483bf 0x16522cdc54b0b35 0xccc1b845958a96 0x165e2a5859686e3) (w 0x1182279c33709e5 0x56c0cb446188d2 0x16662a58598832f 0x15ea2bcc5490af1))))))) (q (q (q (q (q (q (w 0x5640bd457b8a92 0x24de2f1893682f7 0x23b249dc5f51275 0x5640fc48ed8bc6) (w 0x15862a0856083f3 0x159a2b4c5410ad1 0x15042b245678a82 0x158e2a085628acb)) (q (w 0x6120c1c1530305 0x554120418582a6 0x5ae0a8816a82ab 0x13c2120c5430b1d) (w 0x5440b644f18a8a 0x163e07e88ac82db 0x213a456c7431259 0x17944d7427d84fa))) (q (q (w 0x24b61738962909f 0x25d247cc5f911f1 0x150c4bc41c5838a 0x10d6198843492c7) (w 0x1a0a8c1511079 0x196c00346638cc6 0x1e33080068cb7 0x6d2330c6970369)) (q (w 0x1a740da46978d32 0x1a663548154836b 0x55234ec6ab02a9 0x1a9c0aa46a98d5a) (w 0x55635781548d4f 0xe0a355c6d50705 0x1b6c1c146ad8dae 0x1b5636e83828d5f)))) (q (q (q (w 0x105a1c1c6df0705 0x1bc420b46d78dde 0x105e37684168db7 0x13c236ec6ff09e1) (w 0x1c0427846df8e06 0x13c637e84f08ddb 0x1b2a345c7170d15 0x1c5c33046cb8e2e)) (q (w 0x1a9e38b86a68cc3 0x105a355c7170d55 0x1c5c27844178e2e 0x196e38c865a89e3) (w 0x1ab234bc7190d2d 0x1c5433746ad8e32 0x1a1e38a86868cdf 0x1b3a347c7150d1d))) (q (q (w 0x1c5434c46cf8e2a 0x1b5e38a86d68d33 0x1b9a36ec7150db9 0x1c3c00346e78e1e) (w 0x6d638781b4800f 0x19c2357c70f0d5d 0x1bec33a46718df6 0x19fe37d867e8ceb)) (q (w 0x1b1a341c6fb0d05 0x1bec36846c78df6 0x1ba637d86e88da3 0x198a377c6fb0ded) (w 0x1bec36a46638df6 0x1b0636186c08dab 0x19ca34ac6c30d29 0x1b0c35b46738d86))))) (q (q (q (q (w 0x1a9636186a48d6f 0x620aac6c302a9 0xe3400c46c38f9e 0xcd619a8018871b) (w 0x62198c3310031 0xccc00c46f18f9a 0xcde19b80188667 0x621c3c3870031)) (q (w 0x1d9400c43938726 0x1bee3e480188def 0x6237ec7c30031 0x1f5400c46ff8f5a) (w 0x1c0e3e880188e03 0x62387c7c50031 0x1f2c00c47158f2e 0x1c663e380188e2f))) (q (q (w 0x623b2c77f0031 0x5c1cb40198e4a 0x1c963a28396802f 0xe5a007c00f072d) (w 0x1d5439240138026 0x1b0e3aa86c2872f 0x1bc2279c15f09e5 0x57c19b46f18ea6)) (q (w 0x163e149858e866f 0x1bb236fc1570dbd 0x55c27846ed82ae 0x1b760ab86dc89e3) (w 0x1bea37bc73d0ded 0x1d1c37e46fb8e9a 0x1bfe3a186fe8dfb 0x1c0a380c75d0e01)))) (q (q (q (w 0x1d2438747038eb2 0x1c563a087148e1f 0x1c6238bc7510e2d 0x1cfc3b247198e96) (w 0x6638d80188e4b 0xa0238dc5e91259 0x16ec12d474591f2 0x189c2a8850c8eab)) (q (w 0x10741a683348ecb 0x179c256843f087a 0x8ec11c88e68eff 0x774019817a8f2f) (w 0x5c3e947ad84ce 0x1f0e411800f0026 0x1f162bf89bd12e5 0x1f1e2bc81e30c59))) (q (q (w 0x1e223e4c23704b1 0xc6a3e5c78f0afe 0x5c413347cd841a 0x1f462f482430f9f) (w 0x1f5646981890669 0xcb23e3c7c70c51 0x2724143483d8606 0x98a47cc5fb0206)) (q (w 0x714122892d8076 0x25d60ef8130838b 0x25e628085b30c41 0x26be208840f11c9) (w 0xec44dec1e10af1 0x173c315862d04c6 0x235412c49d78b96 0x18b40ed88b093b3)))))) (q (q (q (q (q (w 0x71413248b18c5e 0x85c0e341c5848a 0x3a432e49db8442 0xf5c1ee838293bb) (w 0x278606b86fc93bf 0x277c4f1c60b0c6d 0x279e2aa85a493cb 0x16aa4f4c5d308bd)) (q (w 0x169a448c4d91122 0x23ba4f5c5410a86 0x23be30784c9083e 0x27b621080f90185) (w 0x27be06b811b048e 0x1d6c41189db0e6d 0x3d4003867893e3 0x1b5438385688cf3))) (q (q (w 0x8fe11f827693e7 0x40446649f581d2 0x23362fd8243051a 0x13524fbc4870859) (w 0xec42bc49f9890e 0x27f62de827693f7 0x18b227bc4f70b7d 0x6d435949ff8c22)) (q (w 0x1c33b4a018596 0x280e233843e8cef 0x38421f4a0581c2 0x282625b8876940f) (w 0x282e26584c90f85 0x3c00980170dfd 0x16944e38636941b 0x283e2db8274938f)))) (q (q (q (w 0x284603f80750161 0x10ba4d9c06f1365 0x183417e4a13890a 0xc9250bc6c1142b) (w 0xfbc0584a19851a 0x1fc03a800f1437 0x287e04080a8943b 0xa341424a21811a)) (q (w 0x28661828a189447 0x1692512c3dd09b1 0x2772513c5410a86 0x15fc2d249dd81da) (w 0x21ee07f887a9453 0x1362515c55309fd 0x18144c64a2d891e 0xb1e35882c6945f))) (q (q (w 0x28c62a9848f12f1 0x1892519c23d0b7d 0x26cc3e94a358c12 0x17bc4294a379422) (w 0x3e407f87d290a7 0x7ac0f686389473 0x7ac0f6863c9477 0x9a412182a0947b)) (q (w 0x1c142b34a3f84c2 0x73c520c5410d56 0x7a45078a3a9487 0x1aac3704a0f83d6) (w 0x1162522c3e70dc3 0x159a523c5f706ca 0x199c3644a49839e 0x992525c02b0682))))) (q (q (q (q (w 0x1172526c243051a 0x2652527c41908ce 0x151428049958616 0xab434c869a94a3) (w 0x2956352838294a7 0x295e0f581e904f5 0x15762ae833b0cd1 0x146206ac67701a9)) (q (w 0x7a44b94677809a 0x13bc2804a5983da 0x10cc19d89ae94b7 0xb7452649af885e) (w 0x12c33b4a5d8bd2 0x297e1cd83408cef 0x2462530c4ef09fd 0x298e14685e905ba))) (q (q (w 0xf9e1bf837b07cd 0x1eac3ca86470f4d 0xe841d2850494cb 0x1bd4064849a94cf) (w 0x29a636c86af0cba 0x18b2501c4191405 0x290a535c2690baa 0x1a843844a43874a)) (q (w 0x18da524c5411492 0x18ea536c5470a86 0x292a537c2f10c1a 0xe9427f4a718856) (w 0x29ae2f48a6a94e7 0x19da53ac5ef0fcd 0x15443144a7789de 0x135c1de863694f3)))) (q (q (q (w 0x29462a08a5094f7 0x29f62af81cd0c45 0x281253fc2f10631 0x16fa502c5ef0832) (w 0x24a431144f989f2 0x288e1218a229503 0x29f2541c03f0661 0x1bea475c55f11d6)) (q (w 0x15bc0bd4a7d81b6 0x32405c842e950b 0x5c00986fa8173 0x119c4354a87801e) (w 0x17a453a4a898832 0x2a2e2fd8a2294eb 0x25be16e875d12dd 0x28fa546c0e10885))) (q (q (w 0xbb431d4a8f92ea 0x2a0e0ac8a829523 0x2832549c1010515 0xe7c3344a0d8f76) (w 0x22c05146698736 0x2a5630686388147 0x239a54bc0170665 0x184449c48e78586)) (q (w 0x29fe15d8a7e9533 0x1c3a54dc2f70635 0x1fc400b800f0026 0xa341828326953b) (w 0xd9c081845e953f 0x12a43e14aa18bf6 0x18443184aa3897a 0x24d649a8276954b)))))))) (q (q (q (q (q (q (q (w 0x17bc16d80e11499 0x2aa6116832a954f 0x2aae2338419148d 0x712556c57d0c6d) (w 0x184431542b18562 0x27de20789f6955f 0x2aa558c2e914d5 0x123c26a4ab38266)) (q (w 0xf7e1ef84d8956b 0x8640e34ab7891a 0x5641314ab98446 0xb6c1304abb82ba) (w 0x2afe16d8aba957b 0x2a5e1b18367152d 0x207c00b80130e05 0x2b0e20c88529583))) (q (q (w 0x1162562c6070c41 0xe5a563c3630996 0xcdc199815d11fe 0x24d617a893491ff) (w 0x992279c54d09e5 0xfec1bb492d925a 0x2102564c0750692 0x2440564acb8c0a)) (q (w 0xc2c4cc4acd8436 0x38416982649333 0x2b4604680a8959f 0x18ac4968a8504c5) (w 0x842542c5cb0b9e 0xa3c3cf421194aa 0x296418d4a558eda 0x2b56027835e95a7)))) (q (q (q (w 0x15941a186c70e0d 0x1c1e0bf82748d8f 0x60413c4ad785e6 0x1a6c33189dd15b3) (w 0xeec28a4adb8d3e 0x2b7e26b8add877a 0x2c4046807f0dfd 0x1cc37f4ae1815e)) (q (w 0xbc0564ae380da 0x82418e402f815e 0x2b9e0c3828295cb 0x10ca574c5390ec5) (w 0x188a575c33f019e 0xacc30a4aed8582 0x2bbe07382808567 0x131c578c3eb09d1))) (q (q (w 0x2bd62bf886c95e7 0x169a438c64110e1 0x17a41354af78aa6 0x1914314426b8c92) (w 0x2bee256843c95f3 0x20f257ec56b0c51 0x265c16889d11572 0x26b62fc89ac932f)) (q (w 0x1bda57fc5531501 0xb0457f4b01801e 0x237e16088de95ff 0x265a0c7c18f0501) (w 0x24409e49978c8e 0x177c32186009607 0x5c0098b00960b 0x275e54289d69603))))) (q (q (q (q (w 0x2a1632b86c50685 0x238a583c5750c61 0x7dc0544b09856e 0x3f437b4b0b8122) (w 0x35c37b4b0d81ee 0x17602e8196961f 0xb3e16789db1215 0x18da588c0d1085d)) (q (w 0xf041e24b138b0a 0x2c5620c843a878b 0xc92167c2cf1325 0xd2c21d4b1793b6) (w 0x11944554b1988da 0x2c6e0fb81969157 0x26d2490c2e51241 0x3745874b1d81ba))) (q (q (w 0x2c7e24484d4961f 0x11a4590c40309d1 0x124c19e84329647 0x113a19ec6ad0cb6) (w 0x3442184b2581e2 0x223614c888c964f 0x2ca621d803d087d 0x1f32595c14b021d)) (q (w 0x242431c4b2d85ea 0x100c23484e09213 0x37c1a6843c965f 0x2cce20284e29663) (w 0x138a519c2ab1465 0x110259ac4c307d6 0xf240a24b378696 0x2ce6171862e8793)))) (q (q (q (w 0x2cee17185c10c59 0x110a435c5f710d5 0x12ec318450b8a16 0x1a1c0b64b3d8bce) (w 0x2d062f389ce967f 0xc625a1c46d1651 0x17c22e4b458582 0x131c270405f88b2)) (q (w 0x2cde2f58b36968f 0x119c504c5e71411 0x5244864b498832 0x2d36265887a9697) (w 0x21ea57ec5e515f9 0x138a5a7c4c508d2 0xd2c21e4b5187ee 0x2d5620e843e96a7))) (q (q (w 0x138a557c56b155d 0x229a5abc3eb098e 0xbd418b48a78c92 0x241e161890696b3) (w 0x8dc5adc2f504ed 0x2c25afc0f116bb 0x2c52200c4010106 0x107c22e4b158696)) (q (w 0x2d8e2fd828a96c3 0x2d9625685e70875 0x99a5b3c18b050d 0x60a5b4c2430bda) (w 0x48c15a4b6b8d22 0x2dbe147826496db 0x2da6147817316d1 0x9e25b8c2e904d1)))))) (q (q (q (q (q (w 0x5c37e4b73908e 0x2dd63f08013001e 0x2dde0b9824504c5 0xa0a444c2131111) (w 0x10342274b798bf2 0x2a262fb8a8896f7 0x2df617c82fb1139 0x145428c81f10305)) (q (w 0xf4e1f783d296ff 0x2e0617186470c5d 0x2a960e382d71549 0x71a4abc0bd12ad) (w 0xc2c18482d5160e 0xfac1fb8012960f 0x174c4c286309707 0x9da4c2c5d70b8e))) (q (q (w 0x1f8a5c2c0f1108e 0x2b025c3c0d10976 0x69a560c81f001e 0x96201dc03b0062) (w 0x17ac58a47978f2e 0x2e261628624962b 0x1a6a43bc4ab10ed 0xeec1b04b8b967e)) (q (w 0x2e3e1818ae6971b 0x1d3e3a7857f0a2d 0x110c5c8c48511c5 0x17bc07187ce9727) (w 0x227e081889e972b 0x1d3a561c4671585 0x54e0ab81530a52 0x1d5a0abc101050d)))) (q (q (q (w 0x54e39d853902a6 0x30a39dc5f91331 0xc2c140474f8b8e 0x10fa4ccc1870eaf) (w 0x21cc2264b9788da 0x12c42bc862a9733 0x10642338b368963 0x2e6e247884a966f)) (q (w 0x11725cec5650c45 0xb345bb4b9f88d2 0x11425bbc2990bda 0xd2c2214ba1820e) (w 0x7942bc4ba38bd6 0x123451243b5876a 0x2e962e98442944b 0x13aa5d3c21512c9))) (q (q (w 0x182c2df4ba9878e 0x2eb61ce849a9757 0x13aa5d7c30b0289 0x112a5d8c40308da) (w 0x2ece53d83bb0b6a 0x176422889911731 0x17e4140828301ce 0x179c23289ce9323)) (q (w 0xb8c45d49cf8832 0x2ede0d1832a976b 0x2c52362c6cb0d89 0x191c5da4b1588ce) (w 0x1f4614787d0976b 0x2c62490c5ed1241 0x11a459a4b198bd6 0x2abe2f28aae966b))))) (q (q (q (q (w 0x227a453c5e9114d 0x11b43bf489f8bf6 0x1576249855c8eff 0x27ca4d4c28d1351) (w 0x17bc56749f38a82 0x275e2e089d6959f 0x19a2475c1cb11d5 0x1e439b4669873a)) (q (w 0x1bc38e4bb98eee 0x23743ea4bbb961e 0x2ef64b685fb08be 0xe0a5dfc16f14c5) (w 0x142a5e0c487091a 0x18b43178a6b0ba6 0x142e07082e90976 0x99401f819f02f5))) (q (q (w 0x174c2ea81e10886 0xba44578a6b0c5e 0x67e2f384bb01c2 0x4c20f0c1010f29) (w 0x29ae31783b5876a 0x2a125e1c16904b5 0x12a44574a8582a6 0x13cc2ee48af8c1e)) (q (w 0x2f1e1d7862e978b 0x113a5e4c40509d5 0x139a5e5c41501d6 0x161c31b4bcd8806) (w 0x9640b285b70f2e 0x1a7a5e7c15304ba 0x8e431b86630b0e 0x13f412d85b70476)))) (q (q (q (w 0x9d25e8c1530aae 0x4425e9c2a5054e 0x202c5434bd581e2 0x100c23684e0950f) (w 0x44c0598a4a97af 0x11325ecc153022a 0x12bc2754bdb81d6 0x2f76327840308da)) (q (w 0x112c075835911c9 0x10b2472c153106a 0x199c54283830916 0x245c2164bdf82a6) (w 0xac4734be18926 0x54c217842d0c4a 0x13fc0e9856691cf 0x5c00c4be38a06))) (q (q (w 0x2f963998013001e 0x18c25d4cba909c9 0xa4c1404be7896a 0x11e42694be9860a) (w 0x7a40f885a897d7 0x2fbe2da8b1297db 0x27ca5f8c46516c9 0x2fce2d285a9039e)) (q (w 0x2b925b7c24316dd 0x15c22d4ae5828e 0x155c44e405780a6 0x54c28185010746) (w 0x17dc1b2896a97eb 0x2fde421863892d7 0x18ca5fcc6d306c1 0xfcc0074bfb8472))))))) (q (q (q (q (q (q (w 0xe7426a4bfd87fe 0x54c4b14bff89ae 0x195e0a9865692c7 0x196a003c153000d) (w 0x54c333465b82a6 0x19760a9865c8ccf 0x1a7a331c1530cc5 0x54c350469f82a6)) (q (w 0x1a6e0a9869a8d43 0x1a5a330c1530cc1 0x54c0da469782a6 0x26be0a989ae836b) (w 0x227233cc1530cf1 0x54c529489d82a6 0x28060a98a0094a7 0x29a2538c15314e1))) (q (q (w 0x54c06a4a6982a6 0x292e0a98a4a81ab 0x2772524c1531491 0x54c56d49dd82a6) (w 0xcf60a9833c95b7 0x1e5a5bec15316f9 0x54c5c5479782a6 0x2e2e00986f682a7)) (q (w 0x612600c0d90ded 0x1bd2601c6630d26 0x2eb65d68c058d5e 0x2272603c6630d3d) (w 0x71a104ca450412 0x17543088287030e 0x195c3354c098b96 0x1a3c0c1466b80d6)))) (q (q (q (w 0x4c38c4c0b8d36 0x30363ff8017001e 0x303e13c85bb0a2d 0x30460bf82fb11e1) (w 0x235a5e3c3ad178d 0x78c09848d78baa 0x1bcc24a4c1383ca 0xa40a84c158d56)) (q (w 0x23c260bc25704b2 0x2df444e887903e2 0xb1415e84930916 0x306e14789189833) (w 0xdda5b3c5f916cd 0x30761a6843d0062 0x9da60fc28f1729 0x1472610c23701e2))) (q (q (w 0x14a43b94c238316 0x309e1138772984b 0x1dca614c48f085d 0x1b3c1b04c2b8336) (w 0x173c4964c2d8db2 0x17a43154c2f8b82 0x2bda618c5490a9e 0x3440884af78afe)) (q (w 0x1b8637083e49867 0x227261ac57f1731 0x174142455b8ab6 0x1741414c378506) (w 0x18aa02ec2431446 0x14cc4054c3985c6 0x15242a78c389877 0xf6c44e4c39904e))))) (q (q (q (q (w 0x182c0f785550aae 0x18f44df85a90c1a 0x179454389730c6e 0x14fc1ca83910716) (w 0x52426c43db8afe 0x30342428c3d87c2 0x30e419086490c62 0x15242a7820307b6)) (q (w 0xe541c8822717ca 0x8a440f88270716 0x154c61d438b8ee6 0x1dcc114881f137e) (w 0x2dca1c5c38b0406 0x3c4228439181e2 0x14a42918230872b 0x205461381c3037a))) (q (q (w 0x199c5fc42318716 0xa2c1ab893e8717 0x30c21edc5f90a3a 0x24fe41381c312de) (w 0x8ba5f2c6dd0b7d 0x70c0de85230a52 0x2fc1994c278462 0x3c449a4c31807a)) (q (w 0x153c2f38628926b 0x24f413a4c398a92 0x3c44fe8b2484eb 0xb045f3882693fb) (w 0x10645f84c3f8f1a 0x179c20c8b2897e3 0x17e46114c41895a 0x268a2a5c54d0a96)))) (q (q (q (w 0x8ac40f86551596 0x153c3ff814d0e66 0x17f411887bb0a92 0x22722a6cc27102a) (w 0xe7c0ea8add15ae 0x2a542db85b30c16 0x15fc42089bf0b52 0x309c40a82030a7e)) (q (w 0x268e11887bb05ea 0x207c11581470e65 0xbd45ac831b1346 0x268e11887bb0406) (w 0x1ccc11588b3103d 0x2052621cc27102a 0x2e7a613cc27186a 0x90c1414c458bb6))) (q (q (w 0x7440ea8500988f 0x4ee09d812c9893 0xa02625c1f51139 0xafc3504c4d8202) (w 0xd40964c4f8572 0x17241414c51825e 0x31560a5831a98a7 0x315e303848b0c41)) (q (w 0x1e9262cc53b0ee5 0x313617682f5189a 0x316e2e085cf04c5 0x15324d1c9a30ee5) (w 0x153c2e48243187e 0x1eec62c88230a92 0xc5c0ab82b70462 0x1dcc0d18c4d0636)))))) (q (q (q (q (q (w 0x17ec11887bb0406 0x8ba0abc9a30f4a 0x70c119809b1886 0x1dca0dec231037a) (w 0x2bbc3d241c38a72 0x6f417682f5184e 0x8c43dd81c3103e 0x1dcc0d181570fe2)) (q (w 0x181431141579856 0x8be17a863c837b 0x2b2a118c33f11c9 0x12244b1423385ea) (w 0x208e0b0825c8a9b 0x22724d1c2ed1595 0x2b6a577c5570aaa 0x207a613c0cd018e))) (q (q (w 0xc1419641c38386 0x176146805c903f 0x2f0a36dc6670db5 0x8e412b4c2b819a) (w 0x310e2c48636987f 0x12bc262846509c5 0x31663308704989b 0x107412580f71181)) (q (w 0x3ac06481109183 0x280e2f38a0298bb 0x2a5262fc0d113b1 0x11a44af4c6185e2) (w 0xeec5f7844a92bf 0x17a41748be698c7 0x1e34632c5490a9e 0x31a6171863098cf)))) (q (q (q (w 0x52c3dd82e31679 0x20d2635c5490a9e 0x3bc3334c6d81e2 0xaf43114c6f81d6) (w 0x14a440a4c718c12 0x16a463ac57f18e7 0x152a63bc7730386 0x152e225881506ae)) (q (w 0x70c305841312ce 0x14fc3704c798ee6 0xe7c4df8c728dc3 0x31dc63186e118f7) (w 0x31e43b981c3028e 0x202a370c2f50f4a 0x227440a85550a42 0x16a40ea857f0b0a))) (q (q (w 0x1dcc0e1853f0b56 0x319e15f8c6698fb 0x318c6338c7b1139 0x31e4370831d18fa) (w 0x1ffc3b981c30a7e 0xbd43d282f105ee 0x1e942bf854a8dc3 0x70c5c2863d106e)) (q (w 0x30e2370c6e10ee6 0x17041424c39895a 0x18a446b8293060a 0x39c07884850f4a) (w 0x10340688835085e 0x24fc3c68c390fc2 0x1b8463cc7bb0c92 0x1ffc3b985490a9e))))) (q (q (q (q (w 0x101405846e1904e 0x234361807300fe 0x5040a287330236 0x4043b98157028e) (w 0x17245f346c3898a 0x4042a4854f0516 0xbd43d282ed0bf6 0xe7c2b44733856e)) (q (w 0x20542bf89bf12e6 0x31dc399817d0316 0xc7463386a10e12 0x1dcc0e1853f0d86) (w 0x1e9417882f7104e 0xc9a2b4c2ed05ea 0x1dcc0ab829305c6 0x20e415b832a8d87))) (q (q (w 0x1f84361c6c30f4a 0x192449f8c390f1a 0x55c17685690f76 0x171c5cf4569904e) (w 0xadc5f38101098a 0x15242a785fb062e 0x27742c3869a8e67 0x34413b8bc30c7a)) (q (w 0x1f8415c82371016 0x2f9c59e878d0bca 0xc5c15b8c6718ca 0x70c2a4853f0a9e) (w 0x18ba399c7330f4a 0x10bc12c8485056e 0x1f840688837127a 0x192449f8c390f1a)))) (q (q (q (w 0x1fc42b487330f76 0x209c3ff85490dc2 0x3bc60585168ad3 0x15fc4b38b990b66) (w 0x14fc1788c730dc3 0x1cce17a87730386 0x29bc41b86e10a95 0x2e143d281c30a7e)) (q (w 0x82c10387330ee6 0x15242a78c790386 0xa222a5c8270ee6 0x2f3c59f46e1851e) (w 0x45412e8021008a 0x14fc0688c5f021e 0x1e344ac87e10386 0x1a6c08084c50dc2))) (q (q (w 0xbd43d285fb05e2 0x14fc1768313061e 0x70c103820b0ee6 0x1dcc63a863c8e67) (w 0x1cce39981c31017 0x1f840ab82ed0d85 0x2272361c6491872 0x9642c283a1039a)) (q (w 0x10c4217860b0c1a 0x20dc31d893d0c7a 0x1f840688a3d0d86 0x192449f8c390f1a) (w 0x152c3f887330f76 0x1ffc0e1853f0ad2 0x2bd440a454b904e 0x152c2b4c7730a52))))))))) (q (q (q (q (q (q (q (q (w 0x73c2d2454b8386 0x60c34a89df0b52 0x14540f7804f1816 0x16cc305860d0a2e) (w 0x309440a89670afe 0x70c2a5826d0a7e 0x1ac337869a8d87 0x21bc41c811103a2)) (q (w 0xa643c680d11786 0x14fc0a482e3064a 0x29a20abc77302ae 0x2ffc0878adf019e) (w 0x30ea29fc53f09aa 0x22720abc77302ae 0x55c29f466f891a 0x145c28a8273009e))) (q (q (w 0x259c2db85b30c16 0xbb417d82f90afe 0x205417a87bb0386 0x1b0c3d2854b184a) (w 0x12146344157904e 0x1f842f38c6b09aa 0x1e9417a87bb02ae 0x152c2a4854f0d86)) (q (w 0x15a40e1880b104e 0x52c5a241578386 0x1abc37a84988387 0x152623684e28a7f) (w 0xc622a5c293103d 0x11c4a4454f85ea 0x22d22b4c0f10092 0x139a357c44306e6)))) (q (q (q (w 0xb6c50c46c3880a 0x1cce34b868c8deb 0x25623b9c46909c9 0x1ccc0c2478d8202) (w 0x1e362fd878c8e67 0x1e9617b82f10d3d 0x2f823ddca7716f5 0xefc1c147e1881a)) (q (w 0x192425a8b388fe3 0x202e06f88bc8fff 0x263240ac6950305 0x145a40fc69b0c12) (w 0x15fc4b388278b66 0x24fe244889c917b 0x145a1efc49107bd 0xdda4a4c1ef03ea))) (q (q (w 0xefc5ef495987aa 0xd841df85a896f7 0x3bc32d86cd171a 0x103441a844b01d6) (w 0x1f360a387cc973f 0x46c30983090569 0x1bdc16981c7002e 0x90c04680910126)) (q (w 0x20c309c1570e7a 0x2c450880af0102 0x2f3e106871d080a 0x143c3b580cf173e) (w 0x10c419f8b9e97bf 0x1db43b58bcf081a 0x2f3e3ba850f17be 0x1d825efc195161d))))) (q (q (q (q (w 0x31b4291851f179e 0x2f860e8869e979f 0x113a5f3ca850859 0x3096637866706b6) (w 0x1aa415682a7062d 0x1914174899a9873 0x16fc30d8a5a9337 0x1ad461c82cb02d6)) (q (w 0x198c1528c490d12 0x41c53b831b063a 0x29cc216461b89de 0x1a742df46898676) (w 0x2ac20d9c5470366 0x21b234ec645096a 0x131c5804a73877e 0xba44578bcd1176))) (q (q (w 0x1eea457c1570c8a 0x122c47287bb86b6 0xe8424288af0ef2 0x1034218833f085e) (w 0x6cc4724ab18ee2 0x1262580c40d000e 0x10342254c398df2 0x317e1bf84989877)) (q (w 0x30ec24c837f06c1 0x3bc63786d30df2 0x10bc21883a10222 0x2e342254c3b881a) (w 0x1aa633c4d718cb 0x2ac429e46738ce6 0x1dac27a85fd0a1e 0x31ae291876e9563)))) (q (q (q (w 0x2ac46358b9f0ee9 0x2ac62068431067e 0x43c1ac81470421 0x1eec58080eb089e) (w 0x22bc3bc848b11d6 0x167463584ef14b2 0x10bc1d08485049e 0x1dc42068431067e)) (q (w 0x14f2108cab10ed6 0x1eee27a85fd0a1e 0x3bc18a865d103d 0x317408881151876) (w 0x1eec3b78bcf00ca 0x8443ba820b040e 0x1dc419f8ab10406 0x319a108c40d0862))) (q (q (w 0x31bc3698383105e 0x52c243810f01de 0xe8419f87710422 0x846206842f0862) (w 0x1b620d9c5450365 0x2ffc26a83bb090e 0x1eee20684d70896 0x1eea334c66909b1)) (q (w 0x3bc32e80070366 0x16fa003c14b081a 0x2c04537860b0d52 0x13bc34480ef0cc6) (w 0x2a3a0d9c835081a 0x207e2f482e9096a 0x10342258a7317f1 0x3bc637881f0ef2)))))) (q (q (q (q (q (w 0x31418684f50bfa 0x84406780c90366 0x157c31141b3849e 0x1dac0d988348abf) (w 0x6cc00388348367 0x93c10880cf0192 0xab435441b398da 0x17e41828a228423)) (q (w 0x207e40d87ab0f82 0x1de2475cc6f1781 0x2f04245876b114e 0x121419f8c6f1602) (w 0x93c206842f0862 0x172c07780eb0ee2 0x288c2fc876f09de 0x2a3e3b080e7060a))) (q (q (w 0x2a3c06282db1499 0x1dbc27783590d12 0xc1451185c10bf2 0x103441a844b01ce) (w 0x31b43b081b30ec6 0x18c430186368367 0x2a3e30486229447 0x274a558c2dd1431)) (q (w 0x20724e9c7ab051a 0xbd431c4b018b4a 0x2f3e1d08a84973f 0x4a5fcc0ef01d6) (w 0x2c3c5dd808d11e6 0x2e2a479c1570e3a 0x4b4098811b0106 0x101426084c711e6)))) (q (q (q (w 0x2aa479c1570e3a 0x2eec046813f024a 0x2eba5c5c71d161e 0x47404181c70c26) (w 0x9a4096813102ee 0x1c7420288f31716 0x6c0108115028e 0x1cf43bc82e917f2)) (q (w 0x39c242876d0bda 0x1dac07887610486 0x1444120461382ae 0x1c2c0aa89070b7e) (w 0x7d419e8383113a 0x122c4368833077e 0x93c53786130c0a 0x10c41d087710366))) (q (q (w 0x3c4206844b085e 0x55641a80ef01d6 0x55219ec0211509 0x3bc19e81150296) (w 0xe840d9883501d6 0x556206842f0862 0x4f2309c0210229 0x1640e388f3823a)) (q (w 0xa044908b0f03ee 0xa3452683051432 0x1cf407380f10ec2 0x20d40ab82db0bda) (w 0x6cc3b681550ec6 0x22bc514877480b3 0x23f43bc84b502ab 0xde41cd83a30716))))) (q (q (q (q (w 0x112c364842b0686 0x259c1c54921881a 0x22bc1bf847b0eea 0x12143b587790932) (w 0x22bc5bd886c915f 0x10342258771081a 0xe2c0aa8778915f 0xde4249839d074a)) (q (w 0x1034225876b115e 0x1034490842d090a 0x19743dd876b0df2 0x1dc4077810718de) (w 0x16406480cf0366 0x55628f876e80b3 0x2fdc0d9c51304f5 0x248610685aa915f))) (q (q (w 0x1aca02cc0591069 0xe0a0dac2c9036a 0x1ace3c5848b14e6 0xa94526c1f505f9) (w 0x2dee471886d1066 0x21b453683bf1139 0x1aa633186a89717 0x2ebe07780eb1509)) (q (w 0x2eee15f816504b9 0x18ec31e847b0fe1 0x2eec63786630f4a 0x3ac1d080d1067e) (w 0xc4449e47f181de 0x2fe4016893304ba 0x1d8c3f8833d022a 0x10bc21883a10ee2)))) (q (q (q (w 0x1034225875f01a2 0x16441a80ef01d6 0x1dd454c8ab89877 0x154411a8203137e) (w 0x1ffc17185bf0656 0xe2c3bc84ef0c92 0x1cf41bf847b0916 0x3bc075844b085e)) (q (w 0x3c43b08c3b060a 0x344218833f106a 0x55c02c840d0ebe 0x1dd45e885a49533) (w 0x1dbc5c683bf0a46 0x1dc454c88e50706 0x1dac225842f0742 0xcfc63786d301de))) (q (q (w 0x10343af80d10862 0xa2a54cc059106a 0xcac2e588b1121e 0x55c2f286490c5a) (w 0x20cc0fa8b8a98bb 0x1de424582c510da 0x8d411c82b718ba 0x2fe4016893304ba)) (q (w 0x30ec1828a990eda 0x112c07380f10ec2 0xe84242873d106a 0x1d7c068842f0862) (w 0x2a663b58059081a 0x1eea1bac37509cd 0x6a416447bb8296 0x16dc30682fd04b2))))))) (q (q (q (q (q (q (w 0xefc3dd86370c7a 0x19745e086b90d6a 0xcfc637865b0cc6 0x10bc247844b0862) (w 0x3c407780eb081a 0x1d7c0688a99106a 0xbf23ddc0590ee2 0xefc0fa83830d82)) (q (w 0x8e431b893d1717 0xb40a589330b6e 0x1eec19e8baf022a 0x112c07880eb01de) (w 0xe8454c8487106a 0x1dc4068842f0862 0x16620680590ebe 0x16fa2afc2c30abd))) (q (q (w 0x11ec4f183610a22 0xaec54747bb86fe 0xb74324832e9533 0x16b62d68654975f) (w 0x22ca5fcc60312cd 0x26da4ddc8bd1376 0x2a4414249b782ae 0x71a61dc5cb0c06)) (q (w 0xa1c17f830302b6 0x16fa62ec157050a 0x1692633c5470a8a 0xe0a639c3bb077e) (w 0x18ec1df8c758c16 0xefc29f4c778c7a 0x31e631d863d0c16 0x18f263dc3050651)))) (q (q (q (w 0x2340314c7d8b0e 0x8441df86d480c7 0x29b42db893d0c6e 0x1834152863a8423) (w 0x32061dd84d698ff 0x1b62641c2e30f29 0x30fa642c4930916 0xde462f4c3f857a)) (q (w 0x10bc5e7843098bf 0xde462f8be6979f 0x22a5f3c6670df2 0x208c427408b83e6) (w 0xadc4114c87856e 0x15ac64388949047 0x191432387b2990f 0x322e25a84e49913))) (q (q (w 0x32360ae815b0505 0x1e743d98a630f09 0x19143c74c8f900a 0x3cc11f4c918f0a) (w 0x71e0ab81c681e7 0x1d1211fc15710b5 0x55c47b474582ae 0x23de0ab890a90b7)) (q (w 0xb4a16bc15705ad 0x55c49542d382ae 0x24ae0ab89709217 0x261a4b8c15712f9) (w 0x55c4d4497d82ae 0x7e60ab81f8930f 0x272a4c9c1571325 0x55c4e849a982ae))))) (q (q (q (q (w 0xb560ab82d49397 0x22c2007c157001d 0x55c4ed48b182ae 0x4e0ab801293a3) (w 0x287200bc157002d 0x55c56749db82ae 0x2ae60ab8ab8943b 0x24024cbc157132d)) (q (w 0x55c54b490182ae 0x2b3e0ab8b16952f 0x2c1a167c157059d 0x55c4444b0782ae) (w 0x2c5e0ab8b829113 0x2ff2552c1571549 0x55c6044b8382ae 0x261e327898682af))) (q (q (w 0x1c925fec2030649 0x3f41404c09801e 0x13de30c84f69927 0x1e9a163c661058d) (w 0x5c38046198d3a 0x5c00987168d3b 0x30941c14c95801e 0x10bc21680c90676)) (q (w 0xdda64bc40d15d6 0x8a42a54c9980f2 0x326e29c87bc8a97 0x3022574cae90f79) (w 0x1d92604c0170026 0x222419247658672 0x16a264fc23f193b 0x5c37b4ca18406)))) (q (q (q (w 0x18442584ca3801e 0x1c6c44488b116ee 0xb745d7888d0426 0xbfc44444b18bd2) (w 0x20f2197c32f0652 0xcbc16889cb1112 0x221e2e08886907b 0x1020ccc1990505)) (q (w 0x13f40b6404180fe 0x199c024844e911b 0x52c0648c6f0226 0x16dc12b444f881a) (w 0x329e1478058994b 0x1a7600780130d39 0x32a615c82bf0d3d 0x231a655c0f70df5))) (q (q (w 0x14a43d04cad818a 0x5740ac8266995f 0x32ce27785029963 0x15e265ac0d10f1d) (w 0x4c431880810106 0x32e62948788996f 0x113a65dc5330ebd 0x4c38a444f819e)) (q (w 0x294390807f0106 0x4c408d811f00fa 0x14cc3cf407d825a 0x32fe2a98504997b) (w 0x44a660c0910151 0x4740e34cc380ce 0xb5c098812d0102 0x1f042c78700998b)))))) (q (q (q (q (q (w 0x5cc60d4cc78ef2 0x5bc62e4cc98bda 0x71a665c261110e 0x2dfa666c30b0612) (w 0xa4c41e4ccf89de 0x327608e8c9c99a3 0x9842ea8173196d 0x334e2f482e904ca)) (q (w 0x335665382990f29 0x33543bd82930ef9 0x31bc309843099ab 0x2c42227c40d089e) (w 0x1944ac4613881a 0x2c4608a895989ae 0x14a419f88e50f6d 0x24e2432c40d10ca))) (q (q (w 0x5bc60d4cd78b92 0x336e299878699b3 0x206a66ec5390f1d 0x85416b4cdf8a52) (w 0xfec04180b10262 0x181e303847c99c3 0x338e15f816504ad 0x71a651c0131945)) (q (w 0x66c1924ce585fe 0x113c5e0419b97d2 0x2aa227c14b09aa 0x90c5b34ce78122) (w 0xbcc103831a99d3 0xb5c4d081c685e7 0x33ae0f781849343 0x2ffc63783bb0705)))) (q (q (q (w 0x41c06784d713f2 0x1034225883519db 0x1e5446387c099df 0x1e84118879e99e3) (w 0x1034679c5290a66 0x33de2a8850099eb 0x103440f82311021 0xeac0d083768463)) (q (w 0x22a431886470af2 0x8c42f48a63177e 0x33d41218cc91876 0xce441a80e705b6) (w 0x111c267847510ca 0x1341ab84250bfa 0xe845cd88350896 0x10bc24384850862))) (q (q (w 0x16466a840d19de 0xb8c182819a8343 0x6843be87930ef6 0x20d4073805919aa) (w 0x223a0cdccef1736 0x334c0b780890baa 0x17a4130813104ca 0x31b40cd41a19062)) (q (w 0x8c629487168337 0x327a23acc9d0259 0x22a6096888f823a 0xc941d982270111) (w 0x223c11f88a90252 0x17544cd81a08767 0x192425841a184ca 0x1e7452e88048963))))) (q (q (q (q (w 0x317407b8cc69153 0x5c413587ab0486 0x984443815902de 0x17043e78cc684d7) (w 0x90c4e9828301ee 0x25bc3d58303030e 0x22a4135c26b05ba 0x2fc442499b98da)) (q (w 0xb740b887191112 0x163c18282431562 0x1d2c3ce8805191e 0x1d0425887aa8b1f) (w 0x564531875c910b 0x3f407b86fe93a7 0xb540c3830b0502 0x17a43a187d116de))) (q (q (w 0x2ac60c48c928fa3 0x197435d8c8516f5 0x20d402680b3019e 0x112c3028637077e) (w 0x9aa5b7cc6d081a 0x31b406288a90532 0x9ae02c819b16de 0x13dc2df85110dd9)) (q (w 0x18dc63f8a8f055a 0x144461644f78c0a 0x2e2c31b46ed8b7e 0x1bb2454c40d0896) (w 0x1b5427b88a904e2 0x112c31b804d077e 0x20d4249848b0862 0x103430288331096)))) (q (q (q (w 0x2fa40be88bc84e3 0x20ac41a80e7103e 0x22144e989870962 0xa640cd899b0b1e) (w 0x31b4135827100b2 0x61c456888684d7 0xbb407382810dc2 0x3146788833106a)) (q (w 0x71a2c7cc6d0f2a 0x1bfc0c380bf056a 0x33340ab8ab10502 0x1d0c60d892d02de) (w 0xad63e885e90486 0xb54376cccd1191 0x20d407382b505ce 0x163c13887c10e86))) (q (q (w 0x9ac6368cd50f2a 0x1acc5bd426b80b2 0x1f8432e844b0d76 0x181441a80ef18de) (w 0x334215acc6d081a 0xad43c9858f8c92 0x1df439f80c9019e 0x20f215acc6d0ef6)) (q (w 0xad413887930c92 0x1df46368cd50ef6 0x66c135873f0f0a 0x87411f419b80b2) (w 0x9c61818ce484d7 0xad62f48abb0961 0x61434986d106c1 0xefc28981f10963)))))))) (q (q (q (q (q (q (q (w 0x13417a863d04ea 0x1ace41a840d0896 0xb4c66685c115cd 0x5c4418817504ce) (w 0x3f438c46bb8486 0x33c33347d181ee 0xcec65e481f8192 0x2216463881a907b)) (q (w 0x231c40848a999d2 0x266e2c38638930f 0x1d4440d82d51991 0x5bc6664b6f900e) (w 0x25ca5bdc2d51836 0x2e2e17b86350306 0x122c1c180cf18dd 0x10c421686050fc2))) (q (q (w 0x21b41df8835081a 0x13fa647c40d0896 0x1f1427787bb1486 0x261c36983590c36) (w 0x33c40f88850d52 0x39c5378b6919d2 0x314216844b009a 0x20d420684310166)) (q (w 0x1f1627786888c37 0x1e7c0b98a290c31 0xe2c1d2839d0f8a 0x1be43dd8c5f0932) (w 0x33c40f86a90da6 0x314206879d0f56 0x1864653861a8c33 0x112c0268a6f00b2)))) (q (q (q (w 0x103421880b3085a 0x33b40cd8c8f106a 0x103422588350862 0x2cc21588e68c33) (w 0x16fc05b82108c37 0x212c2458c2d0a22 0x1f8417b83bf0c36 0x29bc302883310da)) (q (w 0x20d4206844b009a 0x2eac64b40b78336 0x22a44c3835909de 0x682108c40d16d2) (w 0x1eac2f482e9096a 0x31407382110f3a 0xee41e0807c8343 0x11f203ec361171a))) (q (q (w 0x1f447282119716 0x12d441e8a8518ee 0x329c3ce87ab05d2 0x1b4c21580c50342) (w 0x41c32d868d0cce 0x197433e81170212 0x1034225804d0056 0x240c53788350166)) (q (w 0x2cc015842b0d52 0x112c0268a6f00b2 0x2dc0cd8835081a 0x2c1c464407d8c32) (w 0x206c3a88b6f0bda 0x75a0d0cce9100e 0x1a9c52987050ac2 0x278c4b385110b7e))))) (q (q (q (q (w 0xbdc18883130c16 0xd6408a8c790a7e 0xcfc01680270342 0x1214537840d0042) (w 0x6861218c3b0742 0x1b4c37c87bb0931 0x13453786670d52 0x32f20ebc40d0896)) (q (w 0x103422580590342 0xe840eb833f01ce 0x20d405b807d1096 0x14fa0d0c6190336) (w 0xf061ac89670c16 0x329c2978caf0f4e 0x75c19f81a114aa 0x1034225883500b2))) (q (q (w 0x1f442583a1016e 0x20d407586190336 0x840a581148343 0x1f40d080eb000e) (w 0x1acc0cd88350c32 0x2f343c740078336 0x211451487851922 0xe641d2839d00fb)) (q (w 0x317c1c587bb11ca 0x1e1435486d30df2 0x1e4c67680cf103e 0x10b464780b3090a) (w 0x13453780070862 0x66c41a840d0896 0x75c19f8cda8167 0x6861d080eb0ebe)))) (q (q (q (w 0x112c227814b1901 0x8441c141d7881a 0x84632d868d0716 0x31dc10883591971) (w 0x19f408b881f0676 0x10bc026802b0cba 0x112c05b81d70342 0x3ac20680b30ebe)) (q (w 0x66c5378835000e 0xe6c1d1807c8423 0x2f9c1a1838b0732 0x207c25a86c90422) (w 0x1e140d0842f0056 0x2dc3c980eb03ae 0x20d4225804d0166 0x1acc003819b081a))) (q (q (w 0x56c5f440078336 0x2ce0e9825680fb 0x1e9431c85a1062d 0x1814160862312b6) (w 0x1c2068b26816f 0x19141f884e68337 0x84632789008343 0xd0e6668911038d)) (q (w 0x1f021cdc92b1939 0xc5a1cec64f0c8a 0xb4446444f9476 0xb04311825d03a6) (w 0x14be2c385a68933 0x32c069865d1909 0xbf2216c431085a 0x1a1c35c84f70932)))))) (q (q (q (q (q (w 0x122c64286ad0daa 0x7d430287e10856 0x13443683bf085a 0x301a216c40d0896) (w 0x2e2463f80cb01a6 0x7d421688e3085e 0x20d4225886d009a 0x1c20686051066)) (q (w 0x1edc2c7881a885b 0x1d4224cc18b02b6 0x97227bc15d16ce 0x2f3c08a802d0622) (w 0x10343f880eb067a 0x31e402683a10856 0x1c267833d8742 0x158641a840d0896))) (q (q (w 0x1d74415839d1201 0x30ec59d8c5c8c33 0x19242c781b902ba 0x39c64d82930c32) (w 0x2f44639838a8c33 0x1edc29087b5067e 0x112c026800701d6 0x1a8230dc835081a)) (q (w 0x71c2c3860d0392 0xc0c31e863b18ee 0xa0427b82ed05fe 0xf0424c861b0526) (w 0xe8421584850c32 0x112c41a80e7099e 0xe742a54499881a 0x7bc50b439d9056)))) (q (q (q (w 0xd6445e89670706 0xe84215861b1166 0x1866206844b0336 0x186e34b86b905f9) (w 0x66c21685610931 0x158627b89968933 0x103422581d70679 0x191c19341d7906a)) (q (w 0x26ec4e588010452 0x14a418287fb1192 0x1d2c40287b30526 0x158440b433d81ce) (w 0x21922b0c7b71036 0x20d4206844b009a 0x24f44a482fc8cfb 0xb449985bb0472))) (q (q (w 0xd645e086c111ca 0x13407385290ac2 0x1034225833d090e 0x126421681d7106a) (w 0xa4c003819b0742 0xcf424383a10cfa 0x1c41a819b03ae 0x19422b0c42d0932)) (q (w 0x232419683251396 0x18f42d482ed0406 0x30b427b83bb077e 0x167430c82931376) (w 0x75c19e84870ac2 0x39c1d0842d0bfa 0x20d4206844b009a 0x75e0cd8499000e))))) (q (q (q (q (w 0x112c29483c10f41 0x103426785390f4e 0x75c0cd83a1085a 0x1e742438cf2867b) (w 0x75c41a80ef067a 0x184c206819b0742 0x7440b64007800e 0x75e1768bfc8337)) (q (w 0x1e636800700b1 0x204a02ccab90655 0x150c0be818b0a2e 0x29b4003433d8a8a) (w 0x25c4109892a800f 0x23b43ad432f865e 0x2b9a1e0c1590e7e 0x9940ee82d3199a))) (q (q (w 0x10b612185f50bc6 0x126607e80f70fa5 0x5bc4438ccd0511 0x12644e082d304c2) (w 0x2182216c6bb085a 0xb4c09d44f7800e 0xb4a09dc1fd0512 0x170444381dd0dda)) (q (w 0x13043e184b30276 0x1aec2168499098e 0x198a09dc2430782 0x75416343c181de) (w 0x2e3c485442d83ea 0x200c0a58ab48ac3 0x1c463882d0276 0x33341698cd88277)))) (q (q (q (w 0xa042e086198616 0x1f4c0c48499050e 0x90c09d80d701ba 0xa0a09dc0070eb6) (w 0x90c16981870c32 0x66230cc5e30bea 0x5bc12185f5199a 0x4ee29d813a8333)) (q (w 0x1c16d88310931 0x1a9e1218cca8cfb 0xa0462d816f04e1 0x35c3e98189050e) (w 0xb6c418867d0d4e 0x90c003875b0f7e 0x18640cc89368cfb 0x66455f87428333))) (q (q (w 0x4ee09d867d0bc6 0x13da0ccc2430ac1 0x14cc407413b8276 0xa5c147879089ef) (w 0xeca09dc0070276 0xece16d883110ea 0x1ea22b0c4a30f85 0x1c09d861998da)) (q (w 0xfcc1ff87c28277 0x46c3a782648cfb 0x20a2123c24701ae 0x131c3e146a78a72) (w 0x14fe19d853e8d53 0x24820d0c4c70341 0x2bc39b46b387c2 0x1bb60368a208d77))))))) (q (q (q (q (q (q (w 0x25fa3a7c00709ed 0x15d40e347bb8afe 0x1f16494894a8aeb 0x14ba09dc53b0275) (w 0x207c1c147e19476 0x2ee08c80ba8fe3 0x71a08cc1cb0b4d 0x994130824502de)) (q (w 0x1bb610f86ec907b 0x50a422c35908a1 0x5fc28b4127824e 0x15642ad45838b06) (w 0x128c25980168ab7 0x2186171877c9097 0x252a0f8c1f10c71 0x14a440c48658c0a))) (q (q (w 0x22164e9874290eb 0x8fa2b0c4b30ac1 0xbdc227488d8ade 0x22a6160898c889f) (w 0x4ec16089250276 0x2bb2472c0071052 0x2392473c2c11246 0x1c416880f0a72)) (q (w 0x14be103852e91cb 0x2396299853b11c9 0x1f22476c3f70f85 0xb44ec49018582) (w 0x248617b8c0a9223 0x1c02492c9770665 0x4b2494c0f701fa 0x39209ac475026a)))) (q (q (q (w 0x2f605e81050012 0x188a23ac5851139 0x121409a8971856e 0x14cc40785530c42) (w 0x4ba4bbc8290eb6 0x25fe10e8321111e 0xec19281871255 0x50c1e683768077)) (q (w 0x136c26f84dd0ac2 0x874190897f111e 0x25dc01e80350076 0x1d6c182849900ee) (w 0x4d201ac6050c9e 0x2f441c82b71426 0x1efc06880350f52 0x103422384250eb6))) (q (q (w 0x239409d824f000e 0x124c245889c806b 0x154c31088450077 0x2c5c08243cd8c0a) (w 0x4dc060811f09c6 0x20e415b8a13025a 0xd629d80348183 0x39c43a8c110799)) (q (w 0x13dc003813b0f52 0x1ea441c82bd058a 0x1efc32782931052 0x1e52082c13b000e) (w 0xa5c2ff80bd0182 0xd406881050c9a 0x93c2068447084a 0x1c44088e50276))))) (q (q (q (q (w 0x89c2638098806b 0xe6c1928141027a 0xc145f488c91256 0x13ec21840998526) (w 0x10342df891d017b 0x306302823701a2 0x5b4082c02d0861 0x247417d86610d0a)) (q (w 0xaf416280c11842 0x264060c7a91072 0x10343ad87bf01a2 0x239429d813b000e) (w 0xd600380351102 0x1c01a88591059 0x184c09d403591ca 0xd4003882d091e))) (q (q (w 0x4de62c8564806b 0x134a01ac53b0069 0x1814454429798ca 0x136e185828a879b) (w 0x14e441483cd0e9d 0xc721e6c13b000e 0x20b226ec147041a 0xf3600387bf079a)) (q (w 0xcba1fec3fd09d5 0x1034060832f8526 0x4ec06880070eb6 0x1c1e6882d006a) (w 0x11cc59040358a76 0xf3608f812a8183 0x2f3a26fc5d90a39 0x5b2082c25b020a)))) (q (q (q (w 0x13ee12c825b057e 0x14fe218853f085d 0x1e922b2c0070d4d 0xcfc47545ff8cc6) (w 0x184e2068431085e 0x10bc19f8c6f1871 0xde4068840d0862 0x185c06888350a7e)) (q (w 0xde6206813b006a 0x198c5dd87a50c75 0x3442068431067e 0x103630580ef01d6) (w 0x14fe34f87a518f9 0x4ec41a840d06f1 0x19243df84f706f3 0x103600380351006))) (q (q (w 0x135a309c0d10c25 0x52c309874f87ae 0x52c2b28613821e 0x1036206813b01a2) (w 0x22241cd81571281 0xc1419288c9043a 0x39c07887a90526 0x10343df82e3106a)) (q (w 0x55e003875b006a 0x13da1cdc2270cb1 0x33820abc00702ae 0x161431e440d897a) (w 0x196610988b08acb 0x184a41ac0691299 0x1a9c309c0d10296 0x13dc00383790276)))))) (q (q (q (q (q (w 0x7440da4379800e 0x3342422c2a50d4f 0xde43df86190eb6 0xd601a800702ae) (w 0xd6c42a41578a76 0x82c605461981de 0x216616b862c90ab 0xca243ac23f0651)) (q (w 0x10ba135c8f704d6 0x39c4dd4881891a 0x1c6c11f488f889a 0x1d8238dcbaf0652) (w 0x31ea454cc6d0a76 0x190c454829505c6 0x239663687609153 0x190c14d82dd13ad))) (q (q (w 0x14ec454876291d7 0x25de49c81c69153 0xc9a4bfc079174d 0x71a446c62b111a) (w 0xd43bb4095812a 0x208201ac8a9000e 0xd64548035000e 0x22a608e86111281)) (q (w 0x259a4a0cbbf04e1 0x8fc02c49878b66 0x26ee149826a932f 0x20e232cc6590655) (w 0x32320cdc91d0336 0x62c4c849c1860a 0x2ae24e9c3050526 0x15bc0e349d7955e)))) (q (q (q (w 0x259610d89649427 0x258a50bc5350eed 0x288631d863705e2 0x184a514c3ef0155) (w 0xd43b686138ee2 0x13046514a438eea 0x12d464589831752 0x290e521876b08e6)) (q (w 0x290a542c2f51165 0x33343a24a43942e 0x2abe1ec84d68e8b 0x2fc08f89db01c9) (w 0x15dc0ed81e5025e 0x7963318ca883b7 0x1dd223ac58708e9 0xd43b5876d0c26))) (q (q (w 0x184e50b8a430c82 0x18a22bac6110ae9 0x184a521c573097a 0x130456046138a62) (w 0x184e309875e95cf 0x1f1a583c2b714d5 0x15d431743ab8756 0x18a22bac2d70c5a)) (q (w 0x64426d43ab8756 0x2c861038ca889b7 0xeda2bac4b50ae9 0xd1c25e83fb0106) (w 0x17e426d4b278ae6 0x25ae234896a89b7 0x310259dc243183d 0xa3c6744b6788ca))))) (q (q (q (q (w 0x29c61d08a7096d3 0x302285c5ed0a15 0x179452140c18c96 0x290e0e78a488c97) (w 0xad20ccc2990331 0x2aec41e42b58532 0x15d62f28574907b 0x2ef242dccb110b5)) (q (w 0xc341ce4a4984da 0xece14c83b2873b 0x2bba2adc5410ab5 0x175461d4aef8a82) (w 0x2e2e17c8a9496df 0x2fd2206c0790819 0xba44504b8f94a2 0xdcc21f4bab8bd2))) (q (q (w 0x12ec13285db0886 0xdce17480e10bd2 0x18b40f185350af1 0x173421d83af0a0e) (w 0x172c256862908de 0x141e32085df12d2 0xad20cfc50b033d 0x11cc43842b585ba)) (q (w 0x130425084e08a17 0x25ec5ef876e89c3 0x333448c81770eda 0xa1c49d82d502fa) (w 0x43c07381fd10b6 0x90c285876b0296 0x1cf42ef82910bea 0xd447285350eea)))) (q (q (q (w 0x56c16a41778c26 0x18bc3088a128a17 0x284e16b89698c5a 0xa2a0bbc53b02ed) (w 0x1aa25d7c5cb0baa 0xde43bb46a98982 0x5dc01ac0351042 0x16142bf838a82ef)) (q (w 0x2ef60ea85a686f3 0x26c666689b10685 0x1dda27bc4f70eed 0x198c5f04bcd8a66) (w 0x23941488cac979f 0x5de3bb81770c26 0x25fa309c0931451 0x14ec0bb48e5880e))) (q (q (w 0x20f616a883c82ef 0x33ba01ac1770069 0x1304272417794da 0xbd43b0497f8942) (w 0xd600380349453 0x71a41ec5e91079 0x27fe2f482d513fe 0x17162e885c50c59)) (q (w 0x30b25e8c0e716b9 0xd43b34bdf877e 0x2f9e63e869e97c3 0x1e5a5fac0eb021d) (w 0x2ff65dd825d02d2 0x1b545c684790895 0x3bc2264b8d8da2 0x1b545c68479183f)))))))))) (q (q (q (q (q (w 0x30ee3d283189873 0x1dda620c3d71871 0x183c3e34c5b8a4e 0x31961f984e298bf) (w 0x31de25284b71945 0x31e606c841d1169 0x3f463dc06f00c5 0x2c12640c19506d2)) (q (w 0xa542834b05852a 0xcac10b88b0990b 0x18a2648c2b7191f 0x12145b7862d03c6) (w 0x43c07387451206 0x1cf43b387610bce 0x17f401a830d0546 0x199c4ef462998b6))) (q (q (w 0xf5c1c5844b0826 0x112a64bca6d09ae 0x324412e4c9b8826 0xf8464b871d003e) (w 0x11424285230eea 0x45408784d509ae 0x1d8c2f3830517ea 0xd439e87670ebe)) (q (w 0x18a63b086290a1e 0xc1425d82e3191d 0x1d9c3b1871d0bce 0x5240a580350e7a) (w 0x1c8464189929923 0x32443ca8741053e 0x17f4314814b0292 0x15bc318462998b6)))) (q (q (q (w 0xa1a648c74505ae 0x1d9a64ec15d02b6 0x324264fc0350976 0x133c2fe865516de) (w 0x6dc01a87670bce 0x39c64f873d0e8a 0x17f431482a3021e 0x2ecc26b4c9198b6)) (q (w 0x24f45268636993f 0x97412d8c7f0b6e 0x325c5c6801f0d7e 0x2ffc26b804507ae) (w 0x2fd408a810f09aa 0x191c3b8875f0eea 0x18a42878c91061a 0x27440564a4d8ec2))) (q (q (w 0xa5c20989de97eb 0xda463d429789a6 0xe8424d4c7b832a 0x112c2dc841309fe) (w 0xd430b85a506f2 0x126c1bc8c9a9923 0x32442a885551446 0x1b34379829709a2)) (q (w 0x185c32d86570cce 0xa2a14bc01b006a 0xde45cc4235846a 0xa5c37b437988a2) (w 0x143c28f8c7b0eda 0x1dd425d85e70ee2 0x3bc01a8767118a 0x52438e80e701d6))))) (q (q (q (q (w 0xa5e0a5876305c6 0x161c152801f179d 0x105441b825b04b2 0x11444238b990092) (w 0x1dd414b8111089a 0x1dc43af87630c8e 0x1d84526814b0c52 0x20dc1df8c4a852f)) (q (w 0x11342288b990826 0x8d2314ca6f17fe 0x272c12c82710322 0x8d62fc82b705c2) (w 0x29362a8859f1445 0x12b42f38b6f0c59 0xc6446b88a4979f 0x12b45e782b703c6))) (q (q (w 0x1d9c3b1876b0e8a 0xa8c0738c9d006a 0xc6a0f1c5fd0bf2 0x22963d283191642) (w 0x1d5428f85030ed9 0x22943318021003e 0x1d1432281c90eea 0x78c3b887630ed6)) (q (w 0x3bc0758297022a 0x17f415180e7193a 0x1d843af85f918b6 0x11b45e441e3821e) (w 0x39447a8b748eab 0x47c08d81db0126 0x20409781310156 0x32743a241db85d6)))) (q (q (w 0x37c09848d78bf2 0x31ec37b48f580fe 0xbac040813101be 0x12b439e8745118a) (w 0x4cc5c180aa8e8b 0x4ae0958133823e 0x44403f80df00ca 0x1c743a280e7161a)) (w 0x1d8c3b58147095a 0xa8c01a82970ece 0x1d840f18c5b0bfa 0x3c7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(23,936845489248256133),(26,16979255381),(29,309517049787042102961060036652),(32,7231862348606625349765),(43,999917878961578119),(44,77380144655278989490208930),(46,609136019684333933426464112808),(47,9076798002144061571207),(49,7305658333200229924999),(62,869295344739180694),(69,1216014784571498502),(74,837764099563708551),(76,8301904128514037399702),(81,5476443726140886613743508215889926),(89,490925348289396781),(90,155035032051733),(91,14905532223640260059189),(92,50583239319571),(93,698225386013423068555558158355),(94,3726688205987186515988),(96,136905372737758),(106,3099287203109908037636),(121,47832917008403),(130,247613700556247612207537471494),(140,508967238280519717),(144,1126021967399051411),(147,999903583565627533),(149,557139514170083251038339530885),(153,68007796524109008760537221),(154,544751954893168253779127230612),(155,277331515939669825596911108140),(157,92914571714612),(168,3689546993467687747588),(169,32040223829836485148057604),(170,15369306214),(171,92915846799445),(181,1315079681447600132),(182,1315106069726666756),(186,101167217877125),(187,53332153114645),(189,1026915284316102788),(193,1324087980348203014),(194,1324114368627269638),(199,7010591510958125006983),(203,1035923583082487942),(204,74356059200793093166407842),(205,10773348945742050795524),(207,140754468642997),(208,1139543211977179343),(217,4095641094161963606038),(218,37480611406061045989883948),(222,8389492796),(225,563003284097843253),(226,73752887558569537844977832),(227,102266259734690),(235,869298094524063793),(236,8855301943827497287845),(237,5131994387421901280432670037311572),(238,9002839869819446468756),(239,125355601207437),(240,968379483134885942),(241,626467482428845628536006295572),(242,262462935623810849065494691844),(248,67074370428967),(252,105015844151461),(254,9076626847213997645974),(260,18611342099260499994968267783582130222),(264,8892344059559383851170),(279,7382507575),(280,761188610368110694),(281,563012082741026871),(282,5132021616359666952859180178251796),(287,106115691282594),(288,13503521126143398363182),(291,846777897163341971),(304,846777897163456660),(309,9445602263833815359650),(312,869299743725289634),(314,4161200166),(318,9113538349759926034565),(320,855785096552431766),(324,9076653869361651949718),(331,626467481986069688538785824788),(344,75869098218849482701185192),(345,138555311210687),(346,1139534413736353961),(355,32038895677780574549164076),(359,1153027619828285585),(361,103915996954786),(362,1139514621721690274),(363,139100905914530),(364,9445818439364708311213),(377,508942495712141344),(407,1153027619761234082),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(414,100616656707691),(417,8191178623127905386646),(440,1035945575865442438),(441,139102516609205),(442,1153045214564942041),(444,4169355985921775812612),(449,1837526928123871308),(451,923326993851793540),(453,3763487110841554223108),(454,932334193106534532),(456,5838921766),(457,986377388634980484),(458,5839044663),(459,119860593524899),(461,7121289990349184639121),(462,76170628539850152043577456),(469,633901773896676373164203933905),(473,869294245227544724),(474,8855504633851362640020),(480,1824005679384510468),(481,968383332164452484),(482,495443793135919174),(484,999914030134444182),(485,8265105224756295286926),(486,120960977109132),(489,1071978770998018193),(493,589329282504707861550000816215),(495,563003284902903825),(499,1513271053555212304),(510,9445818456959310561485),(512,1085480221950484616),(518,9334975832140249464977),(523,14351972260597132320786),(529,62129320009798),(534,274855635860936928313903366196),(538,65592084914381524554621062),(539,8892267487367984693388),(542,990910679573102740),(546,9261364524272049627284),(551,67074571862063),(557,999917878962077846),(560,123709488226454),(570,34156250058728681331179564),(576,1008928926440472731),(588,1116993323036344440),(600,3763487110843433541638),(614,45633759518740),(621,1040432131183337622),(622,62126769537041),(623,9076870067983295602854),(624,9445872500154771898576),(632,213861857525859),(633,15436906723),(635,16643981412),(636,4501496501875354517541),(637,88255274473445787856699396),(643,1139547610023633080),(644,633901773859715317825550090421),(645,1139514621721690279),(663,62129655259183),(671,14905478176593689395244),(676,1013431976714739920),(677,1153054008711504041),(678,309518561313305554164793163820),(679,35738154885152),(685,37783101318059662709833774),(686,68726255427661),(687,563017030409134125),(688,1117016417478754424),(689,13429788193594314358828),(690,7583948862),(691,13429788193594314162220),(692,47832446869511),(698,9445872502354197463202),(700,1080994217999302828),(701,1135039063399170220),(705,508963389318815791),(711,9335065917328345866402),(714,131957436235982),(715,131957436235950),(716,131957436039342),(717,131407076245678),(726,1157561459582697664),(738,1153060608063275196),(767,32038932580268222359584772),(771,563000537063768090),(777,113809185407112),(778,138555311210682),(780,60480052453383),(781,32038895686787773938122796),(788,32040113279986877444915222),(791,1153060608667254972),(793,46733271146546),(805,1153060609606852813),(811,213856219611140),(812,5192923329947298464133601450860706),(813,216055242866692),(814,218254266122244),(815,414377898519330836),(816,1751958533056086060),(817,222652312633348),(818,3318039),(819,224851335888900),(820,3726679202636424126496),(821,81073589989720068),(823,2150175606465544531533988270293036),(824,3318025),(825,1841981044291584004),(826,3318031),(827,56631425687559),(828,3173083187703512612868),(829,1153060608666992819),(830,9150598490336890331256),(831,3318043),(833,3318049),(835,3252517),(836,454917444139106381),(837,3186983),(839,3252519),(840,3285287),(842,3350823),(843,1769972931565568044),(844,14646976032994075500562),(845,1783483730447679532),(846,1135026966690889852),(847,1819512527466643500),(848,1842030525603495980),(850,3350833),(851,37480611406061045989883941),(852,1117016417612955768),(853,1751958535203831884),(854,1769972933713313868),(855,9335151500566686482580),(857,508966138030858257),(859,3350845),(861,74961075454353280875823120),(864,3350847),(865,1153045214564941969),(866,2679109),(867,33853944789819434383802372),(869,3187015),(871,3252551),(872,3318087),(874,1824016129241759820),(875,14647120165776485146642),(876,1783483732595425356),(877,27204004159657834113449988),(878,218259904036963),(879,224307217989731),(880,9076653868811761819798),(883,3285329),(884,3318097),(886,95119098388615),(887,3318109),(888,80273342496875),(890,106115154485424),(891,92368775725188),(893,1026900988382969956),(894,954843394345042004),(895,864771401797632064),(896,1134987379439861884),(897,1080944183911415920),(899,463904850171019311),(903,963850593599782998),(906,819735405523927094),(907,1035908187637710950),(908,1008886589873487968),(909,633901772974109457307475026082),(914,810728206269186100),(921,32040297616812779986280454),(925,1040432681274720431),(935,62128917176352),(938,1153045214430666897),(939,828762948495523990),(946,604183958513105492052281958460),(953,1153045214564942039),(959,9335065928322052685958),(966,1013431976379195575),(971,262461424171356899302904479748),(978,1819512527936544812),(982,604183654732200676539210301577),(989,67627549253702),(993,1117012568181407864),(994,4612194984565687418948),(995,633901773896676373164203933900),(996,32989040254996),(997,1080990366486618164),(998,62126769553425),(999,73751264213560905203613829),(1000,1008906931979452512),(1001,1116972980930379896),(1002,522466313918402277334697787524),(1008,67077793480751),(1016,32039855016569795229425670),(1023,139104060448961),(1029,1031445275444158597),(1034,1842001937495810054),(1039,224855832305670),(1041,103914922221588),(1043,67627347927078),(1047,56630687973455),(1048,846777897163497605),(1049,1024062),(1050,29139205758981),(1051,679998),(1052,46733271162933),(1053,46732801212438),(1054,76471347307691621823561876),(1055,47832447057940),(1056,67077793439806),(1057,67624126308374),(1058,37480611406062145702838309),(1059,5838888982),(1060,34088551882774),(1061,123709890871443),(1062,103366240919692),(1063,77380587570812985120686244),(1064,9002984002601855647877),(1065,972894631594729605),(1066,2292174748148151892795913406832646),(1067,60480052453446),(1068,77380587633871626240901282),(1069,74357940746170613403664532),(1070,60480052568134),(1071,277332120402588647808677019694),(1072,1139514621653680180),(1073,14228062292),(1074,68727060865116),(1075,7932955736791659724950),(1076,12885737536),(1077,1040450275608510614),(1078,1024110),(1079,30240126828564),(1080,9335174032859279851704),(1081,901203),(1082,9445602263833815384226),(1083,9003024536647971258573),(1084,8389509182),(1085,122060287959175),(1086,8187813943),(1087,8389140535),(1088,436895898602676244),(1089,15033368672),(1090,824258248550875200),(1091,1112492474403037332),(1092,869296994543542434),(1093,990910679573176468),(1094,42540427933790804815425656035294445730),(1095,6789226039986243690578),(1096,5132068673494926788620288161873952),(1097,901171),(1098,9445872508951536042172),(1099,139104663568468),(1100,139104663273524),(1101,62129319837744),(1102,32039854985043497118449708),(1103,7932928714643804070023),(1104,1098981675520925843),(1105,9002970478057333629075),(1106,122105677222655503190294560),(1107,9335178524913699397813),(1108,1139515171947372727),(1109,9003024538847128756372),(1110,864795044452089920),(1111,463909798443147286),(1112,633901773675207329297907171490),(1113,7584145470),(1114,1139529467276443796),(1115,1022420481855627428),(1116,247727117905764357),(1117,1153060609002676412),(1118,7584145446),(1119,35737819283488),(1120,14295687315),(1121,945856537129287827),(1123,1139511873076895892),(1124,7010591510958125162646),(1125,69219120699700039325655188),(1126,118210453495989),(1127,9335137974922719461545),(1128,745534),(1129,950360688727212182),(1130,46733808001044),(1131,1040432681274671254),(1132,5838979094),(1133,7932928714643804045462),(1134,968375085894385718),(1135,4612194980716792520757),(1136,118761551667348),(1137,8389361724),(1138,132502896582801),(1139,563009331411722260),(1140,32989040255012),(1141,76473745681688467896443048),(1142,9150598490336890830968),(1143,16980336855),(1144,34088551882790),(1145,104466155225230),(1146,990909028627521669),(1147,1153027619828400290),(1148,532369834232725859626782916743),(1149,1139511873076895877),(1150,8389492828),(1151,42041825443638678169279933591151755396),(1152,562985691240636436),(1153,6510313537),(1154,8855464076159572877366),(1155,563017031214440493),(1156,4612235519708495314993),(1157,869298644079460514),(1158,62128916791313),(1159,1153027620096827559),(1160,3136216737647807332357),(1161,103912238432348),(1162,563000536660975669),(1163,563017029805252677),(1164,9002857885867559002276),(1165,120958897053836),(1166,46732935602212),(1167,7121298999747529744529),(1168,262462935697620347758261362694),(1169,67623992074260),(1170,609126650177158998776142250116),(1171,563009333223923732),(1172,1135007721545826428),(1173,106115557081250),(1174,9002857885867424759941),(1175,563000536661000252),(1176,9261364506677514371220),(1177,46732801359908),(1178,5839003703),(1179,1121499673590669476),(1180,1126004373065261234),(1181,1121500773102297238),(1182,507955),(1183,2535563673064669874986708757757996),(1184,76471679394125893476884642),(1185,9999482902),(1186,30240126844950),(1187,508967787298168864),(1188,56631426015279),(1189,563017031214735452),(1190,29139205685253),(1191,120958896734355),(1192,936845491127328910),(1193,563000534983155732),(1194,120960977436820),(1195,122055791108238),(1196,7969885260327395000329),(1197,563017031214342189),(1198,83018967040070),(1199,123709823836368),(1200,59380406312996),(1201,4095641104608263618604),(1202,1085481871150817416),(1203,8188207207),(1204,633901773675301922483006193826),(1205,127008694296791),(1206,972895730301067411),(1207,869298644079460476),(1208,103912238432364),(1209,60480052568102),(1210,8412706192894945697940),(1211,75564874335436931207626914),(1212,563009333827960868),(1213,62129320009766),(1214,9445818439364976771234),(1215,1153060607929049304),(1216,1153045214430691533),(1217,1153060607929024717),(1218,626468994951359375908892221589),(1219,7584145507),(1220,1153045214162247888),(1221,1153045214363582679),(1222,563017031214735420),(1223,9076870067985174544455),(1224,8523251547150365278295),(1225,9445602263833815302289),(1226,8781474434586324025489),(1227,77380144655277889844248738),(1228,828762948495548566),(1229,67077793103919),(1230,972891882009985093),(1231,846777897163235461),(1232,9335043388884110295188),(1233,105011749986407),(1234,1080990368634101844),(1235,8781690634858913120422),(1236,9445602261634255257762),(1237,74355727132375417770549383),(1238,8523224525002509566087),(1239,262473817100029646078455365636),(1240,8191178622027722571921),(1241,114361021636743),(1242,8449437547608159715461),(1243,626473526762809314453939830934),(1244,8523251547150365401238),(1245,9445602263833748250786),(1246,1080994217999302821),(1247,62129655570480),(1248,1107991623554752675),(1249,9445602261634725044374),(1250,56631627399206),(1251,76473561092628545260077136),(1252,792725353370058887),(1253,1139516821281816738),(1254,74355948497810652570771591),(1255,1139534415213011092),(1256,869296994543485073),(1257,1040437629076971607),(1258,972891881875767367),(1259,633901773564567400001813487778),(1260,382843355748802580),(1261,981896880765149317),(1262,218256749289476),(1263,15053052129185513554001),(1264,7822234720708013883476),(1265,901211),(1266,15053052131385140846673),(1267,508967237811044429),(1268,9261373529272213880982),(1269,7584178224),(1270,968371786755506323),(1271,14429888659),(1272,9150454357554480742416),(1273,37480722248671019093557292),(1274,4161200147),(1275,53332421550148),(1276,53332421550112),(1277,1080994217999442092),(1278,47833453936695),(1279,77380587498728999716487330),(1280,37480611392548597437677612),(1281,1139531666433941652),(1282,120960709206197),(1283,9003002018649834406069),(1284,1139529467276443853),(1285,1117015317564457080),(1286,981897982156210240),(1287,3691388975),(1288,114361021636741),(1289,77380587606848379209236642),(1290,11732683208822041788462),(1291,16174612600),(1292,869298094457921712),(1293,932341889620869256),(1294,7859141737249454276770),(1295,792728651904958600),(1296,4501469474229873811500),(1297,9335151509363249086574),(1298,508960089911697440),(1299,7584178256),(1300,100066832949311),(1301,563012082607079492),(1302,563003285440167968),(1303,68727060865084),(1304,4612194980717128228900),(1305,441397847553171511),(1306,68725651243067),(1307,9150521906049252991096),(1308,1117010915222388856),(1309,8187682863),(1310,401455),(1311,614092011044941609281114112148),(1312,37480832969667857997201452),(1313,37480832969660160073408558),(1314,33853834064321745236099088),(1315,1040453574210543826),(1316,534855084039827981211637301380),(1317,3099395315889445421062),(1318,76473561092628545260068945),(1319,1108007568553975958),(1320,7181475876),(1321,262462330902642123870004674578),(1322,1026922432013566006),(1323,30239858483222),(1324,56631627227183),(1325,59380540940324),(1326,1139516820879220884),(1327,1459212464192790532),(1328,59380540940356),(1329,1139516820879220900),(1330,9482446177196128600118),(1331,55531578957860),(1332,2515281262251981704483687591100420),(1333,77380587588826833874288788),(1334,107),(1335,532539),(1336,418872699906048006),(1337,8389255239),(1338,134702322122836),(1339,56631627014151),(1340,9445872513900345000045),(1341,67076719501344),(1342,68916630846242718391238756),(1343,68723839295520),(1344,563009333827764284),(1345,108312969494662),(1346,62129319714871),(1347,1026940575633997924),(1348,127008023158934),(1349,7932969250889076744342),(1350,9003002017000365523125),(1351,68726724984891),(1352,1564794),(1353,9076766462650871070886),(1354,7382483003),(1355,8043748802220791185540),(1356,68726725025851),(1357,35737349513248),(1358,981902380337037398),(1359,9445602263833748349104),(1360,972895731106373767),(1361,1139547059999326328),(1362,76473561164703735578198178),(1363,117110941868213),(1364,9445818439365111021713),(1365,127008492937429),(1366,1958010),(1367,53331615809553),(1368,855785096552456327),(1369,7674543675628275728520),(1370,68725986992160),(1371,436895898266763281),(1372,1085473625552068770),(1373,1098981675520925859),(1374,869295895300309140),(1375,1098984424299995299),(1376,1080983771162443888),(1377,118211795656837),(1378,68726725247067),(1379,1108004270019068111),(1380,972890232742617221),(1381,68727060881470),(1382,1085481871150817420),(1383,58337681405932864185581713),(1384,792713258406576263),(1385,3800484178484821090336),(1386,1468220762757849127),(1387,463906499438460975),(1388,463901001544548359),(1389,2150190451166623604740542028726276),(1390,56631426162767),(1391,463924644199129120),(1392,62871226962398830050476096),(1393,7084310912915574169664),(1394,35738154803217),(1395,8855450587906115731568),(1396,12885819456),(1397,55531511914501),(1398,563017030878896181),(1399,34156176249234388490338350),(1400,1153045214564909263),(1401,140752589619407),(1402,8389533799),(1403,563012082741321776),(1404,76473782561672966145056988),(1405,9335065929974743072916),(1406,9445872513900143747292),(1407,4612194980715181908021),(1408,1080924390957080656),(1409,855780146803818641),(1410,9335174032858675683511),(1411,77380587588826833873961021),(1412,12684599388),(1413,788221753742688392),(1414,100616589467780),(1415,99517077823622),(1416,7969885260327395000340),(1417,8188207183),(1418,125908847091925),(1419,123709689569415),(1420,1031448024491663570),(1421,1035925232349929606),(1422,1031425481885761669),(1423,68725987041312),(1425,1153054010859307223),(1426,47834259308599),(1427,139103590523025),(1428,9003002018649834406021),(1429,53330676203540),(1430,508942495712018449),(1431,9445818456959444811991),(1432,120960776315013),(1433,1013431976714764433),(1434,123709823836367),(1435,125908511531156),(1436,1153060608667254977),(1437,959367338091946117),(1438,1139548160517644476),(1439,1787984030600568836),(1440,9335065929974743187604),(1441,9003024538846994514053),(1442,562985691710398496),(1443,9445746396616225063119),(1444,139102651064525),(1445,7584096273),(1446,118761685901447),(1447,15101255815),(1448,1013431976714764493),(1449,1031445275444158612),(1450,9003002018649833898131),(1451,123709823844559),(1452,35738154885168),(1453,35737819299862),(1454,35737819324438),(1455,47833118335029),(1456,9076798003793396162710),(1457,7932955736241568268438),(1458,9335065929974743187652),(1459,1139534415213011077),(1460,1040432131384615062),(1461,1805973140476846086),(1462,9224227824150620029075),(1463,138001058816150),(1464,9335151479123860553876),(1465,47832447107094),(1466,981901280825409620),(1467,1031430430090764457),(1468,8523251547150365376678),(1469,626471411400879405884952092834),(1470,32039854985043497454067756),(1471,10847149439983603335174),(1472,1139543212715376833),(1473,1013429776952729733),(1474,5838979127),(1475,9335133486711153532949),(1476,563017029805056045),(1477,7382458423),(1478,8214638363598294908745372354052102),(1479,279804977871408416812245041188),(1480,14832083004),(1481,73752334255331463746527292),(1482,7859141737249454235781),(1483,9003024538846994514068),(1484,7382687766),(1485,563003285574426644),(1486,901258132033129809412350246956),(1487,67077591801911),(1488,47833453699093),(1489,1031445275242807444),(1490,9261364524271848161428),(1491,936844941103079560),(1492,1153045214430691535),(1493,139100570427539),(1494,307041169708493863709477290060),(1495,1130507972356915350),(1496,1153054010859290837),(1497,436896998047211552),(1498,139104395829441),(1499,9445602264933595553961),(1500,136348636741648),(1501,454899300049461268),(1502,508967235126427693),(1503,9334921796642577686697),(1504,15053020599040051159118),(1505,454892702778163205),(1506,75566940623003356736667826),(1507,1153060606586691772),(1509,5839044627),(1510,16644874360),(1512,83017490423861),(1513,33539064520742),(1514,47832446959624),(1515,9445818456959444811989),(1516,3099395315890183536646),(1517,5839142931),(1518,132506252386497),(1519,33551602663466231138934790),(1520,139102449369175),(1521,110016824881920225047052356),(1522,14647264289761727758386),(1523,14905478176593488068652),(1524,869295344739205270),(1525,53332421533776),(1526,62127776063527),(1527,7583981647),(1528,1139534415213011140),(1529,307043285955912527111399260236),(1530,62871263900931769836355724),(1531,60477300727830),(1532,16845250663),(1533,46733271195701),(1534,262473816103792862365304913926),(1535,6510190624),(1536,959359089606967428),(1537,3763342978061292322820),(1538,1571814550109012044),(1539,32038674249289996760563716),(1540,981897982156111924),(1541,32038674285319895036256262),(1542,1008926177124515936),(1543,495452587550883862),(1544,56628540252207),(1545,130306893258900),(1546,32040076413534074370113612),(1547,30225359338372845508116486),(1548,309517049787042102961261436981),(1549,9002857885317668872356),(1550,8117540287063663362181),(1551,5839142919),(1552,47832917008437),(1553,74357719596934552016576681),(1554,15089900570890291265540),(1555,2150190451166623618253540068524053),(1556,563003285440184340),(1557,55528894382085),(1558,32040297760945562395926534),(1559,1112492474403037317),(1560,7342691439533838475398),(1561,46732801130504),(1562,62129319895062),(1563,609136019573626447386241253544),(1564,1002763472118932483977706586188),(1565,14905446628855973773344),(1566,62128917282833),(1567,68723436593188),(1568,8214655695968102810119770835918924),(1569,8188125263),(1570,9076811516241478312086),(1571,9076653869361651949734),(1572,55531914371117),(1574,123709488275664),(1575,15089914069593136472110),(1576,120958896783493),(1577,9076901570639759335590),(1578,53330676531248),(1579,68726725238869),(1580,1643872141999194156),(1582,74356059178275094828253334),(1583,633901773675297423283573186764),(1584,7382507579),(1585,62128246104143),(1586,8302034753247350743185),(1587,7181320242),(1588,9335178535360133824705),(1589,16174612582),(1590,5839167543),(1591,224855966539780),(1592,68726724976693),(1593,62129655373895),(1594,1837536275046449228),(1595,1139532216055480488),(1596,139102718173331),(1598,7583809583),(1599,499771),(1600,127005875118215),(1601,1139514621787897910),(1602,9335174021313602265271),(1603,633901773564567414845756317716),(1604,1157564208629153856),(1605,1153060607929073880),(1606,1107989974287311011),(1607,5192923329947298464133601450803345),(1609,855785096552431751),(1610,1035947774888738918),(1611,279805280065956296231785381892),(1612,7969930297429825233041),(1614,1107986675685154966),(1615,53332153065504),(1616,97314363261008),(1617,119860593524904),(1618,67623992074276),(1620,14905446628856040955950),(1621,8412539539365485903972),(1624,1098979476296196244),(1625,56631627382820),(1626,1080962874132307989),(1627,5132068673496845767985538316533905),(1629,15369404468),(1631,563012082606833700),(1632,792729751416569992),(1633,17593662578695),(1634,9335043388883439091857),(1636,1031427681043259561),(1638,105015642783906),(1639,10847149441632870776838),(1640,9445872482560169549986),(1643,1126034609769251003),(1646,98967388815412),(1647,138549807513702),(1649,454899300049502253),(1651,936844939492425864),(1653,1324114369768120326),(1659,130298906689572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c3a2c0930289 0x5141e380ae918b 0x6445d743c78126 0x22c6195862d1162) (w 0x2eba14bc2970ed5 0x22c631688b102b6 0x8d40ae815b0515 0xc1411ac5f91162)) (q (w 0x174c5a148b181ce 0x192425685e70c5a 0x2d0e024838a9643 0x2c8415b884704b1) (w 0x22c41828235161a 0x1d7c2f384ad0c92 0x1d840f18be1052e 0x81c5fe41e38a52))) (q (q (w 0x18c401c8ba4846b 0x12b406f83b50262 0xa5e10587a48073 0x2f0c32e8c7d0d35) (w 0x3ac5dd82b9127a 0x8d418b48b181de 0x4ca11ac0ef1162 0x32a45fe413380fe)) (q (w 0xbdc1888bfc9163 0x43c07583c09643 0xf0612c8bc30622 0xa5e18c82970639) (w 0x2f26209860b08f9 0x9445e7c0210a05 0xf0433181150b76 0xbdc3d28b2117fa)))) (q (q (q (w 0x28242e98af88783 0x6a46544af98ada 0x198c452c8a5052e 0x316e11c82589897) (w 0xbb428e85d916f1 0x2e6441b83570afa 0x31ee2fc844d08a2 0x20dc2be898f0895)) (q (w 0x1054601498f8c7a 0x105463386969923 0xa940c28c030d1a 0x7bc00f856903a2) (w 0x308413c8bd50f92 0x15a6078823710de 0x78c28785290ebe 0x253e06c894e83c7))) (q (q (w 0x2dd25eac0d90fa5 0xbec6484c6787e6 0x3c45c28b73089a 0x326e0e5831c9923) (w 0x1142653c2bf04ba 0x12ec42c4cad809e 0x11b45a948598bce 0x180c55683da96a7)) (q (w 0x180c54885d10baa 0x2a462568bb08ba3 0x1cf43b0873b0ae9 0x12b45eb45758baa) (w 0x6440738c7a955b 0x1cf43b082d711ae 0x12b45358bd785d6 0x2f5c3164caf818a))))) (q (q (q (q (w 0x15d625685e70aea 0xe5c00980170661 0x32ba1a8c35506a2 0x2f5c45d43558aea) (w 0x2ab426384c11946 0x2ab60c88a128aeb 0x78c151857506a9 0xc721aac5290ed6)) (q (w 0x51c1068521160e 0x8363f186c30e4e 0xadc20684dd0e4d 0x17445ba864b14d6) (w 0x1f8c10684c70982 0x14940c580350e8e 0x1f643d784b50ece 0x31401a83550f32))) (q (q (w 0x3104452420d83c6 0xd560a58bff14da 0x17444c8830b10b1 0x143c1aa8774881b) (w 0x15d60a584d71206 0x110c07b834d0661 0x64442c85d316de 0x12ec2f3840d032a)) (q (w 0x103606285750e86 0x52c481835509ad 0x10343ca87a706ab 0xbac46b440d8a1e) (w 0x174463d862d01ce 0x15d60ad8aac85d7 0xbaa361c14b0631 0x12ec3b082eb8aea)))) (q (q (q (w 0x14a4151840d0bce 0x24e2206c20d03c6 0x18bc2b781c7199a 0x170c2e4873b05ae) (w 0x121429282a305d6 0x52c1aa87e309aa 0x10343cc87af0e8e 0x8362878035041a)) (q (w 0x33407781071895 0x257446942eb818e 0x143c02181950716 0x1cf43bf440d8816) (w 0xee42064575818a 0xd1420d85750026 0x314236843d1682 0x195425a80c7019a))) (q (q (w 0x8343b082a303c6 0x2e9c4d0440d8a52 0x1c9c0edc40503b6 0x434452866300ce) (w 0x31c06680c500ca 0x15d63a387df096a 0x51c393807903b5 0x12d406285750226)) (q (w 0x1f8c3ef82eb0e8e 0x1ebc3b381e3006a 0x83401a8655081a 0x1914292876a83b7) (w 0x2d0a0edc20d03b6 0x4242288b99077e 0x1952175c0c7019a 0x8340ed84cf0a46)))))) (q (q (q (q (q (w 0x3bc0838c9683b7 0x1aba106c0c7019a 0xb8c25d862d0ba6 0x78c0ed85e7018a) (w 0x1d9c3a389ba881b 0xd4206879905c6 0x4d45f4440d83b6 0x1dac3a5818b0526)) (q (w 0x1f643ce82e30976 0x19240f180c5006a 0x9c209ac1db081a 0x27044c88b3d1826) (w 0xb8c0c582930ba2 0x1c722bac5f90976 0x52422188b5086a 0x113408980430816))) (q (q (w 0x1dd410682eb06f2 0x31c06680c50e7a 0x143c2ba84bb0bce 0x15d61718647018a) (w 0x110c45a84350e41 0x44c021840b0292 0x8341758379089a 0x12ec2ba87410f4e)) (q (w 0x31428785e705c6 0x83632380c7019a 0x4c403f811b0df9 0x274c3b342eb825a) (w 0xd409a820d0f32 0x4d60ed840d03c6 0x4d40edc5290ebd 0x300c0278394826b)))) (q (q (q (w 0x3c4610827905f6 0x83606380cd046e 0x4d40f181db0a1e 0x2dcc6568c90826b) (w 0x149c09a41e381e2 0xde629d875e826b 0x8c2090c121002d 0x103600a800d0022)) (q (w 0xd421ac5290ecd 0x129425b8c088aeb 0x1abe209844c8ba3 0x2aa42cc3cb00c5) (w 0x15bc4cb48d3811a 0x235e316862f0c22 0x179c252841b0875 0x179c25d88d692bb))) (q (q (w 0x17342ed828291af 0x235e17188d69323 0xf1c09e84810289 0xa6419344818122) (w 0xa643ba49978452 0xa640b782629343 0x265c446823f0baa 0x223616e82290532)) (q (w 0x57c1cb841b0bb9 0x183c560499782ba 0x180428488ea9377 0x10ea14dc2dd0536) (w 0x31464345098ba6 0x25a2300c5e70886 0xa6413148eb9396 0x25a60ac815d05ba))))) (q (q (q (q (w 0x2ea2386c68f0e19 0x1f1a4e9c4ad08da 0xdb428e49bb9376 0xd020c9c5930326) (w 0x166c2d8436d8d92 0x166e1f88b468b27 0x4c2d8c3970669 0x31e440585d30c96)) (q (w 0xd46256835116ca 0x192e1f884c709d1 0x16f4405cce31815 0x2c1e39e88d6955b) (w 0x1d8a5a1c0690ccd 0x94c52d4b07960e 0x94e18e8bfd1486 0x944317855114b5))) (q (q (w 0x16fc0268253056e 0x104c305844b089a 0x185c2778adf175a 0x135c5378a6d006a) (w 0x148c3b78bff09aa 0x1cf42f38a1303ce 0x94625d814b0b3a 0x2c1c128819f0ebd)) (q (w 0x1802128c76b0eda 0x180657e85d30696 0x179c427825f0885 0x174c2b5875f0696) (w 0x12ec300889515fa 0xb8c3b1425184a2 0x1dbc0cf813484bf 0x179c316860312ce)))) (q (q (q (w 0x94412f84bb0eea 0x168c4f186d4833f 0x1dd412fc31d052e 0x29b426b8bff1766) (w 0x9440cf82b70296 0x104c026844a8ad7 0x18a43d2889d171a 0xf6c0c881c70392)) (q (w 0xbb42be876f0ec2 0x18ec31b896710fa 0x14bc2ea86030c22 0x29345d9862d0b8a) (w 0x135426b8bff090a 0x52c53787710e7a 0x67c2b585e70eea 0xba4430419184a2))) (q (q (w 0x22cc50a8966833f 0xf6e3018a7884a3 0x14be4b385b5111d 0x14262f385090c59) (w 0x1cfa0c9c1930025 0xf6c4df456b9576 0x6443b543db92ce 0x60c34886bc8323)) (q (w 0xd6c0f780f104a2 0x108c4b988b31732 0x24c459e45a38afe 0x38409883b503be) (w 0xb8c2d1876f026a 0x1d8c32387750976 0x1db426781910bce 0x175641a83e68b8b))))))) (q (q (q (q (q (q (w 0x52c65486e90cc6 0x113407588d105ee 0x6c1c546018826 0x7440ea817b14b6) (w 0x28040708a3f0392 0x17f415b86010ebe 0x2ecc537830d0ee2 0x234417b814b09ae)) (q (w 0x1134075844b009a 0x29820bdc76d0826 0x4d4084876f17b2 0x1dc401a824f17fa) (w 0x841c541098296 0x5842828a5b17b2 0x1d7c17480e1147e 0x5ec18e8a430212))) (q (q (w 0x167418685fd0bce 0x13446882f714de 0x104c22680eb0896 0x2ffc26b8bb3175a) (w 0x171448187710296 0x4263b68617006a 0x5ee50889b30ded 0x6442fe830d0ca9)) (q (w 0xfec4ed438b899e 0xc3408486548c03 0x133c0c885fd0b8a 0x126e602849a8213) (w 0xed625d83b51679 0x17162c0835910b9 0x22f445981ef04a1 0x1d84553813484a3)))) (q (q (q (w 0x11344b380f10ede 0x135c5d684130c16 0xd430b8c9f09aa 0x64432387750ee2) (w 0x18a65ff8763099e 0x1a4631b81f50481 0xf4a41ac5b5106e 0x191c3ba484f83f6)) (q (w 0x133c0c888618ec6 0xfec1f78ca28323 0x4c07383c6911f 0x106c1838217089a) (w 0x179c2218cc50816 0x39c42c43c78976 0x22cc5cc817d05da 0x4d43b7857f117a))) (q (q (w 0x1bc04683c701c2 0x253c59388f50dee 0x1cf40a482e30e3a 0x6441a584cf088e) (w 0x1d8c25d86290212 0xf1e29687748323 0xe2c0c841098212 0x26da084c1090b3a)) (q (w 0x64612185cb139a 0x278a1c5c5390211 0x150c58046298afe 0x2e9c4e548598a82) (w 0x3340638666912b 0x2236323888c9263 0x144c41a870d0309 0x13c2268b99077e))))) (q (q (q (q (w 0xeca386c0f108a2 0x1b4434949cd81c2 0x2fbc4b384b093b7 0x7bc02785b50e1a) (w 0x2e145b98451089a 0xa3c1b944b181e2 0x1054066866a8e1b 0xd6c226810f0226)) (q (w 0x3345344a1588a2 0x1354226810f0826 0x1b9c2ea4a4397fe 0xbf435c86bd0cb6) (w 0x3bc07585bf0472 0x113422581f50a22 0x104c23d88d113c6 0x13545ff8c9f175a))) (q (q (w 0x185c01a8a6d09ae 0x278c35645d58962 0xf5c128857f0d72 0x29b426b8bff0baa) (w 0x14bc3c745d58962 0x1dec3be82930716 0x175625881090baa 0x1e418288950649)) (q (w 0x205c486872f044e 0xa4c26b83d50716 0x17543d087b70ea2 0x175609a84b10212) (w 0x11441ec80491485 0x1b9e26b8a150226 0x16e42098adf1759 0x12420a80d4912b)))) (q (q (q (w 0x43c2268451003a 0x5a45e740d58226 0x297c5f14a15929a 0x285433386c90e12) (w 0x14cc406470989de 0x3bc07587090716 0x2ffc0848a6d0dce 0x1b9e30b803509ae)) (q (w 0x1c265d6847b12cd 0x185c44a882f0dce 0x135426b8bff006a 0x2b941f346e794da) (w 0x1a6452986e51892 0xc3c1ed46998b7e 0x167412f88b30caa 0x29b43738c9f19ba))) (q (q (w 0x42426785fd0bce 0x12145ff84d7061a 0x90212fc5d509aa 0x2eb446889e305ee) (w 0x327c1aa8c390e22 0x2ffc12f88130f12 0x185c2ea84d709aa 0x802120c135006a)) (q (w 0x1e9a04bc591012e 0x179c3a08795111a 0x80612084b10212 0x13bc0c88cf70c61) (w 0x36c0b0880d0e06 0x2efc4a08a631992 0xe2c3de82dd14ba 0xa3c2f384d5090a)))))) (q (q (q (q (q (w 0x80444281091676 0xdca0c8c2410c2e 0x12c408487950532 0x14bc0c842018482) (w 0x9041008109051e 0x144434c879e8323 0x278c465844b05ee 0xba4209847b11a2)) (q (w 0x327c5378bad01c2 0x12145ff84d70962 0x29b406a80eb09aa 0x424120824f0322) (w 0xa02100c617006a 0x1b0c17688c90a16 0x18c212fc28f056e 0x5bc4db862d0b5a))) (q (q (w 0xa3c12f89191576 0xc3426785fd0bce 0x80464f870884bf 0x35424280e704be) (w 0x29b426b84d517fe 0x42401a86170322 0x141206ac241049e 0x4220c8c01f0042)) (q (w 0x35425887a10a52 0x35608482410e1a 0x4d43d0857f138d 0x19641ea829914ca) (w 0x23411f80af064a 0x89c38a86ed00da 0x1c8425d88f5129e 0x185c3a087951906)))) (q (q (q (w 0x52c25881090bce 0x1cd2100c0d50292 0xb8c46782930736 0x16bc55242418526) (w 0x1bfc5718ae10dda 0x331450980df01b2 0x1ef425d822b11ca 0x179c12087430e46)) (q (w 0x3540a4814b0212 0xa4c29742418402 0x1af40258b6a84bf 0x94445e8b99147a) (w 0x195425d857f07b6 0x179c120859d04be 0x12c408484cf0bfa 0x90610080d50296))) (q (q (w 0x1cbc17182930735 0x42409a82410f6e 0x80406a81490296 0x35608482010e1a) (w 0x20f2084cab11955 0xa3c0c3818914fa 0x3543b542019676 0x12b42f38af88483)) (q (w 0x1384651425188da 0x100c12886450b36 0x94612084ad08da 0x1e9437187cd07c9) (w 0x155c2aa86d50d5a 0x14f212fc5a70b52 0x1d7a1aac2510bfa 0x261428686311046))))) (q (q (q (q (w 0xe2e06285d70ba6 0xe2c2b98b571945 0xd2c58c8b5312ba 0x1dac256846d06aa) (w 0xa2a1aac0d50bce 0x14e41aa438b81fa 0x1fe42d188008737 0x26ea1edc39b01aa)) (q (w 0x179c4c18ba90b46 0x11ee324846d095a 0x2ea44bf8983150d 0x12b4324846d08f6) (w 0x1ed21edc39b07b6 0xe6c1ed87bd0b46 0x11ee0e589be87b7 0xd6c5778b8f1816))) (q (q (w 0x108c2e2897313c6 0x13bc3d387a30afe 0x2bbc10589be8963 0x25cc4f1835b1816) (w 0xbc42bf84230b8a 0x22bc4fe44e185ee 0x202a285c0f105ea 0x217431b835b0b6e)) (q (w 0x144617b82f112e6 0x11442258a771559 0x3ac603453d8a26 0x23642c58ce314ee) (w 0x166e31e8a6f127a 0x168e1f683f9001d 0x166e49e8c2b0b35 0x17fa2d6c30b16f5)))) (q (q (q (w 0x1134423841519c6 0x296c1d182528b5f 0x22c40b281070a06 0x198c2df87a51952) (w 0xd6c2d780eb0892 0x144431a853d0a32 0xbc4277850b14da 0x334590425385ee)) (q (w 0x29b42cd4449942a 0x3bc1ad84508a23 0x166e20a8bda8a7b 0x2074129853d0891) (w 0x29b4270425389de 0x185c288850b04a6 0x1c0c06d877e84a7 0x1e3c1478b3b1562))) (q (q (w 0x1bc2224c8010eb2 0x2cec1408ab101ee 0x13843c5833d051e 0xbc417b84b10892) (w 0xcf628580d505da 0x11263d3870d0f1d 0x151c12f8a5910a9 0x278c4b98a9506b6)) (q (w 0x15fc2e284231082 0x354129833d0892 0x302c45e42538a16 0x142c404831d0416) (w 0x97e17b82f1101a 0x165405683cf024d 0x8544ca809107aa 0x51c189872d0b52)))))))) (q (q (q (q (q (q (q (w 0xadc16b818704be 0x15fc285879f0e9a 0x1e5a093c2ed101a 0x82c12e8115003e) (w 0x15444df830f0626 0xbdc1da8b3d018a 0x1bec0c480fd175e 0x179c0938039129e)) (q (w 0x142c3cf880d1012 0xe6c12987f9095a 0xbb406a835507b6 0x20342bf86191166) (w 0xe6c1ed835504a6 0x16b408482808073 0x1e1c52a8b3b0402 0x94c3a6879f0072))) (q (q (w 0x179c1ed839b0a16 0xe61aa853306aa 0x82c15f80b3137d 0x42610685688167) (w 0x1d44084858f0f41 0x49c15a8788824f 0xe406a87fb06aa 0x8063228a90824f)) (q (w 0x2bec20d83450025 0x94e236877f116a 0x204c0878b2111b1 0x3ac1e0425f8086) (w 0x1c5c021825f046a 0x94c06280df1776 0x205c2368b5718f2 0x12b43a888130402)))) (q (q (q (w 0x1edc40380d50ff6 0x94a093c039024e 0x1e2423680e116ae 0x1fec2568751024e) (w 0xd5201cc0d50072 0x90201cc0390a66 0xe206ac0390a52 0x4d401c41278a52)) (q (w 0x18c44de8268846b 0x1dfc0c982d48483 0x175c20d83450482 0x2bec2e685d30bb6) (w 0x11b425685e71682 0x9060ca838a8327 0x944070873d0325 0x49c06a82350072))) (q (q (w 0xa3c2fc8c4681ab 0x147c06a41278316 0x191c3df40398072 0xbe431d40d58c7e) (w 0x14a43b841938c1a 0x123c31242359026 0xd7c40a86d284a3 0xe0428a8517009e)) (q (w 0x8d42a285430362 0x1e2c57687b884a7 0xb5632784e684bf 0x10ba189c5c708b1) (w 0x127c271433d899a 0x131c63243558982 0x131c1e484e28717 0xed6327854a8737))))) (q (q (q (q (w 0x335a1e0c9dd04f1 0x173c49c43c98b86 0xb3455c43db8b96 0xb3616c897d1352) (w 0x1ec216cc4a109c9 0x2322224c7af0072 0x57c2ee44a18526 0xb8431744b182ba)) (q (w 0x192423482d8899b 0xd43c144e1897e 0x1704629450b8f02 0x152e01c87668a23) (w 0xd437e4595806a 0x33443b445ad8072 0x138627086490e92 0x16be3ad8cd10eed))) (q (q (w 0x27042eaccd10ecd 0x17d414a887108de 0xd414ac6490b5e 0x33442ca446f89c2) (w 0xd423780390e8e 0x1752237c64909c2 0xe414a44e18c92 0x32143ad429589c2)) (q (w 0xa5614a87470072 0xe5a270c36308b1 0x12b41718bc71752 0x1d243a3846517e2) (w 0x25b419845958c92 0x2d9c5a48aa1152e 0x11bc20c846517e2 0xa542ca87670ed2)))) (q (q (q (w 0x1d242c7446588de 0x19242ca832e8b5f 0xa56232829508de 0x163c232c10111b9) (w 0xd42d7829304da 0xd43b4458f852a 0xa562c782950b2b 0x1386261846909c1)) (q (w 0x16be23484c315e1 0x11bc32489831946 0xa5614a84690b1e 0x2dd2237c5950ecd) (w 0x2fc22c7ca9d006a 0x4c00b83970662 0x16561ff8b8316ea 0x322a189c5c10625))) (q (q (w 0x17563248469098a 0x43a2ebc5cb13d1 0x140200ec113003a 0x27ac40e416782ce) (w 0x45402289ae8bff 0x219a31fcaeb021e 0xb445b64659860a 0x12428c42d18c22)) (q (w 0x1a6653b8113008e 0x81e10282071489 0x1af62f780e11155 0x301a372ca570635) (w 0x74089823d008e 0x27d4372827704f6 0x173c2ed8458803b 0x1e6c01a87988dcb)))))) (q (q (q (q (q (w 0x1c2600387b08dcf 0x90c2f4873b16f5 0x279a093c127051e 0x3dc37e470d87ba) (w 0xe43ec471181fa 0xe4285477f806a 0x1b3c34d450b8f06 0x26fc63981cb06be)) (q (w 0x56c4d3478394b6 0x14ec3ad47a382be 0x5400680110dee 0x3400a86f69017) (w 0x179c25848138022 0xe9460a48158832 0x20f617a8bf69047 0x1e8a423c5290ded))) (q (q (w 0x121431347a386ca 0x211c3a84855887a 0x219e29c86f690bb 0x215619c84fd10a9) (w 0x1bda438c4cb072d 0x15cc28648858a66 0x17940af8159068e 0x15ce20f8396868f)) (q (w 0x10ba446c4b316a1 0xb2244ac0cb0822 0x132443848ab8d6e 0x22be29d86f690e3) (w 0x22c6008800d002a 0x15aa465c4ab1301 0x233e39f82dd0bd2 0x14741b5857311fd)))) (q (q (q (w 0x56c008800d002a 0x384133436b82be 0x1c522b9c15902ba 0x57400a82f51526) (w 0xbb40ad8011001a 0x239614986f691b3 0x1a5c47fc6a3041d 0x16ac2d281ed1283)) (q (w 0x2aaa4c0c553057a 0x621e7c7a3079e 0x165c43883d31696 0x6fc2ce8363079e) (w 0x342d6870f1692 0x1c921e7c011002a 0x1c5415b896f0f92 0x15e432a85fb0c62))) (q (q (w 0x2c543e38815018a 0xe5c252860f1406 0x16745a485e7079e 0x185c26781bf0372) (w 0x343e985ad0e1e 0x1c3a1e7c011002a 0x5400685ad11de 0x52410748158022)) (q (w 0x2b7c35185a90296 0x155c577869707ae 0x183430587530f06 0x145402788b31292) (w 0x22f42bf86370b66 0x1b6440f888090e3 0xee41af86cf0da6 0x21c43a68347072e))))) (q (q (q (q (w 0x16d43058515009e 0x1d4c31b88bd0b66 0x3400a80110b5a 0x1cfa1a3c8150afe) (w 0x57406280d116e2 0x34442481582b2 0x1452438c011002a 0x1d32440c51715aa)) (q (w 0x17a439f487190e2 0x217240ac0d1102a 0x1f4c1e78747068e 0xd1e0088015001a) (w 0x56439e82991579 0x1a841b643cf818a 0x189c547848f0922 0x2a040f5820b0056))) (q (q (w 0x1bfc0a586c3063a 0x540068753079e 0xd1c3ae85530022 0x19840a582f286db) (w 0xa3c34286ff0e2a 0x1cf40b586090532 0x33c51881d10c42 0x9a42f78747091e)) (q (w 0x1cfc1b682b704c2 0x3143a9815902ba 0x154c0088015001a 0x11321b6c3470eba) (w 0x119c364874918de 0xce42dc843d0682 0x141428084850922 0x5400686fd12f2)))) (q (q (q (w 0x307c3a443cf8022 0x21542da8a7108ce 0x954540898d0c4e 0x33406386fd079e) (w 0x1d742a9836d01a2 0x4400a800d068e 0x1224562436d818a 0x20bc6128383079f)) (q (w 0xe641d88ba30816 0x1c5c28685510af6 0x147c2f5834b0e92 0x33406386fd166e) (w 0x3400a81b901a2 0x1d4c0af81590022 0x6f20dcc0c50eba 0x57c1a5850d0aa2))) (q (q (w 0x17b413482b70eba 0x24ba1d8c15902ba 0xec43a3848f0eca 0x1cfc2f68269056e) (w 0x3141b6874d0372 0x57c0ac815d0b3a 0x9620afc3470eba 0xa020dcc5b70c3a)) (q (w 0x2da414787171346 0x4400680150e2a 0xbb40e1436d82b6 0x1c541b68b630e4a) (w 0x19ac07580e90e1e 0x39c02281910d66 0x5740a5810f022a 0x57c438855302b6))))))) (q (q (q (q (q (q (w 0x5400683470eba 0x1a7a0e1c8130022 0x59415e836d8b06 0x1c5c43787c909de) (w 0xa4c29487250e2a 0x89c33881a70532 0x56c0ac801900d6 0x57c1a3875d0ea6)) (q (w 0x4400a800d10e2 0x1940e187431026 0x3a403e87148763 0x44006801501ce) (w 0xec40a4810e8af7 0x70c3a1857b000a 0x15ec088815f1026 0x70c3a1881302be))) (q (q (w 0x1244e2840c8af7 0x4440a4866b008e 0x24341d8440d821e 0x15ec20680450216) (w 0x42e0af88711026 0x21bc277816506d9 0x14a4392871718e2 0x3b40d386630532)) (q (w 0x6438a8079044e 0x42c08a814900fa 0x56c0ac840d01ce 0x57c43885530ea6) (w 0x5400683470eba 0x70c3a188130022 0x8dc5e1410b8af6 0x89c0d382990e4a)))) (q (q (q (w 0x1f400c871500f2 0x44408a80e70292 0x70c3a1810b0322 0x57c43885531026) (w 0x3400a83470eba 0x14ec0ad81590022 0x4400680150dee 0x5a44b08bc280fb)) (q (w 0x57e2e989968217 0x1e8a0e1c2990ded 0x170427081bf0b32 0x127c27241bf8b8e) (w 0xdb60e1856a868f 0x238c24284c50ee5 0x167418686170ca6 0xec6458807d0e96))) (q (q (w 0x1d341b6c5ed06d9 0xec43a182db145e 0x4400a800d049e 0xec415b836c8763) (w 0x4400a800d049e 0x103629982a086db 0x10342bdcc1b0ded 0x5642f6856b06da)) (q (w 0x5400688b1049e 0xdb61d882b70022 0x3b40748191180d 0x1d4c087811505e6) (w 0x16ac1ea895e85e7 0x1f43a582f3062a 0x249c24282c30576 0xa3c38a42f38aa6))))) (q (q (q (q (w 0x5437f873d05e6 0x23f218ac011001a 0x6fc3a8440d8856 0x16742068a61037f) (w 0x9a42a9807d0e96 0x5640ae8315018a 0x3400a86fb056e 0x119438a43158022)) (q (w 0xc5413080c505e6 0x1bec15b81590dfe 0xbce0088015001a 0x16742b58af5037d) (w 0x1f43a582b7049e 0x3400a82f30386 0x1d1c1d8836d0022 0x544b486f6837f))) (q (q (w 0x70e2f48011001a 0x68c04183ff0161 0x1d442be836b034a 0x1d2c30188410c72) (w 0x115c4ce41a380fa 0x101403c843109c6 0x68c258840b08d2 0x1d2c3ae84b50e8e)) (q (w 0x22cc38b41a380fa 0x640d181a58bee 0x1c5415082f50f9a 0x22c43a3875d102a) (w 0x4400680150dfe 0xba42b581c30af6 0x5640df875d0bd2 0x4400a800d049e)))) (q (q (q (w 0x56425786bc82b3 0x57a0acc07d0e96 0x10f421f8b57068a 0x17bc07084af08da) (w 0x5643a480070dfa 0x3400a88b10fa6 0x57e03e874b0022 0x181417a890916b1)) (q (w 0x57c2e68b968347 0x1bf42f780e1095e 0x1d2c0ac8749000e 0x3445887d300fa) (w 0x307a0acc011002a 0x31c24a86630826 0x57e37780cd01a2 0x12142ce86530ea9))) (q (q (w 0x238c26e80190e96 0x1d7437f82c100fa 0x1f4c0ac87250b5a 0x4400a800d1162) (w 0x6fc0038746837f 0x5400688b10fa6 0x23945bc41bf8022 0x6fc0ad815d060a)) (q (w 0x6fe0088015001a 0x1c940df81090e29 0x3400a801102b2 0x16b43ae8af50ea2) (w 0x5400688b10fa6 0x2c4c60c41bf8022 0x1c943a9894b0387 0x4400a800d02b2)))))) (q (q (q (q (q (w 0x1d4c0e142f38c0a 0x5400681590e4a 0x44218ac6050022 0x3b413c836b808e) (w 0x10cc208802d02a2 0x3441798315085e 0x256c11b8839123a 0x340ac87250c0a)) (q (w 0x2c620a8c011002a 0x6fc38784af0832 0x1d2c0088015001a 0x2aac3a842f380fa) (w 0x1bec2a985a50afe 0x31341ea84c505e6 0x1f43a581510dfa 0x5400681bf0e1e))) (q (q (w 0x17543ae41518022 0x1c3c03e874b02a2 0x4400a800d037e 0x404182828a82a3) (w 0x5740a887150bf6 0x340df870f02b6 0x1c5a0a8c011002a 0xa8c290815b9596)) (q (w 0x4042fd88dd11b2 0x26340d1874d0e2a 0x1c3c37f86050582 0x5440ac8725037e) (w 0x4400a800d1162 0x101425a895e82b3 0x1d2c3e6815d8032 0x6fc38786ff00fa)))) (q (q (q (w 0x4400a800d02a2 0x1c5203ec1590eba 0x5417a88d90bf6 0x1bfc03e8011001a) (w 0x440df870f02a2 0x257a03ec015001a 0x51c0ae4151880a 0x11642fb815a82b3)) (q (w 0x1f419a833308d2 0x56626281590e02 0x5640adc14b1819 0x1f41c3838d0726) (w 0x17ec17a871482b3 0x118c262815a82bb 0xe4c17a87150202 0xcd41c3838d0666))) (q (q (w 0x5660ac815d00fa 0xcd4199846708bd 0x101464c415b80fa 0x18f44a38c0c82bb) (w 0x69423141bf898a 0x82c00e80e7037e 0xe4c37882f50636 0xcd41c3838d0666)) (q (w 0x308a0dfc15900fa 0x22cc31e87170afa 0x1bdc03e8333066e 0x26fc26d87168517) (w 0x1c940ea824313fe 0x72410588a5052e 0xf5c242889d0daa 0x135c26a89f90e02))))) (q (q (q (q (w 0x56c37e8ab5144a 0x118c2628c0d0caa 0xa2c17b82f10202 0xccc1c986f10b3a) (w 0x1f419a8387071a 0x17ec4578159061a 0x198a0acc1bf0e2a 0x23fa064c0c9019e)) (q (w 0x2b7c34b85a90292 0x1bec577855707ae 0x56e37b86f10a66 0x28342ea886d0e01) (w 0xe1c1c9838d02b2 0x211c38b857f00fa 0x82e2478864837f 0x1b64145c6cf1101))) (q (q (w 0xc562998a8685e7 0x13c37b815b0f06 0x16cc157860b0a2a 0x303445e896703de) (w 0xe341c986f1037e 0x564223807d070e 0x56642387170afe 0x56e0ac88330e01)) (q (w 0x1c52157c1590c75 0x17740be824304ea 0x1c5c2be85f70a3a 0xabc30188b30c7a) (w 0x56419a8333066e 0x56e03e815b0bd2 0x19ba0d2c1590349 0x161c499825903a2)))) (q (q (q (w 0x18f449e860d085e 0x1bc4068863b106e 0x23442b2815b0e4a 0xe1c1c681bf181a) (w 0x6fe0ac807d0726 0x23c438a81011511 0x1c5c2be851d02fa 0x56c459863d0e4a)) (q (w 0x6fc37e8333066e 0x56603e8159034a 0x117c07389590225 0x1a64075866a82b7) (w 0x6962778115021e 0x20411f86510655 0x2e9c113892b0162 0x26c0d2814b141a))) (q (q (w 0x1c5c0858c0d0b3a 0x1c042a986f70a52 0xe340ac8a9d0b5a 0x1f4c03e8393070e) (w 0x19ac06381a48137 0x298434c8a1517b2 0xf74294871709de 0x16b438085531696)) (q (w 0xe341c98159153a 0x135c37b807d070e 0xb140b28ca48217 0x260412b41a592b6) (w 0x25e428084d10b76 0x11320dfc1a50aa6 0x189c2da81b9020e 0x26a0dcc553131a))))))))) (q (q (q (q (q (q (q (q (w 0x260412a809b87aa 0x52c0d281bf0372 0x2d2c00c80790216 0x1f4c60685ad0e02) (w 0x2a74378847108da 0xe1c1c6839302b2 0x6fe21286f700fa 0x644c080790135)) (q (w 0x1bdc3788c0d1696 0xe4c1c3838d034a 0x1c5a04dc2c100fa 0x2860508529137e) (w 0x2842d2857f0461 0xcc4199815d0032 0x26438a40a180fa 0x284087883f01ce))) (q (q (w 0x1bdc1608a0d0136 0xe340ac8a9d0aa6 0x28603e8393070e 0x31405089231319) (w 0x10f42f085e70e02 0x14cc37d81bf0876 0x1bdc03e83350662 0x189c12a809a8143)) (q (w 0x1c042a984af12f2 0x17842f585e70df6 0x6e20aec0a1090a 0x30342fe810b0136) (w 0xe1c1c68159153a 0x14cc37d807d0726 0x14ec3e985ad0e02 0xe341c98159153a)))) (q (q (q (w 0x109437b807d070e 0xcc422084af018a 0x1f40ae80a1066a 0x26c0df83148137) (w 0x1f41c3838d0726 0x1bc40ab409b8dee 0xe341c98159153a 0x1bf437b807d070e)) (q (w 0x1214546409b8136 0x160c33040a18bde 0x306c0b587150d0a 0x18240168c49056e) (w 0x2984277862702c2 0x1c5c2a989791296 0x28429985290df6 0x1bf42f78701066a))) (q (q (w 0x14ec3e985ad0276 0xe340ac8a9d0662 0x1bc403e8393070e 0x26e37b809b0e4a) (w 0x17a050c4c300bd 0x1614436405f897e 0x4ee063865a8217 0x566277894915a5)) (q (w 0x576560800f0135 0x6961fb8b17002e 0x71a0dcc06f11a5 0x3a0dfcc5d0492) (w 0xff2118c4b9094e 0x73c18e42558956 0xe8c525427583aa 0xc5625f8b60855f))))) (q (q (q (q (w 0x15221b6c4a7087d 0x36c21f43a3895e 0x9721d8c5ef083a 0x3a1fec1cd0396) (w 0x1ab2206ca9706c6 0xbca22bc6cd0c52 0x1a6a179ca2515be 0x103422f428b8516)) (q (w 0x10645a48a4f0992 0x72c52d44658202 0x1e22258c557137e 0x136e1ab83650846) (w 0x148617c82fb058d 0x1c7a2a4c4571101 0x864495456b8292 0x275a2bdc8f712fa))) (q (q (w 0x4a22ccc2191396 0x17ec23145ad823a 0xf5426946098202 0x128c604461d890a) (w 0xea430e878507d6 0x148617a85208753 0x1a405280230229 0x159c2c68c588047)) (q (w 0x161c57740a59482 0x140c0e980a50aca 0x14e43af40a589fe 0x159e33b8ad88a07) (w 0x163626484cb1811 0x142a2ccc6470b31 0x1e4465d878709b6 0x674151461d86f2)))) (q (q (q (w 0x117c2ed82851526 0x40417685fb061a 0x1e44285861d0c7a 0x312414b462786f2) (w 0x277c1eb86a10daa 0x11a43c2814b09ae 0x2a243c086890c4e 0xbdc53787870f16)) (q (w 0x18dc30585b50b66 0x142c65d863d0202 0x302a14bc3790f22 0x14542588627809e) (w 0x16cc14b878912e6 0x18f431b8a6f05ee 0x32ec3c3878b04da 0xa5c117877a852f))) (q (q (w 0xa5c0ed87ca852f 0xea41d541db8b3a 0x2b240dc8334852f 0x116c2c6808307f6) (w 0x1cfc0a4871f09b6 0x142c2108cbb0f0e 0x28421d5c3790f22 0x32dc08e80e513a2)) (q (w 0x20c25e83fb025e 0x8fc4e889508cdf 0x24c09f8145023a 0x67c3378c0907de) (w 0xeac22981490e3e 0x1df42ce8cbb0e7e 0x10842e385d303b6 0x1e442858419083e)))))) (q (q (q (q (q (w 0x1fc30943ab86f2 0x19bc04d8c0900ea 0x32ec39f819f01fe 0x174c0ed877d0b3a) (w 0x106420f84210b8e 0x142c1d581490e3e 0x13541d5c3790f22 0x2df40c98be688a7)) (q (w 0x15e41dc81c90daa 0x107c2ce878b1812 0x1e042438cbb144a 0x174c318850b0832) (w 0xeac229848505c6 0x1e440ed877d0b8e 0x19bc38f41c986f2 0x174c2ce873f121a))) (q (q (w 0x106465d82e30842 0xde43c883ab0a16 0x7240ed877d0b8e 0xc7c22a82848393) (w 0x1d450883770646 0xf5465b80e5007a 0x1dec48684d70e3e 0x121431684db0392)) (q (w 0x1e1c1d582e308a6 0x76c3be859d1976 0x176c2e385d30b9a 0x1e4428584190842) (w 0xa5c4c4403d86f2 0xf43c284690c92 0x32ec28585d30b8e 0x1df42ce83790f22)))) (q (q (q (w 0x1754285403d83b6 0x76c3be83790f22 0x7264fc82f281cb 0xd24564856b02b5) (w 0xb8c25e89c682b7 0xe64277854907ae 0x16342e087890f96 0x1e2c22d845f10d6)) (q (w 0xf42ce850b088e 0x1e1c07287850c3a 0x1e440ed877d1976 0x32405d429786f2) (w 0x2b6c1bf8bef0cfe 0x13c13785490d3e 0x22cc3868b8b0b06 0x13bc21184b1181e))) (q (q (w 0x111c3c587890f96 0x1e1c07287850b3a 0x4043bd80e71976 0x3fc07c809b0036) (w 0xde43c8850b052e 0x11640ad858c8177 0x3e404d80bb0bee 0xf4285829701fe)) (q (w 0x1e4407287850c3a 0x174459440bb86f2 0x1c342a4809b0772 0x1e243e580f909de) (w 0x1634555845b10f6 0x2ec3c088991692 0x142c223878b0c3a 0xf42ce8cbb0f0e))))) (q (q (q (q (w 0xde43c880e50f0a 0x2fb430689408177 0xf5c62181490b52 0x145c38685490392) (w 0x111c3c587cb0962 0x119c3c081db0b3a 0x1e143c484ef0a16 0x1e4465d878701ca)) (q (w 0x2fd20adc0bb06f2 0x20c0978139023a 0x1c7c1fd819f097a 0x142c39f858d1696) (w 0x3943c281db0efa 0x302209cc3790f22 0xf240a1866f0126 0x274411f8611023a))) (q (q (w 0x167465d873f0442 0x118c07c84670efa 0xf40ad85f70272 0x52438f81db033e) (w 0x2ec072878511de 0x2ee1bc87910a16 0x23bc05d86011421 0x3943c281490e3e)) (q (w 0x118c07f80f90136 0xf40ad85f70272 0x2ee1bc87910a16 0x4c409483a91565) (w 0x243438f414380fe 0x194062819f0286 0x26c05d8113021e 0x118c07380ff01f2)))) (q (q (q (w 0x1e1401e81db0272 0x142c0ad85f701ca 0x56c1b283790f22 0xf61bc87910a16) (w 0xf601e85030f1d 0x170c2e4823f12ed 0x191c5c088eb0ade 0x1a4431d40bb85ae)) (q (w 0x4e60a5831c81cb 0xa94310842d10d9 0x50e302883311c6 0xa1a0adc14b0a9d) (w 0x67e2fd824b01f6 0x18140d58c7f1739 0x76e09189ec8357 0xbf2110c1d10a09))) (q (q (w 0x7d463f889d0586 0x1afc302863b10da 0x193c12a426f8daa 0x10ec618848284ab) (w 0xbce25383cc852f 0x740ad81cd0635 0x2b200ec14b05ea 0x24ac48d40ad811a)) (q (w 0x4ea10bc21713a2 0x33445c413b819a 0xfec0dc431b929a 0x274418088f2863f) (w 0xde601083408647 0xea633087050ac5 0xeae24e837b092d 0x1d621e4c09b0e05))))))) (q (q (q (q (q (q (w 0x130409f407d80fa 0x17e4120413f823e 0xf3608189ac8483 0x10b606b80dd0791) (w 0x114e3b480070ecd 0x11563f280350fe9 0x1166207848b0c0d 0x117e24f84ab1945)) (q (w 0x118e1b089db19d5 0x122e16e86490e35 0x1d2224bc5770999 0x41c18c449d800e) (w 0x9dc6758278899b 0xc5c0e7862289b7 0x7d443643178586 0x85c05845059066))) (q (q (w 0x15262fa8b048a17 0x228a2a7c5ef0ae5 0x13143c645638bde 0x76e12681da8ad7) (w 0x21da250c3030941 0x40432c457388da 0xb4618082d08aef 0xac202fc41f00bd)) (q (w 0x17ec54942b18b86 0xe7614a839c8af3 0x235a14dc5df0535 0xfcc2ca458d8c8e) (w 0xea62a083a887e7 0xb32231c04f08c5 0x6c410342cd8c9e 0x29b413742078412)))) (q (q (q (w 0x9be06c888a8413 0x139a12fc54104bd 0x2b922cac4a30982 0x46c0ae45c78586) (w 0x1c4c07245d1823e 0x74c47440e598ea 0x23f2300c2c5037a 0x1aac379855b092a)) (q (w 0x181e01a87da8ab7 0x45408980ed103d 0x21c2b883b68c3b 0x12d41748130810f) (w 0xa341388282876f 0x1efc38487ae8cb3 0xa9c15282768cdf 0xc7e041831e854f))) (q (q (w 0x194a344c081025d 0xfc65d484e307e2 0x1f72348c0d916a9 0x325235ec0350072) (w 0x14ec3b746bf87d6 0x1b0e3f686bd1032 0x1afc27146f1898a 0x1afe36184b511de)) (q (w 0x1afc26184bf1929 0x1bc444646bf8d86 0x11a436146bf8d7e 0xef443646bf8d7e) (w 0x1bc614c891e8d87 0x146a2a5c54b0ef1 0xd1a28dc1ef03ea 0x14ec3bc43478982))))) (q (q (q (q (w 0x1de441281568de7 0x1eaa37dc7e702af 0x51c59646ff8ad6 0x1c0e2578b308e03) (w 0x1c26121828f0f9d 0x120a389c88d0819 0x2c6238ac11f0946 0x1ce238bc41b093e)) (q (w 0x144c5cc471b8292 0x1de238fc0f1072a 0x20b2392c81b0a52 0x90c46d4739800e) (w 0x1d0e18d81e48e7f 0x18ea3a6c1931401 0x1d0c0e68a010556 0x22fc507801d01da))) (q (q (w 0x52c0ad82f513ea 0x50a00ec2f51066 0xd4c21e415b8912 0x326064869e8557) (w 0x2ec213ac2750379 0x20421b43538c9e 0x1d0e3e5886c886f 0x18823a8c46d0e05)) (q (w 0x1d6624884d3073e 0x26ca02cc64700b1 0x1d0a3b2c22d080e 0xf43c985030a52) (w 0x11a4389403d8ebe 0x16a40e789408a07 0x27408747138b4a 0x47456747438222)))) (q (q (q (w 0x71455c475f8252 0x8a416e85e90b32 0x260c4bf8a9c838b 0xf415a87688b33) (w 0x1dce5bb803c856b 0x245a3bdc2dd0079 0x1d744e6477d8742 0x3a456d475d8072)) (q (w 0x17c05080128f03 0x146168bca8143 0x181e01c8606800b 0x85e49582171981) (w 0x2df23c1c4a712a9 0x259a3c2c83717de 0x12ac15547878f76 0x14d429d87748557))) (q (q (w 0x1bee37d87f68f13 0x2142289c5130729 0x2d3c1e4478b81be 0x124c4b1886c8f1b) (w 0xb40828433081e 0x1a1c0cd80030002 0x247441c82bd0d36 0x8dc608860101a2)) (q (w 0xf245a787f2820b 0xaf456d894f082a 0x207412c8bc3056e 0x8dc257846d0e06) (w 0x1c562608714882b 0x238421f8ac10b86 0x16fc2058415018a 0x2d5c299880d09de)))))) (q (q (q (q (q (w 0x105611b846d095e 0x1804419875916f9 0x173c4f6478f8c0a 0x3e406c811b149e) (w 0x170456382308f23 0x1e441e4878b1662 0x1e2e233841910f6 0xf9a38fc71f0721)) (q (w 0x134c26a83e78292 0x1e3c34f84890dd2 0x10544008c430326 0x18146088601103a) (w 0x2b6c20885be882b 0x4145e182bd09de 0x10543f180d11072 0x20ac30086051822))) (q (q (w 0x41640b8237103a 0x1fca20ac2fb0e0d 0x2e1c3f18a030072 0x21bc48e8707818a) (w 0x20e438382588f27 0x31fc3534707846e 0x185c40e830d0f47 0x1e4c11b8817082a)) (q (w 0x1f8a383c8290e0e 0x4123c9c039006a 0x4163c487750e0e 0x1dd2383c2bd1469) (w 0x41608287bb8a52 0x1fcc3e5c0070fc5 0x1a9a3e6c46908da 0x9e413b82a703de)))) (q (q (q (w 0xb427e86c684ef 0x9e643789270866 0x2d5a363c7bb102d 0x12ac44547bb895e) (w 0x2c9401989d48f9f 0x181431282b704d2 0x10f4560848507d6 0xaac2ed840b0836)) (q (w 0x20ac0718853069a 0x1c3f185ef0f26 0xf2425783b08557 0xf400387e30556) (w 0xaae3c48829020a 0xdda1d8c0f908c1 0xfac1348a830066 0x103456083130dca))) (q (q (w 0x2552134c3c900fa 0x10b444682690946 0x1fcc4f784c505b6 0x9a6082803d0556) (w 0x1c3f187bb1581 0xaac24f8a068557 0x1c3f185ef0ae6 0xaac205844c8557)) (q (w 0x9a45a787f301e2 0x1e244148105007a 0x9a63c488290f9a 0x1e2441480070fe5) (w 0x1f41d987748557 0xf40708105007a 0xaae15587e3020a 0x2c423ddc07d0765))))) (q (q (q (q (w 0x18c439a83af0292 0x2b042f484bd063e 0x175c26584c90ca2 0x9ac1b3887b01fe) (w 0x314400807d085a 0xaac16d87750f76 0x1e241348105007a 0x9ae082803d1342)) (q (w 0xf64009831f0e69 0x2d0c5e043af8772 0x10c40e83af148a 0x23bc26b848d090e) (w 0x3a426a848f1056 0x8fa1d7c10f022a 0x52439a86f10dda 0xecc062842d075e))) (q (q (w 0x119c3f182db00fa 0xf4134880104d6 0x512082c2ab020a 0xfbc11f80130992) (w 0xc8c05480af0102 0x3fc037808d063e 0x5e403a804084d3 0x1f413483c9069e)) (q (w 0x4143ba417993de 0x9ae1498774820b 0x20a43c98b9b0e71 0x270c49583288557) (w 0x20a43c9807d0ca2 0xd3e23384648647 0xc9419682e10ca1 0x1fcc2fd81bf043a)))) (q (q (q (w 0x1dd4250807d0646 0x1f2a170c7a7060a 0x20a43ba8243172a 0xaae65a82aa8647) (w 0x1d7c49583211981 0xb3e167807500fe 0x19c3338aaf0705 0x2c7c0878113018e)) (q (w 0xb3c39a814907be 0xf415587e301be 0xc1440e807d0646 0x20a43c9882b0036) (w 0x3f407b87f30792 0x1e9c17080e70202 0xf4409e42ab9002 0x9ac15542cf8282))) (q (q (w 0x9ae08287a70f12 0xdda155c28d0079 0xf22030c06100aa 0x20ca170c10301f6) (w 0xf24125828505da 0x17ec1708a4906ce 0xa4c14a882b08d2 0xc942428b088643)) (q (w 0x48c05f8889087e 0x502091c41d00fa 0x11b409182cf15ce 0xa142e0841d0ae6) (w 0xa040c483c90496 0x1c3f182931056 0xa5419087f3060a 0xb3e0c385108247)))))))) (q (q (q (q (q (q (w 0x48c07e80f70791 0x1d443f141238eea 0xc8608087f3000e 0x48c190807d0131) (w 0x9ac3d388290eea 0x262204cc789020a 0x41623484030c9e 0x114a091c0070ed1)) (q (w 0xc86082826b8a72 0xc84191c4ab06a5 0x307429183708643 0x24201800f093e) (w 0x193c2368af308da 0xcb6068865e8013 0x414190800904d5 0x1c441a140098132))) (q (q (w 0xadc19582190446 0x131c16a84850c4a 0x193c2ca830516ea 0x1bec1da86050246) (w 0x1d1a111c403052a 0x2aa2111c223093a 0x1d5424283051226 0xccc1bb853900f6)) (q (w 0x1a7400b86050662 0x193c14a83970026 0x2bca03dc46d0806 0xa0216ac46d0c9e) (w 0x1ea029c05500a6 0xd4a03dc22305aa 0x264111807b093e 0xc54206407b8012)))) (q (q (q (w 0x17ec23480fb12da 0x17c23080128447 0x17e2fd84690206 0x17e02f822310cd) (w 0x17c111c5390e79 0x17e004809900f6 0x2d8c03083ad09d5 0x176c08184030c9e)) (q (w 0x164a030c4691542 0x9c41818ab90ae2 0x193c030807b85fe 0x1ea030c3850806) (w 0x2f742f8407b870a 0x14b430a84f30bba 0xe2414a81970382 0x108403d8a8b16c6))) (q (q (w 0x92c07d864f0806 0x88c2878061070e 0x1ec14282930bf6 0x1841c3824b01f6) (w 0x17ec201864f0a1e 0x14e463540618446 0x11b43e7406180c2 0x1fb400387dc80f7)) (q (w 0x184191826a8207 0x2643c4800900be 0x17e466803c8013 0xf2030cc711139) (w 0x74c12e41c1954e 0x2e6a125c2c5037a 0xf6c02e417782ee 0xb6c37a82191572))))) (q (q (q (q (w 0x17b455f805d860a 0xf4146826b8a3e 0x50c3a9805c84e3 0x24e202ec30d007a) (w 0xa3437a8ab90562 0x242c0a1c3050486 0x1742fc873b191a 0x26429c830504e2)) (q (w 0x17601e8243051a 0x2a9c16d87470285 0x174247803d0132 0xf429c828d04d6) (w 0x1d743bc405d8132 0x23340a1c7f70df6 0x1daa02ec03d00ba 0x2404c805d0a72))) (q (q (w 0xb740e28a9e80bb 0xa3402e88cf0c8e 0xe3202ec099007a 0x2ffc24d40318062) (w 0x9ae35e87ec838b 0xd3a138c77f0fd1 0x22a402c428d8bf6 0xac6439842e80b3)) (q (w 0x16618280590131 0x16216ac6070fd5 0x16604c822305c6 0x20ca16ec4910a99) (w 0x2fea17fc5050c36 0x31c60b43038572 0x253c04d432184b2 0x1a4404d432391ea)))) (q (q (q (w 0x10c5fe409b9662 0xd0e16186a08667 0x27821a7c3051925 0x12d4275437181ba) (w 0xeb62a987c4872f 0x11d2030c95b00c1 0x106c1b643af857e 0xed600785b086db)) (q (w 0x128c0aec01302b9 0x5721e8c4b31096 0xd43d8415d802e 0x4c1da43db8f5e) (w 0x11962358768876b 0x12f424b823f191d 0x12a425e815c88d7 0x129425b815c88eb))) (q (q (w 0x12862648c0c893b 0x2ca424180bf0661 0xa7401e40bf8876 0xcc650487c6853b) (w 0x2d1221dc4af0d21 0x59452d448385ea 0x12ec59844a98aae 0xfdc25f8ca28967)) (q (w 0x16bc23484eb09ca 0x179c14b843e896f 0x1e2214bc60f094a 0xb6c01e44f38b3a) (w 0x9543258ca28a9b 0xf442724255868e 0x19342398af309e6 0x11bc57a877887a3)))))) (q (q (q (q (w 0x149c3b783d1098a 0x328a1e8c4f30eea 0x2bcc1e883471196 0x317a1e8c64d08e6) (w 0x2bd43b745718712 0x13cc3ba85270ae7 0x16c62428b388b27 0x1de4232847117c1)) (q (w 0xc0449c44658b26 0x1dba122c2db048a 0x121426a430192ce 0x3a45a5866a8be3) (w 0x34441d811501da 0x165c0fd802e8c0f 0xf4c0498421066a 0x328c20684cb158e))) (q (q (w 0x9a4235888f0e7a 0x52438e82e311de 0x1cf40688bc30c0e 0x8dc1e8876b0eea) (w 0xa6c01e85490ec2 0x190c2ef84650be6 0x1db427985930ef2 0x12942b841fb8a4e)) (q (w 0xa6c5638ca28537 0x7ec3b384191692 0x177c23285f309e6 0x14c42c987790c86) (w 0x25741a5857083f7 0xb8c284434b8bbe 0x12741a58ca3068a 0x11bc232864309e6)))) (q (q (q (w 0xd2e2c9877903f6 0x177c2988bf90f8d 0x1de43ba85270ede 0x11bc32184f30976) (w 0xe142c9877903f6 0x20e401e41fb8696 0xf21a5c2b705b6 0xf540bd4385925a)) (q (w 0x11962e18ba487a3 0x3260bf81810191 0x1c3b3846d04a9 0x7ec3bb864f0ed2) (w 0x76c0e3417f820a 0x5ec4a8859112ae 0x1c74116809307a6 0x5fc3b5873d0292))) (q (q (w 0x30fa0c0c36307da 0x199c02e81ab02d2 0x1c7c29e876105fa 0xe0c42f86b90e0a) (w 0xc343b886ad0d56 0x18143ac88330b36 0x1c2a5850510da 0xbfa0d5c1fb0eee)) (q (w 0x2e2447180f10552 0x56c24486af1792 0x1c2a586050356 0x7ec3bb830d0ee2) (w 0x2b7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040297760950510332510227),(3,8120885333),(4,1013416031312355440),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,58280626364471),(17,360305563516649477),(23,936845489248256133),(24,7637681711578803675270),(26,16979255381),(28,139102516093015),(29,309517049787042102961060036652),(30,1474612),(32,7231862348606625349765),(41,855785096552194183),(43,999917878961578119),(44,139101174423664),(46,869295341517537332),(47,118210453495860),(48,20771662167918049804654354475398897710),(49,7305658333200229924999),(61,123709353992340),(62,1966243),(67,8892321549808993599661),(69,1216014784571498502),(74,837764099563708551),(75,8892262993116286804134),(76,16107708528),(77,9003002018649833783409),(80,74357239914028594649202823),(81,5476443726140886613743508215889926),(82,20605285544606018686839159444054982714),(86,936845489248239751),(89,4169428067157662908461),(90,155035032051733),(91,14905532223640260059189),(92,50583239319571),(93,9335137989766461898914),(94,3726688205987186515988),(95,340322912878049595222113151707322227269766),(96,136905372737758),(100,262474421304563426528397156373),(106,1157564208629350464),(114,15053047625586221629516),(121,47832917008403),(129,1035945576267456614),(130,132506252402881),(132,56080931938357),(133,8389533775),(140,508967238280519717),(144,9224371956932157210771),(145,117659019452501),(147,9335092933428417732770),(149,557139514170083251038339530885),(153,8301732974134400450693),(154,139103724535895),(155,277331515939669825596911108140),(156,53330676514864),(157,216057591799814),(159,123709756194958),(161,9298122889584891101305),(168,123709823836305),(169,32040223829836485148057604),(170,15369306214),(171,138546787311701),(172,463926291318824992),(173,7121199878768446595150),(174,131956026753228),(175,122407281429725955374882837),(179,486444291670253573),(181,1315079681447600132),(182,1315106069726666756),(186,101167217877125),(187,68725987008597),(188,72543998754043544361664657),(189,936845490791792785),(191,132506252222632),(192,72845971954537867108483105),(193,1324087980348203014),(194,1324114368627269638),(199,7010591510958125006983),(200,59380405968901),(201,483383),(203,1035923583082487942),(204,74356059200793093166407842),(205,10773348945742050795524),(207,968375087236694163),(208,1139543211977179343),(209,563012080190849079),(210,1080987620258488526),(217,4095641094161963606038),(218,37480611406061045989883948),(220,114358941220999),(222,8389492796),(223,609124836788429574634028155030),(224,117110941868084),(225,2535603291982109968518881091182645),(226,307041169856081330396772024352),(227,102266259734690),(228,2292184664061616232039470068310048),(235,869298094524063793),(236,8855301943827497287845),(238,9002839869819446468756),(239,125355601207437),(240,968379483134885942),(241,56080931938308),(242,262462935623810849065494691844),(248,67074370428967),(252,105015844151461),(253,16711688360),(254,9076626847213997645974),(256,139104395993301),(259,2271892346101135253292024875925553),(260,4612091385279905505334),(261,563012082607071317),(262,459414994439020565),(264,8892344059559383851170),(267,66498041373286456242569352),(272,486444289657118765),(273,1974435),(279,7382507575),(280,121510330744965),(281,563012082741026871),(282,876646),(287,106115691282594),(288,1040435979809603719),(290,137451907014837),(291,846777897163341971),(293,68723033874452),(296,563017030140862524),(297,7181353014),(298,77380144799408472895004840),(303,864790092891242603),(304,846777897163456660),(308,968380033629560967),(309,1139537163924217958),(311,990910679573176467),(312,1139533865389334624),(314,562985691576115232),(315,307041168638452087100130238486),(316,2535578526833688868107797263646740),(318,9113538349759926034565),(320,855785096552431766),(324,9076653869361651949718),(325,2231327530823468051520077376634924),(326,1139528917520408738),(330,139103321989303),(331,5131999341297973902823682334802054),(333,77380587606847829990662357),(334,136901614182452),(339,33539064520726),(341,106115288719412),(343,4021768548371941965830),(344,60479314239508),(345,138555311210687),(346,9335065928873888366644),(355,32038895677780574549164076),(358,8892344059559383834786),(359,9039760381214232797353),(360,1139516821147631763),(361,103915996954786),(362,1139536064412590180),(363,139100905914530),(364,9445872500154973249752),(366,37783027504065619404734508),(368,1080982120351064196),(373,66498742345049960996716628),(377,120410818642060),(383,4612163435176154021932),(384,126455112482929),(385,46733606740021),(393,1103503968993730758),(394,9076811514592278274198),(395,563017027993190445),(397,30240126795781),(399,13758505095),(400,3689619059859966492678),(401,8117526762516657520753),(406,50583239565348),(407,1153027619761234082),(408,42540427933790804778689811469167141074),(409,334275850867807531749907742740),(410,950348591616016516),(411,124804368744580),(414,414377898989232148),(417,123617277219031559224901678),(419,1153045214363582677),(421,106115556352055),(423,869295895434543239),(424,633901773121827541580049457358),(425,1085491220020109505),(426,1013430327178862800),(437,21441953300487),(438,1098998720098902164),(440,954862636805177428),(441,139102516609205),(442,1153045214564942041),(444,1459212463857246217),(449,1837526928123871308),(450,9002857885867223064628),(451,923326993851793540),(453,1013430876934627473),(454,932334193106534532),(456,5838921766),(457,986377388634980484),(458,5839044663),(459,1153060607929024720),(461,8302025743848468627606),(462,8301904128514037088368),(465,123709958037712),(468,37480832969673354212917292),(469,1567320846489067604),(470,563012082607030340),(471,2292187139941215088357317752078389),(472,123709488226451),(473,869294245227544724),(474,981900731069595794),(475,1139534412930777228),(480,1787959291991605252),(481,968383332164452484),(482,495443793135919174),(483,15369306224),(484,131951194325124),(485,8265105224756295286926),(486,8523364137141049639047),(487,68726725288027),(488,792725903193022545),(493,1139528367697559616),(495,563003284902903825),(499,12396716474023505698849),(504,623996741502682518805341135040),(505,76472860107361394892087380),(510,29140346839060),(512,1085480221950484616),(518,981902929958592674),(522,56628540227631),(523,14351972260597132320786),(529,62129320009798),(534,131953543258246),(538,15503884372),(539,1085481871016599694),(541,1099002018633785491),(542,990910679573102740),(546,9261364524272049627284),(548,9335016377178527531072),(551,67074571862063),(553,117661972627577),(554,1139547059529613432),(555,12064679589244968747084),(556,68725584338970),(557,999917878962077846),(559,1013431426489106600),(560,123709488226454),(561,459410047710519335),(562,1130524467044843668),(570,139104328851662),(573,508966138433347621),(576,554661822141755223577036202120),(577,562985691240636448),(581,9335065917328413073570),(587,9445872497405053116589),(588,1116993323036344440),(589,37480611536681379847323724),(592,8265145765950108827744),(596,508963389520125997),(600,62129320009773),(601,139102718173317),(603,1153045214430683304),(614,292768064666263573),(621,10847144912743133528070),(622,62126769537041),(623,9076870067983295602854),(624,1108009217821393103),(632,213861857525859),(633,2040049),(635,16643981412),(636,4501496501875354517541),(637,88255274473445787856699396),(641,8302034752147771941026),(642,1024047),(643,1139547610023633080),(645,66498594793623066038599816),(648,1103486374659940518),(649,499956189325877287),(653,56629546967087),(656,3910993503941745344556),(663,828762944334258263),(670,6912925703),(671,14905478176593689395244),(677,756672915240050772),(678,12953559092),(679,117110337872035),(685,20771479608896829021843539257555632174),(686,68726255427661),(687,563017030409134125),(688,1117016417478754424),(689,959370087072440467),(690,7583948862),(691,463924641380319239),(692,459414994439020564),(693,123709488275639),(697,126455112507505),(698,139103724798039),(699,968380035106267314),(700,968378385771675814),(701,1153054008711512226),(705,508963389318815791),(710,1139543211171651746),(711,9335034403677772824780),(713,16711483517),(714,140752589643984),(716,77380587521266241991458902),(717,712723),(721,132505782591621),(726,103366643581068),(727,140752589611215),(728,1153060608667033693),(738,508963389520404559),(739,68723839180817),(744,1080977173958058118),(746,139103322169537),(747,1130522268155822230),(760,14831853600),(767,16107003952),(768,68723168157741),(772,999917328870719671),(777,113809185407112),(780,60480052453383),(781,32038895686787773938122796),(782,1842018980529963016),(787,32039153918684608174850087),(788,7584145499),(791,1153060608667254972),(793,46733271146546),(799,32040260876468462656159764),(811,213856219611140),(812,609124836751527081486377599138),(813,216055242866692),(814,218254266122244),(816,1751958533056086060),(817,222652312633348),(818,3318039),(820,3726679202636424126496),(821,81073589989720068),(823,1117010369560707136),(824,3318025),(825,1841981044291584004),(826,3318031),(827,56631425687559),(828,3173083187703512612868),(829,1153060608666992819),(830,9150598490336890331256),(831,3318043),(833,3318049),(835,3252517),(836,990895283725615249),(837,3186983),(839,3252519),(840,1098999269854716051),(842,3350823),(843,1769972931565568044),(844,463926293533294599),(845,1783483730447679532),(847,1819512527466643500),(848,1842030525603495980),(850,3350833),(851,37480611406061045989883941),(852,1117016417612955768),(854,1769972933713313868),(855,6107619350),(857,508966138030858257),(859,3350845),(861,74961075454353280875823120),(863,139103657795686),(864,3350847),(865,8389271631),(866,2679109),(867,16107044966),(869,3187015),(871,3252551),(872,3318087),(874,1824016129241759820),(875,14647120165776485146642),(876,1783483732595425356),(877,27204004159657834113449988),(878,218259904036963),(879,224307217989731),(880,9076653868811761819798),(882,999917878962077875),(883,1139528367697477686),(884,3318097),(886,95119098388615),(887,3318109),(889,16913473660),(891,92368775725188),(893,138552828133500),(894,954843394345042004),(895,9298172441277567565878),(896,62126769496081),(897,123709555384453),(899,68725651234869),(900,9002835366219214913669),(902,508967237811183693),(903,963850593599782998),(905,279807698249605411214385856528),(906,137454054760658),(907,125909182669013),(908,1008886589873487968),(909,1134986279256858657),(911,6912925751),(914,16912449638),(921,32040297616812779986280454),(925,1040432681274720431),(927,7932928714644005372054),(929,26939511439377),(930,999912929481638033),(934,37480611392546948170235948),(935,62128917176352),(936,15101239429),(939,828762948495523990),(940,68727664812109),(946,132504104345735),(953,1031430430090666036),(957,139101174472756),(958,68727664648261),(959,1139533859148005463),(960,2150190451166623604740542028767236),(961,120410818969748),(962,34156065519226501907013676),(963,7584145478),(965,131956295262421),(966,1080987620056645764),(967,37782843009599435247640629),(968,122060220833939),(969,1139542655241158743),(971,262461424171356899302904479748),(977,4575269947028936179749),(978,1819512527936544812),(982,604183654732200676539210301577),(993,1117012568181407864),(996,32989040254996),(1000,1008906931979452512),(1001,1116972980930379896),(1002,522466313918402277334697787524),(1008,67077793480751),(1016,32039855016569795229425670),(1023,139104060448961),(1029,1335416),(1041,32947139726638968994431054),(1043,67627347927078),(1048,846777897163497605),(1049,1024062),(1050,1648379043114541134),(1051,679998),(1052,46733271162933),(1053,46732801212438),(1054,60477502054422),(1056,67077793439806),(1057,67624126308374),(1058,37480611406062145702838309),(1060,34088551882774),(1062,103366240919692),(1063,8191286722713437462673),(1064,9002984002601855647877),(1067,60480052453446),(1068,16107003984),(1069,74357940746170613403664532),(1071,277332120402588647808677019694),(1072,1157564203730337856),(1073,14228062292),(1074,68727060865116),(1076,12885737536),(1078,1024110),(1079,30240126828564),(1082,9445602263833815384226),(1084,8389509182),(1085,122060287959175),(1086,8187813943),(1087,8389140535),(1088,12027772588649064611918),(1089,15033368672),(1091,1112492474403037332),(1092,869296994543542434),(1094,123709958062285),(1095,119860794556561),(1096,5132068673494926788620288161873952),(1097,901171),(1098,50583239565331),(1099,139104663568468),(1101,62129319837744),(1102,32039854985043497118449708),(1103,7932928714643804070023),(1104,1098981675520925843),(1106,14905478176593689354272),(1107,9335178524913699397813),(1109,15089995133836673368108),(1110,864795044452089920),(1111,136898996650116),(1113,7584145470),(1114,1139529467276443796),(1115,1022420481855627428),(1117,1153060609002676412),(1118,7584145446),(1119,35737819283488),(1120,14295687315),(1121,945856537129287827),(1122,1013423728363749521),(1123,1139511873076895892),(1124,7010591510958125162646),(1125,1153045214162231501),(1127,1139516820946182196),(1128,745534),(1129,936828446482432135),(1130,46733808001044),(1134,968375085894385718),(1135,4612194980716792520757),(1136,118761551667348),(1137,8389361724),(1139,563009331411722260),(1140,32989040255012),(1142,9150598490336890830968),(1143,16980336855),(1144,34088551882790),(1146,990909028627521669),(1147,1153027619828400290),(1148,532369834232725859626782916743),(1149,1139511873076895877),(1150,8389492828),(1152,562985691240636436),(1153,6510313537),(1154,8855464076159572877366),(1155,563017031214440493),(1158,62128916791313),(1159,1153027620096827559),(1160,3136216737647807332357),(1162,563000536660975669),(1164,9002857885867559002276),(1166,46732935602212),(1168,262462935697620347758261362694),(1170,609126650177158998776142250116),(1171,563009333223923732),(1172,1135007721545826428),(1173,106115557081250),(1176,224853684822022),(1177,46732801359908),(1178,5839003703),(1179,1121499673590669476),(1181,1121500773102297238),(1183,2535563673064669874986708757757996),(1185,9999482902),(1186,30240126844950),(1188,56631426015279),(1191,120960574783635),(1193,563000534983155732),(1197,563017031214342189),(1199,123709823836368),(1202,1085481871150817416),(1203,8188207207),(1205,127008694296791),(1208,103912238432364),(1209,60480052568102),(1210,8412706192894945697940),(1213,62129320009766),(1217,1153060607929024717),(1219,7584145507),(1221,1153045214363582679),(1222,563017031214735420),(1223,9076838540034976702526),(1224,950363987329343654),(1225,9445602263833815302289),(1228,828762948495548566),(1229,67077793103919),(1231,846777897163235461),(1233,105011749986407),(1234,1080990368634101844),(1237,74355727132375417770549383),(1240,8191178622027722571921),(1242,8449437547608159715461),(1243,626473526762809314453939830934),(1244,8523251547150365401238),(1247,62129655570480),(1250,56631627399206),(1252,792725353370058887),(1253,1139516821281816738),(1255,1139534415213011092),(1256,869296994543485073),(1257,1153060607929000143),(1260,382843355748802580),(1262,218256749289476),(1263,15053052129185513554001),(1265,901211),(1266,15053052131385140846673),(1269,7584178224),(1271,14429888659),(1272,9150454357554480742416),(1273,37480722248671019093557292),(1274,4161200147),(1275,53332421550148),(1276,53332421550112),(1277,1080994217999442092),(1278,47833453936695),(1281,1139531666433941652),(1282,120960709206197),(1283,9003002018649834406069),(1284,1139529467276443853),(1285,1117015317564457080),(1287,3691388975),(1288,114361021636741),(1290,454917441991213061),(1291,16174612600),(1292,869298094457921712),(1293,932341889620869256),(1294,7859141737249454276770),(1295,792728651904958600),(1296,4501469474229873811500),(1297,9335151509363249086574),(1298,508960089911697440),(1299,7584178256),(1300,100066832949311),(1301,563012082607079492),(1302,563003285440167968),(1303,68727060865084),(1305,441397847553171511),(1307,9150521906049252991096),(1308,1117010915222388856),(1309,8187682863),(1310,401455),(1311,614092011044941609281114112148),(1314,33853834064321745236099088),(1315,1040453574210543826),(1320,7181475876),(1322,1026922432013566006),(1325,59380540940324),(1326,1139516820879220884),(1328,59380540940356),(1329,1139516820879220900),(1331,55531578957860),(1332,2515281262251981704483687591100420),(1333,77380587588826833874288788),(1334,107),(1335,532539),(1337,8389255239),(1338,134702322122836),(1339,56631627014151),(1341,67076719501344),(1343,68723839295520),(1345,108312969494662),(1346,62129319714871),(1349,7932969250889076744342),(1354,7382483003),(1356,68726725025851),(1357,35737349513248),(1360,972895731106373767),(1361,1139547059999326328),(1367,53331615809553),(1368,855785096552456327),(1371,436895898266763281),(1377,118211795656837),(1379,1108004270019068111),(1381,68727060881470),(1382,1085481871150817420),(1384,792713258406576263),(1387,463906499438460975),(1389,2150190451166623604740542028726276),(1390,56631426162767),(1391,463924644199129120),(1392,62871226962398830050476096),(1394,35738154803217),(1396,12885819456),(1398,563017030878896181),(1399,34156176249234388490338350),(1402,8389533799),(1403,563012082741321776),(1407,4612194980715181908021),(1409,855780146803818641),(1413,788221753742688392),(1414,100616589467780),(1415,99517077823622),(1417,8188207183),(1418,125908847091925),(1421,1035925232349929606),(1422,1031425481885761669),(1423,68725987041312),(1425,1153054010859307223),(1428,9003002018649834406021),(1429,53330676203540),(1431,9445818456959444811991),(1432,120960776315013),(1433,1013431976714764433),(1434,123709823836367),(1435,125908511531156),(1437,959367338091946117),(1439,1787984030600568836),(1440,9335065929974743187604),(1444,139102651064525),(1445,7584096273),(1446,118761685901447),(1447,15101255815),(1449,1031448024491663508),(1451,123709823844559),(1452,35738154885168),(1453,35737819299862),(1454,35737819324438),(1455,47833118335029),(1457,7932955736241568268438),(1465,47832447107094),(1466,981901280825409620),(1468,8523251547150365376678),(1470,32039854985043497454067756),(1471,10847149439983603335174),(1477,7382458423),(1480,14832083004),(1481,73752334255331463746527292),(1484,7382687766),(1487,67077591801911),(1488,47833453699093),(1493,139100570427539),(1498,139104395829441),(1499,9445602264933595553961),(1500,136348636741648),(1501,454899300049461268),(1502,508967235126427693),(1504,15053020599040051159118),(1505,454892702778163205),(1506,75566940623003356736667826),(1510,16644874360),(1512,83017490423861),(1513,33539064520742),(1514,9150544409203177455736),(1516,3099395315890183536646),(1518,132506252386497),(1519,33551602663466231138934790),(1522,14647264289761727758386),(1524,869295344739205270),(1525,53332421533776),(1526,62127776063527),(1529,307043285955912527111399260236),(1533,46733271195701),(1535,6510190624),(1536,959359089606967428),(1537,3763342978061292322820),(1541,32038674285319895036256262),(1544,56628540252207),(1546,32040076413534074370113612),(1555,2150190451166623618253540068524053),(1556,563003285440184340),(1559,1112492474403037317),(1561,46732801130504),(1562,62129319895062),(1563,609136019573626447386241253544),(1565,14905446628855973773344),(1566,62128917282833),(1567,68723436593188),(1569,8188125263),(1570,9076811516241478312086),(1572,55531914371117),(1574,123709488275664),(1575,15089914069593136472110),(1576,120958896783493),(1578,53330676531248),(1579,68726725238869),(1581,32989308690452),(1584,7382507579),(1585,62128246104143),(1587,68010121088617062100770900),(1588,9335178535360133824705),(1589,16174612582),(1590,5839167543),(1591,224855966539780),(1593,62129655373895),(1595,1139532216055480488),(1596,139102718173331),(1597,8523224525001703743510),(1598,7583809583),(1599,499771),(1600,127005875118215),(1604,1157564208629153856),(1606,1107989974287311011),(1613,292766964148117536),(1614,1107986675685154966),(1615,53332153065504),(1616,97314363261008),(1617,119860593524904),(1619,292763115857379348),(1620,14905446628856040955950),(1624,1098979476296196244),(1625,56631627382820),(1631,563012082606833700),(1632,792729751416569992),(1633,17593662578695),(1634,9335043388883439091857),(1638,105015642783906),(1639,10847149441632870776838),(1647,138549807513702),(1651,936844939492425864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da4265818109a9 0x1dac2ce83b902b6 0x3e437b418182fe 0x119c561887b08b6) (w 0x76e14f857a8357 0x1e44598887b0ded 0x1640ed42a988ce 0x1d9c247877910c2)) (q (w 0x7ec186873d0552 0xee40ad87690996 0x12142ce817f0ed6 0x86404b41db8302) (w 0x218405d890f060e 0x1d9c24782db0ef2 0x60424281db0356 0x56c3b483630996))) (q (q (w 0x1dac2ce830d0e7a 0x328a04bc3b902fe 0x16c42b6818191de 0x76e2ce830d10c2) (w 0x76c26a8107085d 0x1de402c87611086 0x1674419863b106e 0x76e0bf876b012e)) (q (w 0x30a20c0cbb50301 0x19fc2078459016a 0x31fc0ea869f113a 0x123c47e82510eb2) (w 0x76c31a81810ef2 0x5fc3b580970ee2 0x2d6635858b0b12 0x2d40c0886d0ef1)))) (q (q (q (w 0x7ec3bb8123012e 0x1d6463f889c816b 0x18940ea87710a0a 0x822091c6050c42) (w 0x1daa0c0c83316fa 0xf9a091c17f0246 0x31fc0fa86970dc6 0x234443684d509a6)) (q (w 0x18940ea859d0ee2 0x18140bf876b0c42 0x48c36184d283b7 0x48e0bf876b03b6) (w 0x52438e822d02f5 0x76e0bf876b07f2 0x8663028c4318d5 0x36434885c90185))) (q (q (w 0xbcc16f80888187 0x1da2044c3890f06 0x277463787611542 0x31408a810f00d2) (w 0x1d9438e81490112 0x106c08f80c30dee 0x122410c83830db2 0x5fc3b587710922)) (q (w 0x2d43b38123090a 0x16c1b383ca8113 0x8fc08a806506ee 0x21c0ed86f7018a) (w 0xfe41a2826f11c2 0x5fc39e80891946 0x2d43b38123090a 0x76c4a1405b812e))))) (q (q (q (q (w 0x48c242826f11c2 0x1f22043c0b50ece 0x38401e824b0302 0x2262488489018a) (w 0xdb42f7878f0079 0x1d840438ca30112 0x1dc402d80e7161a 0x5fc3b582190912)) (q (w 0x25c05a87670246 0x21e0ad876880b7 0x21c2338b3100b5 0x167409184850432) (w 0x2d43b3817f0ed6 0x132443d80be80b7 0x2d245018ca30c1e 0x179c3b4841908ce))) (q (q (w 0x1cf43bc854b18ee 0x2d402d80878ece 0x16e0fd8777012e 0x264c59b80e1053d) (w 0x219438e82b70eda 0x181439e8c3d0c4a 0x1dd430b84cf0ca2 0x1e3a044c1fb00b6)) (q (w 0x1224502803d1626 0x18143b88089090a 0x22602d87750ec2 0x1d64357804f17bd) (w 0xe441ca886d15ea 0x1dd43b8876901e2 0x1d84044860500b6 0x2ac04982308113)))) (q (q (q (w 0x1fc179888f0a16 0x320437b807501be 0x2bd438e876f1182 0x1dd439e80891696) (w 0x65426f407580b6 0x2262fc83690482 0x1bda04bc51f0ed9 0x1d443b540bf9182)) (q (w 0x15f443640c380ea 0x30c18280bf0112 0x181402d87750602 0x121415b894e8113) (w 0x1db42a988fd037a 0x17ac21d40bf8eea 0x11b402d86f7017e 0x11b438180750ed6))) (q (q (w 0x1daa05fc0750ed6 0x1d605f8075169e 0x1a4c368836108a1 0x161c2c28391030a) (w 0x3c4302896710da 0x2fc00081e2817f 0x1d8403a876912ce 0x16c3ba86050112)) (q (w 0x1ddc212808700eb 0x119c5a6408783f6 0x1ddc03a854b0ed2 0x21c04d842503f6) (w 0x1de42f3805b0eea 0x1d42a5876908ce 0x12ec21281fb0eee 0x24ca03ac0750ef2)))))) (q (q (q (q (q (w 0x3442dd85b9017a 0x155c08c8500810f 0x2f603a87668113 0x109c26940bf8852) (w 0x2fc27f859f017a 0x298c3b5803d04b2 0xab43bc85bf052a 0x183463f863b145e)) (q (w 0x8e43b0825702c2 0x121c5778b7d18fe 0x161c2c2859f09a6 0x15543b8863b0c6e) (w 0x18d405240bf8aae 0x1bda052c60d0c16 0x10c2e8811b010a 0x227434f83b90cc6))) (q (q (w 0x4b405285a9147a 0x5a406280cb0262 0x1dc412b825909fa 0x16dc2ab85550b3a) (w 0x2fc171860d0c16 0x21626984850ef2 0x6d42c38a3d0b51 0x155c1868771010a)) (q (w 0x18ca042c0bf0c1a 0x2144ef86b70592 0x2fc2db860b0c1a 0x2162ab830d0ee2) (w 0x1de404287ff0ed5 0x2162a980bd0aa2 0x1dbc02d87870ee9 0xd9422940a586ae)))) (q (q (q (w 0x2940fd877700ea 0x2f613a87a4814b 0x19ca05fc0070a95 0x32fa061c9df07c2) (w 0x64408a8bd90052 0xf3c36c80050cba 0xf5c00380970aa6 0x143c3b8814b07ba)) (q (w 0x25a002c5270eee 0xee41af40978aa6 0x386070803c8197 0x234a08cc7630582) (w 0xb044a9411f8106 0x4b629a87748247 0x328a0adc93b0079 0x65623f817f8996))) (q (q (w 0x76e2c38a3b0b51 0xaf411c8a2f0641 0x1f7a10cc60512b6 0x1f72116c8250072) (w 0x9be2ba80350e3e 0xa4c294852f0fb9 0xe413786e7006a 0x4ec12c4275888e)) (q (w 0x60c01e82bf0d1a 0x16dc17b828f1816 0x259c45e88b30a5e 0x4d20c1ca6f0a7a) (w 0xf6c0c1826b024e 0x1d1c30b822d04ea 0xe413786e7006a 0x74c4df4127888e))))) (q (q (q (q (w 0x25cc30c8c0a8307 0x96c00f811484eb 0x197419080cd0622 0x1a6c30c859b1126) (w 0x2d7c17b82f104ea 0x41c64d42758fbe 0x18dc2db825904ae 0xb5a12bc2bf1732)) (q (w 0x2dd445d8083159a 0x102432281a10b2a 0x95a0d0c4b50e8e 0x1f5c1278135134a) (w 0x54625a81510342 0x1f5c3f181270ecd 0xa7e0dc842c84af 0x19043f2846904ad))) (q (q (w 0x3314040829e84af 0x9bc3cc830b199a 0x12d43a384690fae 0x95e12b84e6853f) (w 0x12d426288ef07e6 0xffc63342a98342 0xb6e21682ea855b 0x3f4462813f02b9)) (q (w 0xc7c14f826f0f32 0x1f5c16d808d080a 0x12d401e82e90552 0x12d412b429f8342) (w 0x14ba12bc4050342 0x1e6409382950546 0x1f7423987e504de 0x95c26287d7026a)))) (q (q (q (w 0x6843f1829f049e 0x269413a88b2824f 0x93c3f181350fba 0x10b41db415182a2) (w 0x20c0dc8151007a 0x68425a838b02ba 0x19243d784c50fae 0x49c26082ad072e)) (q (w 0x49e25a81271666 0xf20a8c2e50079 0x98c01e416f82de 0x6e6133803c8343) (w 0xf20bac1750079 0x99401e42578512 0x996148803c84c7 0xf2130c2610079))) (q (q (w 0x20c401e4267909a 0x37606e803c84eb 0xf206bc0d70079 0x38c01e40db81b6) (w 0xa262f1803c81c7 0xf2148c5e90079 0x17b401e429f8bde 0xa6614c803c8547)) (q (w 0xf20b8c1710079 0x90c01e428f851e 0x5ce0b9803c8487 0xf2154c2e90079) (w 0x231c01e42db85ce 0xb9e48c803c85cb 0xf2174c9370079 0x22b401e42eb90b6))))))) (q (q (q (q (q (q (w 0xc0647d803c85e7 0xf2169c2d30079 0x267c01e427d84fa 0x7760ee803c8623) (w 0xf20fec1fd0079 0x22dc01e4321936a 0xd5e4f7803c868b 0xf21b4c7ad0079)) (q (w 0x2a2c01e436d94ea 0xe2e52e803c8713 0xf21cbca3f0079 0x287401e43b79432) (w 0xf4e52a803c8797 0xf21f3ca050079 0x229c01e43ed961e 0xfe658e803c87e7))) (q (q (w 0xf2207cac30079 0x30bc01e44279676 0x10ee370803c8853 0xf222cc9b70079) (w 0x66401e446b9372 0x91e123803c8333 0xf2237c8870079 0x32c401e43b38766)) (q (w 0x11fe450803c88e7 0xf21b9c3730079 0x93c09a449d9756 0xb36166803c826b) (w 0xf2252c54f0079 0x122c01e44df8ac6 0x93e127825e8917 0xf212fc42d0079)))) (q (q (q (w 0x1cfc01e442d8cb2 0x142e384803c8a13 0xf20a1c1430079 0xdc401e417982f2) (w 0x143e503803c86e3 0xf2122c2450079 0x23545e1403d8356 0x16f449941ab867e)) (q (w 0xcfe010801f0862 0x139e1f584c709cd 0x8fc43a8bb70ed1 0x125e3248749092e) (w 0x125c2c784c106e9 0x139c41c82b70b32 0xa5437387d7096a 0x18215ac2b50c92))) (q (q (w 0x154c5898c570fc2 0x8443f943758c0a 0x1d243f7855d06ea 0xdd615a86fb0fae) (w 0x1cca24bc5330fd5 0x23c44cd8acb01da 0x136a273c6051092 0x19c04e809f1136)) (q (w 0x2760878111029e 0xb404fc1c30865 0x1a04347809d13ba 0x139c17d86610d36) (w 0x133c30285390fe6 0x8dc06887ef061a 0x1bec41c82c5057a 0x1f5c3cd891d056a))))) (q (q (q (q (w 0x70e06283b2813b 0xa8c0b983450a19 0x10cc3f585510672 0x1fb20b9c86511fa) (w 0x14840e689bf0a52 0x1fbc0b988330c3e 0x70c16687f30696 0x1f5c15a86fb0e92)) (q (w 0x263404e82990f36 0xc9444487730fd6 0x1fcc1a5883305da 0x27414c8605059a) (w 0x1e6c15a86fb0e92 0x2774088409d8fae 0x27604e876882e7 0x34e069891104b9))) (q (q (w 0x125a0e1c32f0ed1 0xa8e3b4809d06ea 0x27415182930ed1 0x3f407b870e8547) (w 0x11ac57a87ec859b 0xaac15a86fb060a 0x822197c09d0546 0xedc10185a70b0a)) (q (w 0x315c2ae809d04da 0x1bec15185530a9a 0x154c0de87d7056a 0xb321a2c2b50df6) (w 0xcbc1a287eb07f2 0x27415182430556 0x1fcc32781c28547 0x2763a4809d0546)))) (q (q (q (w 0xeb20d2c3eb0349 0x315c01d889d0676 0x7fc05741c38aa6 0x13aa0ffc2d303ee) (w 0x11a42b0898b11da 0xf8435d42a38b5e 0xaec1a142ab87aa 0xcee5988bd4865f)) (q (w 0x31321a1c3f71899 0x2d3c1a2c3c90806 0x36606c84691662 0xd1409084bf002d) (w 0x13842e1843d069a 0x36421f85c10142 0x28623483430832 0x206c4038865102d))) (q (q (w 0x127c1d8801681b3 0xc2090c0a10956 0xc621c837700ae 0x1e3202bc0990f79) (w 0xc4c0188441069a 0x5740d2840d0986 0x127c20c846900fa 0x1f609080a10956)) (q (w 0x106401888510719 0x2d3c11183630626 0x28409084030986 0x117a018c07d08d2) (w 0x28403e80310a72 0x28629c87668063 0x259c090c4350fb9 0x2843f142238c0a)))))) (q (q (q (q (q (w 0x1b62111c2230143 0x334083865d17fe 0x1b9c14a84488687 0xd16223877f0072) (w 0x1f9c40286ff0fed 0x1ebc2b584488697 0xc43cd4375852a 0x1e721bac3750f32)) (q (w 0x1d2c3f487d9051a 0x152c146c34b06ea 0x27cc4b98cde8697 0x169c2d48c63073e) (w 0xa341a2834b13c6 0xd2c1ce854a8697 0xd143d587c1100a 0xd40ab428d851a))) (q (q (w 0xa4c6228576806b 0x1de426281010bf6 0x1bec40287c10f56 0xa543b04157884a) (w 0x25cc3fc43458ed6 0x2fa40c587fb0a66 0xd2e3f4879d0202 0x16bc4c182d902b9)) (q (w 0x272c195822908d2 0xa543248741098a 0x10941a2834b056a 0xad61468157006a) (w 0x2d8c142819d032d 0x116c22e83650bb6 0x17ec0808469169e 0x1e541ed87b3098a)))) (q (q (q (w 0xa342128157056a 0xbec0f581ef03ea 0xbb40f381a905ee 0x17042e781b882af) (w 0x10cc3be8278833b 0x1fca0d4c605091e 0x287a0f3c7690a72 0x6ee0dd873713e2)) (q (w 0x1fca0faca7b1139 0x31c15742798afe 0x24cc280886f1966 0x1dda146c23709de) (w 0x52439442af8a62 0xed215ac71b0072 0x82216cc41d0836 0xb841c442098eb2))) (q (q (w 0x16041ac8856868b 0xd961f7815c8697 0x30521bac0750ec5 0x28840e78139000e) (w 0x18940de83a50ee2 0xe2643685890c0a 0xbd45cf81b313f9 0x20cc05f41b381e2)) (q (w 0xf8c0a38022873b 0x328c18f83990e3a 0x23041aa839b0dee 0x11b400d8b0d095e) (w 0x6e3ba876b0806 0x22c00d82dd1205 0x1e9433a86e90cc6 0x114c296876d0abe))))) (q (q (q (q (w 0x1dc42bf87750b36 0x18140d98761088e 0xbb41ad8359017e 0xe8a00dc39d05e2) (w 0x21b405f40238806 0xb0c605851885bb 0x112c2dc84130712 0xbc416e801b0a7a)) (q (w 0x18140d9877105ee 0x6e05f8833017e 0x95205ec0bd0631 0x131c1f841b38c9e) (w 0xe42fe84af00ea 0x38212ac0310ed2 0x1bdc06281190666 0x14b4381807b0eda))) (q (q (w 0x21f428287611182 0x181412a87711946 0x1d8c0188769017e 0x130401141b38366) (w 0x2bfc14f40238366 0xb6419c876d087e 0x117c03d843d16a6 0x15ca0d9c0750ec6)) (q (w 0x6cc08c81bd012e 0x1d412a80230eea 0x8e0188769017e 0x1b0422680f105f9) (w 0x25e42f80e50826 0x217a011c46d0045 0x29bc244889d120e 0x1d43b189030036)))) (q (q (q (w 0x1414436877114e6 0x1814011876b0eb2 0x1442f4075817e 0x6c64f84d70ede) (w 0x141443687710296 0xdd405f86050eb2 0x112c228841301de 0x16011876b00ea)) (q (w 0x12240e78a7f03e9 0x52c227831d0922 0x181416088e315da 0x8c3b583750037) (w 0x13240bf40238ee2 0x1da425c83e680eb 0x103401e40bf800a 0x1da439e80bf00ea))) (q (q (w 0xf9a01ec023000a 0x143b4803d094e 0x12ec3bc40238046 0x21ec600403d8046) (w 0xf45018b2900ea 0x1de42f384671412 0x143b484190046 0x8e36a88a4800b)) (q (w 0x1dba01ec005055d 0x7ec3b18527150a 0x1d63b080050eee 0x22f431e8c611241) (w 0x26c021857f0952 0x1d8c2f087710976 0x11c4293876f03f6 0x1d4136803d0eda)))))))) (q (q (q (q (q (q (q (w 0xdca01ec0050eee 0x1ddc03a803d04ca 0x143bb812d000a 0xf42c98778807b) (w 0x20e2002c0050eee 0xfcc3168761056e 0x143b38649052a 0x1d622b835e807b)) (q (w 0x15fc2d28c7307ba 0x2fc2a88c68817f 0x180c027803d0ed6 0x1dc445e89670f0e) (w 0x302c0598242807b 0x28a417a804f0af2 0x5f40f785b705da 0x29bc4b3863d0f0e))) (q (q (w 0x1da42bf8771117a 0x179401e87630167 0x143b380350ef2 0xae462d403d95ea) (w 0xf601e83c6817f 0x16dc15b86330551 0x2cba072c6371446 0x4b63228119898a)) (q (w 0x4c20bfc2f718f9 0x23a2098c07f01ba 0xf40aa41b38396 0x76c5f68826807b) (w 0x7a441341558afe 0x12c42441cf9476 0x17c401e404b91e2 0xfb40bc41db8296)))) (q (q (q (w 0x30f438e873d04d2 0xf424280b50eea 0x143b381db0ec6 0x310c365888082f3) (w 0x5b43b786850afe 0xb42da85b90a3e 0x10bc219833d03a2 0x13d40bc80d1065a)) (q (w 0x2d43ba803d090a 0x1d8c3b480050ece 0x7ec3bb800703b6 0x143b381db0ec6) (w 0x1dbc57a8774816b 0x1de20bcc52d0a3e 0x1dac01e8179096a 0x82c3bc403d816a))) (q (q (w 0x1e941038c54816b 0x1d8c0a585f082f3 0x25d41cb41db80b6 0x16c481876283eb) (w 0xf406281f483f7 0x123c3bc82910552 0x7d212ac0050ece 0x1de414882a9007a)) (q (w 0x7d60028767091e 0x7541208a5b0edd 0xb2c176824303a2 0x277409c8c550ec2) (w 0x2f0436c82070d6e 0x123c01e876d0ee2 0x81e0028767091a 0xef4651856d01c9))))) (q (q (q (q (w 0x39600287670772 0x3945228069040d 0x43c08a81f507da 0x16743b8829104aa) (w 0x1de4246814b13f2 0x143b38a6f091e 0x1b540bc40e58ec6 0x1ac33887a482f3)) (q (w 0x5e41de83d90c7a 0x4545dd81ab008a 0x29bc07280d11076 0x167401e876d0ee2) (w 0x12343b1814b13f2 0x3152072c0050ece 0x39426b4179840a 0x7ec247877911de))) (q (q (w 0x1d9c02d87630296 0x3960ed8535000a 0x3943b584b50259 0xadc1508262825b) (w 0x2454471810107da 0x140c189845b0dca 0x257c06084850946 0x1d9c39e84c5169e)) (q (w 0x11a402d8763000a 0x1de4072876b0806 0x52c26b405b825a 0x11424380c30183) (w 0x20ec50a811509aa 0x1db43b880d1010e 0x52c0028767007a 0x121c06184d681cb)))) (q (q (q (w 0x45426a80450322 0x103442740c3821e 0x12f423a81d9032a 0xa44535817b072e) (w 0x34444783570552 0x1acc061871d018a 0xf43ba876d0e7a 0x133c02d85fd0caa)) (q (w 0x143b388ef061a 0x743b0412d8ee2 0x174c0ca840d0c12 0xa44317862b097a) (w 0x17f432a873d0552 0x23bc18684cf00b6 0x39409685510ee2 0x1d9c05a805b0eea))) (q (q (w 0x1dd401e876d000a 0x15fc0e440b580b6 0x1d9c3b881c881cb 0xf43b684ef000a) (w 0x1ddc293876f0afe 0x16c3ba8447016a 0x4b627780e4816b 0x28f42d3808500bd)) (q (w 0x18345be889d0ec2 0x135c31b863d07ae 0x22451289f90ee2 0x143b3803d0eda) (w 0x16c3ba80b50ec6 0x13fc21580c280bf 0x17c26a84d70b3e 0x1dd401e876d0ee2)))))) (q (q (q (q (q (w 0x17e002876700b6 0x33c1a283c10ec1 0x167c17680c30262 0x135c31d871d090a) (w 0x15342dd890d09aa 0x16cc53d86d9010e 0x14740be8a2513f2 0x13b405285f70afa)) (q (w 0x1d8c096876f00be 0x111c02d8775016a 0x143b3803d0eda 0x17c2d986370ee2) (w 0x2141ab817a80bf 0x223c2d485a50406 0x1dd4436877911de 0x1c7401e876d00b6))) (q (q (w 0x1d8c31b85b30292 0x1d82052c05f0296 0x2df406280d10716 0x29426883d70562) (w 0x18f42d9860b0112 0x21b438687790c6e 0x1dd401e876d0ee2 0x1d8c002876700b6)) (q (w 0x912044c05f0296 0xf444e880a58c22 0xcf205ac73d06ae 0x2d4068832d0f46) (w 0x13442cf88fd0ef2 0x1d9c0a4871d0ee2 0x17c0a58763000a 0x16c3ba80890b0e)))) (q (q (q (w 0x16ac0b2820e816b 0x1db404380850a02 0x1d8c0028767007a 0xd5c09886f6810b) (w 0x1de435282e3010a 0x134c242848f1782 0x1c741348771016a 0x143b3873d0292)) (q (w 0x161402f814b0ec6 0x16c3ba80890b0e 0x12d4432877880bf 0x21601e876d090a) (w 0x1dbc4b581a512bd 0x1de4436857f010f 0x1dd404284b70c92 0x21602f876b00b6))) (q (q (w 0x1dc429f810b0da9 0x315c54c84930eea 0x143b38865120e 0x1db42a980850ec6) (w 0x181402d8775007a 0x2cc043403d8ef2 0x2143b1803d096a 0x16c3ba805f0ed6)) (q (w 0x754110403d888e 0x1d9c0038a1680b7 0x17e01e8769000a 0x149c3b78af50069) (w 0x143b380070eee 0x17c3ba803d0ed2 0x1754137809c800b 0x17e32489d3007b))))) (q (q (q (q (w 0x216236871706a1 0x192414d81a509d5 0xd4c23685e7095a 0x12b4324805f010a) (w 0x84c002403d807a 0x2160258c0280bf 0x21e31589fb0c59 0x22617d81f111e1)) (q (w 0xb4c23f83850fa5 0x1d6c21d89990b82 0x2761478ab10486 0x9d428582cf05a5) (w 0x1d6c04e849901ba 0x16241e2409d851e 0x209c42040b38d86 0xa3c00240b58afe))) (q (q (w 0x4b60c580048187 0x249a098c5250009 0x3b432b417b891e 0x11c26d418b81d2) (w 0x1a2c0c589451866 0x1e6a0cac19b0d0a 0x6520cdc799000e 0x14ec0024195846e)) (q (w 0xf414a879a8357 0x3d4001806a8393 0x76e29c800483b3 0x2f41978a3b1535) (w 0xf7c58f86d50706 0x1205ec605029a 0x168c1bb414d82e2 0x7c62a6826082e3)))) (q (q (q (w 0x120b7c16f0009 0x69c002418d831a 0x7d62998004834f 0x15a0ccc1990009) (w 0x7ee002830d0a72 0xf22102c5290009 0xa9454a42078a72 0x88626584a08427)) (q (w 0x10645a482970819 0x61c169424186ce 0xa3c1218c8d0506 0x1cdc0038726848b) (w 0x17d417542558e52 0x227c00242658512 0x3f40c742698486 0x110c0ce830b1506))) (q (q (w 0x38425283cb1182 0x17342e08243095e 0x1fc0198ce6831f 0x51c37e8727055a) (w 0x9d607b80fd000e 0xcc01b812b04a9 0x3dc13a870f028e 0x1201bc5fd01fa)) (q (w 0x2e4401b412b9192 0xadc1698ccd0256 0x6740ee84730df6 0x170412182e508de) (w 0x63c2e685cb0e2a 0x1c1b840378bf6 0x1c3a095c0fd059a 0x234a13ac371000e))))))) (q (q (q (q (q (q (w 0x4f4009812507fe 0x1c5413f8055118a 0x49604685cd0b96 0x4f666686ed0009) (w 0x51c12a81250502 0x35c09582750022 0x17ec0c7803701ba 0x26ac46940378bfa)) (q (w 0x20413386fd01fa 0x4ae121817502a2 0x1fc18881330251 0x263456687e28267) (w 0x1f6c09982b705a6 0xdc437e832100fe 0x333412b80fd01ee 0x49c37d86050256))) (q (q (w 0x1fca095c2430e8e 0xadc169898d159a 0x333430282570266 0x5d403f87eb0df6) (w 0x90c06e83210602 0x15446941518e92 0x204123870f00ab 0xa1c0fe8ccd05a6)) (q (w 0x1d240a882cd04ae 0x1014121812b000e 0x51c01b85fd04aa 0xc2c12280048257) (w 0x38425283cb04c6 0xdc121812b053e 0x18243ea80048257 0x95c6668175124a)))) (q (q (q (w 0x4042628357193a 0xde12180370256 0x2002095c14b0e55 0x23e43fd8225016a) (w 0x2040a58719079a 0x5f41768ccd02ea 0xd5c64e850904ae 0x4ac12185fb0202)) (q (w 0x1daa0a8c037028e 0x5d412387190dda 0x95c0fe8ccd05a6 0xda4054418f8e96) (w 0xf2c213809103ee 0xa0c00387d9053e 0xc840ba807f199a 0x90c0c787d101ba))) (q (q (w 0x2e4c3ec40a98e96 0x67400382b7007e 0x17043e880dd04fa 0x7dc240403f8b9a) (w 0x333416983690502 0xc840ba84290a16 0x63e2e0824301ba 0xc2c38c80530901)) (q (w 0x20041e588c10436 0x90c003852f0fb2 0xfc0c785f90ff6 0x1fa40548271100a) (w 0x4ac0a8814b0e96 0x272201bc037028e 0x20438c82e903f2 0xc2406e80d705a6))))) (q (q (q (q (w 0x99414381fd199a 0x1d2c40185f502b6 0x4ac01b814b0486 0x2c2c141403f828e) (w 0x1fc66682d30066 0x3740ee82630372 0x200c3e882890bea 0x4ac01f814b0e96)) (q (w 0xce01b8243028e 0xbe0488405005d 0x7dc01788af0931 0x2aa01fc0f701fa) (w 0x374190807f06d2 0x1c5424c867d013a 0x14444c885cb0bea 0xc2c048803f0506))) (q (q (w 0x374099403f8486 0x163c1598c368153 0xa242fa85370bba 0xe1c1c683370a4e) (w 0x12641c983c9066a 0x90c1e582d30152 0x202c07b80fd0202 0xfe0198037007e)) (q (w 0x5f44bd85350e69 0x5d43968ccd0506 0x1cbc00680dd0642 0x3dc29385f50032) (w 0xfc0a3873701fa 0x1201fc0370486 0x35c00c80a98312 0x17d4132828701ba)))) (q (q (q (w 0xdc12181470e6e 0x2a41e44019807e 0x152055c0d701ba 0x14dc295819703be) (w 0xb4c17480ab0812 0x99464e828703fa 0xcc12185270bea 0x1aa202ac019007e)) (q (w 0x33344d88053023e 0x10243ad808d086e 0x2b3404187c28157 0x172c2e681970e2a) (w 0x11ac14088c5013a 0x3de055840904ae 0xb4c0ba82470fa5 0x3dc08fc30b199a))) (q (q (w 0x47a055c75b0156 0xbc3e940f78eb6 0x17340cb8b1b1186 0x95c2358281013a) (w 0xbe055825f01ee 0x14c09281ff08dd 0x19f409e82570502 0x1d6c017808d027e)) (q (w 0xcc01f801900aa 0x2ac40024019806e 0xce0b782e6805f 0x1b9a00cc0c30031) (w 0x1201bc79b0072 0xa74002403f840e 0x15601a822c80a7 0xfa046c4030349)))))) (q (q (q (q (q (w 0x9341684015802a 0x2ae08082cc813b 0x122a07bc4c50441 0x151c127411f919e) (w 0x4ae23688ca824b 0x10b2099c29f0a1d 0x32740df413d8486 0x54601c826e827f)) (q (w 0x4da0adc20b0069 0x150c42f41378a82 0x63e0f681ce8313 0x2ca0cbc605089d) (w 0x179c19840b386b2 0x5de0bb8034833b 0x1a62067c0cf067d 0x87400241a589de))) (q (q (w 0x73e10f8004837f 0x120eec2270009 0xa4c00241df8452 0x7de14c800483db) (w 0x120fcc22b0009 0x1e400241ff842a 0x1ce039800480f3 0x12036c06d0009)) (q (w 0x61c002407180e2 0x1603b8004830f 0x1f4a03bca6d0301 0x24aa0c0c3c909e6) (w 0x23741408325030e 0x9b40f68101060a 0x51c2e38c3a840f 0x856125861a8417)))) (q (q (q (w 0x1d640c983bf012d 0x20cc282886d072a 0x1f9a10dc60510fe 0x7c12d421d8446) (w 0x30ca10fc0cd0222 0x2062110ca77008e 0x7dc1934225840a 0x22d4550833a844f)) (q (w 0x8a620c84bb08ce 0x7c60fb80e103e1 0xa1c17685d9131d 0x4b463d80e70502) (w 0x134088422b8bf2 0x8c459840498092 0x8b60ed8800809b 0x3140688b370fb1))) (q (q (w 0x47404a81808463 0x2560a081450236 0xae016802b10dd 0x2b4208ec2bd18b5) (w 0x21e2122c08100da 0x52123c2f70b16 0xfa006c00d0022 0x3e0078013002e)) (q (w 0x1ebc01e82950f31 0xd1c263800e8023 0x139424f808c8027 0x9a200ac46d09d2) (w 0xb6c01940178186 0x1e02019c2910186 0x23c0ae424d994e 0x23e05680af0106))))) (q (q (q (q (w 0x201a056c093001d 0x2344af415d83ea 0x6941af8b7e849f 0x76c415425589de) (w 0x2844047803e84cb 0xfec1b2426783ba 0x3440bd426784ce 0x2040e780b082f7)) (q (w 0x1b407f80628163 0x1882031c36f031a 0x1a6a07fc62503aa 0x934595417382e6) (w 0xae40a5823715ae 0x6360a5831b0f92 0x1f220eac9dd1289 0x2ba126c86f0d4e))) (q (q (w 0x3a056c401015a 0x7e420080ad07ea 0x150c5cf8252815b 0x40409f40af8a8e) (w 0x6d209fc1bf00be 0x211412d42138426 0xebc31e425b84b2 0x8a134c0bf0632)) (q (w 0x111c136825307ae 0x52c24684870182 0x3060d588288047 0x121c13440238046) (w 0xbd40a580d1091a 0x8c0d588210f52 0x175a011c1db0182 0x6741e187a917a2)))) (q (q (q (w 0x119c25982290d22 0x19540068419179a 0xc3424287e503b6 0x6ac0118897099e) (w 0x3060a584828047 0x1ea455088c10301 0x12142338b310182 0x20b424787e50832)) (q (w 0x2bd440c40238046 0x8e0d580228183 0x1fea0c0c4c9001d 0x234271419d8d7e) (w 0x200c046c4c511de 0x9a60d584850046 0x9a2137c083001d 0x6ac011880308d2))) (q (q (w 0x9d6201895e84d3 0x9d2036c06d007d 0x6ac0118803090a 0x8c151880284eb) (w 0x6ac13482750ca6 0x172c38a4023861a 0x1f02134c41f062a 0x9d63d787b3091e)) (q (w 0xcaa13ec1ff1981 0x342c6427f860e 0x8fc50580948513 0x24404e81c6812b) (w 0x77451b82ab0162 0xf541f087371772 0x20404a4091801a 0x3e408d812f0106))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc5dc82670016 0x23bc04884d70292 0x8c3df82e3090a 0x6ac00688031052) (w 0xb8c13f80ba8017 0x2c06a81df001a 0x8c0d587bf090a 0xc8c15b8a2e8017)) (q (w 0x2f3440780c100c6 0x1f942428b4b0e6e 0x2c4168829091e 0x85a005c1ab1006) (w 0x3447a807f00e6 0x20e16f86888103 0x1ea2005c1db0015 0x314204ac03d052a))) (q (q (w 0x17441348a3912e2 0x2d3c59a888d049e 0x154c302848508d2 0x1efc04a882d101e) (w 0x2c0fa88290046 0x84205dc00b098a 0x462060c00d03da 0x1efc05d864f090a)) (q (w 0x2e0d5800b0046 0xa2a011c269049d 0x1cc50d40bb8b06 0x24c0a28a3900fe) (w 0x8fc58140d583ba 0x46c04e8083038e 0x1cdc5dc826701f2 0x23bc04884d90292)))) (q (q (q (w 0x200c00688290016 0x8fc03c81ba8107 0x52439b809301aa 0x2c04884cb09b2) (w 0x20c55188031052 0x4fc1034083801a 0x2760f680938bf6 0x2bd441440d58f52)) (q (w 0x20c41682051032 0x129c007408383b6 0xb1434d41198972 0xd8c0b8412f857a) (w 0x134002834d071e 0x20a45428224827f 0x203a0a2c0830f7e 0x8a45e6882d11be))) (q (q (w 0x5c63df88290016 0x11433280b901e9 0x52c08a883b114a 0x1ea40b887e501a2) (w 0x2c2238829028a 0x200c04187bf1042 0x13401f408383b6 0x17ec4608aa1158e)) (q (w 0x53a026c4670832 0x1a7c32e868300ce 0x291c40c8c11025e 0x10cc20584110042) (w 0x11a42678821085e 0x3444a982c5057a 0x20b401887e50016 0x20c26287bf012a))))) (q (q (q (q (w 0x1f940688111021e 0x1f0a010c0830062 0x84073846104d2 0x20c23484c5111a) (w 0x71a010c7bf01aa 0x3411f40b9801a 0x51600688f681ab 0xb4a0b8c00d05ad)) (q (w 0x3449541bb801a 0x81e00689d0838f 0xf2a108c00d0719 0x3422c4217801a) (w 0x8fe0068ccc8453 0x4f2127c00d1989 0x34281413d801a 0x906006824084cf))) (q (q (w 0x3a006c00d0331 0x12d404641998e2a 0x9fe041808d88d2 0x2c13f81231059) (w 0xc43f280d10042 0x354194400b8106 0x5c42d680b88043 0x6fc010408384fa)) (q (w 0xc0c56d4021828a 0x1e82091c23713ea 0x2d34108427f813a 0x2e0d5800a8423) (w 0x1ea4145c1ed0a5d 0xa4e1d084fe851f 0xd4410849b074a 0x18a4277800b0fea)))) (q (q (q (w 0x203c00587f50b8a 0x20b409a8819179a 0x2bda14bc00b0fea 0x1814030897b03d2) (w 0x13bc14988210aa6 0x203c2e286290aa6 0x89400587f503ea 0x30d2030c829052e)) (q (w 0x1efc14781e981e2 0x4d440c800b0fea 0x20a400587f5105a 0x1b543d288b2851f) (w 0x2f3440784a91042 0x1fd45e6880f0b8a 0x1aa427142938016 0x11b426e8737080a))) (q (q (w 0xe643868803095a 0x18f214bcbcd101e 0x12a427785171242 0x11b404d80430afe) (w 0x12ec5af870d1006 0x208414982970572 0x15fc22a8bcd101e 0x2c3fa81351032)) (q (w 0x1fd44168035112e 0x18a414788290016 0x20a441681351032 0x13da005c00b0fea) (w 0x20a4030800b10ca 0x1862e184448017 0x330a005c1db0015 0x25940e341358292)))))) (q (q (q (q (q (w 0x188a147c4070f06 0xa4e30288e31046 0x1e9214bc0690cc5 0x71a14cc31915ca) (w 0x5160a2802100be 0x93a0e3c1bf0171 0x2a4140424f8976 0x20b404a87be8537)) (q (w 0x2e0d5800a812b 0x135214ec3ef001d 0x2a41a741c5838a 0x1c1a150c8c1007e) (w 0x20415042a38912 0x14038803e8103 0x1c607e803e800b 0x2dca07ec491127d))) (q (q (w 0x1b2152cb990a26 0x6145e9406d80e6 0x196c164868d035e 0x9dc0c580e90d62) (w 0x1ccc0ea407383a2 0x2c4c36a40e98d36 0x219434f84910912 0x9620c5c605057a)) (q (w 0x74c23d41d5899a 0x96401480c715b6 0x2ef2014c23711d2 0x2fac20b41d3839a) (w 0x5b434284f10b7e 0x83c35286d28557 0x9ae135881a855b 0x1ee2093c1270e4d)))) (q (q (q (w 0x94c4128b9f007a 0x1ec2157c5470a86 0x4740b941c98392 0xff40c1825c82e7) (w 0x4600887e68307 0x54e5fd815304b9 0xac628a86270a2d 0x84c12c85bb0472)) (q (w 0x7260e487f68473 0x60e2bf81d30305 0x92402fc05f038d 0x7b41828283064a) (w 0xbfc0778218838f 0x866302895b0d5e 0x33406384d10555 0x18143e488e911c6))) (q (q (w 0x20d2124c601046e 0x1eda141c6d706fe 0xaae3f6827f84fe 0x1fea159c54310d9) (w 0x49400d82bd8262 0x1b6c51942c5861a 0x309a165c9f511a2 0x3043cc42cd846e)) (q (w 0x63c17b8c548183 0x12c0f281d4831f 0x8dc20a82f516b6 0x1e020eac0c7019a) (w 0x20120f2c23715ae 0xdc3d542cf8efe 0x21bc13b87c885a3 0x1f0213bc23701e2))))) (q (q (q (q (w 0x74443742d38892 0x6cc5ac41d18f92 0x41c02841b3857e 0xa544084051821a) (w 0x67440d41078ff2 0x576102815c821b 0x2f0c12d804b00e5 0x1ce11b886f0f92)) (q (w 0x16aa042c08511e1 0x16aa0cecaef13be 0x11f216bcbeb09f2 0x167c26884ff0b72) (w 0x6741bd834105ae 0x161431a8b4b041e 0x1a5c35186a10d92 0x4d44f28712833b))) (q (q (w 0x25140238113033a 0x19fc4ee88e9022e 0x1a7c34d80e9036a 0x31c04282f90d42) (w 0x8dc03980d1019a 0x21610282aa80e7 0x29a039c15d00e6 0x452053c59f0b42)) (q (w 0x71a022c10f008a 0x1fa208bc12d0bf2 0x814086419d8392 0x1f62039c073036b) (w 0xb2412c41c78022 0x234436a85b70d6a 0xb260d785651336 0x182c12c88ab13bd)))) (q (q (q (w 0x7ac2d486370b6e 0x161c38681af0592 0xd7402881c4835f 0xe0c36c89310d9e) (w 0x16a41eb89e301a2 0x31f40f781f303d6 0x1462c3870d035e 0x1440abc1570c79)) (q (w 0x2c0ae80730b0e 0x1ce25d8a0280a3 0x43c08a804503b1 0x76630589de82bb) (w 0x9ac3d0804d1349 0x76426b41eb840a 0x7ac63086a10c6e 0x1994486815d01a2))) (q (q (w 0x52c00e88a50ce2 0x5fc0da800b0b3a 0x1643cd405180a2 0x238400741d98f62) (w 0x2b2007c4cb0992 0x4143fd41eb80f2 0x76c02b41ef8f6e 0x227216bc05103e7)) (q (w 0xbdc0bc42db955e 0x1cbc44a848d05b6 0x19406780ad0cf2 0x45408789f9008a) (w 0x23bc3ee80d10606 0x9ac40d87a1009a 0x4c4005801d0296 0x131459140658d8e))))))) (q (q (q (q (q (q (w 0x14403281b4815b 0x1e12028ca6d05ae 0x27dc2188433091a 0x19606881950056) (w 0x27e4512874f0da9 0x1ebc02c8798819f 0x656102826a82f3 0x1460058051088e)) (q (w 0x31406880730fb9 0xafc09c810c836b 0x6d40e883fd04fe 0x51c09341399036) (w 0x1441028138836b 0x1fc06f808280a3 0x65206fc8c1007e 0x1d12028c00b00a2))) (q (q (w 0xfec14e41398996 0xa40e98212832b 0x8dc20a857f1716 0x22041f082ac84ff) (w 0x150c2a288590bfe 0x9fc1c081ad0362 0x96c16541ad8b3a 0x6c611b87c9049a)) (q (w 0x5a40d881930599 0x13bc2b3828d02ca 0x1ed20b2c237082a 0x6c621281650512) (w 0x5a41a086c51101 0x15144048a5b14c2 0x15041c0837d0a86 0x6b402b852d0362)))) (q (q (q (w 0x6bc11c41ad884a 0x31455081830f3e 0x12ec45a8b150136 0x179c23384190afe) (w 0x7cc02881ad04a6 0x6b6536827e8137 0x8e20d7c05103e6 0x1e620d8c57f0306)) (q (w 0x1241af4239813a 0xf5c16484570a36 0x60c0d8815507ba 0x8e43d7415584a6) (w 0x8e6028815501a2 0x1ab434a86cd04a9 0x2b7c31f848d1782 0x936277825313f2))) (q (q (w 0x6bc04d823903e5 0x14b413f80568137 0x10943f781650fd6 0x80c2328890835f) (w 0xad4192834d07c2 0x20418282a10e52 0x55406284bb05c6 0x7b42f3800b03b2)) (q (w 0x1ec402881af0f36 0x6b40f340818136 0x6bc0aa81d8835f 0x26c04087d701a2) (w 0xa2c0bc408180a2 0xe4224815105a2 0x1440408447006a 0x15412940818016))))) (q (q (q (q (w 0xc6415c81e48137 0x2bc17a8b5d0366 0x111c0a581798636 0x13bc56f8254835f) (w 0x3d4034823b09f6 0x1b44343868f02ba 0x1a7c34d86710cca 0x329c0878115008a)) (q (w 0x1ca0aec14b017e 0x111c0c7815d018a 0x2040d7809b035e 0x9ba0ecc00b00a2) (w 0x2c411f80830272 0x4044778079032a 0x5743cc8727018a 0x22940bf80cf121a))) (q (q (w 0x20e0d784470296 0x282058cca90531 0x111c0c7815d01a2 0x6bc04d81d90106) (w 0x20e02880810016 0x33e0a5893502f1 0x10c12781b701bd 0x229448686630e52)) (q (w 0x1aa06fc00b0072 0x198c33681130162 0x1fac0d2813b0cf2 0x31c06f87f30a5a) (w 0x63c0ae80c5019a 0x230400280cf0296 0x572035c00b0072 0x1e4a06fc7d701a2)))) (q (q (q (w 0x327c0e2862903b6 0x52c0c780df006a 0x2c06782d100d6 0x26c04180510102) (w 0x204028800b019e 0xafc15c82cc80d7 0xb32040c23715ae 0xc6447481cb05de)) (q (w 0x52c0c68081063a 0x1fba040c23715ae 0x12cc01f408380aa 0x90443d845b01f2) (w 0x26e5a4846701ee 0x1054109857f03e5 0x34411b883903a2 0x1e72067c09b038e))) (q (q (w 0x1eca06fc7950baa 0x15c02c8c89015a 0x55c0d8405981be 0x2c02c80ad8afe) (w 0x12411089c480b3 0x33c02c40df81a2 0x16604d81c701a2 0x164067c2af0ff9)) (q (w 0xe40084059888e 0x3de138819d000e 0x21f202cc00b00b2 0xfa41d383830c16) (w 0x51c18d41398b12 0x8bc2bf83a90272 0xac5e180250756 0x313c33186e90dde)))))) (q (q (q (q (q (w 0x27d402580bf1952 0x75443787c9082a 0x2bc11b82f50366 0xd7a09cc059088e) (w 0x55e1588b7f0b12 0x407a821f0b76 0x1a7c36886650006 0x2bc05f86970d1a)) (q (w 0x19dc1b5851881eb 0x8ec33181798092 0x1a1407a84fb0b76 0x2fc057869f0cc2) (w 0x19e4335811081eb 0x16ec11d816302f2 0xafc0a3825904ba 0x55a07ac0f5194e))) (q (q (w 0x1a5c346869f0da2 0x111c09c80f4828f 0x8c43fc415780b2 0x11a4080802282c7) (w 0x8e25a89cf0f32 0x4e40ab80c502c6 0x44402389c482af 0x2eec0a38a770092)) (q (w 0x16422380af017e 0x314011404989de 0x8c04d87d88047 0x1ac09c81570092) (w 0xbdc31e402380a2 0x20dc21840498b16 0x6cc48e8123005a 0x34402480af05ea)))) (q (q (q (w 0x26e5dd8146805b 0xb407a84ef01be 0x12401180d10606 0x1ac02c8447015e) (w 0x80413c402380a2 0x4465af87d7045e 0x26e27780bf0135 0x1b3416c80cb199d)) (q (w 0x4ec5a088e10d1a 0x7d43f5809b018a 0x31e43a8803f0086 0x44404187d708da) (w 0x32e02c800b04e2 0x45402280eb052d 0x3bc6614045821e 0x11406680c70cc6))) (q (q (w 0xe409381b50162 0x9c404180590196 0x11602c80490016 0x12407a80df0135) (w 0x1c016c0d1005a 0x2c0118083008a 0x8e028806b00b2 0x15c062827f02a9)) (q (w 0x111c412852d166e 0x12602687aa808b 0x2094022881102ca 0x8c3f3844700a2) (w 0x20940408048808b 0x8c3f38051008a 0x25240c18626808b 0x1e1c4c383430c1a))))) (q (q (q (q (w 0x18a413f89671166 0x15c45e8c350696 0x76c2cd853d104a 0x14401180450fee) (w 0x71431482648093 0x2094024814b193e 0x14401180450fee 0x5dc0d68238808b)) (q (w 0x11421286fb00a2 0x12601182650046 0x124040818f02b9 0x5dc0688023104a) (w 0xa82022c051008a 0x74c014404983da 0x9dc5c58415059a 0x15fc02487ab046e))) (q (q (w 0x1f045ee875100ae 0x201401887f7104a 0x5409580128053 0x76c329401388da) (w 0xa418680158026 0x1f9c00588050bfa 0xa6011804500a2 0x84c082857f00ad)) (q (w 0x8dc41c81d1082a 0x109437d80d1104a 0x2b400440598f82 0x20943e080590f56) (w 0xb4005880501a2 0x1140148035104a 0x23a004c02300a2 0x8e508803f00de)))) (q (q (q (w 0x23f2014c195040e 0x12245f5886d0b3e 0x1b7400185bf0dae 0x4bc0c5868702da) (w 0x1f2443782370496 0x2512016c6050112 0x3a40b989dd008e 0x1163e4812f023a)) (q (w 0xc5e1828317c9 0x1a5c016870b008a 0x8dc125811d025e 0xb630280890f92) (w 0x1460048425046a 0x92c016818b00c9 0x16630280890f92 0x1962a0817b0fbd))) (q (q (w 0x92c01680590351 0x214004805100ca 0xadc5178248805b 0x17f42ce86510656) (w 0x14600584cf0c2e 0x1e2a02cc4cb0301 0x142007c467001e 0x4d43d8872903ba)) (q (w 0x11c089804b05da 0x167400780ed128a 0x3e42648140801f 0x1cbc01f81eb0236) (w 0x11e2338523027e 0x1ca403c828f03d5 0x3c02b80470f62 0x12c076813505da)))))))) (q (q (q (q (q (q (w 0x180411a80e90086 0x33430280890326 0x2401680c501a2 0x21401680d10242) (w 0xb608e8214801f 0x1b645178b3f187d 0x2c4c10c80770c36 0x334302875912b6)) (q (w 0xacc2828833005a 0x29cc5d08c9e808f 0x62415180968097 0x1d6401680470096) (w 0x424282886d1066 0x24302800f0566 0xc34092801a801f 0x3e004800f0037))) (q (q (w 0x7ca016c9dd021d 0x24007804795ea 0x112007c0090036 0x92c302801b8112) (w 0x181418d801a808b 0x6e00480850496 0x21b404580a711f9 0x23c436b837f08f2)) (q (w 0x1a3c0c285bf029e 0x9436f86750d06 0x1a6c0018001003e 0x1145e186a10d3e) (w 0x181411b886f0112 0xac04f811d0496 0x21430287c9008a 0xe00d800f0012)))) (q (q (q (w 0x15c09881ef0fd9 0xe00780030037 0x7e3f6807d0fb9 0x662012c2050ff5) (w 0x1ec5ab806105b2 0x7a015c4af08da 0x6c2ce8025040a 0xe00180d1001e)) (q (w 0x6e22d826904cd 0x2200fc7510091 0x1e82001c003008e 0xbfa00fc205003e) (w 0x116125811d0ad2 0x17f400f86530025 0x940f181210016 0x11406680d10c2e))) (q (q (w 0x1674004800f0006 0x7e10680448027 0xaf401580c10f5d 0x344009801f00ae) (w 0x3c0048045018a 0x29b400480470006 0x112c07783608007 0x4e1bf84130d5e)) (q (w 0x125406880d302a5 0x156436886ef0026 0x28bc0de80b712b6 0xb04302819711c6) (w 0x7e57a830d024a 0x484022c0c50055 0x1252023c00b000e 0x1a8436986f90026))))) (q (q (q (q (w 0x1c02380bf0496 0xe940cb830d024a 0x2c16088e3037a 0x4c16288008027) (w 0x240078003003e 0x82c0f587268027 0x1f8c149815f08ee 0x2cc1868125008a)) (q (w 0xb0447181bd074a 0x11e00f800b000e 0x4dc0b4853d0f2d 0x49405f824b04ba) (w 0x6f41d28247061a 0x1caa024c2c111c6 0x57c23b820b03d6 0x34402388010526))) (q (q (w 0x6f405983a50092 0xc3409282c111c6 0xc0078013003e 0x11411140138012) (w 0x1e7200fc00901a2 0x1f64012804d03aa 0x34400f87fd0fd2 0x7e0098003001e)) (q (w 0x97427e819702a5 0x92c12988e713b2 0x96160883901a6 0x185c2fe80150445) (w 0x4c012800b061a 0x2e0048003003e 0x1f64480804d0f39 0x3c012800b0fd2)))) (q (q (q (w 0x7c00980090006 0x260ca80228007 0x1e9a005c2050fd9 0xc0f8400f83b6) (w 0x3c4152821a8027 0xe542318390802b 0x3c40858c351066 0x561598014803f)) (q (w 0x4cc1ab82110231 0x1d32011c0030832 0x135400181cd091e 0x2bc45f8319141e) (w 0x512012c14b05ea 0x7dc26780458ca2 0xc05240478006 0xd5c47780290093))) (q (q (w 0xc0d0404b8006 0x18600181b880a3 0x95a032c00302e9 0xc131406b8006) (w 0x1de001826080df 0x36a03cc00301c1 0xc071407b8006 0x206001816a80fb)) (q (w 0xa7a041c0030521 0xc12140858006 0x22e001877a8113 0xb9a047c0030551) (w 0xc17940978006 0x27e00183008137 0xc42052c0030375 0xc0fe40a78006)))))) (q (q (q (q (q (w 0x2c60018356815b 0x1532059c00306d9 0xc10b40b78006 0x30600183d2817f) (w 0x103a063c0030709 0xc11440cb8006 0x346001846e819b 0x1272069c003058d)) (q (w 0xc29040db8006 0x38600184de81bf 0x4f2071c003023d 0xc28440e98006) (w 0x3b6001814281d7 0x70202ec00300b9 0xc1b940ef8006 0x35e00180d681eb))) (q (q (w 0x37207cc00304bd 0xc02940dd8006 0x41600181f680a7 0x62084c0030299) (w 0xc06140198006 0x42e001816e8187 0xca087c003044d 0xc00b40338006)) (q (w 0xe001800c802f 0x432006c0dd007d 0x1bcc41640dd950a 0x4460528128821b) (w 0x32c233887b007d 0x32c23380228227 0x2860f380a10047 0x2d2403d80590225)))) (q (q (q (w 0x8c3ec405980e6 0x31c01f40738fd2 0x18203dc08501c2 0x21403e80618212) (w 0x2a40b8807a8197 0xcc11f8281030e 0x1e6203dc0c30112 0x44e01187df003a)) (q (w 0x44c3cd87ef0039 0x8c3d8401d80e6 0x13400ec01d0f5e 0x4b405a87dc809b) (w 0xa1414382ed02fa 0x17ec02680c30202 0x13600e80890142 0x29fc58982f701f9))) (q (q (w 0x18144198865120e 0x32c055807b0fee 0x1fac3f480190186 0x94c02687b10fae) (w 0x28400e826d0112 0x184405c401d83ea 0x20c0e781ff010e 0x1234334404d83ea)) (q (w 0x93456f87f080e7 0x1cc4fc84ef034a 0x8b4012800e80e7 0x1744088400f803a) (w 0x104309827d0692 0xfc07c810900fe 0x106058806d00c6 0x243403987210f42))))) (q (q (q (w 0x2bc0a580250f3e 0x102031c1f50b3a 0x1fec380872b0b3a 0x1e7417a88b30f3a) (w 0x3e00e800f00c6 0x7ac00486550099 0xb2004c08f0e46 0x1874033806914d2)) (q (w 0x5245578bc10db2 0x123424388ef0012 0x2c4212848f04ea 0x1f02004c7b90f66) (w 0x195404d8865009a 0x2b840fc81ff0f7a 0x134c0a483d50e46 0x7d43d987b509aa))) (q (q (w 0x1e5405880050012 0x8fa002c01d001e 0x2c4142803f00ca 0x30c2fd80890202) (w 0x160028009802e 0x3e06d809f007d 0x1ec400e80250fd1 0x2ac14d4025800a)) (q (w 0xcc04f800f047e 0x2f4522402d8186 0x15744328a2d14f6 0xb437d8605091e) (w 0x943cd801913f2 0x1ec43f587ef0fd2 0x7d400e8425000a 0xb))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,135252883775671),(2,136354475802710),(3,8120885333),(4,1761463),(5,14362132566),(6,10000416902),(7,139100570443910),(8,1013426472713093184),(9,14295769252),(10,563011532582740023),(11,14429905031),(12,12281454625),(13,1013431976446320790),(15,68727060750391),(16,140750441906360),(17,1761493),(20,8855419046214707069073),(21,15101239444),(22,16980041814),(23,104465954168967),(24,15101255893),(25,16980041901),(26,8322211925),(27,1139528365683712054),(28,139102516093015),(29,309517049787042102961060036652),(30,139103321989175),(31,9798992004),(34,9298276037813631197368),(35,1135043461646917729),(36,16980123835),(37,1139542661550055569),(40,1098981675520901284),(41,2039993),(42,68177841971287),(43,16107044928),(44,16980304085),(45,55529901105197),(46,106115153993840),(47,12953534641),(48,1098979476094746757),(53,1107989974287310998),(55,1098981675520901268),(56,100615448576132),(58,279806489213132361438507622406),(59,103366442385556),(60,1745045),(61,139102516600982),(62,14295408773),(64,160531650748420),(65,2072821),(66,2007253),(68,1499315),(69,16980123837),(70,16980386007),(72,76473708544946561602035793),(73,118210453504183),(74,1117016410968490048),(75,1098981675520942244),(76,16107708528),(78,14429986999),(81,5476443726140886613743508215889926),(82,1548462),(83,103366442164357),(84,12282290311),(86,1107986675685253270),(88,1761427),(89,16442687572),(91,1581245),(93,18777576767992760172817794803836575788),(94,4612163453319438147601),(95,117110337847470),(96,125356741525558),(97,1515703),(99,1098981675520901253),(100,262474421304563426528397156373),(101,117110337847429),(102,9335183005970855198870),(103,68176902357078),(104,135802304004244),(105,3910998007541573992492),(106,12953575596),(107,1220755),(108,9298240003519321784412),(109,16980050067),(110,8486060782389037637687),(111,477416199211638828),(112,117110606332051),(113,139103321989304),(114,279806489213186415080067735584),(116,1107991623487553702),(117,968375087236694166),(118,1135024766794563705),(119,14295769271),(121,47832917008403),(122,16980287672),(123,9335016339795132284992),(124,16107348102),(127,68727664771117),(129,1035945576267456614),(130,1581241),(131,8412584592953274302560),(132,1351813),(133,1417381),(134,16912449656),(135,1153027620231151792),(139,127006546559159),(150,15503646887),(162,17181450424),(168,139096341798967),(172,463926291318824992),(173,508962289740341333),(179,486444291670253573),(184,16980091054),(195,12282355879),(200,59380405968901),(205,963886880704634934),(207,968375087236694163),(209,563012080190849079),(211,828759099600830600),(213,249),(222,8389492796),(223,12953460909),(225,2535581006945598143874949244633132),(227,954831297166606400),(228,1013427572224737344),(235,869298094524063793),(237,241),(239,16174817457),(240,968379483134885942),(244,62129319895095),(250,229),(253,1581168),(258,231),(260,37783433305409793953341494),(270,16913170516),(273,14228103252),(274,16643981414),(277,127005942538327),(278,15033303136),(281,563012082741026871),(287,12819292332),(290,96768634265735),(296,563017030140862524),(297,7181353014),(309,1035945570361876582),(330,139103321989303),(339,33539064520726),(341,1035883995160117302),(344,272378848977474111988048445484),(345,1024107),(359,1008874494372872279),(360,963870384137904182),(361,7896071222853985009728),(362,1139536064412590180),(368,1080982120351064196),(395,563017027993190445),(407,15089999660526313381934),(423,869295895434543239),(444,1459212463857246217),(487,68726725288027),(529,62129320009798),(554,1139547059529613432),(588,1116993323036344440),(600,62129320009773),(643,1139547610023633080),(648,1103486374659940518),(663,828762944334258263),(685,20771479608896829021843539257555632174),(690,7583948862),(705,508963389318815791),(816,1751958533056086060),(823,1117010369560707136),(826,3318031),(829,1153060608666992819),(843,1769972931565568044),(847,1819512527466643500),(855,6107619350),(893,138552828133500),(905,279807698249605411214385856528),(914,16912449638),(921,32040297616812779986280454),(925,1040432681274720431),(929,26939511439377),(939,828762948495523990),(940,68727664812109),(958,68727664648261),(1000,1008906931979452512),(1008,67077793480751),(1049,1024062),(1054,60477502054422),(1073,14228062292),(1076,12885737536),(1078,1024110),(1084,8389509182),(1087,8389140535),(1089,15033368672),(1113,7584145470),(1120,14295687315),(1143,16980336855),(1150,8389492828),(1153,6510313537),(1154,8855464076159572877366),(1172,1135007721545826428),(1178,5839003703),(1185,9999482902),(1209,60480052568102),(1213,62129320009766),(1233,105011749986407),(1247,62129655570480),(1269,7584178224),(1276,53332421550112),(1278,47833453936695),(1298,508960089911697440),(1299,7584178256),(1301,563012082607079492),(1303,68727060865084),(1314,33853834064321745236099088),(1320,7181475876),(1331,55531578957860),(1341,67076719501344),(1346,62129319714871),(1367,53331615809553),(1371,436895898266763281),(1390,56631426162767),(1391,463924644199129120),(1396,12885819456),(1399,34156176249234388490338350),(1402,8389533799),(1417,8188207183),(1445,7584096273),(1447,15101255815),(1453,35737819299862),(1468,8523251547150365376678),(1477,7382458423),(1506,75566940623003356736667826),(1529,307043285955912527111399260236),(1537,3763342978061292322820),(1572,55531914371117),(1584,7382507579),(1590,5839167543),(1616,97314363261008),(1631,563012082606833700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7605b80d50649 0x4140df810b034d 0x77c323810e804b 0x42403b40418116) (w 0x72031c03f009b 0x84085865103be 0x108c56f807480cb 0x1f4026406789de)) (q (w 0x2d2c393404d807e 0x23bc05880490052 0x18a014c7e30fce 0x191c014406381f2) (w 0x1f9c04581050042 0x192010c0050046 0x4e0828013016e 0x8430b81db008d))) (q (q (w 0x3840264021800a 0x1f6402c80128047 0x1942010c0050042 0xa6082814503b6) (w 0x11e05d8add0e25 0x94407f80df1065 0x11a026c605091e 0x160c2588b8b0292)) (q (w 0x2fca023c57f01ca 0x15fc4fc8a25155e 0x1cb4403814907c2 0x13bc023405983ea) (w 0x11c5a5872e808f 0xf843984047861a 0x12c02c8047144e 0x8140ed80990c2e)))) (q (q (q (w 0x11e01080050052 0x42c2b7867b00a1 0x414323804101aa 0x32020c08b0106) (w 0x2adc033400d81ae 0x1c8415580430292 0x2c4025820500c6 0x22c1298105061a)) (q (w 0x2743cf80410f4e 0x8143d0404383ea 0x11c021802880b3 0x12010c0050042) (w 0x2b7465040298052 0x2e2c17680bb064a 0x13bc2bf84b11166 0x1ff43fc82050ff6))) (q (q (w 0x41402088010116 0x84002802903ea 0x10c049879c8087 0x8600281050042) (w 0x41407a80130009 0x9143944013800a 0x18c02f801d1696 0x191c06d80490fe6)) (q (w 0x13405b81450df6 0x4143f780130fae 0x4e00280210fd2 0x41402e859d0089) (w 0x8400280130f36 0x84009879b005a 0x20a404884d68027 0x5240258736803b))))) (q (q (q (q (w 0x1fd40208803003a 0x1600280290026 0x7d43da887f1021 0x160d580048027) (w 0xd4223893505a5 0x8649a87be803b 0x1401080150039 0x30c0c38756802b)) (q (w 0x24a4010c0bf003b 0x30c04480390196 0xb6061802e8053 0x1bec019823f001e) (w 0x3e06184470052 0xb42014c22b04d5 0x8a007c447001e 0x30c0c380a902e2))) (q (q (w 0x111c03d8454805f 0x2240658499000a 0x1422384550186 0x8fc5bc40418f52) (w 0x10441640439032 0x3e0028015001e 0x135c05e84891489 0x1d641598a7b1206)) (q (w 0x3c57486050296 0xe43e0400f8356 0x3b441640158f7e 0x11616887a88083) (w 0x1bea007c1fb001d 0x12023c44702a2 0x1400a8049926a 0x12c02487ae8097)))) (q (q (q (w 0x2042024c005006a 0x12e0fa880f05aa 0x20b4014c52f0051 0x14ba026c0c3088e) (w 0xbc01980430186 0x3c061804d0072 0x111c02480450112 0x30c0144043800a)) (q (w 0x10c3f28029888e 0x111c01a8049008a 0x37a021c00f000a 0x11340de85b91892) (w 0x1ed43dc85531066 0x3c002887f01e2 0x822024c1f50086 0x1365898a2f079e))) (q (q (w 0x14bc05f873b100d 0x7d43cf80c10112 0x154c302804c80bb 0x14024805d009b) (w 0x1eba024c043001e 0x56c009405d90fe 0x1f6a009c61700ba 0x1340fa880f000e)) (q (w 0x10c024801300bb 0x4e0d5800f000a 0xe601c81e90449 0xe4022802f069d) (w 0x111c020808b0046 0x4c082800f000a 0x3c00f80238356 0x3bc3cf401f800a)))))) (q (q (q (q (q (w 0x3c00f804d03ea 0xda009c0230026 0x111c37d80470052 0x3c002803510c6) (w 0x31b43ed401f8026 0x56c10e402383ea 0x7c30b805d0046 0x6ac002800f0026)) (q (w 0x141678882801f 0x1f440104013801e 0x3c04480c30196 0x86007822c803f) (w 0x16c2dd8b5b01a5 0xa9c2ad877d1456 0x1ff421280f10d5e 0x154c3f08a2f1626))) (q (q (w 0x3c3fc8021000a 0x4e0fa80130c0a 0x3c009801f0f39 0x1f6400388828027) (w 0x1600780050026 0xaa007c0530a0d 0x1c400e401380f2 0x22406580bf1182)) (q (w 0x7d43cf80c1003f 0x3340968bc48043 0xfc21080fb033e 0x30c00b8033018e) (w 0x7d404180890bf6 0x133c01881c6802f 0x5c40f080ac8047 0x1e542fd80c3002e)))) (q (q (q (w 0x2343f940178f82 0x76c415800503b6 0x404262801a8053 0x11a4014887f0f4e) (w 0x140ed80570fe6 0x12014c9350037 0x10400a402b8026 0x111c267801101ee)) (q (w 0x126403d4011800e 0x42424c40158196 0x34068807700d6 0x1444030402f805a) (w 0x29400e81870932 0x224016802f001a 0x1e9c061801e801b 0x20a400387e30052))) (q (q (w 0x76c02b81db0036 0x1e4037401b8356 0x133c10280dc803b 0x1200fc0050036) (w 0x7e00f87ab011a 0xaec01d820501b1 0x161c2c283170346 0xc411188790a86)) (q (w 0x181430b859d000a 0x7d400d823305ea 0x70c3cc4029803e 0x161c15d82c30062) (w 0x241443681bd1626 0x167400282530f3e 0xa40fa86050036 0x3184158401f803e))))) (q (q (q (q (w 0x15fc27781590962 0x2400f40298036 0x6c459800a8013 0x2ea00fc2f50012) (w 0x7c3cd402d8776 0x250c037401f8012 0xbb40738319056e 0x17e40968b79050e)) (q (w 0x1fdc04180290fda 0x9b400487ef0fd6 0x7c06180190112 0x21400e402f83ea) (w 0xb0c0e187d7003b 0x2c4c2c382b70576 0x2243f7886d037a 0x154c302801f0186))) (q (q (w 0x243f5801b005e 0xf43cf400983ea 0x133c40887b5020e 0x22cc00d401f83ea) (w 0x8c0648742805f 0x8e34b86a3041e 0x724011802d0b51 0x13bc2c184230afe)) (q (w 0x2400f801b0962 0x2e2c0178273000a 0x7c4b984cf019e 0x6c2bf80050012) (w 0x1eac08280e28047 0x24011802d8f2a 0x244344023800a 0x19843428080805f)))) (q (q (q (w 0xbc01e87248063 0x2401680050046 0x29c0124023800a 0xb8400b800301d2) (w 0x9b400d859d01d6 0x6a001c0c30bf6 0xa5440d401792f6 0x5f4096801710d2)) (q (w 0x72400f80230006 0x6a001c009000a 0x26017800315ea 0x41405b80b100c5) (w 0x7e1028806802f 0x6c2ce8b4f002d 0x2a004c009000a 0x6c004886d0afe))) (q (q (w 0x2a1400d40038006 0x17f400180050022 0x15400c80288013 0x2416885fd0096) (w 0x140088003088e 0x6a004c5fd0006 0x2bbc0b3400b8aca 0x16ec11e87331806)) (q (w 0x2d6c13d804f0b0e 0x3c44fe86af107a 0x2c079800900aa 0xc223804b0036) (w 0x1400882f50bfa 0x8fa005c5fd0006 0xc6415b80510216 0x445bc801905da))))))) (q (q (q (q (w 0x1c05980c3025a 0xb4404485fd000a 0x111c004826b0016 0xbd441980098006) (w 0x2c009819a8017 0x2e0018447000a 0xc00380210fb5 0x460fa800b04da)) (q (w 0xde400080270145 0xc3c2d583e50682 0x1b2437586751066 0x2944533832f0d3e) (w 0x1400384cf197e 0x18143f082c30576 0x6c00180090aa6 0x4540c880308003))) (q (q (w 0x1dc04280c50fbe 0x1f840008161012e 0x2c4c15b82bb0586 0x442a988fd037a) (w 0xc003801b0186 0x2c00c80090c0a 0x6c57a801e8003 0x16a005c1f50012)) (q (w 0x133c2ad80d30efa 0x1f845898005000e 0xc00485530c0a 0x4140eb40078036) (w 0x150c3dc89eb0c72 0x4600486050036 0x3c435782a7000d 0x6c2a981bd0002)))) (q (q (q (w 0x15fc02c80030012 0x6f415b801110da 0x2400d800b0aa6 0x22400e40078002) (w 0x45c08140118186 0x21b42bf80110cde 0x2c2a981bd056e 0xc2fe84470036)) (q (w 0x600380010012 0x43411282330035 0xc22384550f52 0x1e0d5802b0002) (w 0x43404a800f038d 0xc00284cf006a 0x26fc00d40058002 0x80c4d183248013))) (q (q (w 0x1efc08282b70012 0x1400d880f0aa6 0x28bc0fa8001000e 0x14000880f0036) (w 0x411281f5000e 0x30c00a40058356 0x1f9408680050112 0xe0018001006a)) (q (w 0x6c00189a30019 0x89400080050186 0x1ab0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h20 h28 h33 h44 h47 h58 h59 h63 h64 h78 h79 h80 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4137,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,Z2053,Z3101⟩,⟨(R u78 Z287 78),Z1388,(R u101 Z2317 101),Z3469⟩,⟨(R u79 Z557 79),(R u79 Z1582 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨Z956,(R u37 Z1880 37),Z2812,Z4039⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z373,(R Z1445 u76 76),Z2358,Z3525⟩,⟨(R u78 Z651 78),Z1647,(R u116 Z2677 116),Z3902⟩,⟨(R u116 Z1031 116),(R u37 Z1910 37),Z2863,Z4058⟩⟩,⟨⟨Z87,Z1256,Z2167,Z3302⟩,⟨(R u65 Z443 65),Z1513,(R u79 Z2412 79),Z3612⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1734 u33 33) u36 36),(R u37 (R u21 Z2710 21) 37),Z3986⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),(R u121 Z2930 121),Z4077⟩⟩,⟨⟨(R u65 Z130 65),Z1335,Z2221,Z3323⟩,⟨(R u78 Z504 78),Z1541,Z2482,Z3689⟩,⟨Z883,(R (R Z1788 u33 33) u36 36),Z2774,(R Z4018 u20 20)⟩,⟨(R u85 Z1109 85),Z2031,(R u121 Z2975 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1196,Z2057,(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),Z1392,Z2332,Z3495⟩,⟨(R u12 Z567 12),(R u79 Z1591 79),(R u116 Z2580 116),Z3817⟩,⟨Z970,(R u101 Z1891 101),(R u63 Z2823 63),Z4043⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,Z2126,Z3205⟩,⟨(R Z400 u80 80),(R u21 Z1455 21),(R u78 Z2365 78),Z3557⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1655 u80 80),(R u116 (R u100 Z2683 100) 116),Z3908⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2185,Z3306⟩,⟨(R u12 Z463 12),(R Z1524 u14 14),(R u79 Z2421 79),Z3641⟩,⟨(R u12 Z795 12),(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z3998⟩,⟨Z1076,(R u101 Z1988 101),(R u121 Z2934 121),Z4088⟩⟩,⟨⟨(R u12 Z152 12),Z1339,(R u100 Z2254 100),Z3328⟩,⟨(R u12 Z515 12),(R u78 Z1545 78),(R Z2486 u80 80),Z3694⟩,⟨Z903,(R u100 Z1801 100),Z2778,(R Z4024 u20 20)⟩,⟨(R u21 Z1130 21),(R Z2036 u36 36),(R u121 Z2979 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1205 u20 20),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),Z1424,Z2343,Z3503⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1609,Z2606,Z3824⟩,⟨Z980,(R u101 Z1896 101),Z2842,Z4047⟩⟩,⟨⟨(R u65 Z63 65),Z1231,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3209⟩,⟨(R Z405 u80 80),(R u85 Z1482 85),Z2369,Z3598⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R u116 (R u100 Z2687 100) 116),Z3912⟩,⟨(R u21 Z1052 21),(R u101 Z1939 101),Z2909,Z4069⟩⟩,⟨⟨(R Z113 u131 131),Z1293,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R Z3311 u127 127)⟩,⟨(R u12 Z475 12),Z1530,Z2450,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2753,Z4004⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z2939 121),Z4096⟩⟩,⟨⟨(R u100 Z177 100),Z1353,(R u100 Z2263 100),Z3357⟩,⟨(R u12 Z522 12),(R u63 Z1557 63),(R Z2511 u33 33),Z3706⟩,⟨Z923,Z1817,Z2795,(R Z4028 u20 20)⟩,⟨(R u21 Z1142 21),Z2045,Z2998,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1217,(R u121 Z2093 121),Z3166⟩,⟨(R Z349 u69 69),Z1431,(R Z2353 u14 14),Z3519⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3868⟩,⟨(R u116 Z1019 116),Z1905,(R Z2856 u127 127),Z4054⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2161,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z421 1),Z1501,(R u78 Z2373 78),Z3608⟩,⟨(R u79 Z765 79),Z1712,(R u116 (R u100 Z2692 100) 116),Z3916⟩,⟨(R u85 Z1061 85),Z1958,(R u57 Z2926 57),Z4073⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,Z3318⟩,⟨(R u78 Z492 78),Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2767,Z4010⟩,⟨(R u85 Z1103 85),Z2020,(R u121 Z2943 121),Z4115⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3427⟩,⟨(R u79 Z551 79),(R u63 Z1566 63),Z2548,Z3749⟩,⟨Z929,(R u37 Z1873 37),Z2802,(R Z4032 u20 20)⟩,⟨(R u85 Z1157 85),(R u100 Z2049 100),(R u121 Z3040 121),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1182,(R u100 Z2054 100),Z3105⟩,⟨(R u78 Z288 78),Z1389,Z2325,Z3473⟩,⟨Z558,Z1584,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩,⟨(R Z957 u20 20),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2813,Z4040⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4157,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1223,(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R Z1446 u76 76),(R u78 Z2359 78),Z3546⟩,⟨(R u79 Z656 79),Z1650,(R u116 (R u100 Z2679 100) 116),Z3903⟩,⟨(R u116 Z1033 116),(R u37 Z1911 37),Z2869,Z4059⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2168,Z3303⟩,⟨Z455,Z1515,Z2413,Z3613⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1735 u33 33) u36 36),(R u37 (R u21 Z2716 21) 37),Z3988⟩,⟨(R u85 Z1068 85),(R u37 Z1974 37),(R u121 Z2931 121),Z4082⟩⟩,⟨⟨Z139,Z1336,Z2222,Z3325⟩,⟨Z505,(R u78 Z1542 78),(R Z2483 u80 80),Z3690⟩,⟨Z900,(R u100 Z1796 100),Z2775,(R Z4019 u20 20)⟩,⟨(R u85 Z1111 85),(R Z2032 u36 36),(R u121 Z2976 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1197,Z2064,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z326 u5 5) u15 15),Z1393,Z2335,Z3498⟩,⟨(R u12 Z570 12),(R u79 Z1596 79),Z2586,Z3820⟩,⟨Z971,(R u101 Z1892 101),(R u63 Z2824 63),Z4044⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2135,Z3206⟩,⟨(R Z401 u80 80),(R u21 Z1456 21),Z2366,Z3559⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1656 u80 80),(R u116 Z2684 116),Z3909⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3307⟩,⟨Z469,(R Z1525 u14 14),(R u79 Z2426 79),Z3642⟩,⟨(R u12 Z796 12),(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),(R u121 Z2935 121),Z4090⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1340,(R u100 Z2257 100),Z3351⟩,⟨(R u12 Z516 12),(R u78 Z1546 78),(R Z2487 u80 80),Z3696⟩,⟨(R Z904 u20 20),Z1808,Z2790,(R Z4025 u20 20)⟩,⟨(R u21 Z1131 21),(R u100 Z2042 100),(R u121 Z2980 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1213,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R u79 Z335 79),Z1425,Z2346,Z3505⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1614,Z2613,Z3825⟩,⟨Z981,(R u101 Z1898 101),Z2851,Z4048⟩⟩,⟨⟨(R u65 Z64 65),Z1232,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3210⟩,⟨(R u1 Z408 1),(R u85 Z1488 85),(R u78 Z2370 78),Z3602⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1698 65) 101),(R u116 (R u100 Z2689 100) 116),Z3913⟩,⟨(R u21 Z1057 21),(R u101 Z1940 101),(R u57 Z2923 57),Z4070⟩⟩,⟨⟨(R u65 Z116 65),Z1296,Z2197,(R Z3312 u127 127)⟩,⟨Z479,(R u78 Z1532 78),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2764,Z4007⟩,⟨(R u21 Z1083 21),Z2009,(R u121 Z2940 121),Z4098⟩⟩,⟨⟨Z179,Z1358,(R u100 Z2266 100),Z3359⟩,⟨Z528,Z1558,Z2537,Z3742⟩,⟨Z924,(R u116 (R u100 Z1858 100) 116),Z2796,(R Z4029 u20 20)⟩,⟨(R u21 Z1143 21),Z2046,(R u121 Z3028 121),Z4129⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1218,(R u121 Z2096 121),Z3167⟩,⟨Z353,Z1433,(R Z2354 u14 14),Z3521⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3899⟩,⟨(R u116 Z1022 116),(R u37 Z1906 37),(R Z2858 u127 127),Z4055⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2164,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z429 u137 137),Z1504,(R u78 Z2374 78),Z3609⟩,⟨(R u79 Z766 79),Z1729,(R u116 (R u100 Z2693 100) 116),(R Z3981 u20 20)⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),(R u57 Z2927 57),Z4074⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,Z3319⟩,⟨Z495,(R u78 Z1538 78),Z2464,Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2768,Z4012⟩,⟨(R u85 Z1106 85),Z2021,(R u121 Z2944 121),Z4116⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3428⟩,⟨Z554,(R u63 Z1571 63),Z2551,Z3756⟩,⟨Z932,(R u37 Z1875 37),Z2803,Z4034⟩,⟨(R u85 Z1159 85),(R u100 Z2050 100),(R u121 Z3041 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4139,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1190,(R u100 Z2055 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z291 78),Z1390,Z2329,Z3488⟩,⟨(R Z562 u76 76),(R u79 Z1585 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),(R u63 Z2814 63),Z4041⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4158,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1224,Z2117,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u21 Z1449 21),Z2361,Z3551⟩,⟨(R u78 Z702 78),(R Z1653 u80 80),(R u116 Z2680 116),Z3905⟩,⟨(R u116 Z1035 116),(R u37 Z1913 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2169,Z3304⟩,⟨Z459,Z1518,(R u79 Z2415 79),Z3632⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z1749 100),(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨(R u85 Z1069 85),(R (R Z1983 u47 47) u167 167),(R u121 Z2932 121),Z4084⟩⟩,⟨⟨Z141,Z1337,Z2250,Z3326⟩,⟨(R Z509 u76 76),(R u78 Z1543 78),(R Z2484 u80 80),Z3691⟩,⟨Z901,(R u100 Z1799 100),Z2776,(R Z4021 u20 20)⟩,⟨(R u85 Z1112 85),(R Z2033 u36 36),(R u121 Z2977 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4144,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R u57 Z2067 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z331 79),Z1421,Z2340,Z3500⟩,⟨(R u12 Z576 12),Z1606,Z2592,Z3821⟩,⟨Z972,(R u101 Z1894 101),(R u63 Z2826 63),Z4045⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3207⟩,⟨(R Z403 u80 80),(R u21 Z1458 21),Z2367,Z3560⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1657 u80 80),(R u116 (R u100 Z2685 100) 116),Z3910⟩,⟨(R u21 Z1048 21),(R u101 Z1936 101),(R u116 Z2896 116),Z4066⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3309⟩,⟨(R u12 Z473 12),Z1527,(R Z2429 u127 127),Z3644⟩,⟨Z797,(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z2937 121),Z4093⟩⟩,⟨⟨Z173,Z1341,(R u100 Z2260 100),Z3352⟩,⟨(R u12 Z520 12),Z1553,Z2488,Z3697⟩,⟨(R Z906 u20 20),Z1810,Z2793,(R Z4026 u20 20)⟩,⟨(R u21 Z1133 21),(R u100 Z2043 100),(R u121 Z2981 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨(R u79 Z343 79),Z1427,(R Z2351 u14 14),Z3506⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1620,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3854⟩,⟨Z982,(R u101 Z1901 101),(R Z2853 u127 127),Z4050⟩⟩,⟨⟨(R u65 Z66 65),Z1235,Z2154,(R u63 Z3226 63)⟩,⟨(R u1 Z411 1),Z1496,(R u78 Z2371 78),Z3603⟩,⟨(R u79 Z762 79),(R u101 (R u65 Z1703 65) 101),(R u116 (R u100 Z2690 100) 116),Z3914⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u57 Z2924 57),Z4071⟩⟩,⟨⟨(R u65 Z117 65),Z1305,Z2200,(R Z3315 u127 127)⟩,⟨(R Z484 u14 14),Z1533,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,Z2765,Z4008⟩,⟨(R u21 Z1085 21),Z2011,(R u121 Z2941 121),Z4100⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2272 u76 76),Z3388⟩,⟨(R Z538 u15 15),(R u63 Z1560 63),Z2541,Z3746⟩,⟨Z926,(R u116 (R u100 Z1861 100) 116),Z2797,(R Z4030 u20 20)⟩,⟨(R u21 Z1144 21),Z2047,(R u121 Z3029 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1219,(R u121 Z2100 121),Z3168⟩,⟨Z370,Z1435,(R Z2355 u14 14),Z3522⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2646,(R Z3900 u20 20)⟩,⟨(R u116 Z1024 116),(R u37 Z1907 37),Z2859,Z4056⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),Z2165,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1507,(R u78 Z2375 78),Z3610⟩,⟨(R (R u79 Z771 79) u80 80),Z1730,(R u116 Z2695 116),(R Z3982 u20 20)⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u57 Z2928 57),Z4075⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,Z3321⟩,⟨(R u78 Z502 78),Z1539,Z2473,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1786 u33 33) u36 36),Z2770,Z4014⟩,⟨(R u85 Z1107 85),Z2025,(R u121 Z2945 121),Z4117⟩⟩,⟨⟨Z247,Z1377,(R (R Z2299 u47 47) u173 173),Z3445⟩,⟨(R u79 Z555 79),(R Z1574 u15 15),Z2560,Z3765⟩,⟨Z936,(R u37 Z1876 37),Z2806,Z4035⟩,⟨(R u85 Z1166 85),Z2051,Z3052,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4141,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1191,(R u100 Z2056 100),(R u57 Z3111 57)⟩,⟨(R u78 Z293 78),Z1391,Z2330,Z3491⟩,⟨(R u12 Z566 12),(R u79 Z1587 79),(R u116 Z2579 116),Z3816⟩,⟨Z967,(R u101 Z1890 101),(R u63 Z2815 63),Z4042⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4159,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1225,Z2124,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z376 u136 136),(R u21 Z1452 21),(R u78 Z2362 78),Z3553⟩,⟨(R u78 Z705 78),Z1654,(R u116 (R u100 Z2681 100) 116),Z3907⟩,⟨Z1036,(R Z1931 u166 166),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),Z2170,Z3305⟩,⟨(R u12 Z462 12),(R Z1521 u14 14),(R u79 Z2417 79),Z3639⟩,⟨(R u12 Z794 12),(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z2933 121),Z4086⟩⟩,⟨⟨(R u12 Z146 12),Z1338,(R u100 Z2251 100),Z3327⟩,⟨Z512,Z1544,(R Z2485 u80 80),Z3692⟩,⟨Z902,(R u100 Z1800 100),Z2777,(R Z4023 u20 20)⟩,⟨Z1129,(R Z2034 u36 36),(R u121 Z2978 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨Z333,Z1422,Z2341,Z3501⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1608,Z2594,Z3823⟩,⟨Z979,(R u101 Z1895 101),Z2829,Z4046⟩⟩,⟨⟨(R u65 Z62 65),Z1230,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3208⟩,⟨(R Z404 u80 80),(R u21 Z1462 21),(R u78 Z2368 78),Z3561⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1658 u80 80),(R u116 Z2686 116),Z3911⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),Z2899,Z4068⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨(R u12 Z474 12),(R u78 Z1529 78),Z2435,Z3645⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R u121 Z2938 121),Z4094⟩⟩,⟨⟨(R u100 Z174 100),Z1352,Z2261,Z3353⟩,⟨(R u12 Z521 12),Z1554,(R u57 Z2490 57),Z3701⟩,⟨Z920,Z1811,Z2794,(R Z4027 u20 20)⟩,⟨(R u21 Z1140 21),(R u100 Z2044 100),(R u121 Z2982 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,(R Z2086 u33 33),Z3158⟩,⟨(R u79 Z346 79),Z1429,(R Z2352 u14 14),Z3517⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3866⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),(R Z2854 u127 127),Z4052⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2158,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1500,Z2372,Z3604⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1704 65) 101),(R u116 Z2691 116),Z3915⟩,⟨(R u85 Z1060 85),Z1957,(R u57 Z2925 57),Z4072⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2207,Z3317⟩,⟨(R u78 Z491 78),(R u78 Z1536 78),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2766,Z4009⟩,⟨(R Z1102 u150 150),Z2019,(R u121 Z2942 121),Z4114⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3417⟩,⟨(R u79 Z550 79),(R u63 Z1562 63),Z2547,Z3747⟩,⟨Z927,(R u100 Z1866 100),Z2799,(R Z4031 u20 20)⟩,⟨(R u85 Z1156 85),(R u100 Z2048 100),(R u121 Z3039 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1220,(R u121 Z2102 121),Z3178⟩,⟨Z371,(R Z1444 u76 76),Z2356,Z3524⟩,⟨(R u79 (R u78 Z648 78) 79),Z1641,(R u116 (R u100 Z2676 100) 116),Z3901⟩,⟨(R u116 Z1030 116),(R u37 Z1908 37),Z2862,Z4057⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2166,Z3301⟩,⟨(R u65 Z437 65),Z1511,Z2409,Z3611⟩,⟨(R (R u79 Z772 79) u80 80),Z1732,Z2700,Z3984⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4076⟩⟩,⟨⟨(R u65 Z129 65),Z1331,Z2220,Z3322⟩,⟨(R u78 Z503 78),(R u78 Z1540 78),Z2475,Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1787 u33 33) u36 36),Z2771,(R Z4017 u20 20)⟩,⟨(R u85 Z1108 85),Z2026,(R u121 Z2973 121),Z4118⟩⟩,⟨⟨(R u78 Z284 78),Z1385,(R u101 Z2304 101),Z3447⟩,⟨(R u79 Z556 79),Z1580,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩,⟨Z954,(R u37 Z1879 37),(R u63 Z2811 63),Z4037⟩,⟨(R u85 Z1167 85),Z2052,Z3097,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
