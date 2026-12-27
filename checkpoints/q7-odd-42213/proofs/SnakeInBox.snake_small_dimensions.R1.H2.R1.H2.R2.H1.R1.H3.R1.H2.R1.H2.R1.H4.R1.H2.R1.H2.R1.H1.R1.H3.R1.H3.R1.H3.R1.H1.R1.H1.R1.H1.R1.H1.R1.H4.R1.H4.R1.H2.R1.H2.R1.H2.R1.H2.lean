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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 7449468967) (lf 15101206735) (lf 16577650871)) (node (lf 11611021453) (lf 9002857885867424759956) (lf 16711950553) (lf 3244315)) (node (lf 14429642899) (lf 12685058221) (lf 1876069) (lf 3211615)) (node (lf 8412490009117514285188) (lf 14430036103) (lf 139104127590573) (lf 16644374648))) (node (node (node (lf 2483134469) (lf 131956831289446) (lf 2483134469) (lf 2483134469)) (lf 62126769446957) (lf 1728595) (lf 68726792364093)) (node (lf 44532435656713) (lf 9076626847213796245654) (lf 12839366271999406669900) (lf 3326247)) (node (lf 1269907) (lf 12953575607) (lf 61029808136231) (lf 3187075)) (node (lf 8486285992611741450374) (lf 876623) (lf 1080995317913796782) (lf 13087719478))) (node (node (lf 1006706695) (lf 106114751733905) (lf 50583239802948) (lf 141304224751841)) (node (lf 3025491222364862709779) (lf 4094124083) (lf 16980386013) (lf 3178813)) (node (lf 12819062935) (lf 869299194305118384) (lf 1876137) (lf 136349106503696)) (node (lf 1433773) (lf 7315529805) (lf 811059) (lf 126456722931776))) (node (node (lf 13355901063) (lf 12550840499) (lf 135804250415255) (lf 3260675)) (node (lf 117110136283283) (lf 11658630518499585720364) (lf 6510321697) (lf 3195211)) (node (lf 1368227) (lf 14295867589) (lf 68727060930661) (lf 16107044899)) (node (lf 4094009357) (lf 7449747535) (lf 1728691) (lf 117661971955796)))) (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 123709085573265) (lf 2056315)) (node (lf 13758734477) (lf 1499191) (lf 1007707) (lf 3293473)) (node (lf 14429905047) (lf 1564735) (lf 59930162274341) (lf 3342687)) (node (lf 56628540137479) (lf 127008023044231) (lf 1957999) (lf 13087703092))) (node (node (node (lf 9463472261) (lf 16108052592) (lf 9463472261) (lf 9463472261)) (lf 11216124835161333678124) (lf 5839151123) (lf 68726725247036)) (node (lf 2951695242168969052172) (lf 101717107974313) (lf 12839492374438441812044) (lf 3260715)) (node (lf 12550627475) (lf 1581121) (lf 60480052314150) (lf 98965710602256)) (node (lf 101716705222821) (lf 1679555) (lf 62129856946257) (lf 125356540198966))) (node (node (lf 1543626759) (lf 8855301943827497320616) (lf 121510330671253) (lf 141304224555201)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 16980353229) (lf 3211583)) (node (lf 12751945870) (lf 1153027620231119024) (lf 2039977) (lf 12080930868)) (node (lf 1433763) (lf 3984911095072614285324) (lf 2056437) (lf 136352327729216))) (node (node (lf 1140924423) (lf 12550824083) (lf 1108004270019068054) (lf 3350935)) (node (lf 117110136283269) (lf 106115557187765) (lf 141302345474265) (lf 3342667)) (node (lf 29140078338053) (lf 14295801989) (lf 68727060930605) (lf 12080971828)) (node (lf 12684992677) (lf 647183) (lf 16712114357) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 14027432081) (lf 1007707)) (node (lf 113809185431687) (lf 34088551858198) (lf 1810525) (lf 3260709)) (node (lf 2214780937) (lf 4362592311) (lf 486444291670442020) (lf 3178861)) (node (lf 96218610196615) (lf 14564253833) (lf 7584211023) (lf 125356405981236))) (node (node (node (lf 10000375941) (lf 16913358972) (lf 10000375941) (lf 10000375941)) (lf 106114751783057) (lf 14295916691) (lf 9445872513899808129212)) (node (lf 936845489248256140) (lf 136901614297257) (lf 139103053766869) (lf 3211569)) (node (lf 12684796045) (lf 35738221944865) (lf 1974503) (lf 116557896908816)) (node (lf 6789194545579406164104) (lf 1794255) (lf 62129789829168) (lf 131953610063926))) (node (node (lf 2582715319200744800263) (lf 3691421747) (lf 9002984002601856041108) (lf 1157563659344281824)) (node (lf 5704425491) (lf 1548349) (lf 6510272591) (lf 3293509)) (node (lf 6510092321) (lf 1728707) (lf 909419) (lf 14228414548)) (node (lf 1925307) (lf 15906480325) (lf 2056439) (lf 15033983072))) (node (node (lf 9731907719) (lf 33538661720085) (lf 123709622509781) (lf 3293449)) (node (lf 5838659603) (lf 139100906021045) (lf 140752589652184) (lf 3162451)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 110016824881924623630630956) (lf 14228455508)) (node (lf 15906218125) (lf 62128917192783) (lf 16443547861) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 35737416622097) (lf 16175079633) (lf 16846119099)) (node (lf 13892706439) (lf 135802505322663) (lf 53332555767885) (lf 3211559)) (node (lf 2147663880) (lf 11732417495893935570990) (lf 9003074083391570215076) (lf 3285391)) (node (lf 100617059360903) (lf 647245) (lf 110620845065368920025317422) (lf 131953475846196))) (node (node (lf 13221666949) (lf 97318390276241) (lf 1744981) (lf 1007679)) (node (lf 1543675923) (lf 1116994424628740264) (lf 139103322218709) (lf 3227955)) (node (lf 120958896783508) (lf 35738154827808) (lf 16712081637) (lf 126453501706256)) (node (lf 483375) (lf 1053962173398220994) (lf 1007715) (lf 116561118134336))) (node (node (lf 10134610055) (lf 3691405331) (lf 5839151175) (lf 3187075)) (node (lf 5704687637) (lf 35738221977645) (lf 712783) (lf 3227975)) (node (lf 319523) (lf 46734412128261) (lf 1958123) (lf 15435874339)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 2056403) (lf 1925315))) (node (node (lf 11342520453) (lf 32988905898004) (lf 16711885015) (lf 3277079)) (node (lf 47832446984211) (lf 139101174472885) (lf 1859683) (lf 3178845)) (node (lf 125906229469349) (lf 1468229558850871302) (lf 139104396091597) (lf 15436415078)) (node (lf 3288719375) (lf 62128917192721) (lf 16712130775) (lf 14362173526))))) (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 4228243471) (lf 16174948559) (lf 2039929)) (node (lf 13758505101) (lf 9002839869819446395028) (lf 1794139) (lf 3293467)) (node (lf 118209782145171) (lf 139100905971885) (lf 59930162520133) (lf 3244383)) (node (lf 1368103) (lf 15503777927) (lf 139104127393965) (lf 16912810108))) (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (lf 62125695672337) (lf 5839167571) (lf 68727664902236)) (node (lf 44533509398537) (lf 9076653869361651826838) (lf 12839492374438441861204) (lf 3162411)) (node (lf 1532059) (lf 12953575599) (lf 60480052543558) (lf 3219847)) (node (lf 97318121824421) (lf 876635) (lf 1080995317913600174) (lf 116560447045686))) (node (node (lf 1543577607) (lf 132504104607913) (lf 50583239802900) (lf 141304224751809)) (node (lf 10134659219) (lf 8254890043) (lf 139103053717709) (lf 3277117)) (node (lf 104463940632718) (lf 9445602264933595545776) (lf 2040049) (lf 138548129792016)) (node (lf 1417379) (lf 6241755205) (lf 679987) (lf 12885778496))) (node (node (lf 13356032135) (lf 12148170899) (lf 118211661586583) (lf 3293443)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 6510223393) (lf 3244363)) (node (lf 1466531) (lf 15369609413) (lf 62129722662989) (lf 16107462768)) (node (lf 7315365933) (lf 647239) (lf 9224480056518695862450) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 131956428636256) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 132505178595473) (lf 1024123)) (node (lf 918828891648401540) (lf 34638307680295) (lf 14832853203) (lf 3178789)) (node (lf 118209782145159) (lf 35738356244535) (lf 59380406698052) (lf 3162467)) (node (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 7584211047) (lf 116560312827956))) (node (node (node (lf 10000343173) (lf 16643981419) (lf 10000343173) (lf 10000343173)) (lf 11216124826914795126800) (lf 12470404365078758055954) (lf 9445872513900345131228)) (node (lf 97316511015053) (lf 136901614297269) (lf 123709890978005) (lf 3309867)) (node (lf 10403094669) (lf 35738356260913) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 11879653541) (lf 1794253) (lf 62129856946225) (lf 126456051843126))) (node (node (lf 2617434119) (lf 8855234388183685070992) (lf 9003002018649834406084) (lf 141303956250849)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 9298167940976811344076) (lf 3350935)) (node (lf 12751913102) (lf 1153027620096901296) (lf 1117024664420122792) (lf 12215148598)) (node (lf 1532079) (lf 14832771277) (lf 2007267) (lf 138551351017536))) (node (node (lf 1140924421) (lf 1482805) (lf 9076770979996205891734) (lf 3178761)) (node (lf 954862087049461892) (lf 12953559227) (lf 141302345474257) (lf 3178833)) (node (lf 55528894341157) (lf 15369543813) (lf 62129722466349) (lf 12215189558)) (node (lf 11611185293) (lf 13893165199) (lf 16980549861) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 15301697636) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 132506252353741) (lf 1007675)) (node (lf 11745239183) (lf 30239925518358) (lf 53332555817045) (lf 3309861)) (node (lf 2214764553) (lf 4362592303) (lf 59380406452260) (lf 3309933)) (node (lf 100616656707719) (lf 1777861) (lf 7584210991) (lf 126455917625396))) (node (node (node (lf 11074117765) (lf 136355548954736) (lf 11074117765) (lf 11074117765)) (lf 132504104607919) (lf 14698602707) (lf 9335178535360133824700)) (node (lf 936845489248256136) (lf 106115288703145) (lf 14832853205) (lf 3309873)) (node (lf 14832607373) (lf 35738289143856) (lf 16175128745) (lf 117657408552976)) (node (lf 385069) (lf 1925327) (lf 62129789599792) (lf 136351656640566))) (node (node (lf 10134560903) (lf 3959857203) (lf 9003002017000365523092) (lf 1157563659344281792)) (node (lf 46732801122323) (lf 35738222026805) (lf 794711) (lf 3342661)) (node (lf 53330676293649) (lf 1859779) (lf 876643) (lf 14362632278)) (node (lf 1053944579064430754) (lf 15906611405) (lf 2023635) (lf 15302418532))) (node (node (lf 11342520455) (lf 32988906012708) (lf 14564384981) (lf 3326217)) (node (lf 3691175943) (lf 16980091067) (lf 140752589652176) (lf 3227987)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 110016382146554406048989228) (lf 14362673238)) (node (lf 1433647) (lf 53331750412305) (lf 16443547829) (lf 123159664394326)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 15101206673) (lf 1135045110511911098)) (node (lf 13892968591) (lf 7010591510958326464662) (lf 68725987057749) (lf 3227943)) (node (lf 2147647496) (lf 106115691405495) (lf 1892455) (lf 3309935)) (node (lf 127005875364007) (lf 745549) (lf 132507191861423) (lf 136351522422836))) (node (node (lf 13221798021) (lf 106114751766673) (lf 51132995625029) (lf 909375)) (node (lf 3422724115) (lf 1116998273120780456) (lf 15101305045) (lf 3277107)) (node (lf 120958896783500) (lf 106115691421873) (lf 1974501) (lf 9664552976)) (node (lf 876591) (lf 1679437) (lf 1007699) (lf 117660629778496))) (node (node (lf 11208351879) (lf 3959840787) (lf 5839052823) (lf 3195139)) (node (lf 46732801122309) (lf 68723839311925) (lf 1576312652178309198) (lf 3293511)) (node (lf 417827) (lf 55531042021381) (lf 1925347) (lf 15436374118)) (node (lf 7315267629) (lf 1695823) (lf 2056371) (lf 16107724912))) (node (node (lf 11342585993) (lf 103915996881045) (lf 15101272277) (lf 3293463)) (node (lf 47832446984199) (lf 12953559213) (lf 6913040483) (lf 3277149)) (node (lf 99517413499013) (lf 14430101703) (lf 139104396091565) (lf 1376363)) (node (lf 7449485359) (lf 12396644407632502292496) (lf 16712130743) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 7449600047) (lf 14027448465) (lf 141303956054201)) (node (lf 11610988677) (lf 9002857884217955877012) (lf 761947) (lf 3326235)) (node (lf 12282159239) (lf 16980091061) (lf 59930162520101) (lf 3293535)) (node (lf 30239724199943) (lf 118211393151111) (lf 8855504637150434525356) (lf 100067638165556))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 62126769446929) (lf 6107603027) (lf 68727664902204)) (node (lf 44533509529617) (lf 9076653868811560468630) (lf 12839492374438441861196) (lf 3195179)) (node (lf 1794203) (lf 12819325111) (lf 60480052543526) (lf 10939924496)) (node (lf 11879653543) (lf 1486246157188972620) (lf 1076488969238724782) (lf 117659958689846))) (node (node (lf 2617319431) (lf 132503030800529) (lf 46734747664404) (lf 141304224686305)) (node (lf 10403094675) (lf 4228341811) (lf 14832804045) (lf 3309885)) (node (lf 10335993998) (lf 1153027620231151800) (lf 16712081577) (lf 1376291)) (node (lf 1532077) (lf 7315497029) (lf 67076786634802) (lf 15772155968))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 1108004270019068102) (lf 3318163)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 53332555735073) (lf 3260747)) (node (lf 1859747) (lf 13758931077) (lf 62129722662957) (lf 16644333688)) (node (lf 11879686309) (lf 7449731143) (lf 16980582645) (lf 125358553464916)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 15101206733) (lf 8389615707)) (node (lf 1216014783430647814) (lf 34638307581975) (lf 14832853147) (lf 3195173)) (node (lf 963870385950048390) (lf 4362592315) (lf 59380406698020) (lf 3228003)) (node (lf 10847144907794593103878) (lf 14564253893) (lf 62129856897103) (lf 117659824472116))) (node (node (node (lf 11074084997) (lf 16644923512) (lf 11074084997) (lf 11074084997)) (lf 106114751783081) (lf 14430150867) (lf 9445872513900345131196)) (node (lf 792713258540826760) (lf 106115288719529) (lf 139103322218715) (lf 3326251)) (node (lf 12684845197) (lf 35738356260897) (lf 1892581) (lf 105562780467216)) (node (lf 101716168319113) (lf 1925325) (lf 62129722499121) (lf 12214689846))) (node (node (lf 4764917767) (lf 8855301943827497320592) (lf 8117540287063797563540) (lf 141303956119745)) (node (lf 1220629) (lf 16845889723) (lf 6510305367) (lf 3178821)) (node (lf 4362346513) (lf 1614019) (lf 1925227) (lf 12886237248)) (node (lf 1925295) (lf 15906513101) (lf 2007251) (lf 14228676692))) (node (node (lf 1188959098322862084) (lf 33538661834789) (lf 1108004270018969750) (lf 3211529)) (node (lf 1237015) (lf 139101174472891) (lf 1153045214430691536) (lf 3211601)) (node (lf 55528357404677) (lf 117111747289221) (lf 68726792429645) (lf 12886278208)) (node (lf 15906218149) (lf 1071971074416623758) (lf 16980549845) (lf 131955623329876)))) (node (node (node (node (lf 1597587) (lf 15772450916) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 123709085556881) (lf 16980599003)) (node (lf 13892722831) (lf 34088551759894) (lf 68725987057755) (lf 3326245)) (node (lf 2147663892) (lf 4228341815) (lf 15906676933) (lf 3342701)) (node (lf 127005875314855) (lf 1777873) (lf 7449927759) (lf 12080472116))) (node (node (node (lf 13221601413) (lf 138554572243056) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 14430134419) (lf 9445872510601273245884)) (node (lf 936845489248239752) (lf 136902151184565) (lf 16980353243) (lf 3326257)) (node (lf 103364428988556) (lf 35738289143840) (lf 2040039) (lf 123154966773776)) (node (lf 483373) (lf 1794243) (lf 62129655382064) (lf 138550679928886))) (node (node (lf 11208302727) (lf 3557187603) (lf 9003002018649834291348) (lf 1157561459784024256)) (node (lf 3556941829) (lf 68723839311931) (lf 794703) (lf 3162439)) (node (lf 1297089473536073744) (lf 1613893) (lf 1007723) (lf 15033720928)) (node (lf 1417261) (lf 14832738445) (lf 2023603) (lf 15436636262))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 136903762043093) (lf 3326223)) (node (lf 5838659591) (lf 106115557138605) (lf 140752589619408) (lf 3277139)) (node (lf 99517413531813) (lf 1468229559387799623) (lf 110016824881924623630434348) (lf 15033761888)) (node (lf 3288719399) (lf 62128917192781) (lf 16443416757) (lf 125358687682646)))) (node (node (node (node (lf 2483101701) (lf 15435915366) (lf 2483101701) (lf 2483101701)) (lf 62125695688721) (lf 16174948497) (lf 2072701)) (node (lf 1187857) (lf 9076653869361651925158) (lf 68725987057741) (lf 3260711)) (node (lf 155037179535378) (lf 12953575611) (lf 61029808365607) (lf 3342703)) (node (lf 127005338427527) (lf 876621) (lf 131407143362735) (lf 138550545711156))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 46734814781461) (lf 8188182590)) (node (lf 1812127763) (lf 1116998273120764072) (lf 139103322218701) (lf 3309875)) (node (lf 120958896734348) (lf 141300197744817) (lf 16175112361) (lf 15771762704)) (node (lf 876603) (lf 5436448837) (lf 1007667) (lf 123158187999296))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 47834259308566) (lf 3227907)) (node (lf 12147925139) (lf 68723839311917) (lf 1843297) (lf 3342663)) (node (lf 811043) (lf 1459212463857246212) (lf 2056427) (lf 1335403)) (node (lf 4094009381) (lf 5436465223) (lf 1859795) (lf 16644595832))) (node (node (lf 756683911430455428) (lf 6936804533563976614036) (lf 136904298930389) (lf 3326231)) (node (lf 10256777044238822162438) (lf 139101174472877) (lf 13060772241828668530722) (lf 3293533)) (node (lf 125906229502117) (lf 15503843527) (lf 132507057627309) (lf 1925288)) (node (lf 4228243495) (lf 12396716465226540220432) (lf 16577781975) (lf 131955757547606))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15033262176) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4058562945784431820814) (lf 132506252353743) (lf 9445854497302812229816)) (node (lf 13758472325) (lf 9002857885867424645268) (lf 745555) (lf 3178785)) (node (lf 14429642887) (lf 16980091053) (lf 55531981545509) (lf 3318163)) (node (lf 56628540203047) (lf 127007486173319) (lf 9298240007368015970476) (lf 105565196386356))) (node (node (node (lf 4630814725) (lf 16107044971) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 5704933395) (lf 68727664771132)) (node (lf 2951695233922430500872) (lf 106115288719541) (lf 12839492372788973043788) (lf 3244331)) (node (lf 14698111123) (lf 12819292335) (lf 56631426072614) (lf 11275468816)) (node (lf 12416524455) (lf 1695949) (lf 1974385) (lf 123157516910646))) (node (node (lf 4764803079) (lf 132504104607889) (lf 50583239688212) (lf 141304224686273)) (node (lf 14161191059) (lf 4228341787) (lf 16980353237) (lf 3326269)) (node (lf 12751945878) (lf 1153027620231151792) (lf 1974441) (lf 1376419)) (node (lf 1925293) (lf 7315628109) (lf 2023669) (lf 131954281152576))) (node (node (lf 1122313) (lf 12282388627) (lf 972895731106496662) (lf 3326211)) (node (lf 14295670933) (lf 11658900736126696718380) (lf 53332488618016) (lf 3293515)) (node (lf 1351717) (lf 15369674949) (lf 68727060930637) (lf 16912769148)) (node (lf 15906250925) (lf 909391) (lf 16712114389) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 16174948557) (lf 8389615675)) (node (lf 9731956871) (lf 34088551858214) (lf 1126020867820241050) (lf 3227941)) (node (lf 2214780949) (lf 35738356211759) (lf 55531914428452) (lf 3309923)) (node (lf 100617059377319) (lf 1712327) (lf 62129856897071) (lf 123157382692916))) (node (node (node (lf 13221568645) (lf 16912449643) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 14698586323) (lf 9445872513900345000124)) (node (lf 936828446616682632) (lf 136902151184567) (lf 15101305051) (lf 3178801)) (node (lf 14832328845) (lf 35738356162593) (lf 15504023721) (lf 13087408144)) (node (lf 12416589993) (lf 1695939) (lf 62129789829200) (lf 15772074038))) (node (node (lf 4765048839) (lf 1466419) (lf 9003002018649834406036) (lf 141303419248833)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 794715) (lf 3227973)) (node (lf 6509830161) (lf 1630403) (lf 893035) (lf 1597603)) (node (lf 1532067) (lf 14832738501) (lf 2007219) (lf 14362894422))) (node (node (lf 92918464454791) (lf 29140480991253) (lf 1108003719927611542) (lf 3227913)) (node (lf 3691175955) (lf 12685107381) (lf 123709823844560) (lf 3293521)) (node (lf 55528894275589) (lf 1630279) (lf 68726792429613) (lf 1597608)) (node (lf 15906349229) (lf 1712209) (lf 16980549813) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 131956697071716) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 132505178579089) (lf 16980598971)) (node (lf 11745222791) (lf 135802102669463) (lf 68725718605909) (lf 3162407)) (node (lf 1476558856) (lf 4228309039) (lf 15906676901) (lf 3211631)) (node (lf 127004935774343) (lf 972891882010476680) (lf 7449927727) (lf 15772057652))) (node (node (node (lf 11074183301) (lf 138555109113976) (lf 11074183301) (lf 11074183301)) (lf 106114751766697) (lf 14698569875) (lf 1007727)) (node (lf 1204243) (lf 136901614280873) (lf 123709890928845) (lf 3195187)) (node (lf 120956615032972) (lf 35738289045536) (lf 1892521) (lf 125353990062096)) (node (lf 876589) (lf 1925339) (lf 9445818464107209818288) (lf 13087801408))) (node (node (lf 13355786375) (lf 3959873587) (lf 1761367) (lf 3162371)) (node (lf 5704425477) (lf 68723570860085) (lf 745559) (lf 3211591)) (node (lf 303139) (lf 55531042086981) (lf 1941739) (lf 15302156388)) (node (lf 3288703013) (lf 15906480269) (lf 2056419) (lf 1597547))) (node (node (lf 9731907717) (lf 29140413874196) (lf 15101272279) (lf 3227927)) (node (lf 5838921751) (lf 12953559221) (lf 1153045214430691536) (lf 3342675)) (node (lf 99517145063557) (lf 1468220762757849094) (lf 110016824868412175078228012) (lf 15302197348)) (node (lf 4228259887) (lf 53331750395921) (lf 9298276040562678857908) (lf 126458199326806)))) (node (node (node (node (lf 4630585349) (lf 15772467302) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 132506252353681) (lf 68727732019293)) (node (lf 26940249612297) (lf 9076653869361651925142) (lf 68725718556749) (lf 3309863)) (node (lf 155037179789339) (lf 106115691372719) (lf 56631493189671) (lf 3252619)) (node (lf 127005875298439) (lf 745551) (lf 1080995317913796814) (lf 105565330604086))) (node (node (lf 1105927) (lf 132503030833297) (lf 51132995510293) (lf 141304224751857)) (node (lf 5570224147) (lf 4228358203) (lf 15101305037) (lf 3326259)) (node (lf 10403111055) (lf 141300197728433) (lf 2040037) (lf 131951059927056)) (node (lf 10994736881380318609442) (lf 6241787981) (lf 811091) (lf 125357211287616))) (node (node (lf 11208417415) (lf 12282405043) (lf 119311441748119) (lf 3252619)) (node (lf 14295408787) (lf 68723570810925) (lf 6510321745) (lf 3162443)) (node (lf 1351843) (lf 1459221259950268420) (lf 1941613) (lf 1925283)) (node (lf 7315234853) (lf 663631) (lf 1859763) (lf 16913031292))) (node (node (lf 9731940485) (lf 9002857885867424759972) (lf 16711885013) (lf 3195163)) (node (lf 12282159251) (lf 16980123837) (lf 8634112179769926238370) (lf 3342685)) (node (lf 125906229436549) (lf 15503909063) (lf 139104127590605) (lf 16107503728)) (node (lf 3154436111) (lf 12396716473473078771728) (lf 16577781943) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6e14d85d50545 0x9f613e85cf050d 0x5ee071817b0602 0x9f2151c25f053d) (w 0x110241cc0e302ee 0x18c241dc6230b76 0x9d2318c6350b92 0x20f6128863581b2)) (q (w 0x5ca41fc0d90229 0x1c32b86590d16 0x210e07b81149083 0xa42422c58b0c79) (w 0x173422648478b7a 0x1764227444d88aa 0x2126128829088ab 0xa02425c4230885))) (q (q (w 0x4d20d6c285035a 0x11b2426c12101ba 0xdec233c4670ba6 0x171c14b828088db) (w 0x21461b48450909f 0x1c6434e485381d2 0x21562df85228d3b 0x215e2f485ef106d)) (q (w 0x216632186410f79 0x2164407864d0f95 0xc7419181d290b3 0x217627d852290b7) (w 0x1ef242fc7230dc1 0x15243cd486188f6 0xa7a432c76910c7 0x14dc3e048678c02)))) (q (q (q (w 0x9da435c76d10d3 0x1794303486d84a2 0x21c61b0844a90df 0x18f2439c4230889) (w 0x20540e948758c16 0x21de0af817502f2 0x203243cc38108cd 0x21f63ba887b8a92)) (q (w 0xb3a43fc19700c9 0x1c8c33f48818c2e 0x220e2ea82808cff 0xa3a442c23703a5) (w 0x11320ffc20303fe 0x90c1a5420386c2 0x22261eb8632910f 0x222e248855f0c65))) (q (q (w 0x18b2332c6650cf5 0x1fba33dc5cf0bb6 0x1e2a446c5e50bda 0x16ca447c5ef0bda) (w 0x1c1c37348918b16 0x224e0df83a50d56 0xa0244ac1930541 0x2266070889784c6)) (q (w 0x9f244dc381002d 0xc2414f489d82ea 0x6fc33486ac913f 0x2286216844e8d5b) (w 0x228e19081930535 0x19da452c61703a5 0x17b422746778e3e 0x19a433e48a7898e))))) (q (q (q (q (w 0x22a60f281d28cfb 0x1f763b287dd002d 0x18c2455c01d10d9 0x11aa456c4c90af2) (w 0xc4419b48af8702 0x22ce09080ca9163 0x22de06f88b584ce 0xa6a45cc3050501)) (q (w 0xc8414f48bb831e 0x226e1a7889a917b 0x22fe2e985e10541 0x6fa460c5c30889) (w 0x173c31546ab8d56 0x10dc093848e9187 0x13ec2c58522824f 0x231e30082a0918b))) (q (q (w 0x23260b081630e96 0x22e612f85ef1171 0x18a2465c3110529 0x131410148cd8ac2) (w 0x23463058626919f 0x9d2469c311051d 0x217c38b48d58b86 0x23662cc88d7874a)) (q (w 0x1a9c46dc71f0cb9 0xc0c0e948dd800e 0x236c37142f185e2 0x9ca46dc3a5000e) (w 0x1c7c37148df84a2 0x238e2dc850c91c3 0x123a472c25f0505 0xa3a473c125096a)))) (q (q (q (w 0xc1c0e948e984a2 0xe41ec42f385e6 0x199e334866691d7 0x142a334c2630195) (w 0x74a476c4410b7e 0xa0c140832503d2 0x225a477c25f0546 0x9940e9489781ba)) (q (w 0x23ce07188b891e3 0x23a247ac60b0c45 0x18542f148f78622 0x23ee18d834491f3) (w 0x23f63d485610f61 0x189247fc2db0671 0x16ac31249018ad2 0xd2417d885a9207))) (q (q (w 0x197400349058696 0x170c221465d8cbe 0x8241a3465f84ee 0x48c0a34907841e) (w 0x242e16886269213 0x188a486c2db0c4d 0x23c414f490f878a 0x9fa478c1610336)) (q (w 0x15843bf491184be 0xd04184863c9227 0x4ea48ac2170b56 0x36443649178246) (w 0x246e12083409233 0x244246ec8dd037d 0xaac472491d82fa 0x247e2de827491cb)))))) (q (q (q (q (q (w 0x243416d892181b2 0x248e3b68769121b 0x188a353c6a7037d 0x142a492c4430b76) (w 0x1b8c1d249278b72 0x24a617481d28dc7 0xbbe18082ef03a5 0x16ec313492b8f8a)) (q (w 0x494247492d8882 0x7a60f48280925f 0x2442498c0d904ed 0x48c16749338556) (w 0xaae15582a2926b 0x195e32c8657000d 0x24de10b82d10681 0x196632c866b00d9))) (q (q (w 0x45249cc265059d 0x196436f493b819a 0x9441494659874a 0x11742e18292927b) (w 0x25062b08622927f 0x4e24a1c0d50235 0x20405849458242 0x9d42de8626928f)) (q (w 0x252e11f80b09293 0x1dca4a6c3210295 0x37c459494f89a6 0x22de21888b69167) (w 0x5124a8c1250271 0x3342214953818a 0x255e216846892ab 0x25662b482df0c49)))) (q (q (q (w 0x217e1d2885f0e01 0x24a24adc0ed08b9 0x1704286492985ea 0x215642a845c92bb) (w 0xd241a282311251 0x18b428b827e92bf 0x17a430385d10baa 0x176c0f2827e8a2f)) (q (w 0x213a4b0c1e70c5a 0x171c12f8911006e 0x258e04980b2909f 0x25962f3847d0c0d) (w 0x11aa4b3c43308c9 0x25a63008103086a 0x25ae17c88311251 0x25b617582fb03a5))) (q (q (w 0x9fa4b7c4fb0a49 0x25c60e282610302 0x18603080630541 0x25ce2ca85971125) (w 0x22fc14f820f0341 0x162c4b749758bc2 0xd2c18f896c92ef 0x25b447d49798692)) (q (w 0x25e411e823303a6 0x25ee2dc852291f7 0x25f625e840d09ed 0x216a13dc27b0a31) (w 0x25fe1a2834b047a 0x18924c0c4af09e1 0x8241a449838ac2 0x261617a892910b6))))) (q (q (q (q (w 0xd141a5823b10b5 0x26260498214930f 0x24a44c2885b0462 0x74a4c2c98705ea) (w 0xd2c18d831f047a 0x66c14e498b868a 0x263e260862e931b 0x9f24abc47112ad)) (q (w 0x4e24c8c02b005a 0x18b441849938246 0x1fb42c587e6932b 0x82e10588a8932f) (w 0xd2c140828704c2 0x172c2ef827e850f 0x22a62fe852a8b97 0x24a2333c667000d))) (q (q (w 0x15415049998466 0x26760cf82a09337 0xd2c1a4831f1251 0x268620d80b2933f) (w 0x2ca4d1c0930295 0x5fc14149a5811e 0x83c15049a78be6 0x74c107c25f0546)) (q (w 0xa8a4d4c5d10c2e 0x7a414149ab8bfe 0x26b62c585b083d3 0x26be14d82110295) (w 0x82414d49b1864e 0x26d627d85269367 0x23ba0f2c1e50491 0x2541f648ef841e)))) (q (q (q (w 0x15402d80ac936f 0x26ee42d83489373 0x74a4dec4b9089d 0xd224dfc2fd05da) (w 0xa6a4d9c31f1366 0xdbc1cb49c18642 0xe9447086ce9387 0x26644c548e186be)) (q (w 0x8f41a5498b933e 0x155c31642f585ea 0xd1414082870bb6 0x7ac0c0428785f2) (w 0x186a0f5c15f0066 0x15642d2461b8aba 0x167e2ac859e8b4b 0x16821c5c34f0715))) (q (q (w 0xd4c27f45a18ab2 0x11b623b846c89ff 0x168a0d0c1610341 0x155c2c245a38ab2) (w 0x161e2ab85868b0b 0x24ca0c0c15f0301 0x17ec15549338bd2 0x23962f488e48557)) (q (w 0x15da105c15f0415 0x153c2ba45778a9e 0x15ce2a785728aeb 0x62a2b8c54f0ae1) (w 0x5640c6418b82b2 0x56e0ad825c831b 0x16620b8c15702e1 0x154c27e425d8aa2))))))) (q (q (q (q (q (q (w 0x5ce0ab817289fb 0x24aa2ccc1051145 0xa5c42748a38e9a 0x213e1818960852f) (w 0x25c2478c5ff11e1 0x174c4ba41cf839e 0x25862a889729257 0x21024b8c7af10b5)) (q (w 0x198c003415782ae 0x196e32d80068cc7 0x6fa003c661000d 0x1a940df46618d46) (w 0x6fe35481be8d47 0x56a352c6b902b5 0x1adc0ad46a98d76 0x1ae635e815a8d6f))) (q (q (w 0xe920adc6bf02b5 0x1b841d246bb8dbe 0x1afe37283a48d7b 0xe9236fc6e70749) (w 0x1bcc21543a58dd2 0x1b9637a842a8dc3 0x10aa373c6f70855 0x1c3427e442b8de2)) (q (w 0x1bc638784fc8dd3 0x1a5a27ec70b09f9 0x1c8436a46978e42 0x198639086608dab) (w 0x10aa35dc7210d75 0x1c8427e442b8e42 0x1a36391868c89fb 0x1a8a32dc7230cb5)))) (q (q (q (w 0x1c8c35b46a38e46 0x1af639186bc8d6f 0x1a3a337c71f0cdd 0x1c7c34d468f8e3e) (w 0x1b3e38f86ce8d37 0x1a9236cc71f0db1 0x1c7c37046a58e3e 0x1ba638f86e88dc3)) (q (w 0x1a348c7190d21 0x1c640df40078e32 0x1afe38c86be837f 0x1a0a338c7070ce1) (w 0x1c1c34446838e0e 0x1b4638386d08d13 0x1bba36dc7070db5 0x1c1c37e46ef8e0e))) (q (q (w 0x1bd638387048de7 0x1b7a331c7070cc5 0x1b2c33a46df8e0e 0x1a5636586948ceb) (w 0x1a82342c6cb0d09 0x1b2c33946a18d96 0x1b1e36586c68ce7 0x56a35ac6cb0d69)) (q (w 0x1f6400b415b8d96 0xebe1d780168d97 0x5a1a8c351002d 0x1f5c00b434d869a) (w 0xd3e1a780168def 0x5a1a9c353002d 0xed400b43a98752 0x1bf63b78016876b))))) (q (q (q (q (w 0x5a382c7d3002d 0x1edc00b47078f9a 0x1c363ef80168e17 0x5a387c7db002d) (w 0x1e8400b47198f9e 0x1c863ea80168e3f 0x5a391c7d1002d 0x1cbc00b476f8f12)) (q (w 0x5600a83b8802f 0xee2397c74f0771 0x441dc400d801a 0xee63af872e8023) (w 0x13fa365c75f0d95 0x1d7437b44ff82ca 0xd4e0b283528def 0x1bc22ccc2ad0b31))) (q (q (w 0x57427e46f182ba 0x1ba60ae86e889fb 0x1c1237ec7470df9 0x1d4438347058eae) (w 0x1c2e3a6870a8e0f 0x1c3a386c7670e19 0x1d4c38c470f8ec6 0x1c7e3a5871e8e33)) (q (w 0x1c8a390c75b0e41 0x1d243b747238eaa 0x5e39280168e5f 0xa6a392c5ef109d) (w 0x1d2c4b8474f91e2 0x1e262e082768edf 0x1e86314855f0a31 0x1134218836906a1)))) (q (q (q (w 0x1ede2f684b9089e 0x1f3612a825311b9 0xa0c0f4802d0301 0x4400a87dc8f9f) (w 0x18ba3e8c82d001a 0x9d23e9c58503de 0xf1444947d584a2 0x1434287854f03b6)) (q (w 0x1e642c587928faf 0x1f6e11283368fb3 0x97c3efc1770505 0x64c1a848418bde) (w 0x1f4c315484f917e 0x23c618f83488fa7 0x180408589b90541 0x14ac2c4863c92e3))) (q (q (w 0xa422ebc5d70c12 0xdc13f4973849e 0x73e0e7826112eb 0x4f24ccc6cd06b9) (w 0x271613e899f83d6 0x271e28685b90c45 0x236e213842511b5 0x16124e4c95d0521)) (q (w 0x9fc1e981ed83da 0x17442ea862d0c5e 0x273646082749397 0x18c431781e71149) (w 0x9840e78280914b 0x8ec11881d2839f 0x2746077865c939f 0x274e1f883f50749)))))) (q (q (q (q (q (w 0x1c1a4eac5630749 0x2f408e49d781ba 0x27662b185ae817b 0x16d24edc5d908d5) (w 0x2372445c4e71116 0x15442d849dd84ae 0x10cc47349df8a9e 0x40406548e78c2a)) (q (w 0x48413189e1886a 0x273c3a049e381ba 0x19e24f2c765105a 0x15da33cc0fd000e) (w 0xa424f3c6df0e26 0x27ae07789e984b2 0x97c15381091179 0xf9c1d248bd8c02))) (q (q (w 0x27be013844693db 0xa424f8c3d30b09 0x140c2e249f38b86 0x27de04a80b093eb) (w 0x27e617281bf0d85 0x39c4fdc473089d 0x27fe073844e93fb 0x1c2a500c4c310e1)) (q (w 0x280e0068011002a 0xa3a502c07f0169 0x1dc05a4a078b7a 0x1c44d24a0980fe) (w 0x282e2488442934b 0x2d2506c2a70681 0x1dc0068a0f880a 0x2040564a1180fe)))) (q (q (q (w 0xa7a50ac08f1427 0xc845064a17854e 0x28661fa84e6941b 0x286e2a785510b5d) (w 0x16ba4e8c0f313a1 0x41c43c4a1d8b16 0x28862b0850a943f 0x20ba511c49b09cd)) (q (w 0x28962a785550c4a 0xb82513c60b1305 0x126c4e34a298d82 0x15543114a2b8ac2) (w 0x22be08388ae945b 0x189a517c2570b89 0x26943ee4a318c1e 0x17d44294a339412))) (q (q (w 0x40408387dc90a7 0x7dc0fd863c946b 0xa1412f82ba946f 0x281c51b4a3984fa) (w 0x1baa503c1f703ea 0xff61fe86eb8d76 0x28ee2fe837f08c9 0x1b4a2bac1db0ae9)) (q (w 0x28f6012835d0cce 0x28fe12f82a70501 0x2906216847308d1 0x14324c4c3271311) (w 0x1ad41d24a438aa6 0x7dc0fa8294948b 0x292616085c4948f 0x18a2516c54f1459))))) (q (q (q (q (w 0xd5c4764a4b83b2 0xb545184a4d8ada 0xef44938622949f 0x1342934a518ada) (w 0x7ec0fa896e94a7 0x295e27d850c94ab 0x110c223835711b5 0x296e1f3852294b3)) (q (w 0xbe451f4a5d87c6 0x12c5294a5f8bde 0x15d61e0857494a7 0x2442530c4fb0a15) (w 0x298e15385ef05f2 0x29961e183c70a25 0x197437d80d1094d 0x27ea533c6e30d7e))) (q (q (w 0x176c31749fb885a 0x17bc17c8a69850a 0x29b61e3850a94d7 0x1fc2534c5ef14d1) (w 0x13ec5294a6f8bea 0x290e2a78a4294e3 0x29ce2b781d90c49 0x27f253ac30d0669)) (q (w 0x17124fec5f5085a 0x249c31245058a0a 0x285e12f8a1694ef 0x29ca53cc03b0699) (w 0x1c1253dc56f11c6 0x15ec0c04a7d81c2 0x34405f84428303 0x540088704817f)))) (q (q (q (w 0x76c5254a7f801a 0x2a061de84409497 0x285a537c5ef14dd 0x1d9c4b54a178c02) (w 0x39c229496b85f2 0x2a164cf8a389507 0xa9253cc15f14f1 0x1f145014a878212)) (q (w 0x2a260b385129407 0x23b61de83c111d9 0x18f2545c36f08cd 0x541a74a8d8c26) (w 0xef41e0883a951f 0x1b7c38985729077 0x2a4e38e825c9523 0x29d246ec2dd11b9))) (q (q (w 0xc1451c4a7585aa 0x2a5e1898336952b 0x5400680110e31 0x42c2354a998ff6) (w 0x110254dc6010702 0x12d43e84a9d884a 0x185c3194a9f8992 0x2a8e51a84669543)) (q (w 0x28ea552c247068d 0x1b7a553c473085a 0x1b8a554c4d5099e 0x29a2555c4d5099e) (w 0x11d42274aad860a 0x4fc0574aaf885a 0x257c10989289563 0x139a4afc987130a)))))))) (q (q (q (q (q (q (q (w 0x2ace24c898587ee 0x2ad611e823303a5 0x2ade0b1815f04fd 0x9f255cc36f08dd) (w 0xe045474abb85ee 0x443874a8f86f6 0x142a55ec829002a 0x10b44294abf877a)) (q (w 0x2b0e30686229583 0xee2562c37b08c9 0xd4c1a7816311f2 0x13fe2ad84fe91f3) (w 0xa2423188c91255 0x24ae4ba828088c7 0xdda4bac60b1089 0x1354563caab0db2))) (q (q (w 0x158427086229593 0x24c0584acb8c16 0xc9c4c64acd846a 0x39c1778280931b) (w 0x2b4604780ac959f 0x18b4495818104fd 0x8aa0c0c5d10baa 0xaa43d44a45948a)) (q (w 0x295419b4ad38eee 0x2b5e24385c495ab 0x1c4a56cc04f06ed 0x1b462b9835f0da2) (w 0xa3a56dc3df09cd 0x2b7e1878add830e 0x2744570c1890525 0x2b8e35586a70cc6)))) (q (q (q (w 0xf861f083dd0a45 0xa605980290161 0xa72572c21f0671 0x35c2234ae7831e) (w 0xb6c3124ae986b6 0xb36166861a95d7 0x21ba576c40109e9 0x15842d8486f8c82)) (q (w 0x19242f7828695df 0x2bc6322862a850f 0x2672579c4b90899 0xb6c466499d8bfe) (w 0x6660cc829a919b 0x181a57ac0930285 0x16d257bc5e50c86 0x6044e54af987f2))) (q (q (w 0x195c366835e8303 0x2bee16888d09397 0x2bf604982090159 0x2bfe07f81050df9) (w 0x682580c0dd0df9 0x273c482405f80be 0x36422142eb85d6 0x2c16216844a9607)) (q (w 0xd02175c2eb130d 0x22f44a74987939e 0x11ec1b3844a960f 0x228623888a09613) (w 0x18c2585c2090341 0x16c0a54b0d8972 0xc0448e4b0f8536 0x2c4607189a6923b))))) (q (q (q (q (w 0xce2580c0e31601 0x2772589c2dd1496 0xa5414889eb030e 0x2c5620c84f493bb) (w 0x121c2214b1788ee 0x3dc22e4b19890a 0x2c7606c84449637 0x82a443c2b3110d)) (q (w 0xb2e1a583450596 0x2c7e2258039089d 0x1f6a590c1510229 0x240c31e4b238622) (w 0x106423b84ec9207 0x3941b4844c964b 0x2ca620d84ee964f 0x2cae322841f09e5))) (q (q (w 0x13ba596c2c3145d 0x10042774b2f87de 0x2cce1b384509663 0x18c259ac60b0b89) (w 0xb2c13e4b3785fe 0x5e4159827c8597 0x17b426386329673 0x2cf634781729677)) (q (w 0x2c7a59fc5ed1379 0x3b42344b4188f6 0xf3c2284b438522 0xb6c19a4b45889e) (w 0x2d2624884ee968f 0x2d2e21685f9115d 0x2cca5a6c10708dd 0x17b45004b338be2)))) (q (q (q (w 0x2d3e21684731403 0x287a5a8c47308cd 0x10342774b5388ee 0x2d5e17b813896ab) (w 0x2d662f981790505 0x113a5adc3670899 0xc441994b5d8862 0x2d8616e890096bf)) (q (w 0x9445b1c3110521 0xa425b3c0f716cb 0x20c05a4b6981da 0xd9c5824417882e) (w 0x2dae2198468960b 0x112a5b6c6010549 0xa825b7c4b90bda 0x93c13a4b71832a))) (q (q (w 0x17cc1414b73853e 0xb3a5bbc25f16eb 0xaa41404b798252 0xaa40bc8b7696f7) (w 0x3400a870696ef 0x21fa5bec7eb0022 0x4da43fc389011e 0x9fa5bfc4bf0106)) (q (w 0x22125c0c17904c2 0x17fc14e4885845a 0x2e16211845c9707 0x2e1e1e384850749) (w 0x2e2618a83171125 0x148c29382010315 0x26de20289b69717 0x2e3617f86470c61)))))) (q (q (q (q (q (w 0x2a860e982f31541 0x424a9c0c312a5 0x18ca5c7c401081a 0x17742e685d904f6) (w 0x36426387ec84f7 0x20a40068abc9723 0x8c3338b86957b 0x9cc31382750c4a)) (q (w 0xdc01581b09727 0x1f363e68274806f 0x21c2582c5f11609 0x2cf43534871896e) (w 0xa4c027845c967b 0xc7c57340fb81f6 0x1d642c58524972b 0x2e5e24888d08eb3))) (q (q (w 0x3a43ef4b9988a6 0x42c44a4b9b8bea 0x2b062398ac0912b 0x5740ac85370eb1) (w 0x57608482a082b3 0x1d142a381590ec1 0x1d162ff898c82b3 0xa6a3acc5cd0195)) (q (w 0x113a3b0c18f064e 0x1614316498d88f6 0x11cc5994b9d897a 0xb443194b33885a) (w 0x16d419c84910abe 0x8941fc815309ce 0x21fe037887e973f 0x11a25d0c49b1095)))) (q (q (q (w 0x11dc2334ba388ee 0x17cc1748b80974b 0xd9c2294b818566 0x7c42c24ba78be2) (w 0x126450c43d787ae 0x2ea62ec84529433 0x52a5d5c22f12c5 0x11ec27b4bad864e)) (q (w 0xefc2da4baf8832 0x99449a4bb1878e 0x2ed624d89489767 0x10b42f684711379) (w 0x2ede17f88ac937b 0x15d25dcc6d50d99 0x179c55745758b5a 0x2abe2398b048b5b))) (q (q (w 0x2102582c647176d 0x17cc48e48418552 0x2c262f88b08923b 0x22525dbc4771661) (w 0x41c43f48958c02 0x2e1e2a78b8690ff 0x29323dbc47b0f6d 0xa9c4c54a4d893e)) (q (w 0x279e2a789e69317 0x602567c5f5159d 0x17442eb41818b8e 0x29ee0eb8a7a8baf) (w 0x2942476c3bf11d9 0x127c41d4a51877e 0x1e0403d87409077 0x2c0403887269777))))) (q (q (q (q (w 0x11ac464884e977b 0xe92235c9690c02 0x1e7a5dfc4930932 0xf5c09e4bc18212) (w 0x9da5e2c6311787 0x5644e54bc782de 0x2f2627f85e29397 0x13ca5e5c41b09ed)) (q (w 0xb041474bcd8832 0x3dc08b4bcf857e 0x29fe40a8a7e97a3 0x28f25e9c0450315) (w 0x56408d81190172 0x11ec25d84f68173 0x2f5e327841917ab 0x2f6624f890f0881))) (q (q (w 0x1104313802511b9 0x260a46ec1590886 0x5a471c56111c6 0x1cf4008800d002a) (w 0x2f76260863297b7 0x2f7e20984bf09e5 0x2f8619082ad0535 0x2f8e0fa82010b65)) (q (w 0x279a5b7c47116dd 0x2f962d785b303b6 0x2dea372c4870dc9 0xb743134b7b84be) (w 0x2b960a68ae497cf 0x15e029805708cd 0x14341e285651125 0x259a5f4c1590a1e)))) (q (q (q (w 0x18f24b3c5fd06fe 0x1b741bc4beb908e 0xd661ac844497db 0x56426b84d91125) (w 0x2fc6129863497df 0x2fce20a84090019 0x1f5a4b0c15912c1 0x56432b47d782b2)) (q (w 0x1e0ac80068caf 0x236a32dc1590cb5 0x56433348db82b2 0x19760ac865c8ccf) (w 0x1aaa331c1590cc5 0x56435646ab82b2 0x1a9e0ac86a68d5b 0x1a8a330c1590cc1))) (q (q (w 0x5640df46a382b2 0x29660ac8a58837f 0x224a33cc1590cf1 0x5644fc489382b2) (w 0x299e0ac8a6693f3 0x274251ec1591479 0x56457149d182b2 0x27760ac89dc95c7)) (q (w 0x1f325c4c1591711 0x5645c947cd82b2 0x5660ac8b3c9727 0x63259ec0df0df9) (w 0x1bea5fac6630d3e 0x198c3554bf78d7e 0x198c34f818a97f3 0x2ff6345817297f7))))))) (q (q (q (q (q (q (w 0x2ffe1fe821f1125 0x19ae03686570cd5 0x740ab4c01978e 0x300606c89311802) (w 0x300e353869b0315 0x5400680110e45 0x17042924c059012 0xc5c4744c078526)) (q (w 0x40c2344c09830e 0x230a605c4350c02 0x7bc09e48c38bb6 0x1be42504c0d83e2) (w 0x8c0ab4c0f8d76 0x23a2608c27304ea 0x2e2444988750402 0xb7c16b849f092e))) (q (q (w 0x16441ef85ae9827 0x740eb87cc982b 0x45408d827901ea 0x30661548910982f) (w 0x306e26884cd0dc5 0x2dc212ec1fb04b9 0xac1cb4b718bfe 0x2e6a60ec369089a)) (q (w 0x3dc1484c1f8552 0x6542954c2184a2 0x309629b877c9847 0x309e41482430ef9) (w 0x18b2614c2410ef9 0x30ae2ab855d0bd6 0x124424d86311061 0x17b43164c2d8aae)))) (q (q (q (w 0x2d0a617c5570aba 0x171c18487af04a2 0x6943be4b438b9a 0x178c06386ca834b) (w 0x156c2ae892b0502 0x1b8c36c8378818f 0x15742f7862c9863 0x25d46134c338aae)) (q (w 0x309e612881f0612 0x111c41485091359 0x36432f877d0486 0x12443f58a7f0f2e) (w 0x18b42f68c2b1866 0x155c2ae82170c62 0xecc1db833b067a 0xcee612881f075a))) (q (q (w 0xcee19d8c271061 0x45a19ec58b15dd 0x1bac1fd4aef81b2 0x134c26c83c10dd7) (w 0x162c4d685b309ae 0x15a44494c278a9a 0xa7402f829e9857 0x30d631d829480bf)) (q (w 0x18b261bc1af0ef9 0x150440a4c3985fe 0x155c2ae8c389877 0x53c2734c399062) (w 0x16ca61fc3f9187b 0x85c3248c0507f2 0xedc1d9824117b6 0x90c414858b075a))))) (q (q (q (q (w 0x13c32e4bdb8efa 0x30841bb4c418dc6 0x1af43d786d71712 0x13c2b18565053a) (w 0x25bc4d683e30306 0x1fac06c8b19118a 0x17ac2f6879714fe 0x30e42e385cf0bde)) (q (w 0xcec2a6821717b6 0x30dc1d683b70766 0x90c41488310b16 0x158461d433b8efa) (w 0x90c41489ad075b 0xcee19d82170efa 0x71c29b85310495 0xcec40f8c29039a))) (q (q (w 0xcee3338bec8497 0x20c40e6896b1865 0xede21485c48767 0x139a5edc6e90b89) (w 0x14dc1244bed8922 0x92c0e681c70a62 0xe4062834e9853 0x15742f6862a9867)) (q (w 0x27cc58d4c378aae 0x2f7441849f381ee 0x2dba61cc79705b6 0x10b458f4b6f885a) (w 0x308a61dc4b90bda 0x15662ad85590bfe 0x20a432a89751329 0x20240a9873d048a)))) (q (q (q (w 0x92c3e285570aba 0x2656614881f0c06 0x78c1f08adf1125 0x16f42dc86110782) (w 0x21144d685b3151a 0x207c10b854d0b16 0x92c3e283111852 0x9140a6873c9847)) (q (w 0x2d7c19b8c231052 0x92c3e282170622 0x91461388289847 0x30a440f82170e7a) (w 0x30a62f08ba2984f 0x1432621c25f0539 0xa6a622c1dd03c6 0xb643564c478212))) (q (q (w 0xc409c4c4985a6 0x173c14e4c4b8276 0x313e32e8aaa989b 0x188a628c151066d) (w 0x1df2629c60d092e 0x311c3d74c558a92 0x9fa623c3090622 0x1df262bc5c70baa)) (q (w 0x30e44ca4c239846 0x155c2ae85cf04be 0x92c3e28c55105a 0xcdc199815d05a2) (w 0x85c3be81af188e 0x1ebc300824b0f8a 0x1fc057415d9846 0x57461387fa835f)))))) (q (q (q (q (q (w 0x734126809d0492 0x1df20aec24b038e 0x5760ae81c78a8e 0x572124c6ad0e39) (w 0x182c312415d834a 0x92e1108892834b 0x1a7a126c31112e9 0x59c13c482d8cc6)) (q (w 0x308e1848974932b 0x309e2b285631125 0x30e606a80cf15c5 0xd220e3c1c71051) (w 0x42452048298642 0x199c3734c478c02 0x316604786ca8dcf 0xd7262dc25304e5))) (q (q (w 0x3176498827701aa 0x317e25d847109dd 0x2e2a630c6610e21 0x13ec538845b01ee) (w 0x99c07f88b298c7 0x34408b48b38862 0x17b44fd4c6581e2 0x319e06c89cc93f7)) (q (w 0x16d2634c30d1519 0x13ba635c56311da 0xc145ee4c6d88ee 0x31be2ab855d0bde) (w 0x31c62b3849f0c45 0x2c6436080d905c1 0x31ce2a688930cc2 0x31d61ef85910b65)))) (q (q (q (w 0x1e5a63bc47b1651 0xbfc59d4c7998de 0x15740a88c7b8f8a 0x12143114c7d8aae) (w 0x3d43334c7f8c1a 0x17d42f14c8181e2 0xb5c3124c838f2e 0x14dc40f4c858c1e)) (q (w 0x71c2d9858b190f 0xb6463c4c898efa 0x30de25c8c369917 0x1d403f841b0169) (w 0x1cf4090808f0d96 0x5740a681470296 0x2f72646c1090efa 0x155c2ae82a50b9e))) (q (q (w 0x1ebc18486010212 0x15da647c2d10622 0x162c4d6896f0782 0x323c0c18195103e) (w 0x322c35687151912 0x71c2a68c8d0672 0xc3418988310efa 0x323618483110f5e)) (q (w 0x57415682ff0685 0xb441a34c8f8efa 0x324664787af107a 0xecc61b87970fd6) (w 0xc2464687c50c92 0x2e8a646c83102ba 0xaa41514c938b9a 0x325e025818c992b))))) (q (q (q (q (w 0x1fac0ae83091921 0x224a648c649186e 0x15a45c44c9983b2 0x2344312849f092e) (w 0xe9264dc60b0a9a 0x188c35684250ace 0x36460982df0886 0xb441a082b30f2e)) (q (w 0x1df40ae854d1936 0xc5c30581c70612 0x9446414c9b862a 0x255c0768291049e) (w 0x320e2ad855d085a 0x205443b85f30a31 0xb741108332993b 0x32860ed85ae993f))) (q (q (w 0xb6431985ef0f2d 0x1574110833905a2 0x5445a34ca38aae 0x24061688900994b) (w 0x1292653c0d918f1 0x136437dc6bf0df6 0x21cc42583c30a9a 0x20c440484d7194e)) (q (w 0x303c1df85b29953 0x32ae0e3854d065e 0x2fbc1df83c70b5d 0xc3465583390442) (w 0x71c2a6863b0626 0x13ba655c4d709b2 0x16cc1f78cad88f6 0x12e40e3832f195f)))) (q (q (q (w 0x32c661b86490f8a 0x1974659c03f0f6d 0x305c06680d5019e 0x18cc168854d0ebe) (w 0x157425c85570bda 0xce411086a718f2 0x18ec189830d1962 0x18cc16881c70a9a)) (q (w 0x157425c85570bda 0x31e661b86490f8a 0xb223afc75f1965 0x1a9c08e861304a6) (w 0x33c3af865d0d02 0x135c2a680cd01aa 0x155c2f6863305a2 0x31bc3cb855d0972))) (q (q (w 0x16f44228c868ebf 0x31bc3cb875f04ea 0x31e419982210436 0x18cc32482d10f8a) (w 0x1fac25c85ed186e 0x71c2ab855d1952 0x1d7e40488310efa 0x1e5a63cc3c30df5)) (q (w 0xcbc3e288bd1922 0x319a648c831191a 0xf1c1e185b50662 0x86c3554ca9877e) (w 0x164463a8a8d0442 0x129437c86f30d76 0x2c640e3854d1952 0x20c46378797194e))))))))) (q (q (q (q (q (q (q (q (w 0xef44494ca99012 0xb4c2c985911912 0x9d431e8c8b0662 0x110c22385c30b76) (w 0x153463787971952 0x32446538b19038e 0x20a2644c8091062 0x1f143248829855a)) (q (w 0x20c43be815d1912 0x9c3e64c899012 0x8843cb89cd04f2 0x32341898c950656) (w 0x1df40e3854d0612 0x32363008831194e 0xaa412f8895018d 0x2f72063c6010bde))) (q (q (w 0x323419a82d11926 0x3b430085570aba 0x329c08a811b0086 0xc846474c8d9062) (w 0x322464687c50c92 0x2024418875f0ff6 0x164452c81569913 0x18f402580271916)) (q (w 0xa3c148893104ea 0x31bc2e185bb0f2e 0x27ac6548443088e 0x329c0e3854d0622) (w 0x32243d788091062 0x18b423b8b42991b 0xecc3cb82ff068e 0x32341d9c7c50c92)))) (q (q (q (w 0x1fec0ae85570aba 0x322440488310ebe 0x1e5c1288c009687 0xcd43ed8c8b18de) (w 0x3cc07781c70622 0x1ebc65381150236 0x15746448b430766 0x1d7c3fd815d0aae)) (q (w 0x2b421d9c8091062 0x4c406f86cb00de 0x1df40ae814d0e7a 0x302c45786ca8263) (w 0xc4419a4b438c02 0x4c45a187af18df 0x30ec22782d10f8a 0x11c421686330c92))) (q (q (w 0x1fac25c85ed186e 0x15743af87fb0766 0x4c640488310aae 0x1fec3be8305018d) (w 0x2fc435540c789a6 0x16cc55482d10436 0x137c24c8c2d1946 0x19540a8854d0922)) (q (w 0xca40e385a718aa 0x9c46d43b389ba 0x110c223865f07ea 0x13542c583b309ce) (w 0x10c612881f0a9a 0x1e5c06c81150236 0x31e0e38151018e 0x34406b80470cb9))))) (q (q (q (q (w 0x3dc4218b1b0232 0xece2a684231836 0x278c0598a0918b1 0x124427383ef00f6) (w 0x17bc5cf873d0c66 0x1df40ae85570aba 0x1ebc188833505a2 0x30023afc151038e)) (q (w 0x23a441f811b0096 0x1f6c3cb80d904a2 0xcdc4f582210ebe 0x1ebc1d987fb0622) (w 0x71c0a88a19018e 0x178455c8528818f 0x2f842c5829f0306 0x309440f81090642))) (q (q (w 0x134c15687fb0c02 0x31c3e281c70efa 0x2b409781448ebf 0x1b2c047806f020e) (w 0xacc4f186331072 0x5742ab855d0bde 0xa42097c2ff0efa 0x15345558b8913a2)) (q (w 0x17ac28c46cb89aa 0x1b2a55cc55b0aae 0x9c55c881506ae 0x111c0b381dd06aa) (w 0x20f443682511632 0x1fec097879701b2 0x53c270873d09a6 0x1d7c3d780c70f8a)))) (q (q (q (w 0x1cf255cc8310262 0x124427383f9025e 0x15742f7896b0c66 0x71c4188557039a) (w 0x77400e86ca825f 0x21b41288b190236 0x4bc3cb80d9107a 0x2ae450c83b30ff6)) (q (w 0x31c3e2875f0f5e 0x31e0e381311062 0x3dc0238045127d 0xb4432a8c2e825f) (w 0x169c1948311066a 0x315463e81c709ba 0x114c1c988a68767 0x1d7e26987fa8d97))) (q (q (w 0x311c3d783b318f5 0x4c406387eb0ebe 0x31e41885570aba 0xdbc1b98559103d) (w 0x34406b8b850cce 0x13ca098c77d021e 0x212c24883b38836 0x135c5ec83a50262)) (q (w 0x1cf4329860b09b2 0x169c2a68329029a 0x31540e380c70c3a 0x2832098c7fb0846) (w 0x15763e2855985ee 0xa5239ec15d0262 0xc4426b8bd91882 0x108c063854d0c16)))))) (q (q (q (q (q (w 0x35c06883e301ee 0x15841aa8c9c8ebf 0x7342428c7f153a 0x1df42ad855703a2) (w 0x2c6a2abc1c7018e 0x27222adc4230ebe 0x59c43b83090ac2 0xacc17b827d0682)) (q (w 0x734066855b0f8a 0x31c3be815d03a2 0x47a0e6c0f7038e 0x27ac12c80c1058e) (w 0x7461d286850cce 0x2f4424f812f003e 0xf8c0e688731096 0x1cf43d780f71636))) (q (q (w 0x155c21188090a9a 0x144a0e6c7fb018e 0xe9421f869502e2 0x182c26c8b610c46) (w 0x31c2b080d70a9a 0x20545268557038e 0x1e5c3be80cd16ee 0x1e5c0ae855d018e)) (q (w 0x81452586aa858f 0x16bc2da860f108e 0x20ec2b38bd9093e 0x4bc331865d0dc6) (w 0x3dc58d811907c6 0x34406b82c70f5e 0x1e5c2ab84230a9a 0x1b8a163c1c7018e)))) (q (q (q (w 0x3d400f865d09b2 0x45408d849f01e2 0x73416388731096 0x31c3fd854d0aae) (w 0x59c47141cd8f2e 0x2ddc14182d1102a 0x1df4154825f16f6 0x1a62163c1c7018e)) (q (w 0x63412b855b8d46 0xa541488593009e 0x2d844f9897510ea 0x31c2a6860b0622) (w 0x24041a0455d838e 0x5742a683091712 0x1cf6063860b038e 0xa542c9804f0319))) (q (q (w 0x1cf44f9897510ea 0x31c2a683a50d42 0x1cf626b84d9038e 0xd04140830912e5) (w 0x17d407382c68ebf 0x1ebc07b855c858f 0x1d7a418c2c70abb 0x159c31282d101ce)) (q (w 0x31c0ae860b0e7a 0xacc07b85f5038e 0x1ebc41887c50efa 0x1e5c0e687eb058e) (w 0x159c60741cd8ff6 0x136426b88d10c4a 0x20242a681310c16 0x31c16d81c70ff6))))) (q (q (q (q (w 0x4c63fd855d039a 0x1894013856902e5 0xd0416882791306 0x13641d286950642) (w 0x31c0ae854d0c16 0x319c3be82ad038e 0x23442b38c0f01b2 0xc841a082d10c4a)) (q (w 0xab426b860b09b2 0x1df40ae854d058f 0x7340e380c70ff6 0x16ba098c1310f8a) (w 0x15762b38623077e 0x18ec2ae89591711 0x153430584d909ae 0x1ebc61081c7018e))) (q (q (w 0x7343fd81310e7b 0x31c65588d08263 0xcd410d8c1701b2 0x1fec2a682db0672) (w 0x4c40e681c7018e 0x4c416387c48263 0x1fec3be815d0a9a 0x1cf40e681c7018e)) (q (w 0x207a098c7fb039a 0x4245b88c951846 0x71c154825f0c02 0x207a0e6c0c70efa) (w 0xc44163cc2512ea 0x71c06381cd0f5e 0x31c435e473d8262 0x18f42c884db0e02)))) (q (q (q (w 0x155c17b83410612 0xacc0e3815d0a9a 0x155e063860b0efa 0x260c2488aaf1029) (w 0xc241a082d111a2 0x31c30581c702ba 0x320c2fe881e8ebf 0x1fac3af883192ea)) (q (w 0x1df415984570aae 0x1cf43e288bd0f5e 0x71c06388090262 0x1cf623b84f08aaf) (w 0x1d7e32988d10922 0x18742d3832905b6 0x155c3cb81311012 0x211e62a81c7018e))) (q (q (w 0xd04168810916e5 0xab4300815d0612 0xb5c63948738efa 0x2054526898305be) (w 0x164c2c8881f0a5e 0x364439863d12ea 0x182c2ab87970efa 0x211c3e281c7018e)) (q (w 0x4244ab48158262 0x180440a87eb103f 0x5ca40ac1311012 0x1a2c2b0862113de) (w 0xc5c64d8661182a 0x21ce06381c70a9a 0x164c2adc55b0319 0x18f44ba82910096))))))) (q (q (q (q (q (q (w 0xb7c16b887311d2 0x153441e891901b2 0x9440e380c70c16 0xfbc1d685ae90e7) (w 0x31c3be863b18be 0x1fac4188809038e 0x1f1440a87af10e6 0x1e5c0988809108e)) (q (w 0x4c60e380c70aae 0x207a1d6c975190d 0xbdc1a145578c02 0xc2418887c50566) (w 0x1874328877d02ba 0x169c62a84dd018e 0x7343d783ad038e 0x4c43be84d30ff6))) (q (q (w 0x1aaa0e6c1c7018e 0xd221d6c313061a 0x1ebc1d687c5055a 0x25642ae8aa91712) (w 0x133c26a863b0ca2 0x169c0ae854d0c16 0x71c063861d0efa 0x4c418484dd18aa)) (q (w 0x31c16381cd0f2e 0x25ec42240c7838e 0x5765388b848263 0x21120e3c42317b1) (w 0x130459b41cd8c26 0x1a840c542c78c92 0x1df60c185288a9b 0x1e5e353860f1305)))) (q (q (q (w 0x224a3d7c5b90a49 0x12744c247c5892a 0x7f410285248fd7 0x1f6e0a687da8ff7) (w 0xc243ed808f0e4d 0xe0c0cf82a500ca 0xaec12f85ff1602 0x2fba404c77f0c06)) (q (w 0x16cc2d888ed0aca 0x277c18683130c76 0x48421b8668902b 0x25437e8083002a) (w 0x106c50480b3016a 0x1f6c3338727007e 0x1dec26b8815074a 0x1dd40638c7518d6))) (q (q (w 0x186419282ce8cd3 0xbbc0e980150242 0x23c04980950dfa 0xb3e063874704be) (w 0x282405980810106 0x894393841b016a 0x35c06886690c33 0x117240ac7770eea)) (q (w 0x3c458c8c751862 0x110c1e18669000a 0x1dec211844506b6 0x20543bb87750c32) (w 0x202430cc77f0a36 0x2c02404c6030576 0x17fc12f82a1033e 0x18643b548158ed6))))) (q (q (q (q (w 0x14c42968809102a 0x24c177827c8c33 0x106c05a80b303d6 0x34433482250e4e) (w 0x1d1c3ba877701ae 0x180c14482bb019a 0x19cc1d24669818e 0x534097806d1632)) (q (w 0x210c5e8835b07c6 0xf0c3bd87771636 0x19a42118443088a 0x14c43bf86190a5a) (w 0x199c1b9845c8c33 0x121454e46699902 0x202636983a506be 0x1ae416282c10665))) (q (q (w 0x1914182898e858b 0xd5c5368440902b 0x6f435485c4903f 0x130455646a98aaa) (w 0xdc452d48318c8a 0x17142aa83a5108f 0x108c3348663058a 0x238e3228bcc90e7)) (q (w 0x1b20aec37302b9 0x4543398901829a 0x13640788c65074a 0x1e0c24b815d10e6) (w 0xf0c248826b11c6 0x108c222835b0886 0x1b8a439c4fb0ef6 0x1c32e86a9108e)))) (q (q (q (w 0x1bfc25248478846 0xf0c22e8c811632 0x24fe2118443088a 0x24fc252839f06f1) (w 0x3d464086dd0dfe 0x110c22283c3022e 0xca430c439f8846 0x255e339806c8c33)) (q (w 0xdc426b85610df5 0x152a4b9c8c5135a 0x1404301851b10e6 0x14c43bc48738eea) (w 0x45c023837892f7 0x1b8c64086d908ba 0x1dfc58c8c75074a 0x110c1e1887312f6))) (q (q (w 0x1dec211844506b6 0xdc40a68a4490e7 0x211c078845d022a 0x1e0c24b8a7b02ba) (w 0x25ec27d8a5511c6 0xf0c248826b0b4e 0x108c222835b0886 0x57643987750ef6)) (q (w 0x1404301851b0a95 0xcc432e8796908f 0x45c08d839f01ea 0x2bfc30c806718ca) (w 0x106c42387791412 0x894110821b0e4e 0x21cc10b815d0efe 0x11143bd835b0eea)))))) (q (q (q (q (q (w 0x306a0aec76b0846 0x3c407a839f8cba 0x1dec0ae8151022a 0x110c22283c306b6) (w 0x974546415d8846 0x1aa230cc3ad09b2 0x23b427346a98aa6 0x134460d8bbf0f2f)) (q (w 0x320432e80070d52 0x1e0a8842301ea 0x3d432d869918c5 0x21ce26b83a4908f) (w 0x207c423845d06e2 0x1dec21184fb0cd2 0xc142608a84908f 0x1dec43949858bde))) (q (q (w 0x26143c18a4d09b2 0xca428086031902 0x263e0ae80d7019a 0x261619486031309) (w 0x15842da8c7f0dd5 0x27262b786248dd7 0x1bae37585310efd 0x10dc00a49ef8ef6)) (q (w 0x2dfc0a280cb012a 0x282457f86fd0242 0x1c9c20d89ef042e 0xfc0238119029a) (w 0x26143c18a4d0676 0x1de44c7845d07c6 0x14042118775108e 0x57406880d7019a)))) (q (q (q (w 0x10de063876b04be 0x2efc1d283570881 0x11c26884cd0cce 0x544003811908ba) (w 0x35c068877b086e 0x1e135842302ba 0xd6c0a6812f0cb1 0x210c5e88b190786)) (q (w 0x2c6c1f18443088a 0xc3c4ee415d8846 0x95c3c188dd17ce 0x12243ba85c5130a) (w 0x19741d28c1b090a 0x13ec1b98669103e 0x108c58d83e30a02 0x34406b80cd01ee))) (q (q (w 0x10de003877b02ba 0x108c58d83e30675 0x1dec0ae80d101ae 0x1e0a32cc437000e) (w 0xcbc3ba89850dd6 0xa5440f8151029a 0x4bc02785c10232 0x10dc3bc865901f6)) (q (w 0xf8c3bd815d019a 0x108c00380f71636 0xf8c35d40078a02 0x2c64252893f0df2) (w 0x108c22184450786 0x4546408bbe82bb 0x108c22184e109a2 0xc8457f8b0e886f))))) (q (q (q (q (w 0xbdc4e280e31602 0x1db43b582a70a02 0x108c2218491000e 0x193c48989c68cb3) (w 0x271409a84910596 0xbdc13e81eb02ce 0x1dd2165c0c70a02 0x1e0c16586eb929e)) (q (w 0xa9c32c80cd14be 0x1c3b684570ed6 0xd6c09781d08597 0x11145e88b190786) (w 0x108c58d83e30886 0x207c43941d181ee 0xf8c3bd84fb0cd2 0x2f1232cc4231636))) (q (q (w 0x211e32484c1179a 0x2722439c4570dd6 0x237626b8b89188a 0x13c2de85c1052a) (w 0x2c6c1f1833b01f6 0x196443987830846 0x74406680d701a2 0x293428080f70ef6)) (q (w 0x33417b88730f06 0x1dec3b682cb03a2 0x1892003c501000e 0xbe450642cb8c1e) (w 0x1ed415389c08cb3 0x244e2d7882690e7 0x1c7a49fc3110c79 0x4e409084f3171e)))) (q (q (q (w 0xf0c4e54985818e 0x51409580ae931f 0x1c9c5808bbd011e 0x74c1678bac9383) (w 0x4f40be81230106 0x272a167c2850272 0x110c22283c3000e 0x271607a80f10846)) (q (w 0x97c2f98747059d 0xc9c4d142cf818e 0x270416782ef13bb 0x46c0a687270836) (w 0x1dac4e28019003e 0x1ddc3a380ed01ee 0x110c2488445000e 0x23824e0c0c70846))) (q (q (w 0x117408b83e3003e 0x138400f811a938b 0x108c2228443086e 0x10dc4e08774886f) (w 0x1dec0038b19138a 0x108c22184450786 0x27be09181429383 0x2c04104805b03a6)) (q (w 0xc84506829b123a 0x3dc3b582a7147e 0xbdc2f9874701da 0x2c644e2491d818e) (w 0x108c22184450786 0x27043b6891d148b 0x247600387770ef6 0x13044718a1d0efd)))))))) (q (q (q (q (q (q (q (w 0x270619d88f50f06 0x5fc0be82cf0115 0xb3e1828285027a 0xf1447a87830982) (w 0x1dd412f85f30776 0x1ddc21f89cb1497 0x13644044a5b819a 0xb3c3c148098ef6)) (q (w 0x124440483bb093e 0x17cc2118a5b0882 0x97c07680cd0eee 0x2a0427342cf8ed6) (w 0x134460d8809977e 0x43c640865d059e 0x1dec21180f701ea 0x247406880d7000e))) (q (q (w 0xdcc2968778859f 0x272e3bb89cb14b7 0x23d40bf8a950f05 0x17cc3018a4b15fe) (w 0x148414a4a4b878a 0xcec1888a6d97d6 0x1dac52d8a8187c6 0x11743bb89cb1496)) (q (w 0x16d2525c76d0846 0x10fc5254a85844a 0x34406b80cd000e 0x1862525c2cf123a) (w 0x232c35282c5036a 0x106c27986530b4e 0x53430587270b8a 0x11c027861d0232)))) (q (q (q (w 0x199c33486e9094a 0xe9437186f90e2e 0x180c35d86bd0dbe 0x1db422e83e30ef6) (w 0x6d624284910eea 0x25c008840907d9 0x16bc37e81d30b12 0x49409081230116)) (q (w 0x238c09c813d0efe 0xc1451c817f02fa 0x127c1df83c70f06 0x110424881b50776) (w 0x9ac30187751496 0x1c3bb85f30e8e 0x247406880d7019a 0x108c167845d06de))) (q (q (w 0x20241d2417d818e 0x133408c80470cce 0x1dec3b6817d02a2 0xf8c48e80d101ae) (w 0x5f6167842308ba 0x117406880d71395 0x247400382cf0846 0x4840bf86fc836b)) (q (w 0xfc07d824f050a 0x12145ab83a50cce 0x1dec0da84410922 0x11741f180d101ae) (w 0x28fc3b582cf0846 0x17cc48e80cd05ee 0x6d60be80070eee 0x296c3ba83e31381))))) (q (q (q (q (w 0x35c21f83bd078a 0xb3c211845d01a2 0x6d448e80070eee 0x5fc20d808a858b) (w 0x19245358c0d09e6 0x127c09e8783058e 0xeec16284410922 0x1ddc2118775036a)) (q (w 0x5f417b80cd000e 0x1e22b894f123a 0x5f617181bf0d85 0x1ae20dac3a30949) (w 0xbfc42342c58cc6 0x182c0e383a4859f 0x22a1d1c4d709b2 0x1854200841b001a))) (q (q (w 0x13cc09e81f10afe 0xb1c17f85eb0c5e 0xb1e06386490982 0x133616c816b04f1) (w 0x45c08a80471201 0x18663398c8108ba 0x1864339c4d90749 0x11141e1877b06b6)) (q (w 0x1db458c84230886 0x1a96003876901b2 0x9c13c82db0949 0xe9435d8c810df2) (w 0x1db43528a4509b2 0x110c22283c30ef6 0x1da406c8b190846 0x2cd40ae46a5800e)))) (q (q (q (w 0x199c1bc825509f6 0x1b6422e8117008e 0x13641d286e31902 0xd6c58c84430786) (w 0x57621180d9088a 0x1ba600387690ef6 0x17fc37e805b0549 0x17045c587790242)) (q (w 0x640138931049e 0x3d407686a11902 0x13ca02dc0f70ed6 0x16c3394717872a) (w 0x1dac19081470296 0x291407680f708b6 0x1dec58c86a50dd2 0x36422184450786))) (q (q (w 0x10dc00384230ed2 0x1c3b4877b01b2 0x16e16e89c8800f 0xd2a21bc2d50595) (w 0x26a2339c2f90c92 0x5840e946a5818e 0xa7c150831b063e 0x157c54446e9818e)) (q (w 0x1712404c63114d2 0x16ba423c5550aa6 0x23821f2c3dd07ca 0x192465c37109ae) (w 0x1bc42e24901811e 0x6d61ce81b4923b 0x316a4d4c4c10f79 0x263c22249c185ae)))))) (q (q (q (q (q (w 0xbfc1a3498f8886 0x272e29887c09393 0x1ef24cac2d11329 0x1bea51fc6450c8e) (w 0x292e63a84851762 0xa7252dc4c109e1 0x1292534c16302c2 0x1e3a252ca65090a)) (q (w 0x203c3d387bd14c6 0x1e3c322879894d7 0x18dc2c5891c9513 0x1e9c32287b0923b) (w 0x3e607c89e8952b 0x216a0e9c0c703a5 0x31c3a7485b818e 0x23be06388ee8e9f))) (q (q (w 0xbca482c0c71209 0x31c17742f3818e 0x24a6063892885df 0x25e24b6c0c712d9) (w 0x31c4bf4979818e 0x262e063898a92ff 0x26ea105c0c70415 0x31c4df49bb818e)) (q (w 0xbc606382f0937f 0x2292006c0c70019 0x31c4e748a5818e 0x460638010939f) (w 0x284200ac0c70029 0x31c56749e9818e 0x257e063895e9423 0x23ea54ec0c71569)))) (q (q (q (w 0x31c54748fb818e 0x261e0638986951f 0x2212175c0c705d5 0x31c5c74885818e) (w 0x2a860638aa0955b 0x1712063c0c717e5 0x183c517428b8516 0x262e327898a945f)) (q (w 0x1cba55ac2170681 0x41414d4ab9801a 0x2cd618786aa959f 0x56e47a815b13e9) (w 0x28a230fc61f13e9 0x30342c249f58cc2 0x3400a871e9453 0x20c641887b0966f))) (q (q (w 0x1c825a1c0150e19 0x2dce00680150022 0x3441ab86690749 0x108c57484430882) (w 0x2e1603d839696ff 0x221a414c2431051 0x94407d4b8f85ee 0x90c17a89ba975b)) (q (w 0x4455c4bb18c9e 0x2dd43ab4ab9802a 0x1e825bac16302be 0xb3c3c747a186aa) (w 0x22141a04bbd819a 0x16ca5f9c85b17cf 0x5437e4c01842e 0x185c5ce4c0d801a))))) (q (q (q (q (w 0x1c9444288a51702 0xbe43398887045a 0xc6c44248878bde 0x23c25cec34b068a) (w 0x2e7417689bf110a 0x220e2e3888291e3 0x1e4a60bc0d90f09 0x3443344c2596fe)) (q (w 0x2e2a616c4230f26 0x1fc01e4c2f94a6 0x30de28481729863 0x1a620c5bd04e5) (w 0x445a14c558552 0x147c0c64b43801a 0xb4c16c86aa98b3 0x319607f870498b7))) (q (q (w 0xa0a635c5370f55 0x143a638c16302be 0x3643cc4c7389f6 0x1f4c1e684f298f7) (w 0x20c2c24c7d8c56 0x4f431980811907 0x4c005871e990f 0x74c042871e9913)) (q (w 0x4f409c81230242 0x15043b44c899912 0x32362118b1a9917 0x2cde38f8087166d) (w 0x144a647c5410f51 0x24c0564c918ac2 0x326e03481189927 0x7460e880f71489)))) (q (q (q (w 0x32763a582f31911 0x204651c12303a5 0x329e179813d0272 0x1e0c3e585990e19) (w 0x14240ef8bfc9953 0x16f401386250cae 0x3c4633827504f2 0x1ea25fec0d901ea)) (q (w 0x1712633c7ab0a5a 0x5e460c4c5998b2 0xc940e94cab8be6 0x13ec5c54cb1864e) (w 0x32d615688f09967 0x32de37d83c30889 0x321a5f3c12317cd 0xa0413e85db02f2))) (q (q (w 0x1e7a65cc5ef060a 0x1e1a65dcc550566 0x32ee65d8785055a 0x24d265ec4231605) (w 0x5d460c4cbf8b9e 0x330e2a087909983 0x192662c5470f31 0x2092032c191012e)) (q (w 0x2ddc40141918a6e 0xb6c5fe4cc78f1e 0xb640b582729993 0x30360088c0c9997) (w 0x2ba666c31b03a5 0x97c5b84ccf8126 0xc3c10d833699a3 0xbcc4c981d2861f))))))) (q (q (q (q (q (q (w 0x334e0fe818c9327 0x5d404585db1111 0x9f409e82811972 0x2d5a444c8390bde) (w 0x1ea409089410922 0x2ec459c871f0f62 0x1d2c3d382f71072 0x29241704b39819a)) (q (w 0x23441af856f0a06 0x2926305844111ea 0x3245abc5370e41 0x9f444181750dd2) (w 0x97c17b88390272 0x33560ca8b829973 0x2ce452484911971 0x1b34334865d007e))) (q (q (w 0x1aec1d186e30d8a 0x136426b84230dbe 0x35c06880cd038e 0x2ce626980070c16) (w 0x1c2a65ccc810745 0x1d1407f88a31072 0x199c3e0803f19a2 0x34406b825f0cd2)) (q (w 0x108c59c879f0746 0x2f9c09c4b39800e 0x23745ba82f719af 0x292414a84910612) (w 0x199c07d804f0b82 0x3dc58d80d101ae 0xe8c06680070846 0x1aec36686df0d8a)))) (q (q (q (w 0x182c0e384d91672 0x2d643df4a4989ae 0x93c2e0829511ba 0x35c33380fb009e) (w 0x292407b8b1b01a2 0x108c0668b390746 0x182c0e384d9000e 0x29263b78be691bb)) (q (w 0xbdc09188851419 0x4e40af81751492 0x124400382f704fa 0x51a59cc4230886) (w 0x1dbc02cc14900b2 0x31aa3b7c74b1492 0x8dc1a0830912ea 0x1c7c5d887b10ede))) (q (q (w 0x1dbe17b874b0f4e 0x1c3c4b98cd50e41 0x283438282170486 0x32ac12f85990642) (w 0xbdc06e80e30ede 0x2ce430581c7000e 0x237426984230886 0x25ce0918bf28edf)) (q (w 0x1664b9885b00b1 0x1dbe46e81d10edd 0x74c3858105041d 0x4e40ba81230242) (w 0x1d3413e88831072 0x1f0412d86689493 0x1d1430f856f17de 0xb44451862503e6))))) (q (q (q (q (w 0x2ddc3df835b1492 0x97c248860b0846 0x74c0ba8c5684b7 0xa6c19383251146) (w 0x1c2c0c981050542 0x97c12d80dd01c6 0x1dbc3a681d10f3e 0x237422284430746)) (q (w 0x182c0e380070846 0x187e4b9813884b7 0x35c3b7c5371859 0x96c1d180071147) (w 0x232c297879291bb 0x1cbc2b080190f22 0x3b407f879908ba 0x63c4dd8be10c9e))) (q (q (w 0x25b417d8625045a 0x16643a4860b05a2 0xc4061872e9197 0x8dc4b9813b028e) (w 0xc84465834119ae 0x74424887850b32 0x1e1c46e84450886 0x108c12d87490f1e)) (q (w 0x182c0e384d3000e 0x35c334886884b7 0x108c15981d101a2 0x228c0e848698746) (w 0x96c65d83a310d2 0x904045425b800e 0x187c09a834107aa 0x5dc1eac97310b6)))) (q (q (q (w 0xbdc13e815f02ea 0x2054444461f819a 0xc144d482810bb6 0x187c3de87cb0bde) (w 0x1924443461f819a 0x1e9c52f880e902b 0x1ba407f8ca890d3 0x5dc14387b504be)) (q (w 0x9f4441815f02ea 0x171c3ef8ca8850f 0x97c439829d01fe 0x25ac3da831f031e) (w 0x744434828705f2 0x22140628880850f 0x196417c81770e46 0x29ac2cc832104be))) (q (q (w 0x16663aa87a7101e 0x19663a588150f69 0x283442582171495 0x21a640a898b106a) (w 0x22060af8a630ecd 0x21cc01b80c31951 0xba44b58885031e 0x1964440881510d2)) (q (w 0x96c30f82870b32 0x187c0e8800709a6 0xa1e00384d304b6 0xa6c08280ff0e15) (w 0x2dec178818f064e 0x16662f7874d1082 0x51a32cc193159d 0x196438580c3018a)))))) (q (q (q (q (q (w 0x306449581751962 0x1664182825f0e9a 0x1f2c2f781d10f3e 0x134c003861f050e) (w 0xb1c5de428784b6 0x1e122ccc78f019a 0x19242cc81d111e2 0x1d243c787870f3a)) (q (w 0x96c2698007050e 0x22c20480b2850f 0x31620d4c1750352 0xa441498639062e) (w 0xa140d681a88c3f 0x4404c861f049e 0x196c1d286990776 0xacc385803f0cce))) (q (q (w 0xa44184814a8133 0x340e9824f0136 0x21c042810d050a 0x48404c800902ee) (w 0x4f409c8123024a 0x35c2f783051352 0x1d343e580cd01a2 0x3dc64681d10f7a)) (q (w 0x135c21184570566 0x742042c28909b2 0x2143c3879d0b32 0x1c12d82871976) (w 0x32c445d408589a6 0x192465a409985e2 0x6b63278b8e8353 0x333212dc23710b5)))) (q (q (q (w 0x2adc40a4287863e 0x157c55045998bde 0x1a7c36d837890d3 0x1484100804f031a) (w 0x108c22e8beb052a 0x2b9a439c31109b2 0xa0c1778cb10b8e 0x97c0bb883902f6)) (q (w 0x3fc08287229103 0x10fc1ad8618910f 0x15bc0b848a38846 0x1114285850f01ae) (w 0x20145bf84fb1146 0x1a54440888719a2 0x135c04284230746 0x331c62a875509b2))) (q (q (w 0x262465c4d3000e 0x21045bd81e9110e 0x26612f87550bde 0x315404c88cb101d) (w 0x2a0204cc4d3000e 0x27ac14a80d7009e 0xc4407b81d1191a 0x134c04280990f4e)) (q (w 0x34406b86668133 0x212c45189c483a3 0x71c21183a309ae 0x293c0ad48418c16) (w 0x34406b843f11c2 0xe8c26c84d71082 0x182c04281c70846 0x24c11789a082b7))))) (q (q (q (q (w 0x4e439582ef00f6 0x43408c80c9029a 0x744248803f008e 0x115c0ad84450882) (w 0x108c22e83a3000e 0x232e04c80850e96 0x140c2e280bb0d71 0x10fc4708a4f11ea)) (q (w 0x2ee36f860b004a 0x2d5c281c00b1101 0x108c06880d70cd2 0x23760ad84448d73) (w 0x108c1d180070d72 0x3154465810501fe 0xbbc64448cb9196 0x194c12280b30126))) (q (q (w 0x1cac03d841b09e6 0xfc0238119029a 0x111422081d10922 0x1c194860302b6) (w 0x108c22e83a30c3a 0x56e04c80850e96 0x48409c89b105dd 0xfc1b986b90eb6)) (q (w 0x2ec220849103a2 0x71c26c84d70846 0x334404283a30c16 0x117446e800718aa) (w 0x56e0ad88cb0846 0x26c200859d07d9 0xfc3d58c9d166e 0xdbc21181d10cd2)))) (q (q (w 0x1ae626080d701a2 0x2a52465c357191d 0xfc4c28379143a 0x130409c81250012) (w 0xfb4109814a91bb 0x2cdc086809b0802 0x2e1c1df88dd193a 0x1b741d288cb0882)) (w 0x4f409281210d72 0x115c26083050272 0x136426b84d30846 0x21386de))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,92367097618517),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(20,936845489248256133),(27,6789194545579406041221),(43,118761685328007),(44,58337607600934473249865863),(45,563017030409134125),(47,609136019573626447386241253544),(48,9076694401758298259591),(50,7305698876042572267655),(66,4464589495232673349684),(76,554651846953969164777857654836),(92,3099395315890183536646),(93,1393940869587277584696848125528672276614381589),(94,155037179535383),(95,50583239319571),(99,1013429776952729733),(124,47832917008403),(125,391858251249369095),(147,137453719216275),(151,47832446869511),(152,508967237945180222),(171,3689546993467687747588),(172,32040223829836485148057604),(173,30076785510776645810161393716223705110),(174,3911164659971186663477),(184,1315079681447600132),(185,1315106069726666756),(189,101167217877125),(190,37480611406061045989883948),(192,633901773785923822537653264552),(197,1324087980348203014),(198,1324114368627269638),(200,138549807513702),(204,7010591510958125006983),(208,1035923583082487942),(210,8389492796),(212,9335065917328345866402),(214,1085491218207908009),(215,936828446616649861),(218,1567320847227289693),(223,1806001728584532012),(227,563017029469773901),(230,62129319690299),(231,73752887558569537844977832),(232,224855832305670),(233,102266259734690),(242,8855301943827497287845),(244,9002839869819446468756),(245,125355601207437),(246,1080994217999302821),(255,30239925592079),(257,990910679573176468),(261,105015844151461),(263,9076626847213997645974),(265,2821350551987961110734949904430929119141085205),(292,1652879341253935148),(293,2292174755704676234238282831372334),(294,563012082741026871),(301,869299743322611874),(302,13503521126143398363185),(317,626468994951359375908892221589),(318,846777897163456660),(323,869299743725289634),(325,4501446951832817950759),(331,9113538349759926034565),(333,855785096552431766),(337,9076653869361651949718),(341,1121500773102297238),(354,17531416866987303042596868),(355,1139536614907191444),(357,68726724984891),(358,138555311210687),(359,1139536065151377556),(373,1153027619828285585),(375,103915996954786),(376,1139514621721690274),(377,139100905914530),(378,9445818439364708311213),(391,508942495712141344),(413,3763487110841554223108),(414,563012082741321776),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(428,382851053470777349),(453,1035945575865442438),(463,32040113279992923013824516),(465,1837537374558150741),(466,1837526928123871308),(468,923326993851793540),(470,1819512527936544812),(471,932334193106534532),(473,140752589652113),(474,986377388634980484),(475,549493036447842323),(476,119860593524899),(490,477901681466855204862901256324),(491,131957302001805),(496,56631426162767),(498,62129655373895),(510,33853834064321745236099088),(523,1085480221950484616),(533,14351972260597132320786),(539,68726725025851),(550,990910679573102740),(554,9261364524272049627284),(561,569517405619501529370367164550),(563,118761685827734),(565,4381532848454270822085732772905014),(566,123709488226454),(594,12839492377187422281764),(614,454899300049461268),(638,213861857525859),(639,15436906723),(641,6789226077374068719749),(642,4501496501875354517541),(651,633901773859715317825550090421),(678,1842001937495810054),(683,123709488275639),(684,106115154485424),(685,32040297616812779986280454),(686,563017031214809165),(696,13429788193594314358828),(697,13429734148748914294828),(698,1639378441399312433),(699,13429788191944442740780),(706,1080994217999302828),(707,1135039063399170220),(716,76472859994756559123423401),(719,131957436235982),(720,131957436235950),(721,131957436039342),(722,131407076245678),(726,1121517267924459668),(741,1022420481855627428),(747,1130530513351917630),(780,15089828510546333433860),(781,138555311210682),(783,88859073327489146176061446),(792,1153060608667254972),(794,46733271146546),(811,213856219611140),(812,855785096552456327),(813,216055242866692),(814,218254266122244),(815,414377898519330836),(816,1751958533056086060),(817,222652312633348),(818,3318039),(819,224851335888900),(820,15089900570890291265540),(821,81073589989720068),(823,3252489),(824,3318025),(825,9335065917328413073584),(826,3350799),(827,3252503),(828,3173083187703512612868),(829,1153060608666992819),(830,3350807),(831,3219739),(833,3318043),(834,3350811),(836,3318049),(838,3219749),(839,3252517),(840,3285285),(842,3350821),(843,3186983),(845,3252519),(846,3285287),(848,3350823),(849,1769972931565568044),(850,626473526762809314453939830934),(851,1783483730447679532),(852,14757877189211370979346),(853,1819512527466643500),(854,1842030525603495980),(858,3350833),(859,14499402080404399087634),(861,1751958535203831884),(862,1769972933713313868),(863,1806001730732277836),(867,3350845),(869,9335151500566686482580),(871,3252549),(872,33853944789819434383802372),(874,3187015),(876,3252551),(877,3318087),(879,1824016129241759820),(880,14647120165776485146642),(881,1783483732595425356),(882,1801487135586017298),(883,27204004159657834113449988),(884,74356059178275094828253334),(885,15034138792),(887,3318097),(888,222108194734179),(889,3318109),(890,3318111),(891,80273342496875),(893,37480611550193828399530060),(894,92368775725188),(898,1026900988382969956),(899,954843394345042004),(901,864771401797632064),(902,1134987379439861884),(903,1080944183911415920),(907,140752589652185),(908,963850593599782998),(911,819735405523927094),(912,1035908187637710950),(913,1008886589873487968),(914,9445872477612233072813),(919,810728206269186100),(926,140752589652183),(930,1040432681274720431),(935,8523251547150365327510),(940,9039706321523815121043),(943,623996742056098349065119440956),(944,828762948495548566),(951,1012689360032715079994489085956),(958,91816603738182),(964,54429382639636),(971,3726679202636424126496),(976,604183958513105492052281958460),(983,67627347927078),(987,9335065928322052685958),(994,2535563673064669874986708757757996),(998,262461424171356899302904479748),(999,604183654732200676539210301577),(1000,1117012568181407864),(1001,633901773896676373164203933900),(1002,32989040254996),(1003,250093509938992619872183500836),(1004,1080990366486618164),(1005,62126769553425),(1006,1116972980930379896),(1007,73751264213560905203613829),(1013,563003284902903825),(1021,56631426015279),(1028,633901772789619494721535385668),(1034,76472859994754359898742946),(1039,454917444139106381),(1044,1153054008711504041),(1046,162179173105668),(1048,626465668671185826522751434806),(1052,846777897163497605),(1053,68725181653069),(1054,46733271162933),(1055,46732801212438),(1056,309517049565681169129212657684),(1057,47832447057940),(1058,67077793439806),(1059,7181320242),(1060,34088551882774),(1061,50583374045204),(1062,103366240919692),(1063,522466313918402277334697787524),(1064,9002984002601855647877),(1065,972894631594729605),(1066,495452589698629654),(1067,134702322122872),(1068,1157562001754161216),(1069,106115691282594),(1070,60480052568134),(1071,1580821749363753036),(1072,977398230013444160),(1073,98967388880948),(1074,12080578612),(1075,7932955736791659724950),(1076,76473561092620852638531693),(1077,12885737536),(1078,30240126828564),(1079,9335174032859279851704),(1080,9003024536647971258573),(1081,391859901187940374),(1082,8389509182),(1083,6863004042621361627236),(1084,118761685434503),(1085,123156644692064),(1086,15033368672),(1087,1040449722765156487),(1088,55617340025848371891830917),(1089,1112492474403037332),(1090,869296994543542434),(1091,1008906931979452512),(1092,626470203544993467178805436564),(1093,5132068673494926788620288161873952),(1094,139104663568468),(1095,139104663273524),(1096,62129319837744),(1097,32039854985043497118449708),(1098,7932928714643804070023),(1099,1098981675520925843),(1100,9002970478057333629075),(1101,968383332164452484),(1102,6936804533563641110676),(1103,9076626847213796114495),(1104,9003024538847128756372),(1105,123616391716781322249216065),(1106,633901773675207329297907171490),(1107,1139529467276443796),(1108,8781690634858913120422),(1109,247727117905764357),(1110,1153060609002676412),(1111,1108004270019068039),(1112,35737819283488),(1113,14295687315),(1114,945856537129287827),(1115,117110270509203),(1116,1139511873076895892),(1117,7010591510958125162646),(1118,118210453495989),(1119,950360688727212182),(1120,46733808001044),(1121,1153060608667254963),(1122,62129320009798),(1123,7932928714643804045462),(1124,968375085894385718),(1125,6715375997901714530358),(1126,4612194980716792520757),(1127,118761551667348),(1128,8389361724),(1129,35737819299878),(1130,45633759518740),(1131,1652879343401680972),(1132,277332120402588647808677019694),(1133,32039670540121858879045636),(1135,32989040255012),(1136,32040223973969267557703684),(1137,139104395993308),(1138,1121496924677243028),(1139,16980336855),(1140,34088551882790),(1141,71334740861516985945653381),(1142,55531042119757),(1143,609140250592629665003625169044),(1145,1139511873076895877),(1146,8389492828),(1147,35737819324454),(1148,42041825443638678169279933591151755396),(1149,9445818439364708327586),(1150,8855464076159572877366),(1151,562985691106377760),(1152,7305658333200229924999),(1153,4612235519708495314993),(1154,1153027619828400290),(1155,1153027620096827559),(1156,12752216214),(1157,103912238432348),(1158,563000536660975669),(1159,563017029805252677),(1160,9002857885867559002276),(1161,1080924390957080656),(1162,58337607600906981700640817),(1163,120958897053836),(1164,46732935602212),(1165,7121298999747529744529),(1166,14905478179344817471538),(1167,67623992074260),(1168,67625669853237),(1169,7084360464604760604757),(1170,563009333223923732),(1171,67627213692996),(1172,869298644079460514),(1173,9002857885867424759941),(1174,563000536661000252),(1175,137453719216338),(1176,46732801359908),(1177,1121499673590669476),(1178,1126004373065261234),(1179,869299194035675185),(1180,9224227824150620070042),(1181,9999482902),(1182,30240126844950),(1183,67077591801911),(1184,563017031214735452),(1185,29139205685253),(1186,120958896734355),(1187,936845491127328910),(1188,563000534983155732),(1189,8892267487367984693388),(1190,106115154231438),(1191,14362673249),(1192,120960977436820),(1193,10000425102),(1194,81919790981202),(1195,1841981044291584004),(1196,563017031214342189),(1197,83018967040070),(1198,59380406312996),(1199,9445602261634590720145),(1200,4095641104608263618604),(1201,936845491261546632),(1202,9445854497301537136824),(1203,127008291619031),(1204,972895730301067411),(1205,869298644079460476),(1206,106115557081250),(1207,60480052568102),(1208,532369834232725859626782916743),(1209,58337607600934473249865883),(1210,68727060881470),(1211,62129320009766),(1212,9445602261634725052578),(1213,16174612582),(1214,1153060607929024717),(1215,9445818439364976771234),(1216,140752589643992),(1217,563017031214735420),(1219,58337681405932864185581713),(1220,8781474434586324025489),(1222,9003024538846994514068),(1223,30226281806164425760096260),(1224,846777897163235461),(1225,9335043388884110295188),(1226,103914922221588),(1227,1080990368634101844),(1228,1747442840008957956),(1229,74355727132375417770549383),(1230,8523224525002509566087),(1231,8412706192894945697940),(1233,104465349918865),(1234,114361021636743),(1235,8449437547608159715461),(1237,8523251547150365401238),(1238,62129655570480),(1239,855785096552505494),(1240,101167352111254),(1241,9445602261634725044374),(1242,56631627399206),(1243,130855776862353),(1244,792725353370058887),(1245,9445602261634255257762),(1246,1139534415213011092),(1247,1139516821281816738),(1248,68723436593188),(1249,972891881875767367),(1250,2150183033198975185128325870960660),(1251,563009333827960868),(1252,1153060605781328048),(1253,132504036884544),(1254,382843355748802580),(1255,869296994543485073),(1256,218256749289476),(1257,15053052129185513554001),(1258,123314603055803474457083982),(1259,7822234720708013883476),(1260,508967237811044429),(1261,9261373529272213880982),(1262,100617059221649),(1263,7584178224),(1264,968371786755506323),(1265,14429888659),(1266,9150454357554480742416),(1267,37480722248671019093557292),(1268,981896880765149317),(1269,4161200147),(1270,1837529677976780876),(1271,104466155225230),(1272,1080994217999442092),(1273,47833453936695),(1274,32038895677780574549164076),(1275,936862533758886028),(1276,37480611392548597437677612),(1277,1139531666433941652),(1278,120960709206197),(1279,9003002018649834406069),(1280,1139529467276443853),(1281,981897982156210240),(1282,936845489248206981),(1283,3691388975),(1284,114361021636741),(1285,121501739794452),(1286,869298094457921712),(1287,932341889620869256),(1288,7859141737249454276770),(1289,792728651904958600),(1290,792728651904909447),(1291,7932969250889076744342),(1292,508960089911697440),(1293,7584178256),(1294,62129655570512),(1295,14497276039),(1296,563012082607079492),(1297,563003285440167968),(1298,16912310332),(1299,68727060865084),(1300,8855504633851362771092),(1301,4612194980717128228900),(1302,8389484636),(1303,563003834994483255),(1304,68725651243067),(1305,9150521906049252991096),(1306,1117010915222388856),(1307,8187682863),(1308,614092011044941609281114112148),(1309,127008090284242),(1310,3099395315889445421062),(1311,1157564208629153856),(1312,135254360367254),(1313,7181475876),(1314,3911160151423622234132),(1315,30239858483222),(1317,4575301495318421151792),(1318,68726255427661),(1319,68725651284027),(1320,68726255394893),(1321,56631425687559),(1322,56631627227183),(1323,59380540940324),(1324,262473817100029646078455365636),(1325,140754468741336),(1326,6913015887),(1328,59380540940356),(1330,55531578957860),(1331,2515281262251981704483687591100420),(1332,1107989974287311011),(1334,463909798443147286),(1335,134702322122836),(1336,56631627014151),(1337,563017030409003053),(1338,68723839295520),(1339,563009333827764284),(1340,108312969494662),(1341,68726255132717),(1342,68916630846242718391238756),(1343,1026940575633997924),(1345,9003002017000365523125),(1346,508966136890007569),(1347,9076766462650871070886),(1348,9482765963555997745204),(1349,118761685434439),(1350,7382483003),(1351,8043748802220791185540),(1352,277331515939669833294834925612),(1353,15053047628335000698926),(1354,9482765964655509372982),(1355,35737349513248),(1356,981902380337037398),(1357,972895731106373767),(1358,1085473625552068770),(1359,1139547059999326328),(1360,76473561164703735578198178),(1361,9150557956290238251128),(1362,9445818439365111021713),(1363,15503909077),(1364,222658218958924),(1365,217710416633932),(1366,123709689569415),(1367,125908847091925),(1368,7674543675628275728520),(1369,436895898266763281),(1370,869299194305118257),(1371,1098981675520925859),(1372,981897982156111924),(1373,869295895300309140),(1374,1080983771162443888),(1375,486444291670548557),(1376,118211795656837),(1377,68726725247067),(1378,1108004270019068111),(1379,32040113275490426790928390),(1380,3911146640074380730374),(1381,563012082607071265),(1382,1085481871150817420),(1383,855785096552431751),(1384,792713258406576263),(1385,1026922432013566006),(1386,3800484178484821090336),(1387,67076786708530),(1388,1468220762757849127),(1389,53332488609824),(1390,463904850171019311),(1391,463906499438460975),(1392,463901001544548359),(1393,2150190451166623604740542028726276),(1394,35738154803217),(1395,74355948497810652570968233),(1396,55531511914501),(1397,563017030878896181),(1398,140752589619407),(1399,46732801130504),(1400,76473782561672966145056988),(1401,9335065929974743072916),(1402,855780146803818641),(1403,9335174032858675683512),(1404,508966138030718993),(1405,12684599388),(1406,788221753742688392),(1407,100616589467780),(1408,99517077823622),(1409,50583239802933),(1410,139104395829441),(1411,869295345544527969),(1412,1031448024491663570),(1413,1035925232349929606),(1414,9445872506202488479932),(1415,855785096552300679),(1416,1031425481885761669),(1417,563000535318634528),(1418,140753663434968),(1419,140753663434967),(1420,6107602964),(1421,47834259308599),(1422,46734747664437),(1423,9003002018649834406021),(1424,53330676203540),(1425,508942495712018449),(1426,1153054010859290839),(1427,120960776315013),(1428,123709823844497),(1429,1139543211977179281),(1430,441397847553171511),(1431,123709823844433),(1432,123709823844559),(1433,125908511531156),(1434,122105418783589787358388268),(1437,1139548160517644476),(1438,959359089606967428),(1439,9335065929974743187604),(1440,9003024538846994514053),(1441,1135026966690889852),(1442,9002984002601856114836),(1443,562985691710398496),(1444,123709555343453),(1445,1121515068901204103),(1446,1108003719927611527),(1447,139102651064525),(1448,118211795796118),(1449,15101255815),(1450,123709823844557),(1451,761188610368110694),(1453,1031445275444158612),(1454,9003002018649833898131),(1455,35738154885168),(1456,563017031214440493),(1457,35737819299862),(1458,35737819324438),(1459,47833118335029),(1460,83017289097266),(1461,1108005919353659542),(1462,7932955736241568268438),(1463,1139534415213011140),(1464,8523224525002509721750),(1465,1035947774888738918),(1466,828761848178442340),(1467,1031424932129874068),(1468,9224227824150620029075),(1470,981901280825409620),(1472,1031430430090764457),(1473,8523251547150365376678),(1474,7969930297429825233041),(1475,224307687694414),(1476,32039854985043497454067756),(1477,10847149439983603335174),(1478,1139543212715376833),(1480,9335133486711153532949),(1481,2535603289865456617888771672784902),(1482,74356059178275094828277929),(1483,14832083004),(1484,73752334255331463746527292),(1485,7859141737249454235781),(1486,77378373745326616365834402),(1487,76473782561602588071436305),(1488,563003285574426644),(1489,1108009217821393046),(1490,123709488152726),(1491,1031445275242807444),(1492,9261364524271848161428),(1493,936844941103079560),(1494,391858251249393671),(1495,1153054010859290837),(1496,72846082535910472374624418),(1497,1126004373065261239),(1498,4612122914324513988628),(1499,123709823836367),(1500,2679109),(1501,136348636741648),(1503,15053020599040051159118),(1504,968379483134885942),(1505,8855504633851362640020),(1506,77380587588826833874288788),(1507,454892702778163205),(1508,75566940623003356736667826),(1509,1153045214430691473),(1510,140753663434972),(1511,33539064520742),(1512,47832446959624),(1513,1324087980348203017),(1514,140752589594832),(1515,132506252386497),(1516,563017029335531597),(1517,14647264289761727758386),(1518,9335178535360133865660),(1519,140753663434957),(1520,869295344739205270),(1521,62127776063527),(1522,307043285955912527111399260236),(1523,58337681405931763667320987),(1524,2292174759029960170999003052621860),(1525,60477300727830),(1526,121502545084448),(1527,3911101598579340722220),(1528,46733271195701),(1530,3763342978061292322820),(1531,1571814550109012044),(1532,32038674249289996760563716),(1533,1992455546985175367684),(1534,4612077878328240283671),(1535,18611342099260499994968267783582130222),(1536,97314363261008),(1537,32038674285319895036256262),(1538,1008926177124515936),(1539,495452587550883862),(1540,56628540252207),(1541,118761685704851),(1542,119860593524904),(1543,32040076413534074370113612),(1544,30225359338372845508116486),(1545,309517049787042102961261436981),(1546,7584186447),(1547,819754093932625941),(1548,9002857885317668872356),(1549,1783483733065261132),(1550,8117540287063663362181),(1551,7859137233649826865285),(1552,47832917008437),(1553,105011749986407),(1554,38218955975018805746712932517048598580),(1555,279807396018245097444260397102),(1556,1108009217821139094),(1557,2535581007852476998544657566089262),(1559,10847149439983603335191),(1560,7231862348606625349765),(1561,7342691439533838475398),(1562,61026586640406),(1563,10773389469341865779204),(1564,2150190451166623618253540068524053),(1565,9335065929974877429893),(1566,53332488618001),(1567,62128917282833),(1568,67623992074276),(1569,9076653869361651949734),(1570,55531914371117),(1571,14430150839),(1572,15089914069593136472110),(1573,120958896783493),(1574,9076901570639759335590),(1575,3911146634572929744900),(1576,53330676531248),(1577,68726725238869),(1578,6826119565518266097749),(1579,1112492474403037348),(1581,14905446628856040955950),(1582,11953832471272177942564),(1583,123709488275664),(1584,1643872141999194156),(1585,1324114922074464279),(1586,8412539539365485903972),(1587,100062404050998),(1588,7382507579),(1590,123709823836368),(1591,35738154885152),(1592,1098979476296196244),(1593,56631627382820),(1594,7583948848),(1595,123709823819921),(1596,37480611550193828399530053),(1597,1080962874132307989),(1598,633901773896676373164203974876),(1599,8389492827),(1600,224855966539780),(1601,8855504633848141062285),(1602,68726724976693),(1603,5132068673496845767985538316533905),(1605,15369404468),(1606,47834460635191),(1607,100066900344886),(1608,563012082606833700),(1609,792729751416569992),(1610,9076653868811761819798),(1611,1324114368627269655),(1612,262470492037476330044412796974),(1613,17593662578695),(1615,563012080190865453),(1616,508967236401504301),(1617,95669055668379),(1618,563003284097843253),(1619,9335043388883439091857),(1621,1031427681043259561),(1622,123709823819984),(1623,8302025742192892297264),(1624,105015642783906),(1625,10847149441632870776838),(1626,9445872482560169549986),(1627,2515281263158786803707249154441236),(1628,4612163447822349426692),(1630,50583374045237),(1631,1126034609769251003),(1632,9002857885317668905129),(1633,98967388717108),(1634,98967388815412),(1636,4612077878328575827991),(1637,454899300049502253),(1639,936844939492425864),(1640,8523224525002711048342),(1641,1324114369768120326),(1643,544751954966973252719281979540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29141e188a30749 0x84c1f6c84b088a 0x108c22e84d909ae 0x22e441242138f6a) (w 0x2d5c07f8cd10d73 0x108c0e88669007e 0x206a281c50301a2 0x22e40c848dd9172)) (q (w 0x140c1d2881f09f6 0x135c21188dd01ae 0x140e5bb8c5509b2 0x108c26c84d707d9) (w 0xfb4281800687db 0x1c042815b0426 0xd6c647415b8132 0xe8c65c81d1088a))) (q (q (w 0x292a109c0f50846 0x20240b88a9503ae 0x24721f6c7b5094a 0x20c414285af049e) (w 0xefc1f687a902f2 0x1ed42f78441078e 0x1bfc1d2868b1196 0x130418286570cc6)) (q (w 0xfb63da80d703a2 0xfb4252ccb71095 0x108c07880f50426 0x136426b84d3000e) (w 0x32e204cc15b0132 0x21da109c15b01ae 0xbbc09c827d0246 0x32e41ad8b751362)))) (q (q (q (w 0x84c42584450922 0x31540ad80ed0846 0x1ada109c0070132 0x18dc2e283350582) (w 0x217427d86990c76 0x43c46e86b918c6 0x3c462a845b0846 0x2ddc6688213094a)) (q (w 0x56c076809918aa 0x134c00380850846 0x21ca04cc4d909ae 0x21404c815b81ee) (w 0x108c42084448133 0x151c32984f28427 0xd6c40187370836 0x7c08d814d0a82))) (q (q (w 0x180c30e82131902 0xe9424884d30652 0x136426b884b0786 0x1bec21180cd088a) (w 0x135c42583c309a6 0x108c066844509b2 0x26600380850132 0x2ea109c5930c79)) (q (w 0x2ee30581c70846 0xbc460c81751961 0x35c3b783a287db 0x2a245e68798894b) (w 0x14dc3ec45038f1e 0xefc28185a70b5e 0x12943ce86fb078e 0x108c22284410922))))) (q (q (q (q (w 0x134c26c84d70ed2 0x228c66143bf8132 0xefc1d180bb1096 0x2143b484d709b2) (w 0x14dc61240bb8132 0xf143ec85ae894b 0x1e44470852f077a 0x1da426b84d9094a)) (q (w 0x130428185a70132 0x134c3c78025087e 0x26405d879d077e 0x26463c884a8133) (w 0x135c26c83bf0176 0x216042815b09a6 0x9ca04cc16117c1 0x16ac19940bb83be))) (q (q (w 0x18944ac83ad0c7a 0xcca0adc60b05b6 0x2c721dfc63d04ba 0x13ca252c0850846) (w 0x23ea281c645080e 0x1f043ad86b78c9e 0x1bc42e2824f16e2 0x32c448481d28d73)) (q (w 0x25b45f381468de3 0x193c32287ca8edf 0x207e51b83329013 0x134c26c84d718f1) (w 0x1dbe4d8876e9063 0x2714269815d0109 0x182c0e3842301da 0x30da420c43f09ae)))) (q (q (q (w 0x189413c81df004e 0x164c2d8484b85b6 0x28dc35c882110e7 0x17045f78b711716) (w 0xb7c16b8621049e 0x9c22d8bfd18ba 0x5741af8a450002 0x1b7c21184d31082)) (q (w 0x71c35d86cd0d42 0x10fc42584d709b2 0x129430583a30d2a 0x3b43b746b9810a) (w 0x1d54190815d148a 0x10fc42586b90f7a 0x1a54042860b09a6 0x21458184a50746))) (q (q (w 0x14bc3e046b98846 0x9c62e85c11716 0x1efc22d8cb901ea 0x214425815d148a) (w 0xe8c350869509a6 0x182c0e386bb0d9a 0xab425284d709b2 0x71e04280d90d72)) (q (w 0x2c0c0e388310949 0x2f320e3c423010a 0x28dc43987b10c9e 0xb7c16b86210d56) (w 0x29146648bfd0f3e 0xf0c37d86df0c16 0x305c581815d0922 0x9ac21181c70f4e)))))) (q (q (q (q (q (w 0x136426b84d3010a 0x20a2003c007094a 0xc620aec8351012 0x9da0e3c6a30d92) (w 0x1a6c37143a382e6 0x7740b944a58316 0x1ae61848ab48d2b 0x1b6c2e2851f06f1)) (q (w 0xa4c148869f0c72 0x187e26c845b0c3e 0x3232163c2c7059d 0x108c5d682510c3e) (w 0xd1a003c085000e 0x2ad44ef4085953a 0x2ec4512882705a2 0x201c3e182b3102a))) (q (q (w 0x18f426983090622 0x1dec2a885550eba 0x334440e42cf800e 0x62c37b852501fe) (w 0x1aa4162869d0032 0x154c2a881bb037a 0x6f63d687950ef6 0x2dc37b80e31101)) (q (w 0x14bc40e40b78eba 0x117452183731026 0x1a4400080f502e2 0x1dec0db86a9037a) (w 0x18f41848659016e 0x15442aa84230b8a 0x1eb462a877b0aa6 0x2de0038795059e)))) (q (q (q (w 0x60c0ca85251039 0x2da0dec5530aa2 0x7c41642c581b2 0x14941b9811717a6) (w 0xa6c40e80ed0a46 0x155431e83091706 0x6f42a985510376 0xb14222877b0f5a)) (q (w 0x1714127825104aa 0x108c05b85530aaa 0x1bfc0da42c5800e 0x6d608b801f0c32) (w 0xa9429185ff1039 0xc240da80ed08b6 0x6f412785510c7a 0x2bac06c84451606))) (q (q (w 0x1eb416282ad0f86 0x154c21185c504a2 0x153c2aa80b70ef6 0x25b2003c4d3000e) (w 0x2de5ce8979045a 0x57c3a488e50ec9 0xbbc6588ae6836b 0x17ec2f4828103d2)) (q (w 0x3fc3ee42c584be 0x32c415142cf820a 0xbbc13e81751106 0x220416282cf1362) (w 0x18660038862858b 0x198a0dac1b50589 0x78c4fa42c581ea 0x1a465ca89288c3f))))) (q (q (q (q (w 0x33020dac0070369 0x171c1938cb105de 0x64c16782a10536 0x6d406e80e30fba) (w 0x1524003876504be 0x1a4612f8690836b 0x20620dac1b50c31 0xaa43cd469d8a82)) (q (w 0x6d600381b50562 0x20cc354c9751045 0xc4400385470a6e 0xf52366c0070f66) (w 0xf5617b8839113a 0x1b32404c4af0fa1 0xc2435446cd836a 0x16411b83410a6e))) (q (q (w 0x134c40681ad1066 0x20e41ea80dd0fba 0x1b343e4876505ee 0x10543e84059800e) (w 0x8e451941ad8812 0x1ac32e46a98836 0x4843ac82808d9b 0x20da131c26301ba)) (q (w 0x320c55047599656 0x28cc047822f015e 0x222406e87dd0d52 0x1d045dd841b0eb2) (w 0x1d941828839029a 0x1c41b88570a02 0x1aa62488007101a 0x1bea3acc8e3106d)))) (q (q (q (w 0x334421482d86ae 0x20dc18287591112 0x1c3548491101a 0x2222354c0070f66) (w 0x1304182875912aa 0x20dc211880d0d52 0xfe454246a9800e 0x1aa626986a88eb3)) (q (w 0x1f243b288151019 0x20c60598740902b 0x1aa441b84d31029 0x1a740da800700b2) (w 0x1bc50a4059800e 0x1aa6003869c836b 0x16240ac9271281 0x28dc43940598a92))) (q (q (w 0x212e0e883a49083 0x16c2431c11f0181 0x5d40e9487783ae 0x2206140827d04c2) (w 0x5220dac2390369 0x61c292412d825a 0x159c615458f8b1e 0x12bc25f80149113)) (q (w 0x16602c8618913b 0x18f2451c2ff0f0d 0x2a143a048cb8402 0x194c27983ef0836) (w 0x20cc3e4861d0ac2 0x28a45ee48dd800e 0x2992471c2850bb6 0x124406688e302ce))))))) (q (q (q (q (q (q (w 0x108c37d84450776 0x20dc42b880d1032 0x20dc182882d000e 0x135c26c849111ba) (w 0x206440685470566 0x1bee02c82b7000e 0x238a46ec60b1281 0x4843ee8177010e)) (q (w 0x74409e8139007e 0xe9422184c1019a 0x110440c842306ae 0x237442b8837060a) (w 0x135c2a388330df6 0x203440c842309b2 0x1660038059056e 0x162043c5371045))) (q (q (w 0x16630c854109a6 0x202230cc04517e9 0x5e462b46fb897e 0x215e2bd885a9013) (w 0x207a137c26f0a1d 0xb6c4c1481f8626 0xb6c490805911c7 0x2396003883300b2)) (q (w 0x23c616d891f15d5 0x20dc40c854711c9 0x86c43948e5800e 0x15042a488e491f7) (w 0x242620687d091cb 0x273248ec2db0fa9 0x1841a74921804e 0x335c0a08138924f)))) (q (q (q (w 0x43400480ea8283 0xb4431240c38186 0x188c248814112ab 0x1d942a088190ac2) (w 0x25cc09d49799066 0x25b24c2c237067e 0xde01b8341031e 0x1bec0a483eb072d)) (q (w 0x26144b984eb09d2 0xc401b8237067e 0xb3c03c89790072 0x182c32787650642) (w 0xb4450581408063 0xc43d980c3107a 0x10e43b287c901b2 0x9ac003842308ae))) (q (q (w 0x224a018c8e500b2 0x136401bc49f092e 0xe630585610c46 0x4942778aad0219) (w 0xb4450581390192 0x1524018410d907a 0x21c60480388063 0x1a7400380590f66)) (q (w 0x1ecc41e82d705be 0x1f2432782ad1066 0x1e7a01cc059000e 0xac430280c3021a) (w 0xc406c80390c9a 0x9ac21184570872 0x1c43d88e500b2 0xab4190876e8063))))) (q (q (q (q (w 0x21e28384448073 0x36421185c51232 0x1112061c60b04a2 0x1a2c0b9810d804e) (w 0x308448c83170cc2 0x20f416b82df0186 0x36401c80c38f66 0x1c21187650f92)) (q (w 0xc4472854900b2 0xc442c88368063 0x162018c8e5000e 0x1c41b849b197a) (w 0x31842b940318062 0xc62a480308273 0x20cc354860b11c5 0xac602c80070a8e))) (q (q (w 0xfae0a682250671 0x1c3e482b1106d 0x104e20984f68563 0x30c05bc2ad016d) (w 0x36400387650846 0xac441b803100b2 0x2c52018c549000e 0x49409b40c38902)) (q (w 0x13a62ef852a8563 0x43613b810d131d 0x9d413b82d902e5 0x1114416844289d7) (w 0x218c32d44238846 0x141e036866d0cfe 0x364018861d0845 0xc626b84d900b2)))) (q (q (q (w 0xc2211c30b1669 0xc6003869d09a6 0xafc2efc1dd02f9 0x19fe2a480308c0b) (w 0x2152354c5d50195 0x300a3b7c0f506e6 0x96c1a2482d8442 0x1c9442d425b920a)) (q (w 0x602339c673068a 0x60632182b505f2 0x74a392c93503a5 0xc43c04097812e) (w 0x48c30b89388063 0x218e42d808490b3 0x20f212dc2ad04b5 0x29a234ac9190d2a))) (q (q (w 0x15ec0e9487b8642 0x8d611a896291c7 0x1e02472cbb303a5 0x101405749398a86) (w 0x1dd42408a5a92c7 0x32c43a7497389a6 0x4944f480ea8e9f 0x79c0f8813b018a)) (q (w 0x198c62d49798b06 0x262e2698774930b 0x23924b9c9730c82 0x160631985811962) (w 0x2f12472c55f10e5 0x94c449498f85a2 0x18ac1e687d29343 0x26a631d85b2879b)))))) (q (q (q (q (q (w 0xf624e2c21b18b5 0xd8c26484110106 0x11dc4b34a0b8afe 0x285612f8c1e92cf) (w 0x3342514c4711875 0x192c0614a458552 0x1a4615986908187 0x22022ccc2b30b31)) (q (w 0x31c44774881956e 0x11ae144846a91df 0xf520aec32902b9 0x153c44443d58566) (w 0x29262a78c269113 0x160252fc3151519 0x277c52545818bd6 0x298e5218be89497))) (q (q (w 0x29ae2f78305112d 0x17842298393089d 0x39c2f784c70502 0x150c2c24393860a) (w 0xf4428a862f03de 0x18ac23e85d30896 0x17944b285d10972 0xbe42cc43d18c82)) (q (w 0x160617985808a2b 0x238a2ccc4ad09d9 0x18ae31786310c2e 0xa92471c54912e5) (w 0xc24b2c5d10bb6 0x16c2018c8e31056 0x268c37848e383c6 0x1a743c049739962)))) (q (q (q (w 0x268e2a087808d3b 0x22024b1c09512c5 0x12b4278488185e2 0x2a26188876a9503) (w 0x2202018c0070061 0x53408a48818bde 0x2a860768b64952b 0x1f32573c0310ee1)) (q (w 0x2c56266827902de 0x1e0258ec3ad0669 0x18543e94b2b8a6a 0x12c42618c0c966b) (w 0x37c21888a68987 0x2ce60388900966f 0xf4257bc2af15ed 0x8c44524b59855e))) (q (q (w 0x115c4a74b71868e 0x58c0b082a096eb 0x67c1c18b3896ef 0x66c12782a49673) (w 0xbf44df8275050e 0x2f52127c5ff05a2 0xc243ed87270812 0x18543bf8c0d053e)) (q (w 0x18bc2bd85830bb6 0x2c3625c85ed161a 0x7bc19a88c3113d 0x1d3c25c8b0d05a2) (w 0xc43b8876d0eea 0x17fc15e80ed16ee 0x31dc39f41ef8c06 0xcd44e28336913f))))) (q (q (q (q (w 0x1dda4e2c3ad1187 0x743c4852d0a1e 0x1dfc4e28663003e 0x1dd43a7864503aa) (w 0x46c0f7877b0eda 0x2ddc07a80f116ea 0x2cac30182bd01da 0x4543b587690bfe)) (q (w 0x1e2623d8bca83df 0x2df2586c74505e5 0x25e404a80eb11d6 0x4f405781250242) (w 0x23ae18380810276 0x25e603f80e50279 0x4f40728b390df9 0x1d3c45b83070102))) (q (q (w 0x2ba183c4b90e8e 0x31e092813f018e 0x3940338137826e 0x3b457f811700fe) (w 0x53425c8727060e 0x2dd43b8876d0eea 0x2cac30182bd0062 0x52a09fc76b03de)) (q (w 0x12f45be41ef812a 0x66c4b24307895a 0x66e1a3862f114a 0x18bc0cd816112c9) (w 0x58c0b082a48337 0x66e2ff819b049e 0x2d02127c0ed0642 0x12e42f6862f0bb2)))) (q (q (q (w 0x11c19d474f8c92 0x170c12a845d07c6 0x643a782d104ea 0x146c190819b15fe) (w 0x17b425c8649049e 0x17b43b4824f022e 0x2b9c4c586490972 0x4fe29b876b027e)) (q (w 0x2ea20cdc21b1629 0x2f0c09e8633006a 0xeb2127c4b901ca 0x8bc4c4474f8442) (w 0x14341e28bee914b 0x170413682130a1e 0x135c4ea48b78b7a 0x197435388fb09b2))) (q (q (w 0xb4c45b8bc71902 0x22de07a80f1099a 0x3d445b819b0665 0x31e03f80c68337) (w 0x2c5245bcc5b1629 0xb124eac313065a 0x2f1c196811501e2 0x1d3c19c42c584ea)) (q (w 0x7c287474f866a 0x46c2e0826d0a1f 0x275458a82c50cc6 0x2bc2162c313075a) (w 0x15e62bc8a010bb2 0x27143a781b318b5 0x24024eac663138b 0x94c13a4ae780de)))))))) (q (q (q (q (q (q (q (w 0x10a442386a295e3 0xafc0c68bf50d32 0x7f400e812f03ba 0x30841498bd10faa) (w 0x4be07b825110da 0x1da2423c0df0e5d 0x4fc28d8537025e 0x251606f8944827f)) (q (w 0x2df257fc0df0fb9 0x75c19c4b2b8812 0x2d6a59cc2d904f2 0x12e45d74b4188f6) (w 0x2dd625c8bc496b7 0x2dd43b587471619 0x12e42f68c7d0bb6 0x4fc5ad80cd0a5a))) (q (q (w 0x176e29b8775057a 0x894297898f0671 0x1fb41d98731029a 0x13043b885330062) (w 0xc42ed87e30f72 0xcd21d9c13f019a 0x134c1d945db82a2 0x3d408789d48767)) (q (w 0x22fa4c7c0cf01aa 0xfc0cf833b12b6 0x1eda19dc4210a36 0xcea45fc0cd0e8e) (w 0x10bc45f801107b6 0x11ec2268b3f06c2 0x130406780d5019a 0x1dac15e813f0caa)))) (q (q (q (w 0x264a19dc5370766 0x22fe20d88eb1756 0x271433180690e62 0x35406680670226) (w 0x1d443f484c1019e 0x1cc403d88be91d7 0x3344758119029a 0x1fa44c787510982)) (q (w 0x1dc409f80310fda 0xc432a833b0f72 0x14cc3ba433b8766 0xcee1d9833b0c8a) (w 0xcec26e85310ca9 0x1764365433b8766 0x33417f84c70c5e 0xece09f833b0bda))) (q (q (w 0xbfc3b8875104b5 0xcec01883b30f46 0xab40a08be084b7 0x131c3ba8755032a) (w 0xc43f187a705fe 0x96c324813f019a 0x1da20a0c4d30676 0x5060a0825b8a6e)) (q (w 0x10842698861114d 0xc5c3dc8bf501f6 0xc46108b650526 0x24ba07dc25101ee) (w 0xcee2638615085e 0x33c06a80cd01f5 0x50409f825b0a36 0x25141b4872281f7))))) (q (q (q (q (w 0xbfc26385ed08a6 0x108426982c70fc6 0xc45fa803f175a 0xc5c12880f70526) (w 0x33c06a80cd1842 0x50407d851b058f 0x3ee29a825b027e 0x5209fc5490ed1)) (q (w 0x3c5ab4127824e 0x1dc20a0c0130016 0x1b2e01883b38a6e 0xbe01a802f015d) (w 0x2ba01ac2250e4d 0x1ab45494861811e 0x185c2bd8862917f 0x112a431c62f0c62))) (q (q (w 0x23ae2f684b1085e 0x218e2f684c710c5 0x256e2e985e10539 0x178a431c2ff10c5) (w 0x58c0b283b9085e 0x181c28b8180931f 0x18aa0c0c2f9056a 0xacc13f4517937e)) (q (w 0x181e0af816305f2 0x18ae25c847b09e1 0x202617c82b31011 0x16740ce83870a55) (w 0xe1e369835c833b 0x13b22cec5a50b6d 0xee41a845a5880e 0x1b4e20384f48b6f)))) (q (q (q (w 0x224a4c9c3150d55 0xc1445149d58402 0x6760ce80109147 0x108a549cab70e91) (w 0x2ade19c83350442 0x2c3650489a50df9 0x129a4f4c41113d1 0x2f0c59d44a797ee)) (q (w 0xdc442e4b75898e 0x8344db43718b1a 0xdbc65380b30b1b 0x46422e80cd00ce) (w 0x11762028095022a 0x2dee3b686470efd 0x2dfe20884051819 0x244a5c7c53b0efd))) (q (q (w 0x199a489c54f0aa2 0xf525cac0d5019e 0xaa41c94b9d81ce 0x16fc22c8522975b) (w 0x1cc03c870e9763 0x250c0b7850e9767 0x2ef62a088168a1f 0x26e2cd809b0429)) (q (w 0x144a10ac9a104e9 0xd424d0c01d003e 0x19646324bc3801a 0x64c53e88809797) (w 0x220650a82a9031e 0x29f618985970c79 0x11ec25c85ed0af1 0x16942cc8c0c8af3)))))) (q (q (q (q (q (w 0x11ec20c85790c8a 0xfea2bcc98b0972 0x1af41d686ed0fb6 0x16cc2b285630dbe) (w 0x180c2a543fb8b62 0x26543b4454b8af2 0x176413d85190c66 0x303213dc0cd0bba)) (q (w 0x23ac13d857f1662 0x152c1b38b091682 0x17b43ba84b908f6 0x414152427b89a6) (w 0x16662a3827a8a97 0xa2e5f586390515 0x171434c82550cb5 0x16963fd86390316))) (q (q (w 0x1d5406682ff19ad 0x300c10b88e48ddb 0xb4462283410c66 0xab440386ed04ea) (w 0x182426387a70642 0x1694546863d0b7a 0x221c00c8a150f1e 0x60c14587a717c2)) (q (w 0x25bc22d845906e6 0x202c27d858b118a 0x9ec26985ed1006 0x12e427846ed8b32) (w 0x1bb4324862a91cb 0x2f8c2b184a48ddb 0xa2c23d8b2f0b5e 0x135c22d845906e6)))) (q (q (q (w 0xdc42c588c512de 0x1f1c3df84b909f6 0x166437687bd0f86 0x75c4d644a589a6) (w 0x29245318c030ddb 0xdc44b784d706e6 0x1ec43d6858b118a 0x8844d647ad89f6)) (q (w 0xdcc6018a4911d7 0x23141b8896f09ae 0x2656189830d0b16 0xc44536ca6d13e5) (w 0x3542664b2f81ee 0x2ec41b985a51806 0x13ec31d896f10ba 0x325a0c313061a))) (q (q (w 0xfb25e6c403081e 0xdcc5fd4bd1864e 0x1eda42ec96f10ba 0x26d40228117019a) (w 0x2f4e01f80f506e6 0x3544c4858910b9 0x2c540c7822f019e 0x18bc5eec2d105e6)) (q (w 0x182439a84c714aa 0x18f43ed837307f6 0x26541b888c509ae 0x202c32a87a70b16) (w 0x180c2f688070eaa 0x2f9e597832909a6 0x2d0659788271681 0xdcc0b784590b49))))) (q (q (q (q (w 0x2654462896f1486 0x13ec5978b410b16 0xcd40a6873e88b3 0x1d8c41382d117ba) (w 0x3c406045a58f62 0x47c33180c18852 0x1a0c169816f04da 0x157c45b8b150a1a)) (q (w 0x16945ba8b3b019a 0xbca58ac82709f6 0x5345ba873f114a 0x11408b8119019a) (w 0x21744da85890306 0x1400080f506e6 0x21763d88763162a 0x295419b814d113d))) (q (q (w 0x9b408f80c0913f 0x1f5c341866304e2 0xcdc19a82d318b6 0x6d439f814d0a1e) (w 0x64c08289651962 0x169412789450e1e 0x209c25c84fb0bda 0x2f4c42e87b10ec6)) (q (w 0x12e45978763113e 0x116426b84d917ce 0xfec52a8c028183 0xdcc2de85551996) (w 0x2314422896f151a 0x136426b80c10b16 0x30659784d308b2 0x196438780e10f6d)))) (q (q (q (w 0x1d8c3cc82a9142a 0x3fc37b411f9016 0xaa450a829b0cb2 0x47c4ca8795037a) (w 0xc2418683130f5a 0x1e6208fcb2f09a6 0x20b20dec7b1175a 0xdcc2aa83fb14aa)) (q (w 0x211426b896f151a 0x6f42c58371118a 0x2cbc26980c1023e 0x116c22e859e8183) (w 0x149429489890b7e 0x8841128c030e6e 0x204c3ab8339042e 0x205c2c58b2f0f52))) (q (q (w 0x2c208fc313061a 0x8bc04983ef025a 0x53419787370b66 0xb44179818f023e) (w 0x162c59787a90eae 0x1f3208fc309102e 0x88413c811b003a 0x157c4d6832b065e)) (q (w 0xc4c5ba8b3b019a 0x1c140c9810512ca 0x17b408f824f128a 0x2cbc3d488171026) (w 0x166406088030972 0xc24269827b094a 0x1f6c63b8736823f 0x134c40184b9023e))))))) (q (q (q (q (q (q (w 0x30440b858b0ede 0x47e2cc84a504f6 0x22045e88bcb0535 0x47c3c88ad3142a) (w 0x2cbc06087570f52 0x9ec2f684a50b32 0x26b2060c27b0a82 0x1a6411086bd0ad6)) (q (w 0x215208fc18b1806 0x4b607b89f30c76 0x88416c80bb1359 0x6f6163812e8177) (w 0x1d6c0de81a90f55 0x6f428a8792837b 0x304269880504f6 0x93e3228b5a837b))) (q (q (w 0x2bcc21783610021 0x9b623d87b7114e 0x2a5439c81b512e5 0xb12163c1050eb6) (w 0xfc163819b01e2 0x33407284cd0e42 0x11ec5988b3704da 0x2d9c3d5824f1042)) (q (w 0x12e43ad881d04f6 0x1f0440884d3100a 0x9b20cdc0c1037a 0x1e4c23d80e71662) (w 0x201425c875b0336 0x9ea060c4d30182 0x262a060c0c10a82 0x3020cdc0c10a6e)))) (q (q (q (w 0x3ec06041bd8a6e 0x18cc0f6828484db 0x1edc0ce82f083db 0x1774217836103da) (w 0x2bcc2e985d90bc2 0x11ec25c85ed167e 0x7b60cf854a833b 0x15e407387470339)) (q (w 0x6f40cd826d0182 0xaa42ff8c428337 0x14b40cd419d832a 0x191c3e440c18182) (w 0x14dc3bd419b8c7e 0x126c31341bd903a 0xddc2a686dc84db 0xe842918525009e))) (q (q (w 0x6f42a985510376 0x1e5457587c284f7 0xb1e32784f2858b 0x1192186c10908cd) (w 0x68c1a1432f8b9a 0xdce46a84428347 0x25ba1fdc64f1051 0x172465f4459830e)) (q (w 0x17442ea893488bb 0x26ec1748a9c894b 0x1eea17ac2f512fe 0x22ea28ac7b90182) (w 0x5942f1454b855a 0xbf4318454d82c6 0x2a022ccc57b0af3 0x1e322cfc64908ee))))) (q (q (q (q (w 0x31322d2c78b0062 0x3043b8463f8b8e 0x1c1a3d6c0310d07 0x1dca3dbc0c10062) (w 0x167c3248753196a 0x1d9465a87808b3f 0x1f5e65a87708f9b 0xabc437847d10f6)) (q (w 0xabe32487cd0bf6 0x1eb23e6c59f0062 0x1f340608751196a 0x167e324859f0062) (w 0xaba3d6c6490fad 0x1d92157c7ad0182 0xabc3a880c116b2 0x1d4423888e4855f))) (q (q (w 0xd323d6c6490ea6 0x2d3c54d8a8f12d2 0x10b42388b6f1452 0x1eb43b887730b3e) (w 0x1d4c0d44471855e 0x19243d680b68f9b 0x2322157c471055e 0xa240d484718212)) (q (w 0xabc01887cd055a 0x1eb601887728353 0x2b12157c1a9055e 0x42423747cd88ee) (w 0x20a623b8aec8faf 0x167c324897d181a 0x6a615784770352 0x2df2157c7ad0ee1)))) (q (q (q (w 0x14aa2cfca990062 0x171c19745dd8bba 0x192423b8a5a865f 0x20b62e889da8f5b) (w 0x6e08c801b0229 0x2fba0b6c16d0a19 0x1a9a42ac2dd05aa 0x209a42ecb13149e)) (q (w 0x10c52c486f93be 0x21ee57481150236 0x219a440c6550c61 0xbb45bc48678642) (w 0x7c46d42ed8c2e 0x46c22384430086 0x11c293489f822a 0x22965388119008a))) (q (q (w 0x22ee10c821b07f9 0x22862fa80e71141 0x2fe246aca47066d 0x6c08c8257008a) (w 0x27ac46a8291052a 0x17542f0846491ab 0xd3c1a8846491cb 0x1e9401887a292cb)) (q (w 0x265600387ba9313 0x97c2f7874507d9 0x15da0cec19d0552 0x27621f6c6ad0e2a) (w 0x3fc383457787ea 0x3043f14715820a 0x3042d247458062 0x1b6435345a58f1a)))))) (q (q (q (q (q (w 0x26b41f281d706ee 0x58445443e594ae 0x15243b248a982ca 0x4c005800f0dfa) (w 0x2c00986fc9377 0x17b42a649d9801e 0xf1c607454d885a 0x217e42f84da93b7)) (q (w 0x1bf2514c31117d5 0xdfc4544a478a6e 0x113424886289153 0x296e523875a94ab) (w 0x295254ac5470df9 0x1bf252ac3550a12 0x15fc28c4af38a82 0x17ac0b2815f06c6))) (q (q (w 0x15fe25f8b5486c7 0x34e06984270885 0x4c58ac5490df9 0x2a4a597c00f0016) (w 0x2cee3a482f90bde 0xa0a5a0caa90759 0x2d660af816301ce 0x4c1888a870e3d)) (q (w 0x584007800b02c6 0xab437e4b5b8612 0x1a8c358822696df 0x16d42d781fb16eb) (w 0x299a5bcc56105ae 0x16bc38284cf0ac6 0x150408a801b09ce 0x6243a383f9029e)))) (q (q (q (w 0x1c7c4db8c07002e 0x1194233860101da 0x2a9c39085a10b16 0x7242d383db06f6) (w 0x10b4239861d0eba 0x4c00587b70e32 0x1f54397401b801e 0x18cc38f82d112d6)) (q (w 0x3342c286550c02 0x27ec55787d30a9a 0x6c1dc84b10c2a 0x70c2d38b4f0bda) (w 0x1c6430e84dd0392 0x4c00587dd0f6e 0x239c38c401b801e 0x3c009800b0f6e))) (q (q (w 0x25ae3ae8ac88a9b 0xfe40a78a1917c9 0xee41bd89b7002e 0x2c009875706c6) (w 0x25aa1b1c61d001e 0x23142bb896f009e 0x153426784d506c6 0x7242d385a10b16)) (q (w 0x4c00587b70e32 0x2bca1b1c51b001e 0x153600780130016 0x25ae2928ad90a45) (w 0x296a2a6c54d0ead 0x1f7400d875106c6 0x6e00780130016 0x57c3a382b31575))))) (q (q (q (q (w 0x1ab41c34363819a 0x18a4165849b093a 0x29dc0fb8221004a 0x1c2c0a885db0672) (w 0x4c005875d06c6 0x6c3b38561001e 0x19840a8830e8597 0xaa4345870b0e3e)) (q (w 0x1d1c0b8860f0566 0x35c51581dd0c46 0xa142fa87510936 0x1d2416582d104fa) (w 0x3343ae815f02c6 0x158400780130016 0x1d4a165c01b0ece 0xd7423986cf1836))) (q (q (w 0x12741aa844d06c7 0x1d744e385130922 0x3c009800b0e0e 0x295424e8362870f) (w 0xe1c1388a770c52 0xb2c06c80d50e0e 0x6c3b3875d0ac2 0x33400780130016)) (q (w 0xe9424a8ac28597 0x2e9c21084d10cd2 0x157c2c383bb07a6 0xd9c3a987210a32) (w 0x1c1c599852d0be2 0x70c06c80d5019e 0x57c007800b0026 0x3343b3875d02ca)))) (q (q (q (w 0x14642af81a48387 0xb443b3816506ce 0x57c0b185f3050a 0x126c3d0892c86c7) (w 0xa1416883630ea2 0x1d5c0e187490be6 0x58c2d380cd0596 0x6c3b3816502be)) (q (w 0x1c84611829a8387 0x4c38f8a450552 0xb2e0b0800f0016 0x2db439783091949) (w 0x3bc38c871f0596 0x26843ac866b01e2 0x45408d80ed0086 0x15840b0816302a2))) (q (q (w 0x6c3b381c30a9a 0x276400780130016 0xd8e2c786aa8597 0x1f5427d816b05ae) (w 0x1cbc38f872110da 0x6c415982ad0a6e 0x5c03682410ce2 0x1d9c3ae816102be)) (q (w 0x2c2a681c30036 0x1d344ec800f0026 0x1c7a1c3c0670596 0x4c07680ef0132) (w 0x4522c3c00f0016 0x161c0028387029e 0x70c4ec82cb0e9a 0x27640e18587022e))))))))) (q (q (q (q (q (q (q (q (w 0x502002c2cb0e9a 0x19ac0228047136a 0x50608a8117029e 0x30fc2d7849513d9) (w 0x199c1c383f90fd6 0x5043ae80430222 0x1d9c2b089d9000a 0x4460e1854d0036)) (q (w 0x21b427d816b06c5 0x14dc3978721190a 0x3cc0d886630566 0x5c38f807b0482) (w 0x44408d814f0132 0x5840af814101da 0x70c2a685610eba 0x4c005801b0ece))) (q (q (w 0xb2c3a689d9001e 0x9445e34005800a 0x9040d882b30e5e 0x26400b871f00f6) (w 0x45c08d80ed029e 0xb2c3a680051342 0x70c2a6856113b2 0x2c009801b0ece)) (q (w 0x15240b0815f001e 0x3c00580130dfa 0x5bc4ae8bc6800b 0x2662ec898e8037) (w 0x22a2088c2b30df9 0x171c3e681c90b46 0x12ac27841418b9a 0x7261b385188387)))) (q (q (q (w 0x1d7a165c1111525 0x1d542d383290c3a 0xb2a1b1cb2f000a 0x289c3ab82cb8be6) (w 0x9ac1b1874d05ee 0xd8e00780130016 0x9ac1b182d10595 0xb2e00780130016)) (q (w 0x1bf21c3c5410575 0xb2c1c3854d9832 0x9ac0af85f31526 0x3c009800b165e) (w 0x2fe2165c36305a2 0xc3c07980ef1342 0xe1e3ae81150236 0xcc42da83ef18d9))) (q (q (w 0xb540028755070e 0x1584492849105ba 0xcc4154871e8663 0x2c009870b0e8e) (w 0x10fc47a4387801e 0x29840a0875a887f 0x143aa85a7087e 0xe1c06682850ac2)) (q (w 0x1c14168815f02c6 0x506007800b0026 0x33419884710e3d 0x57c385814104fa) (w 0x4c005870505a2 0x305442f4141801e 0x9f40668925092e 0xb4422b875d02be))))) (q (q (q (q (w 0x2c3828a4d0ac2 0x444002800f0026 0x3c00580130282 0x5063a883630596) (w 0x2c00986070df9 0x2ca2165c5ef001e 0xd8e260833188ee 0x5c00287550ece)) (q (w 0x1c2c38f83110fb6 0x1534007800b0026 0x1d9c2f783050596 0x4c005815f0282) (w 0x12ec4504141801e 0x50600287550282 0x113c59883610131 0x39c25d847b089a))) (q (q (w 0x1d4c00387070bea 0x4c59787dd0282 0x143aa800f0016 0xc444818b5e8133) (w 0x174c4c642cb8c16 0x17d407384bb0132 0x5043a980070e0e 0x2cbc3ee80050eaa)) (q (w 0x26600780130016 0x3640a0c4d70941 0x194c3c443878de6 0x5c3aa84910b4e) (w 0xb6c00288d107d6 0x1cbc3db87670e16 0x2c59787dd0132 0x1d4221fc00f0026)))) (q (q (q (w 0x2cbc3ee843f000e 0x10fe00780130016 0x1d5c2af85f10391 0x5940af89830c4a) (w 0x1c38387670c16 0x2c59787dd0f6e 0x2e0a0afc00f0026 0x5840b1832116de)) (q (w 0x3c009800b087e 0x2fbc31d855c82cb 0x59438f8c21062e 0xb5c16f860b0eba) (w 0x1d9c04c872f02be 0x3c59787dd0f6e 0x5963ad800b0026 0x15745f78a37195d))) (q (q (w 0xb5c25d81650b16 0x1c383815f05be 0x143aa875d0c16 0x1edc3b380990e5e) (w 0x4c0058b2f0fba 0x3054609415f801e 0x1d742b0894102cb 0x4c00580990e5e)) (q (w 0x5920e4c60b001e 0x1cbc3ae81658c42 0x3c009800b0132 0x11c60228116887f) (w 0x9c0ab80f30526 0x10fc2218447084e 0x20f448c80d90392 0x1cbc305895904a2)))))) (q (q (q (q (q (w 0x3c009800b0132 0x12ec2168b0882af 0x4c005815f0e32 0x7260028755001e) (w 0x16bc2c58aa70eb5 0xfbc0e487050ac2 0x1d540ab870718be 0x2c0af8719000a)) (q (w 0x1d9a0abc00f0026 0x143aa81570f5a 0x4c005815f0e32 0xc841524157801e) (w 0x55c38f86010212 0x57c38c816102c6 0x55e00780130016 0x14bc0b0c9750e41))) (q (q (w 0x18044648b5b057a 0xb2c3ab871f0212 0x1c2c30582db1306 0x264397815f0e32) (w 0x4c0058b2f02ae 0xd8c00b4099801e 0x143aa87db02c7 0x55c0af87190e16)) (q (w 0x1d9c00780130016 0x180438f40058132 0x2c009831116b6 0x55c3858005001e) (w 0x2c007815f0e32 0x4244b940058026 0x60c29587208133 0x2fac14a85890b16)))) (q (q (q (w 0x11bc07681090e3e 0x141a8834f06a6 0x57e0a6816282af 0x11dc23285fd02c1) (w 0x1c340028351069e 0x544602415f82be 0xea41d783b502be 0xc4438f415f800a)) (q (w 0x1f5c38f41618c02 0x141a8834f0622 0x2e120afc15f02c2 0xf8c1bb41618836) (w 0x1aac29186db02c7 0x162c4228a8d0b72 0x3cc23785fd0e42 0x88410d88d501da))) (q (q (w 0xd3c37b8311066e 0x57c22b800506a2 0xd441a787d682bf 0x57c38f8601000a) (w 0x25ac2df844082bf 0x2e2436d81c9878a 0x16bc2d981db0d56 0x8862c58317062a)) (q (w 0x1cbc0e982f70949 0x227c44980d903aa 0x24c11083f509c6 0x1bdc61f80170296) (w 0xed41d78a0308ae 0x118418480050752 0x1c1c26a84cf0e42 0x1c7c18a831708e6))))) (q (q (q (q (w 0xa960af85fd0c02 0x16bc2d981db1125 0x1c1c15284df0932 0x1bdc26784d508e6) (w 0x1c7c2c58317062a 0xa962fe87210c02 0xd8e06880d70cc5 0xebc15284771809)) (q (w 0xa9600283a9076a 0x16bc46283e31491 0xe5c2a083ef0e0a 0x162c002834f069a) (w 0xf5406c872e887f 0x45c06684510e0e 0xd3437e843f00ce 0x29fa21fc00506a2))) (q (q (w 0x280a230c94115e6 0xed41d7815f087e 0xd3c23380ed0752 0x1184386443f800a) (w 0x133c2428c050f5a 0x280c31c82a5087e 0xea41da83af02be 0xc5c18a85c7000a)) (q (w 0x17f439086010e3e 0x1c1452e8a48854b 0x119221fc6fd0a82 0x68c60c446188ee) (w 0xacc12f8691053a 0xd441a784608347 0x2e22230c2a5000a 0x12141e384d503b6)))) (q (q (q (w 0x162c61f85af0b66 0x257c00b84a587f2 0x1bdc15981a30e3e 0xa94184815f1406) (w 0x11846028a470e42 0x141da83a9075e 0x22f450141a38dfa 0xed41d483af02be)) (q (w 0x4444c3454d800a 0x5c17c86170223 0x169c30184a50ca2 0xc240af8a030dee) (w 0x11846028a470e42 0x141da83a9075e 0x161e2a6871f0346 0xd040d5853f039d))) (q (q (w 0xba413f82e9056a 0x1f4415a86430c36 0xd441a985e30b0e 0xa94184815f1406) (w 0x141da83a9075e 0x44400b41ab8346 0x2c5432884a505f2 0x153438f81ab04c2)) (q (w 0x280c37b85a70346 0x291c390830902be 0xea41d78461180a 0x2372088c005076a) (w 0x1c3438281a38936 0x17d42f785f30e0e 0xed42308c050222 0x44600283a9075e))))))) (q (q (q (q (q (q (w 0x1b8c0d5c6d912d5 0x138c2708220839f 0x1c7c2398707107e 0x1bdc26784d50212) (w 0x1c84088872f08ae 0xebc2308c05148e 0x11bc07683b50752 0xa944b28351069e)) (q (w 0x150453f4111800a 0x57c17b8a02854b 0x141d483b5075e 0x1c842fe8156856b) (w 0x444386897505d3 0x57c3d68a0288c3 0x141d483b5075e 0x162c17444a588c2))) (q (q (w 0x295a174c1110c7a 0x315c38281671492 0x61c37e82b31012 0x1c7c2fe828f0e42) (w 0x57c50188bd02ae 0x133c26a8461056a 0xba430985bd0222 0xebc1d484a5180a)) (q (w 0x2d420afc005076a 0x18f42de829101da 0x162c1a786010e3e 0x4442fe8721000a) (w 0x43421f83e4856b 0x115c37b89eb01b2 0x163c30885bb151a 0x23a40c485b90a46)))) (q (q (q (w 0x18f42de815f0e5e 0x1c842c586010e3e 0xad438381110bfa 0x19aa086c11102ae) (w 0x46c08a88a501e2 0x19441a3411189f6 0x25b405a808110b6 0x5445018bab0482)) (q (w 0x30142d3809d0222 0x1bf429b87210036 0x2a643db870d0ac2 0xed41d483af021a) (w 0x224a04ec7dd000a 0x874111815789a2 0x30fc3f585b5092a 0x55a0afc14f07f2))) (q (q (w 0x139c0fd849d092a 0x4420abc5af0b6a 0x143c05c866b019e 0x1c8427d8a61114a) (w 0x32140af83f50a6e 0x2a643db870d0ac2 0xebc1da86f7021a 0x2e637e80050752)) (q (w 0x2e42da8a7b02ad 0x1c342b08c850dee 0xebc0868a990f6e 0x2e600283b50752) (w 0x256416f816b1881 0x17045bc82728223 0x15844e3850d09ca 0x138431441578222))))) (q (q (q (q (w 0xfbc04e42b58ac2 0xad45bc8271013b 0x2e40a8811102ae 0x32140af801700f6) (w 0x30143db870d0ac2 0x1bdc23f847b0fba 0xebc1da810d1532 0x10e437e80050752)) (q (w 0x2de403d809c82af 0x1bdc602815f002e 0x4442b08c850dfa 0xea41d7810d1532) (w 0x27616d8005076a 0x29429b89ad0e41 0x16bc2c58b56814b 0xd3c0b08017014a))) (q (q (w 0x1c7a052c005069a 0x45442180ed0072 0xb6c501809d014a 0x43454c85610dfa) (w 0x141da83a9075e 0x29448f8982814b 0x179c2f6870d019a 0x1c140ab844b089a)) (q (w 0x141a8834d0a82 0x9c404e40a58dfa 0x158425d89c70c52 0x17c42f687050e1a) (w 0x44605284910bce 0x180c05c809d0569 0xed41d483af180a 0x1c342a08705000a)))) (q (q (q (w 0x2a642a487dd0f6e 0xea41d783b5021a 0x33421c86fd000a 0xd441a684510976) (w 0x2760028111014a 0xed404e81570549 0x1bf400283a9075e 0x2a6437b867e813b)) (q (w 0xea41d783b5021a 0x27438386fd000a 0x17d42488a82813b 0x1a2c2c78660814b) (w 0xb4460c81710e3e 0x59c3078027188a 0x250453084fb0c52 0x1c143908561138e))) (q (q (w 0xd4405285410a6e 0x16438385f50e1a 0xd342a487dd0f6e 0xea41d7810d1532) (w 0x1cbc37b8005076a 0x196a02cc6fd013a 0x1fec56a409d819e 0x3402c40a589f6)) (q (w 0x2ab400a80b9957a 0x294449410d881a 0x1ba413281d28223 0x1314259800c82af) (w 0x58625b841282bf 0xa960f181db0671 0x113a15ac3c51479 0x12ec65642e98966)))))) (q (q (q (q (q (w 0x10c4070844e878b 0x75c13c40e18bea 0x20ec27343e583b2 0xdec00644138936) (w 0x1b64555443f951e 0x286452e81ce88c3 0x6ae0d586a6839f 0xa2a23fc1d90669)) (q (w 0x75c52b428b8a3e 0x1e4a252c565135a 0x13461b7837f118a 0x139618a831713e9) (w 0x25b22a6c46112d5 0x161e482897f0466 0x1c4a2d1c1230269 0x1da22b9c5731552))) (q (q (w 0x180423745db8a5e 0x53c5f646078212 0x1004202878f0e52 0x12d455c460f87de) (w 0x51a307c3cb0c1e 0x259c55c46298212 0x30f439446698802 0x100420287058f1e)) (q (w 0xf2c24883ef1572 0xe54232470b8966 0x132c2fe837f0916 0x1c3c686690c1e) (w 0xe561e5870b0f16 0x8864ba84d50441 0x88418486290f09 0x1234259878b12ea)))) (q (q (q (w 0x1ca42028ab90906 0x12441f78795187e 0x1e743cc84570796 0x8861ca87930c1e) (w 0x1e3c20084af1571 0x1c12110c3cb0442 0xfbc110841d0832 0xc4427242218922)) (q (w 0x1c385878a872b 0x2194110c2210f1a 0x11d421684648797 0x1584542448b8bf2) (w 0x2c2420d87910e52 0x4c2265c3cb07de 0x151c3b441318b16 0x183e5298ae089cb))) (q (q (w 0x2382382c1010e5d 0x14b43ec470b804a 0x11941b785228e3f 0x16923a6c4210b7e) (w 0x1d5e09f879b061a 0x3b43ab8a290f09 0x4fc3cd85a508ce 0x7c40f389f68eaf)) (q (w 0xf4c11080991572 0x2e7c316862f0e52 0x1d2430385d90b9a 0x4fc3cd85a511ce) (w 0xc3c1258c5083cf 0x79c3c2831114be 0x2864554874f05a2 0x1e2c26784d502a2))))) (q (q (q (q (w 0x11dc239878f0caa 0x169c2d287950eae 0x134409f879b0652 0x1e6c64587910b4a) (w 0x13442d241e7827e 0x4fc3cd8c8b0f22 0x2a1c0d382bc83e3 0x13c601424b853e)) (q (w 0x79c12d87d887a7 0xf2c1e641e78b4e 0x3ac4e78a08879b 0x104409d8c870246) (w 0x251a075c0830992 0x52c091885b139e 0x2ae42028095028a 0x53c39488a301d6))) (q (q (w 0x1e1c2d38c8b0e92 0x10d42e685d903ce 0x1e6c2d2842d0866 0x1fc4b1474f827e) (w 0x3ac02c8ab900ee 0x322c3a488a3020e 0x17640f387870b4e 0x10b421984350b9a)) (q (w 0x16943a7814f0e52 0x25323a7c13f0f36 0x1e14186845f012a 0x1e1c09f879b0b4a) (w 0x19c0d780588eaf 0x197404a8119007e 0x1d5c3ca8aab13a2 0x321c2648ab9087e)))) (q (q (q (w 0x110c57480cd01a2 0xfbc1fc83f50e52 0x17642d3874909ce 0xbfc21984350842) (w 0x79c2e6874f0f0e 0x10b43c58c8b0f22 0x6be09f879b0b4a 0x18dc35582570591)) (q (w 0x222c2d7811d03f6 0x1244319855f09be 0x27ac17385cd0bb2 0x1b7c5c486850d8e) (w 0x16141ed81d5177e 0x10cc2d387951572 0x1e2c2498c8b1432 0x176431985a5085a))) (q (q (w 0x1d3c0d7849105fe 0x1e6c0f387870b9a 0xae2173c61d027e 0x1f6442d83410a6e) (w 0x137c44585af042e 0x1d2414482e70b06 0x1244319855f0b4e 0x1d3c17f85d9035e)) (q (w 0x17340f38787027e 0x219c0d38768835f 0xc3422f8321150e 0x1e1c26885e10ba6) (w 0x4fc3cd85a503ce 0x6bc3c28c8b0f22 0x19241e684f4835f 0x17340d7878f08ee)))))))) (q (q (q (q (q (q (w 0x1e6c64585a50bb2 0x79c3c385a7027e 0x1e6c3d685a4835f 0xb9e0f38787027e) (w 0x15320e7c4cf039d 0x1f6427d857709aa 0x169c22b87950f26 0x322c3c882e70f1e)) (q (w 0xc3609f879b0b4a 0x169418685fd08c9 0x4fc3cd81f1035e 0x3ac04a8ab883e3) (w 0x185c091845d0292 0x1d2411d89cf10b6 0x11cc3c385a71916 0xc342fe846f0202))) (q (q (w 0x1ca40f388a3035e 0xb9c3c788e7029e 0x4fc3cd85a503e2 0x3ac4f48a0881d7) (w 0x1e3c0a7872911ce 0x41c080805905ce 0x6bc18685fd08de 0x3ae09f879b0b4a)) (q (w 0x4f409a82211561 0x1354533422180fe 0x8843948c3f00d2 0x45403380cd1146) (w 0x3ac50c84cf0232 0x41c08080590032 0x79c3ca846f01da 0x1e2c173878f035e)))) (q (q (q (w 0xc342fe81f108e6 0x187409f879b0b4a 0x1e6c2d2830d06fe 0x13943cc40eb827e) (w 0x287c38240eb81d6 0x216c39241af88ce 0x145c2bd85c90b9e 0x79e1798647171a)) (q (w 0x28120f8c1510671 0xf2c278422180ea 0x236c22042e789ea 0x544637430d81ae) (w 0x99c08182a08797 0x11cc43c43cd8c02 0x3ac3ce445f820e 0x1616072884689a3))) (q (q (w 0x1c122e6c4b71571 0x4a44f046c7820e 0x144e0ee85128e0b 0x10fc234848d0d51) (w 0xda439781af0d8e 0x6be216874908be 0x171c23483690d8d 0x6be21681af089e)) (q (w 0xa4414a825713a9 0x12362678b8910ea 0x15b4084878509aa 0x234447a80ed03c6) (w 0x1244234879d0f22 0x11342e385ed0be2 0x1e543c781af08a2 0x1fec31e41af885a))))) (q (q (q (q (w 0x6be25d81ae8d53 0xda424780c90769 0x11a4457842d087e 0x11342e385c9065e) (w 0x10b43a481af089e 0x11341b686c68193 0x3245a285c708d2 0x32606484c5085a)) (q (w 0x5820d7c45f0b09 0x12cc49741618c9e 0x112c619848e8d8f 0x3260d780c88e4b) (w 0x6d40328ca30289 0xac2032c107011e 0x76419b41af8966 0xc4446a83cb0563))) (q (q (w 0x23c058474f82a2 0x273c4b689168163 0x11cc06442318462 0x1d5e0ec88d48193) (w 0x1732088ca7b0221 0x35404e45cd8956 0x250c06a88aa813b 0x273c18e89ee8eb7)) (q (w 0xdbc3be8a868ebb 0x42423484670bc2 0x198438885708ebf 0x12a41cd84a28ae3) (w 0x12a602c870e8947 0x512002c0050ec5 0x17fc0f64145824a 0x1c3e085899c83db)))) (q (q (q (w 0x1c4606e80e30951 0x1d8e3b980070ee1 0x1e2c3cd80070f19 0x1fbc01887fe8efb) (w 0xf9c24288d88f43 0xccc31e81fb0b56 0x2bac1e3861d144a 0x16ae16d88d10c16)) (q (w 0x1ede25584b71819 0x19ca30fc2bf0c3d 0x15e2339c2f90c92 0xf1c46b45798b06) (w 0x182c4688625077e 0xf9c3058627090a 0x1c3a943bf90ea 0x1f5e08783348b07))) (q (q (w 0x20261488cd30525 0x922186c30d088d 0x1892124c25d140e 0xcce16e833303b6) (w 0xc1a421c1230291 0x17ec57b43078972 0x21962fa8b58908f 0x161243cc5f51131)) (q (w 0x9a4382458581ce 0x152e18f854a8e0b 0x219a438c47b10e1 0xc7417648678212) (w 0x226621988ae85db 0x572363c42f0d8d 0x17940c0415d8352 0x145e32385168303)))))) (q (q (q (q (q (w 0xfb2431c64710c5 0xc8431443ed8a9e 0x19a620686688c53 0x187a2b8c54f0ae1) (w 0x154445f461f8a9e 0xbd632782f49143 0x228e5ff81bb1175 0x80a42eca2d10b9)) (q (w 0x28b438548a981be 0xb12385c4410886 0x12bc27942c58a9e 0x22ee16e8ae49157) (w 0x22fe09281210171 0xb7c0d281df11bd 0x222425088f491ab 0x23d237cc6bb0df2))) (q (q (w 0x121431348d7981e 0xc43f2460d8c1a 0x240e07981d091b3 0xf6248bc11b0232) (w 0x1432044c0890afa 0xa1c14e43d983ae 0x26543dc491f854e 0xafc148492d8f92)) (q (w 0x19244e4492f8582 0x2536040813a9287 0x13c427784070ca5 0x257e06f8b5c92bb) (w 0x259601880c10fcd 0x2dca4bfcb1910bd 0x15243bc498d8802 0x263e3fb89651046)))) (q (q (q (w 0x1304473898d09dd 0x263a4c6c57f131e 0x246a4c6c98d08ee 0x1a0c3c1491b8566) (w 0x7f410285288d07 0x26562a48782931f 0x19fe3c1882f0cfd 0x155c3da499d8fe2)) (q (w 0x27260a68b22938f 0x2c9a030c06108c5 0xaa43ef44638976 0x15fc21f47df84be) (w 0x494257848e93ab 0x10bc2558b0893b3 0x1d0e0a7874293d3 0x27b641285370f05))) (q (q (w 0x231a4f7c007106d 0x1d6c4c248c784be 0x280e0798bf493ef 0x1c341c485dd08dd) (w 0x60c2c48a030032 0x27e44f18bcf18d2 0x20bc0ec831113d6 0x1e7407688250bfa)) (q (w 0x20043a780f313ee 0xc444f583cb105e 0x134c0a888b1140e 0x5400888f88bbb) (w 0x176430a85d706fa 0x139c248862f0ba2 0x28644e98655111e 0x1c741dd825d0b4e))))) (q (w 0x6434c86a10d7a 0x13540c18bf5031a 0x17744fc8bcf18d2 0xb44194860309ba) (w 0x3cc4fb81d9099e 0x27ac4588a070e9e 0x146c0a883cb0622 0x6fb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1966243),(3,8120885333),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,486444288650149893),(20,936845489248256133),(23,936857034120347781),(24,16979255381),(26,756683909819277361),(27,309517049787042102961060036652),(28,869295344739172502),(43,118761685328007),(44,80273342496881),(45,563017030409134125),(47,609136019573626447386241253544),(48,4990042279903930425820394183606440),(50,64987068476136914322260103),(66,77380144655278989490208930),(67,3726688205987186515988),(68,8892321549808993599661),(75,837764099563708551),(76,968374536742650001),(77,8892262993116286804134),(78,216057591799814),(82,463926291318824992),(88,936845489248239751),(91,1153027619761234082),(92,8855419053362740609158),(93,4169428067157662908461),(94,155037179535383),(95,50583239319571),(96,139102516093015),(97,16712081633),(99,8301732974134400450693),(100,118211795648564),(105,50583239565331),(112,990910679572979859),(117,16980017204),(124,47832917008403),(125,139103724535895),(134,1080987620258488526),(136,170158797820751662134769955355494147563552),(143,153825244208519377580406540572076108210182),(147,1126020866947776659),(150,56630687875127),(151,459414994439020564),(152,62129319755838),(155,557139514170083251038339530885),(156,277331515939669825596911108140),(159,16711581748),(160,12839366271999205343308),(162,14698070158),(171,609124836788429574634028155030),(172,32040223829836485148057604),(173,14905532223640260059189),(174,8301904128514037088368),(175,121510330744965),(176,8892344072205713907905),(177,179226167271430),(178,309519165886877807124075175989),(182,486444291670253573),(184,1315079681447600132),(185,1315106069726666756),(189,101167217877125),(190,37480611406061045989883948),(192,77380587629352631638859944),(197,1324087980348203014),(198,1324114368627269638),(200,138549807513702),(204,7010591510958125006983),(205,1157564208629350464),(206,9335092933428417732770),(208,1035923583082487942),(209,563012082607071317),(210,8389492796),(212,139103321989303),(213,2231327530823468051520077376634924),(214,9150598490336890331256),(215,120410818642060),(218,95119098388615),(222,876646),(223,1806001728584532012),(225,1153045214363582677),(227,32038895686787773938122796),(228,6612337910546116370023561327919181),(230,62129319690299),(231,2292184664061616232039470068310048),(232,224855832305670),(233,102266259734690),(242,8855301943827497287845),(243,9335137989766461898914),(244,9002839869819446468756),(245,125355601207437),(246,1040435979809603719),(247,113812205387921),(248,53330676514864),(255,30239925592079),(257,990910679573176468),(261,105015844151461),(263,9076626847213997645974),(265,67077793103919),(266,2150158270771006091217481025028116),(272,936845490858893445),(280,8117436684477937098892),(282,1085481871150817416),(292,2271904730338006148794490091348012),(293,5030646713191789882029337891717270),(294,563012082741026871),(295,139104395993301),(301,15503622196),(302,13503521126143398363185),(305,846777897163341971),(310,563017030140862524),(311,3726683693039764267029),(317,7181353014),(318,846777897163456660),(323,869299743725289634),(325,33249260438015692270526486),(331,9113538349759926034565),(333,855785096552431766),(337,9076653869361651949718),(338,59927746158624),(341,1121500773102297238),(343,139102583947432),(344,292768064733552672),(346,4021768548371941965830),(354,864790092891242603),(355,1085491220020068545),(357,563012080190849079),(358,138555311210687),(359,1116993323036344440),(371,1153045214161961012),(372,9002997515050207035540),(373,1153027619828285585),(374,1139516821147631763),(375,103915996954786),(376,1139514621721690274),(377,139100905914530),(378,8892344059559383834786),(387,1139534415615606868),(390,32039928803546090068017158),(391,508942495712141344),(407,134704671678662),(408,123709823836305),(409,563017027993190445),(413,16980336853),(414,563012082741321776),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(428,382851053470777349),(433,222656809050118),(440,508963389520404559),(441,414377898989232148),(446,69820041420268950346276919),(451,122407281429725955374882837),(453,1035945575865442438),(457,139102516609205),(458,3910993503941745344556),(463,32040113279992923013824516),(465,88255274419400942658158596),(466,1837526928123871308),(468,923326993851793540),(470,1819512527936544812),(471,932334193106534532),(473,15503884372),(474,986377388634980484),(475,549493036447842323),(476,119860593524899),(479,37783064411067312606003260),(482,15101239504),(485,53330676514871),(486,968375087236694163),(488,1139547610023633080),(489,32039153918684608174850087),(490,869294245227544724),(491,131957302001805),(492,486444291670286381),(496,56631426162767),(498,29140346839060),(501,62126769537041),(502,37480722248663321169739820),(509,1085491218207924393),(510,33853834064321745236099088),(521,563003285440143392),(523,1085480221950484616),(529,14905446628856175190060),(533,14351972260597132320786),(539,68726725025851),(543,981902929958592674),(550,990910679573102740),(554,9261364524272049627284),(556,495452590638030895),(558,134702926627003),(559,14430150791),(560,179777265475660),(561,123709555384453),(563,118761685827734),(565,534855084039827981211637301380),(566,123709488226454),(568,21441953300487),(575,292768063928246304),(581,136903627808966),(582,309517049934584529253631885334),(593,1567320846489067604),(594,62129320009773),(595,37480611536681379847323724),(596,131951194325124),(609,1139532216055480488),(613,4564069586754678496892740818182196),(614,454899300049461268),(616,12080611380),(626,16174710836),(628,9076870067983295602854),(629,88255274473445787856699396),(638,213861857525859),(639,15436906723),(641,1139543211977179343),(642,4501496501875354517541),(643,14955478253783959948738707888206299140),(647,454917441991213061),(649,486444289657118765),(650,9335016377178527531072),(651,76473561187221734990135458),(677,869295345141883030),(678,272378848977474133430672932940),(683,123709488275639),(684,106115154485424),(685,32040297616812779986280454),(686,563017031214809165),(696,37480832969673354212917292),(697,33853944816854228166869036),(698,1639378441399312433),(699,508967237811183693),(700,9445872497405053116589),(703,15101264077),(704,76473782494107423305220258),(705,117658683908181),(706,117107988676660),(707,1153054008711512226),(710,932353986396545169),(711,508963389318815791),(716,9445872508950931841197),(718,633898146602645627224366383278),(719,9335034403677772824780),(720,131957436235950),(721,103366643581068),(722,1139528365549494324),(725,563006032876912693),(726,1121517267924459668),(731,65894242622850078675615876),(741,1022420481855627428),(742,8302030245798761365556),(749,127008962412596),(750,9297717515585011064887),(751,37480611406061045989883941),(770,37480611406062145702838309),(771,118211594469559),(774,8389353532),(775,463924641380319239),(780,3763342978061292347396),(781,138555311210682),(783,4021678473083544305710),(788,118210453495962),(789,140754468741333),(792,1153060608667254972),(794,46733271146546),(799,1103486374659940518),(811,213856219611140),(812,855785096552456327),(813,216055242866692),(814,218254266122244),(815,414377898519330836),(816,1751958533056086060),(817,222652312633348),(818,3318039),(819,224851335888900),(820,8523409190181498421300),(821,81073589989720068),(823,3252489),(824,3318025),(825,9335065917328413073570),(826,3350799),(827,3252503),(828,3173083187703512612868),(829,1153060608666992819),(830,3350807),(831,138546787311701),(833,756672915240050772),(834,3350811),(836,3318049),(838,3219749),(839,3252517),(840,74356059200793093166407842),(842,10773348945742050795524),(843,3186983),(845,3252519),(846,16643981412),(848,3350823),(849,1769972931565568044),(850,626473526762809314453939830934),(851,1783483730447679532),(852,549499634591744047),(853,1819512527466643500),(854,1842030525603495980),(858,3350833),(859,8892344059559383851170),(860,869298094524063793),(861,1751958535203831884),(862,1769972933713313868),(863,1806001730732277836),(867,16779010261),(869,139103724798039),(870,1787938948811661318),(871,3252549),(872,33853944789819434383802372),(873,1153054010859258063),(874,3187015),(876,3252551),(877,3318087),(879,1824016129241759820),(880,14647120165776485146642),(881,1783483732595425356),(882,1801487135586017298),(883,27204004159657834113449988),(884,74356059178275094828253334),(885,15034138792),(886,508966138433347621),(887,3318097),(888,824254400864469142),(889,3318109),(890,3318111),(891,80273342496875),(892,20771479608896829021843539257555632174),(893,1117016417478754424),(894,92368775725188),(898,118210050556051),(899,954843394345042004),(901,309515236361441714717917298764),(903,8523364137141049639047),(904,131953543258246),(906,954863736451006548),(907,140752589652185),(908,963850593599782998),(911,1080989816730804276),(912,1035908187637710950),(913,1008886589873487968),(914,340322912837482299227926181406617592045702),(919,810728206269186100),(926,140752589652183),(929,1134986279256858657),(930,1139533859148005463),(934,9076770979989494227027),(935,477434891177746454),(939,262462935660740370959815671830),(940,508966138030858257),(941,30240126795781),(942,7121240438656440869006),(943,74356907868117922541846631),(944,828762948495548566),(945,117661972627577),(951,60480052453383),(958,1117010369560608820),(964,1153045214430666897),(971,3726679202636424126496),(976,1139547059529613432),(982,139103322169537),(983,67627347927078),(987,1013431426489106600),(994,2535563673064669874986708757757996),(998,1108009217821393103),(999,604183654732200676539210301577),(1000,1117012568181407864),(1001,633901773896676373164203933900),(1002,32989040254996),(1003,292768064666263573),(1004,1080990366486618164),(1005,62126769553425),(1006,1116972980930379896),(1007,9002835366219214913669),(1013,563003284902903825),(1021,56631426015279),(1028,10847144912743133528070),(1034,4612194984565687418948),(1039,67074571862063),(1044,140752589611215),(1046,1130522268155822230),(1048,74961075454353280875823120),(1052,846777897163497605),(1053,68725181653069),(1054,46733271162933),(1055,46732801212438),(1056,67077793480751),(1057,12752216206),(1058,67077793439806),(1059,1139547609419489463),(1060,34088551882774),(1061,32039855016569795229425670),(1062,103366240919692),(1063,522466313918402277334697787524),(1064,9002984002601855647877),(1065,972894631594729605),(1066,37782842964555741520175150),(1067,9335137999112310874274),(1068,1139515171947372727),(1069,106115691282594),(1070,14610384306913283522592),(1071,3911142138674447761484),(1072,936828446482432135),(1073,1139543211171651746),(1074,117110337872035),(1075,968380035106267314),(1076,76473561092620852638531693),(1077,12885737536),(1078,30240126828564),(1079,16107003952),(1080,1099002018432434381),(1081,62129655119919),(1082,8389509182),(1083,508967238280519717),(1084,959370087072440467),(1085,32040260876468462656159764),(1086,15033368672),(1087,1040449722765156487),(1088,626472622134718654160500687036),(1089,1112492474403037332),(1090,869296994543542434),(1091,1008906931979452512),(1092,37783101318059662709833774),(1093,5132068673494926788620288161873952),(1094,139104663568468),(1096,62129319837744),(1097,32039854985043497118449708),(1098,7932928714643804070023),(1099,1098981675520925843),(1100,1108005919353659527),(1101,968383332164452484),(1102,123709890871443),(1103,32039928803546090067722260),(1104,33854018585804027250196524),(1105,2271892346101135253292024875925553),(1106,463926293533294599),(1107,1139529467276443796),(1108,990910679573176467),(1109,140752589643984),(1110,1153060609002676412),(1111,1108004270019068039),(1112,35737819283488),(1113,14295687315),(1114,945856537129287827),(1115,1000287592003342115796875902982),(1116,1139511873076895892),(1117,68723839180817),(1118,118210453495989),(1119,1080977173958058118),(1120,46733808001044),(1121,122105677222655503794348064),(1122,62129320009798),(1123,7932928714644005372054),(1124,968375085894385718),(1125,67074370428967),(1126,4612194980716792520757),(1127,118761551667348),(1128,8389361724),(1129,35737819299878),(1130,68723168157741),(1131,309517654729616802386811666508),(1132,1139536064278200407),(1133,32039670540121858879045636),(1134,68727060865116),(1135,32989040255012),(1136,32040223973969267557703684),(1137,508967235126427693),(1138,118761685827763),(1139,16980336855),(1140,34088551882790),(1141,508966138433511469),(1142,55531042119757),(1143,74357940746170613403664532),(1144,563009331411722260),(1145,1139511873076895877),(1146,8389492828),(1147,35737819324454),(1149,62129655259183),(1150,8855464076159572877366),(1151,562985691106377760),(1152,7305658333200229924999),(1153,1842018980529889301),(1154,1153027619828400290),(1155,1153027620096827559),(1156,9150598490336890830968),(1157,103912238432348),(1158,563000536660975669),(1159,563017029805252677),(1160,9002857885867559002276),(1161,16107003984),(1162,58337607600906981700640817),(1163,1842018980529963016),(1164,46732935602212),(1165,7121298999747328417937),(1166,562985691240636436),(1167,609124836751527081486377599138),(1168,3136216737647807332357),(1169,7084360464604760604757),(1170,563009333223923732),(1171,609126650177158998776142250116),(1172,869298644079460514),(1173,9002857885867424759941),(1174,1117010369560707136),(1175,33539064520726),(1176,46732801359908),(1177,1121499673590669476),(1178,1126004373065261234),(1179,869299194035675185),(1180,16174612600),(1181,9999482902),(1182,30240126844950),(1183,67077591801911),(1184,563017031214735452),(1185,1139534413736427696),(1186,120960574783635),(1187,936845491127328910),(1188,563000534983155732),(1189,8892267487367984693388),(1190,990895283725615249),(1191,14362673249),(1192,120960977436820),(1193,10000425102),(1194,103912238432364),(1195,1841981044291584004),(1196,563017031214342189),(1197,950363987329343654),(1198,76171477234213074878718144),(1199,1098999269854716051),(1200,4095641104608263618604),(1201,113809185407112),(1202,1139537157682937943),(1203,127008694296791),(1204,972895730301067411),(1205,12027772588649064611918),(1206,106115557081250),(1207,60480052568102),(1208,532369834232725859626782916743),(1209,824253300681654417),(1210,68727060881470),(1211,62129320009766),(1212,990909028627521669),(1213,16174612582),(1214,1153060607929024717),(1215,32040076382006127796781076),(1216,140752589643992),(1217,563017031214735420),(1218,262462935623810849065494691844),(1219,58337681405932864185581713),(1220,1139528367697477686),(1221,15033761879),(1222,139103657795686),(1223,56629546967087),(1224,846777897163235461),(1225,14905446627756126617644),(1226,16913473660),(1227,1080990368634101844),(1228,1747442840008957956),(1229,74355727132375417770549383),(1230,138552693194839),(1231,8412706192894945697940),(1232,59380405968901),(1233,16644874360),(1234,114361021636743),(1235,8449437547608159715461),(1236,62127776194608),(1237,8523251547150365401238),(1238,62129655570480),(1239,855785096552505494),(1240,101167352111254),(1241,9445602261634725044374),(1242,56631627399206),(1243,130855776862353),(1244,792725353370058887),(1245,1335416),(1246,1139534415213011092),(1247,1139516821281816738),(1248,68723436593188),(1249,972891881875767367),(1250,14905478176593689354272),(1251,9298172441277567565878),(1252,62126769496081),(1253,132504036884544),(1254,382843355748802580),(1255,869296994543485073),(1256,218256749289476),(1257,15053052129185513554001),(1258,8302016736649750831266),(1259,7822234720708013883476),(1260,137454054760658),(1261,32947139726638968994431054),(1262,100617059221649),(1263,7584178224),(1264,968371786755506323),(1265,14429888659),(1266,9150454357554480742416),(1267,37480722248671019093557292),(1268,125909182669013),(1269,4161200147),(1270,16912449638),(1271,1135043453861421141),(1272,1080994217999442092),(1273,47833453936695),(1274,32038895677780574549164076),(1275,2150096368630332294061419653120006),(1276,37480611392548597437677612),(1277,1139531666433941652),(1278,120960709206197),(1279,9003002018649834406069),(1280,1139529467276443853),(1283,3691388975),(1284,114361021636741),(1285,139103590523025),(1286,869298094457921712),(1287,932341889620869256),(1288,7859141737249454276770),(1289,792728651904958600),(1290,959367338091946117),(1291,7932969250889076744342),(1292,508960089911697440),(1293,7584178256),(1294,62129655570512),(1295,14497276039),(1296,563012082607079492),(1297,563003285440167968),(1298,16912310332),(1299,68727060865084),(1300,60477502054422),(1302,8389484636),(1303,563003834994483255),(1304,68725651243067),(1305,9150521906049252991096),(1306,1117010915222388856),(1307,8187682863),(1308,614092011044941609281114112148),(1309,127008090284242),(1311,1157564208629153856),(1312,135254360367254),(1313,7181475876),(1316,34156176249234388490338350),(1317,558508482644123696),(1318,68726255427661),(1319,68725651284027),(1320,68726255394893),(1321,56631425687559),(1323,59380540940324),(1324,262473817100029646078455365636),(1326,6913015887),(1327,7382458423),(1328,59380540940356),(1329,279804977871408416812245041188),(1330,55531578957860),(1331,2515281262251981704483687591100420),(1332,1107989974287311011),(1333,139100570427539),(1334,463918594536169494),(1335,134702322122836),(1336,56631627014151),(1337,563017030409003053),(1338,68723839295520),(1340,108312969494662),(1342,67077122039855),(1344,1153060607929049304),(1348,100066832949311),(1349,118761685434439),(1350,7382483003),(1352,277331515939669833294834925612),(1354,132500950139012),(1355,35737349513248),(1356,981902380337037398),(1357,972895731106373767),(1358,1085473625552068770),(1359,1139547059999326328),(1360,83017490423861),(1361,9150557956290238251128),(1362,9445818439365111021713),(1363,15503909077),(1364,222658218958924),(1365,217710416633932),(1366,123709689569415),(1367,125908847091925),(1369,436895898266763281),(1370,869299194305118257),(1371,122105677222655503660146720),(1372,981897982156111924),(1374,1080983771162443888),(1375,486444291670548557),(1376,118211795656837),(1378,1108004270019068111),(1379,32040113275490426790928390),(1381,563012082607071265),(1382,1085481871150817420),(1383,855785096552431751),(1384,792713258406576263),(1385,1026922432013566006),(1387,67076786708530),(1388,1468220762757849127),(1389,53332488609824),(1390,463904850171019311),(1391,463906499438460975),(1393,2150190451166623604740542028726276),(1394,35738154803217),(1395,7305671852795540676743),(1396,55531511914501),(1397,563017030878896181),(1398,140752589619407),(1399,46732801130504),(1400,32989308690452),(1402,855780146803818641),(1404,508966138030718993),(1405,12684599388),(1406,788221753742688392),(1407,9150544409203177455736),(1408,99517077823622),(1409,50583239802933),(1410,139104395829441),(1411,869295345544527969),(1412,1031448024491663570),(1413,1035925232349929606),(1414,936845490791792785),(1415,855785096552300679),(1416,1031425481885761669),(1417,563000535318634528),(1418,136898996650116),(1419,140753663434967),(1421,47834259308599),(1422,14905446628855973773344),(1423,9003002018649834406021),(1424,53330676203540),(1426,1153054010859290839),(1427,120960776315013),(1428,123709823844497),(1429,68010121088617062100770900),(1430,441397847553171511),(1432,123709823844559),(1433,125908511531156),(1434,633901773675297423283573186764),(1435,139102718173331),(1436,292763115857379348),(1437,1139516820946182196),(1438,959359089606967428),(1439,9335065929974743187604),(1440,3911146634576084328492),(1441,1135026966690889852),(1442,9002984002601856114836),(1443,562985691710398496),(1444,123709555343453),(1445,1121515068901204103),(1446,1108003719927611527),(1447,139102651064525),(1449,15101255815),(1450,123709823844557),(1455,35738154885168),(1456,563017031214440493),(1457,35737819299862),(1458,35737819324438),(1459,47833118335029),(1460,83017289097266),(1461,1108005919353659542),(1462,7932955736241568268438),(1464,5192923329947298464133601450803345),(1465,1035947774888738918),(1466,32038895664264827462058000),(1467,1107986675685154966),(1469,1157564203730337856),(1470,981901280825409620),(1471,119860794556561),(1472,1031430430090764457),(1473,8523251547150365376678),(1475,224307687694414),(1476,32039854985043497454067756),(1477,10847149439983603335174),(1479,15369306224),(1480,9335133486711153532949),(1481,2535603289865456617888771672784902),(1482,224853684822022),(1483,14832083004),(1484,73752334255331463746527292),(1485,7859141737249454235781),(1486,959372835650085026),(1488,563003285574426644),(1489,1108009217821393046),(1490,123709488152726),(1492,9261364524271848161428),(1493,936844941103079560),(1495,1153054010859290837),(1496,60480052453459),(1497,1080956829100482672),(1498,4612122914324513988628),(1499,123709823836367),(1500,2679109),(1501,136348636741648),(1502,131952737648740),(1503,15053020599040051159118),(1504,968379483134885942),(1505,65894242622850079749456006),(1506,77380587588826833874288788),(1507,454892702778163205),(1508,75566940623003356736667826),(1510,132505782591621),(1511,33539064520742),(1514,140752589594832),(1515,132506252386497),(1516,563017029335531597),(1517,14647264289761727758386),(1519,140753663434957),(1520,869295344739205270),(1521,62127776063527),(1522,307043285955912527111399260236),(1525,60477300727830),(1527,3911101598579340722220),(1528,46733271195701),(1530,3763342978061292322820),(1536,97314363261008),(1537,32038674285319895036256262),(1539,495452587550883862),(1540,56628540252207),(1541,118761685704851),(1542,119860593524904),(1543,32040076413534074370113612),(1544,30225359338372845508116486),(1545,309517049787042102961261436981),(1546,7584186447),(1548,9002857885317668872356),(1550,8117540287063663362181),(1552,47832917008437),(1553,105011749986407),(1556,1108009217821139094),(1559,10847149439983603335191),(1560,7231862348606625349765),(1562,61026586640406),(1564,2150190451166623618253540068524053),(1567,62128917282833),(1570,55531914371117),(1571,14430150839),(1572,15089914069593136472110),(1573,120958896783493),(1575,3911146634572929744900),(1576,53330676531248),(1577,68726725238869),(1579,1112492474403037348),(1581,14905446628856040955950),(1583,123709488275664),(1587,100062404050998),(1588,7382507579),(1590,123709823836368),(1592,1098979476296196244),(1593,56631627382820),(1594,7583948848),(1597,1080962874132307989),(1599,8389492827),(1600,224855966539780),(1602,68726724976693),(1608,563012082606833700),(1609,792729751416569992),(1610,9076653868811761819798),(1611,1324114368627269655),(1612,262470492037476330044412796974),(1613,17593662578695),(1615,563012080190865453),(1616,508967236401504301),(1619,9335043388883439091857),(1621,1031427681043259561),(1622,123709823819984),(1624,105015642783906),(1625,10847149441632870776838),(1634,98967388815412),(1639,936844939492425864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c444849d0c45 0x21d416a84d50492 0x146c1be82498c16 0x76418884cf140e) (w 0xdf61e581511162 0xc442678a070491 0x2b9c39c424983b2 0x9745b98225070a)) (q (w 0x1c8435e871d0776 0x63400c86990d42 0x31a426a818317ea 0x17744fc88e7179e) (w 0x1e4c3bc89e30492 0x76426784d30fee 0x1d3c07989f701da 0xc444f588b1140e))) (q (q (w 0x9261be81510796 0xdf62b78c450349 0xe1627d89610d51 0x288a2ebc6bb1331) (w 0xdb422645dd82a2 0x1aa61b186aa86db 0x189a152c2a50349 0x187e30588f50c3e)) (q (w 0x252a35dc64f175d 0xc243af470d8102 0x2c4c54888f48e3b 0x126c26784d50826) (w 0x2e8c3be472182a2 0x1d3e3c7813f0872 0x178430082bd00c1 0x10e43be825b0a8e)))) (q (q (q (w 0x1e3c3a78ba5027e 0x1df408486010652 0x442030c13f0872 0x1c845268a7509aa) (w 0x4462688151099e 0x1842d3879518a2 0x44215ec25b0f26 0x169c12d87930f2a)) (q (w 0xb745a0411180c2 0x1e54088833909a2 0x44615e806102a2 0x544088841309a1) (w 0xc24125406180c2 0x1e643c9832912ea 0x1843be81090c02 0x134409f843904b6))) (q (q (w 0x11dc3c741118bc2 0x15741d684691552 0x1f64305897516c2 0x180408484d10222) (w 0x10e403087990efa 0x4fc12d87930f2a 0x12ec26584f280c3 0x1e2c06485a50f3a)) (q (w 0x194c3cc813f0f36 0x1e6c3c580c90b4a 0x134c3c78329027e 0x4463c580c90f1a) (w 0xf12125cc0312dd 0x4443c582bd8832 0x134c3c6411180c2 0x132e030878b0192))))) (q (q (q (q (w 0x44626581110f1d 0x1e3a2d2c47b08c5 0x2ab41e2472189a6 0x44421784310e5e) (w 0x11ec23180610f16 0x1e3a030c0610f16 0x212030c0610996 0x10744d240858c8e)) (q (w 0x28243974111848e 0x484123841d011e 0x236a265c14f0e52 0x258416085c5114a) (w 0x1b6427d8ae912d6 0x189c0f18aab0ae6 0x133c26a860b11ea 0x132c511883b0936))) (q (q (w 0x4243c581470296 0x1e64269878d0192 0xc8412d87930f2a 0x3ac3ce80610f0e) (w 0x1d2432880b68997 0x3ac0308787027e 0x132c26e85a70ed2 0x1841fd87868997)) (q (w 0x15ce265878f0ed2 0x11ec55c85cd16a9 0x1f6438e89748e53 0x1e1c0d4879d0f26) (w 0x96c2b9879900c2 0x132c3c784770c02 0x4fc21c877d0e3b 0x135c2ae85d68e5f)))) (q (q (q (w 0xdc4013860b0fb2 0x1e343ca8a2114ae 0x96c3c984fb0e3a 0x1e1c0d4879d0ac2) (w 0x1e2c584879100c2 0x1e64265878f0e5e 0x10bc39440618ae6 0x132c3c785cd00c2)) (q (w 0x1e2a030c72f0f16 0x184200872f195a 0x1e3c25d84cb0f1e 0x186397878b0996) (w 0x1e3212dc02506bd 0x187a1afc0c90e42 0x1e1424d8311062e 0x1c7c3c844cb80c2))) (q (q (w 0x3ac3ce85a711ba 0x132c43a8cc50ae7 0x1e741af878b0936 0x3ae3c7876901d6) (w 0x2dd21afc47713a9 0x132e2d785b303b6 0x11dc3348b490ae5 0x15ce272879901d6)) (q (w 0x1e2a2e6c0f71869 0x1e6c075800708f6 0x3dc497471d827e 0xfbc2da8a7313ea) (w 0x2504248871d09de 0x176c3c88a270ac2 0x182c03087850f2a 0x13943cc859309a2)))))) (q (q (q (q (q (w 0x176e07585730f1a 0x124446e852d0f21 0x1e64075866918da 0x187a334c4d109ca) (w 0x19a43be471d892e 0x235a334c13f0872 0x2fbc26b84d90ad2 0x3263c580c90f1a)) (q (w 0x157418a83170cd2 0x1e143ca85db10ea 0x1e6407584dd00c2 0x176e268860b09ca) (w 0x3ac26e87950191 0xc5c18a860b0aba 0x13943ec879910ea 0x1c72064c0610f0a))) (q (q (w 0x19a60308785062e 0x1c7608b809f0229 0x1aac3588363044e 0x15a414681890d46) (w 0xf8c60a8c750a52 0x324003866910be 0x21d42ae8315062e 0x1e542ed87930fb2)) (q (w 0x3ac26e80610f0a 0x4fc3cd84e50f32 0x21d2064c4d10c16 0xc4426884e50fb2) (w 0x176e03087850192 0x15cc3be847b05cd 0xc4432985db10ea 0x134430e80c90652)))) (q (q (q (w 0x4fc07580610f0a 0x48c4c3406189ca 0x14f43fa40c9826a 0x25f45408a9881d7) (w 0xb9e4948060827f 0xd1c3a988570c61 0x13463b982ff0486 0x5bc42480f314b1)) (q (w 0xf6c06c87f90cbe 0x12b425e859f01d6 0x1e943f084d10922 0x90c1a383090352) (w 0x145a075c77305fe 0x3ac2f684b90646 0xbfc3b98243068e 0xf8c29140eb8ea6))) (q (q (w 0x12f65c08060895b 0x243a17cc2f900c1 0x1d4c4b644d18786 0x3043b38b9c89cb) (w 0x14f60778ae28a2f 0xb222b9c0250bad 0x175e3098257062a 0x324a2edc0c111b1)) (q (w 0x2542334c96d0462 0x84c548471f8966 0x1c8631e83e71126 0x273c11d885b1085) (w 0xdb625b836c8477 0x1ca62a185490efd 0x2142397c99d1001 0x3645da474981ca))))) (q (q (q (q (w 0x1d9e5a984a88e9f 0x5541ef83e9014d 0x84223849b1826 0x8a4013875b003a) (w 0x1a3c34486b10d2a 0xb5c35386ab0d46 0x235406c8919107a 0x2d4c3fe40a79812)) (q (w 0x2b8c4a284290952 0x9d45e382d105ae 0x12ec23d8463104e 0x17244ec422984a2) (w 0x334467844f157a 0x13ec2e284210452 0x12ec5988541102e 0x2782114c25108f6))) (q (q (w 0x37c0908a410baa 0x2b140af43e98202 0x12a43a48b270b8e 0x11cc2168a1f07d2) (w 0x134c3a4c7fd0853 0x302446a82291016 0x109c2e242298c16 0xb5c27d8ae30ed3)) (q (w 0x36441e80a7178e 0x182c60482290fda 0x944413883511aa 0x2e1c53040a79042) (w 0x2f1c52c86670876 0x14741f385c5177a 0x2f3c52f89eb0312 0xca4604817d057e)))) (q (q (q (w 0x36430e8251104e 0x8a641e891903ba 0x1ff221dc31715b9 0x2e443f689fb0182) (w 0x21b448c8667819a 0x20f433382748efb 0x1d244cb466784a2 0xafc52f82291842)) (q (w 0x209c19485df0586 0x944410843b0c3a 0x1dfc41986670efa 0xb0e50382068453) (w 0x199e06080310fd9 0x1dfc1948229014d 0xb5c51840a78e52 0x1d2629b877e8453))) (q (q (w 0x1c3f640a7814e 0x11dc23d87fd0efb 0x24bc0fe85de8f0b 0x1b42149c2930522) (w 0x249422380270a12 0x1d2441046d190da 0x205c2a0877e8e93 0x1e2e25d8b308f0f)) (q (w 0x270a101c4b70405 0xb441428b1b005a 0x1244200860b0c4e 0x1084217844d157a) (w 0x214c1b4836d0bc2 0x17d4333883501d2 0x3821b6c0070fda 0x1fb41b684a90976))))))) (q (q (q (q (q (q (w 0x20cc0538061000e 0x40423640e18e52 0x29e4016839686db 0xcbc4728401050a) (w 0x12a4002843f157a 0x1e3425789508f1b 0x278c17b87110afe 0x29c03080e10ffa)) (q (w 0x1fb43c58abc81c3 0x12ac4ff478b800e 0x1fb42fa88710f16 0x12dc277478d800e) (w 0x1e342178aad0f16 0x2d4c3fe80070fda 0x20cc053806101c2 0x1ca441987850e52))) (q (q (w 0x20cc00387fc81c3 0xf543bf47858e52 0x39c0538061000a 0x1e143f680a700c2) (w 0x1e2e00283d48f0b 0x1dfc3c58a1f0e21 0x1e2e05380610f0a 0x1cfa3c6cadb10f5)) (q (w 0x2aac03289d100d6 0x45408d878d0932 0x1961c08827000a 0x1cfc48d81b510b5) (w 0x150440b8065029e 0xf5406687111766 0x1fb44f182f7000a 0x384405878b08e6)))) (q (q (q (w 0x1963c280a700c2 0x2b4040885b0295 0x41c038808f0eba 0x5fc03b8c30814f) (w 0x1405384a906d6 0x1943bf40e193c6 0xdae156877e80cb 0x20cc3338ba113dd)) (q (w 0x26cc4b683448ebb 0x20cc33380050ca2 0x1e2e33388348f0b 0xd041a482fd0ca1) (w 0x1ff43008157046e 0x1dfc2a580050f0a 0x1df217ec7b10642 0x20cc3bf825f1736))) (q (q (w 0x1d7663d875c8a97 0x3244b6833f1925 0x1de175807700fe 0x4640678069073d) (w 0x1cfc0a787eb022a 0x1d743f680e500ee 0x209c002854b00c2 0x199c41a80190642)) (q (w 0x3fc3fe84a91066 0xbf40768109020a 0x1ca41b5880b0f62 0x18200cc0650f62) (w 0x9541db4077854e 0x18c02a83968193 0x42c08184a880c7 0xe0460584a8854f))))) (q (q (q (q (w 0xab423b82a708d6 0xd042488afa85d7 0x4a40628885089e 0x11ec0a38431000a) (w 0x12a4133829f0b8e 0xab441a829b0326 0x1ff419080070fda 0x18fa094c1a905d6)) (q (w 0x3fc25442eb831e 0x4a63bf8129020a 0x1ff400385a50fd9 0x1401c42fd8212) (w 0x20cc3bf812905fa 0x1ca403280190f62 0x106432784f48033 0x1c3b9403988ee))) (q (q (w 0x4a62a3876280cb 0x12dc35d42fd8072 0xe2a17ec2fd067f 0x342558c1d0a62) (w 0x2bb423d80090832 0x197a1b5c64f08f6 0xdac094438b81b2 0xbf600c803905fa)) (q (w 0x8cc11e87150de1 0x124431382d1068e 0x1943278321058e 0x6a439783fb0c16) (w 0x160c3a8423d8832 0x242c552423d847a 0x1f43c484910642 0xd341a783970a8e)))) (q (q (q (w 0x445a180150c16 0x106432781a90772 0x193c576407d88f6 0x14c14d42c788f6) (w 0xb1c03e405380aa 0x12ac35d407d847a 0xbf400c823d00fa 0x25a45b5843e80fb)) (q (w 0x8f630084770206 0x42c44c846d0021 0x2a52163c60108ee 0x1d1a163c2c7047a) (w 0x1f4163834f8a8e 0x13da03ec2fd0032 0x193c5b68063079e 0x2a6c2f0810b0832))) (q (q (w 0x15f42ce406388ee 0xc6c143831f153a 0x106432780630217 0xe9c0854063874e) (w 0x178c5eb85f68217 0x72c29d861b09fe 0x2db41d581a90342 0x106421a810b142e)) (q (w 0xea413381030c9e 0x18041a7851b00c6 0x40c085829f055a 0x146c03183a904ce) (w 0xd3c30084190c9e 0x18c2a3897a80c7 0x42e23d820280c7 0x72e3fb80070fcd)))))) (q (q (q (q (q (w 0x1f4031833f0251 0x18e00c872905fa 0x224a03ec8bd00c1 0x77c13c4129990a) (w 0x1562101c2df034a 0x18400c8b070486 0x1cbc28b8782850f 0x151c3ba42c79002)) (q (w 0xa1e0318019050e 0xeba17ec43f08dd 0x25943fb402b8056 0xc7e3a287f28637) (w 0xc8400c88590109 0xcfe2ed87f4810b 0x641a782ff0109 0xdae1698bf0810b))) (q (q (w 0xe7e13a80cf1821 0x1621dbcaa91389 0x1ab202ccb2712be 0xc8456743b985ba) (w 0xfee07189d6879f 0x4a2235c5611029 0x10bc174412992b2 0x13fe24284a685d3)) (q (w 0x10342008aad1785 0x152e00685b68a2f 0x12bc05cc0110171 0x2e22acc4bf113a) (w 0x184442f40b9802a 0x1ee401887ba8afb 0x152e008854a8b07 0x222223cc4790ee5)))) (q (q (q (w 0x156c469459d8b22 0x15e442d8b708b6f 0x132405c45798992 0x3141a644b5896a) (w 0xd362258b1f091e 0x1f4a15bc2b700c1 0x1904540444b9402 0x176e25d895e891f)) (q (w 0x145a2fbc311168d 0x12742a6461b8862 0x162c27d84d511ba 0x199e2638b268cbf) (w 0x12c42f68725089d 0x169c39446bb8c2a 0x1c5617b80608de3 0x70c0b086d31819))) (q (q (w 0x70e29f877682c3 0x2bb4378855909e1 0x2cd2326c64d0902 0x134c23c46d38756) (w 0x24d223cc64d0eea 0x98617b8261063a 0x1dfc24d88dd0385 0xc7632687750de2)) (q (w 0x122a2d6c5ad129d 0x1314259894f087e 0xc743b887750e8e 0x1934375448b8c9a) (w 0x39437e8b4b0dd7 0x122c4af87750b5a 0xc743b885e70c9a 0xeec21f431d88f2))))) (q (q (q (q (w 0x2dac4e88aab08ce 0xa2245c83f01da 0x10d41a885a1041a 0x10fc56289b7012a) (w 0x15e45bf8747181a 0x1c9c17f88e7014e 0x3645e3848b029e 0x19343ba87470ef6)) (q (w 0x184423876b04a2 0x179423c85f90302 0x1bc418e87830c86 0x1b4a0c0c5350eee) (w 0x2b14606420d8962 0x1dc42168b4f041a 0x11e42fc86f10302 0xc743c186430bca))) (q (q (w 0x22a20c0c6eb0a7e 0x182106c4c508e6 0xc7616882f7107a 0x2c3223cc92b00c1) (w 0x17245d4448b87de 0x61c0c486a88963 0x1dc423d8160830f 0x1e043278773000e)) (q (w 0x74a0b0c0390302 0x251c2cd89530e0a 0x91c04a89b7161a 0x1dd43a3814f0e4e) (w 0x100e1bd840302c2 0x2a44449838512f5 0x100c27383c1099e 0x134c3b9877b05ae)))) (q (q (q (w 0x78c30585a707b6 0x5843ba88d111ea 0x119c08086fc870b 0x15e62398ac1143e) (w 0x227c24689030749 0x15e43b884030826 0x184143876b099e 0x23d446881e3070a)) (q (w 0xdec0c087810ef6 0x1dd41ed84d30ee6 0x313a1c2c5a702c2 0x21ec45288ed01a2) (w 0x2ba427d840309ce 0x1dc429887770ef2 0xdec3bd85790a76 0x1dd41ed84d30ee6))) (q (q (w 0xae42c3440382c2 0x2dec04284030573 0xca43a383850f06 0x1bf21c2c5a70302) (w 0x11cc1f48b27143e 0x2dec04282b887d3 0xfa43b8849b0f06 0x1dcc0c083290e8e)) (q (w 0x169c0b0877509a6 0x26a15cc3850922 0x79c48383230466 0x126c17b878316f6) (w 0x124415c85790ee2 0x134c3b9837b070a 0x1dd42d383290e8e 0x239c606409b82c2)))))))) (q (q (q (q (q (q (q (w 0xb044b04233960a 0x274215ccbd90b8a 0xa1c3b5848d15d2 0x2aac4b08a9105ae) (w 0x133c2ca85a70ef6 0x23d431b826d03c6 0xb060c087810936 0x18a40a38b690ed5)) (q (w 0xb041dd8c0d024a 0x14ec3bb42c18c76 0x236a1c2ca4d05ef 0x6241c28a9115d2) (w 0x1dec16083210ed6 0x170c2ca809b0b4e 0x126c47a81e30572 0x133c31b851d04da))) (q (q (w 0x1e0a0c4c1610eea 0x62604d81890466 0x49444983bb1819 0x1dec143862905ae) (w 0x27d215cc1810f02 0xae43b588e9179e 0x126c47a826d03c6 0x18dc0c482330f06)) (q (w 0x16542cb84cf0c76 0x26c2d383290ef6 0x6264bd81610eea 0x1424361838b05c1) (w 0x78c2688a910d7e 0xb061ca876a8573 0x6043c0877b050e 0xae406c844685c3)))) (q (q (q (w 0x133c0f182bf05c2 0x23d4136887509aa 0x8cc3c1849b0c16 0x169c194877b0312) (w 0x1940b087750136 0x3032032c1810f02 0x161438f85f5168a 0x25ac4b082d700c2)) (q (w 0x2a9c50f877909f6 0x1dec54886bd0dae 0x78c168809b0b4e 0x1dc4239842d08ae) (w 0x15b417b418980ca 0x188c313894f0312 0x62630581610eea 0x8ce0b084cf0ee9))) (q (q (w 0x1dd411984d50311 0x91c586418982c2 0x1dd4207814f0e4e 0x13543ba423382c2) (w 0x173c065424782c2 0x22a065c0df12be 0xeac38f81af05f6 0x1dac54d87728117)) (q (w 0x45403589d11902 0x53c04580cd0236 0x32c37e81110e4e 0xe94371842f024a) (w 0x1dec24e8495048e 0x62424881610eea 0x52a045c0650ee2 0x46c033839700ba))))) (q (q (q (q (w 0x8cc37e80cd10b6 0xd8445488cf0112 0x1d1c0458c0d081e 0x1943b881890922) (w 0x8cc49d405d8136 0x62424888a9119e 0x452044c0650ee2 0x1b1a045c0cd09c2)) (q (w 0x303404582e90b92 0x1dd402e80ed0112 0x1943b8818902c2 0x253c2398b270136) (w 0x5843ba81890922 0xd3202ec0650ee2 0x27ec6068615143e 0x1dcc2168473169e))) (q (q (w 0x1e0c34184c30bda 0x19402e87710e8e 0x1760c087810136 0x13a2044c94f0852) (w 0x17fc1c181ed033e 0x26e45986fc8117 0x32e04485a50ee9 0x157446e84d9181d)) (q (w 0x14b42c4877709ae 0x1dec190809b0116 0x182c21c805d0efe 0x2372045c0cb0112) (w 0x186c277409b981e 0x12ec4f4847b1612 0x135c2ae809b0eee 0x22c3bc858b09b2)))) (q (q (q (w 0x1743bf87470ef6 0x2243ba860b0872 0x1bf4106823c8117 0x1dcc2168a9b08c6) (w 0x1dd423d87470116 0xb444a2408b8112 0x158447a81a50922 0x176a04dc77f0eee)) (q (w 0x17437e809b0be2 0x118c044877508f6 0x26e044877508f6 0x26c0448b530ee9) (w 0x2ec41458c068137 0x32e07b858b025a 0x157426c83170df1 0x182c26b887514be))) (q (q (w 0x58631d89f28223 0x63434f86db06f2 0x4442c985910b9a 0x13c0b041898196) (w 0x1dcc08881890b9a 0x224045876b0136 0x10e402e877f0ef6 0x1a0c22f87728113)) (q (w 0x10e40c087810112 0x17b402e877f00b2 0x1a0c3b984730f06 0x10e40c087810112) (w 0x2260448783098e 0x17042df80871261 0x21dc286408781b2 0x4945bf408b8aca)))))) (q (q (q (q (q (w 0x8ec0a48101161a 0x303204dc7470296 0x1c2a092c8e71416 0x2f920a4c49b0aba) (w 0x303439383bb07f2 0x5243c188e7024a 0x16fc044837b0ee2 0x133c26a894f0b72)) (q (w 0x23142c587770a46 0xdbc3bc805d0efe 0x2241bf8762824b 0x49609281810f02) (w 0x227a0a4c2a50759 0x1c341416181b2 0x274c1fc89568313 0x6be1ed8376833f))) (q (q (w 0xb6c073c0e700c1 0x197c0e141ed8eda 0x115c29a87790ef6 0x70e3c185430efe) (w 0x1ac3938b7f1619 0xb6c4a4420d8cba 0x8ee15580608467 0xce40fb8b390429)) (q (w 0x70c4a74215866a 0x14fc19e8776847b 0x28dc2d942478ef2 0x289c1cf426d8b26) (w 0x182c4ac82d704a6 0xa964d483368517 0xaae41780c10fd1 0x250a15cc6470b31)))) (q (q (q (w 0xae40c4824310b6 0xc43a8861d0982 0xae622b84d3063e 0x1f9c15c80cb0fd9) (w 0x14842e642b98062 0x4b415c85831452 0xc43f380f708ae 0x67407d412d8d96)) (q (w 0x92e252824a833b 0xae618985410fca 0x5d4183886914ad 0x1f9460c89b702ce) (w 0x2eac2a082f10b42 0x1f6c398841b00f6 0x160c3f385a70ea2 0x29bc22b80c10352))) (q (q (w 0x4c41b780310c3a 0x31a430e82ab0572 0x1f9c2d389970ede 0xc7c0d485830062) (w 0x304096898909a6 0x141c08b42b988ae 0x160406687e5178e 0x106c03d8bab194e)) (q (w 0x16f430487310982 0x4c442287db08b6 0x4b44c480310ea2 0x1dbc63484d70182) (w 0x134c18f858b1762 0x162c12542e188ae 0xbc60ef89ac8497 0xcb415283c11359))))) (q (q (q (q (w 0x2ec1cf8bef0656 0x92c08f85250b82 0x31a403082e10626 0x1dbc26c84d70572) (w 0x1f9c30e82ab0b16 0x115c0968989033a 0x2ee06080310ea2 0x22b40418acd05e5)) (q (w 0x191428188ab16fa 0x47e2608751083e 0x1f843f680bb0ee1 0x1fbc32487b908ee) (w 0x2caa05dc4f30c82 0x130405d419d882a 0x1304594841b023e 0x47e18080608177))) (q (q (w 0x1820bac17500c1 0xa0c030424b84fe 0x5ee0bd806084ff 0x182141c2a300c1) (w 0xa1403042818502 0x9f613e8060850b 0x182151c84d00c1 0x38c03042b99072)) (q (w 0x37606e806081c7 0x182074c0e900c1 0x17bc03042e18bd2 0xc062fa806085ef) (w 0x182183c5f300c1 0x5dc03042b38566 0xaa6154806082ef 0x18212fc25f00c1)))) (q (q (q (w 0x5fc030417982f2 0xc16182806082ff 0x182181c30300c1 0x2444030432d9172) (w 0xd864998060869b 0x1821bcc26b1245 0x23cc030438391de 0xbbe1778060870b)) (q (w 0x18214bc29700c1 0x7a4030439f9322 0x83e107806083d3 0x1821d5c9a700c1) (w 0x278c03043bb8b96 0x100e3e7806087d3 0x182207ca6f00c1 0x283403044139472))) (q (q (w 0x118e508806088bf 0x182246cad300c1 0x2c0403044c393fa 0x140e583806089d3) (w 0x182283cb1100c1 0x285403045219582 0x160662b80608a63 0x1822c2cc9500c1)) (q (w 0x26ac03045878d4a 0x166e34880608b33 0x182131c26300c1 0x220c03045a19956) (w 0xf561ea80608b5b 0x1822e5cc7100c1 0xe4c03045cd912e 0x173e53580608727))))))) (q (q (q (q (q (q (w 0x18207dc26b01f5 0x219403042f585ea 0x179643c80608bb7 0xb122f4c67300c1) (w 0x1c44030426b84d6 0x17be48f8060858b 0x1822f8c8c700c1 0xb1c03045f38fbe)) (q (w 0x3860708060858f 0x1821fdc3fb00c1 0x98403045f593fe 0x1862bc806084c3) (w 0xd6e1ad88c1178d 0x7422285c31261 0x10042794579803e 0x13cc38b813e89e7))) (q (q (w 0x4a209fc6490982 0x158460a8c531082 0x1adc3fe44f38c16 0x1d4c3fc8a4d09e6) (w 0x13ce09f872f0fc2 0x156a30ac5410fe9 0x23a4109897501e6 0x202230dc60b1092)) (q (w 0x1a404f80a11122 0x28608a811702aa 0x9c0b2c165088d 0x1a1c34d80a113a2) (w 0x186c18b86610d4e 0xca426e85470ffa 0xb5c12880d90ff2 0x4fc397883d05be)))) (q (q (q (w 0x2863f087a51232 0x14621eac0cd07a9 0xd5418381790776 0x23d422387f50abe) (w 0xf9c42f417991ba 0x1fda1ddc60b0c7a 0xe540ec89ad0a6e 0x125c24f83bb0c42)) (q (w 0xc7426e87f902f2 0x1d4c1ea82f50ffa 0x1e943f0813f0e5e 0x1fd44c180a10566) (w 0xc241a08885097a 0x5e424b849f0776 0xbd41ea87fd063a 0x137405082b30c16))) (q (q (w 0x4fc39787530ff2 0x45a050c7e10f4a 0x2843b9417993a2 0x36c49082788143) (w 0x2de05b877281b7 0x1dcc05084f30c29 0xbd4156877285eb 0x3fc38c42f58142)) (q (w 0x16843b9431d820a 0x25bc3fa89b105ce 0x16640c187f70b16 0x1dc3a983210536) (w 0x217a173c0a105ea 0x117c10b85b10b22 0x293426e80a10ff2 0xbd42b0871518a6))))) (q (q (q (q (w 0xf563f0813f0e5e 0xf543fa85070639 0xbd412f807705ce 0x193c05b40778142) (w 0x1d4c05080770ffa 0xd2c19184e480ef 0x1ff4121864f0692 0x120c37a84da8143)) (q (w 0x101c16b8a990d56 0xf9c5ef8bd51726 0x75430588750402 0x3cc075885b1002) (w 0xc244f58849051e 0x1dc3a987f909ba 0xacc12887fd0c9e 0x2de03187a50142))) (q (q (w 0x182c43a85951725 0x212414780f317ea 0x237c01182510ff2 0x7cc16887d5019e) (w 0xacc17f880109ca 0xd1c03187a50142 0x1dcc121864f016e 0x14cc3fb40eb8ffa)) (q (w 0x3ac46a831515c6 0x8c06784e503e6 0xbfc46f87d51002 0x1fe405b834705a2) (w 0x9443fe82430c9e 0x1e943b980a10566 0x286455440a180c6 0x3ae31a8c5b016f)))) (q (q (q (w 0x3262173ca5f15c5 0x16c463f82bf146e 0x157443a81a5182a 0x100408642f58c16) (w 0x224c1ab846a821b 0xd262b08c53006e 0xbbc10482110165 0x260448484f68423)) (q (w 0xd2e41484770df6 0xf561f783f91061 0x2bfa1dcc2d50771 0x158417a4401964e) (w 0x10362068c5e880f 0x117e254841918bd 0x37c23b8b2716a6 0xda4093845e81bf))) (q (q (w 0x22bc3e685c9089a 0x10b406f844f0b8e 0x208206fc477081a 0x49e412881111ba) (w 0x12dc255836d0029 0x15c015436d81be 0x1f1a015c449072e 0xda43b340578032)) (q (w 0x10fc197802b08a2 0x11dc00280b9021a 0x37c25b84ab085a 0x21441d7400586da) (w 0xdec197842d0056 0xdb420c8b53069e 0xae002847701be 0x1401585470f6d)))))) (q (q (q (q (q (w 0x151c3b8402b81be 0x69430689da81bf 0x134c088434f91a2 0xdb61d987e68223) (w 0x1fb2065c7e10196 0x32e06583b381be 0x1c1a1ecc1db07b1 0x107c122887f0442)) (q (w 0x281c19b814d0e62 0xccc3f385a71142 0x32c1f487e30c16 0xf9c1a782d50b56) (w 0x1fa4188824910ea 0x1d40178c308443 0xfec04a840902ee 0xcc443f85590e0e))) (q (q (w 0x8843f687db0e62 0x9242d587e307d2 0x1f9c18880cb0fd2 0x265c43a402f8ee2) (w 0xc4401780df0a36 0x26240d48514805f 0x37e22b87450182 0x1fc440789c71001)) (q (w 0x1ee42ab85148443 0xac3d2434f8352 0x1e9a1a7c34f0f46 0x1fcc3f18409988e) (w 0x1a0c110c221069e 0x279c4b78190869f 0x16c42d983df0782 0x88406f834f09ae)))) (q (q (q (w 0x6440ae86828323 0x37c3da87cb101e 0xc433f40df8442 0xab461488668063) (w 0x1ed43c181090c02 0x10e4397880f0f96 0x1dd40d4876a82bb 0x15044b788028323)) (q (w 0x4245f08195100a 0x2e2110c7f30f4e 0x11dc414897d1502 0x1d2c4df83470486) (w 0x88409f81a90c92 0x37c0ae80310322 0xa7c0d381a08323 0x11a41bf85e116da))) (q (q (w 0x42423b8b5308ce 0x1e7c2c187bd0c02 0x37c21c815d0322 0xc5c0fb81fd040a) (w 0xc240f981b30626 0x171c2ea827e81bf 0x111c26886d082bb 0x1ff20c8c60b0936)) (q (w 0x284a0d3c7730a8e 0x7160e2874113ca 0x1ff20fec4d51125 0x81447442218b16) (w 0x33c15a42058402 0x24c4286886d18e6 0x1e0215ac25109f6 0x53c399434f8a7e))))) (q (q (q (q (w 0x152a206c7430182 0x2e2217c431085e 0x2243b64431880a 0x5260a483348893) (w 0xd5464883670eed 0xc04209844d02ce 0xfac47f82d103da 0x1db40c48603029a)) (q (w 0x12ec044895c8313 0xac3b980c10c06 0x180c32984ec86ab 0xd5415e87b70182) (w 0xd9e01587730112 0x106c39380350311 0x1edc044876d06ce 0x1dcc15e877f06aa))) (q (q (w 0x262c044c47b0056 0x76c53a81fc8313 0x207c19c849d092a 0xb6c4688aeb02a2) (w 0x1dd422481fd8c16 0x9ba044c77b0112 0x1314261426f8b82 0x1821aac1890ee6)) (q (w 0x1dcc3a38355087e 0x130a030c0890312 0x6243b980610966 0x131c3c140618112) (w 0x287c59e408980c2 0x11cc04489fb163e 0x10b403087830bda 0x1192030c1890ee6)))) (q (q (q (w 0x2b1445780b90d76 0x10b43a385431402 0x1843c085f908ea 0x70c01587748113) (w 0x22603087810112 0x136418988890c49 0x1db4634863d09ae 0x182c04487730302)) (q (w 0x1e0429a87790b16 0x192c5d7418980c2 0x24e20e1c0610f02 0x6260c4877f00c2) (w 0x257c2fa851709dd 0x7b416d82e90976 0x1db42f387470312 0x1843c0847d0302))) (q (q (w 0x70c08684ec8313 0x265432084b9091e 0x1843c0847d0312 0x1dd4044894e80c3) (w 0xb4c578406180c2 0x62623f8c508113 0x8520e1c6451649 0x7b6168830501b2)) (q (w 0x237a174c007069d 0xa3c3b5435583ae 0xc243af8a8886cf 0x1eba1f5c58b0262) (w 0x11262c5826d17c6 0x1192158c2b10669 0x10cc4ec85d1071e 0xf6c2bf8c6d181a))))))))) (q (q (q (q (q (q (q (q (w 0x12143ba885f08ee 0x115c3bd849b093e 0x1f21c7c0610ee2 0x1db43b585bf1606) (w 0x1dc418983170ff6 0x61c221444d80c2 0xf8c29485230b7e 0x31b4086848309b6)) (q (w 0x1843b884570632 0x1a8c38086c90b4e 0x1d7a18cc7750ef6 0xc64544844f8c02) (w 0x2aa43ba84770612 0x25d415f844d0d56 0x78c3bd858b0aba 0xc6647a860b0c4e))) (q (q (w 0xf0438085dd09b5 0x4e435183990736 0x1db452784570ef6 0x1843b8877f00ba) (w 0x1dfc02e876d14fa 0x189c47a81e30632 0x1de4280860b071e 0xdbc1f541398a5a)) (q (w 0x17442ec847708ca 0xca43bf86331102 0x1b5c56c87ae8633 0xf7c351863d0262) (w 0x16bc47d88eb0656 0x31a418c855f135a 0xb4430184570ef6 0x25aa18cc77f0b16)))) (q (q (q (w 0x18f435185b90dae 0x7d43d7432b951a 0xafc0be436f946e 0x7641ef836f0656) (w 0x115c3bd89ad0b5e 0x11340be438f8b16 0x133c26a89e70932 0x192431e8775057e)) (q (w 0x78c31986310c12 0xc643b6838f0abe 0xb4429d877f0b16 0x1843b885010ef6) (w 0x1e0c2f5852d0ef2 0x2e1c0e443198272 0x1a8c35683ed0dae 0x1dac5f8807c8393))) (q (q (w 0xe3e030877114be 0xfe41cdcc6d0ee9 0x26b42d7822707de 0xe3c35181c90d62) (w 0x1843b8858b0eda 0x2aa21f5c77b08ae 0x16bc23b877507ea 0xeb40e486010ebe)) (q (w 0xc241f58c691512 0x1dc422b877b0656 0x1db20e4c58b00c2 0xcc41f68035071e) (w 0xf7c63a87750b5e 0x162c0e4839909aa 0xf7c6508c748393 0x110412d84428663))))) (q (q (q (q (w 0x2aac2a686cf0b7e 0xe6c12dc58b09be 0x15ac0ed85b307de 0x162c19884570ef6) (w 0x96a0edc0610ee2 0xfbc636877507ea 0x1dec19881db0b5e 0x162c030877108ae)) (q (w 0x122406f863c83b7 0x26b41e089e704b6 0x724224836f07be 0x115c3bd858b03b6) (w 0x1c9a0e4c0610ee2 0x1d1c0ea821f0132 0xc640e48b8e8133 0x4e429687790a02))) (q (q (w 0xd3c0308763069e 0x1c9c11282468273 0x12040618b290efe 0x7260c0876d0a6a) (w 0x180421a810308dd 0xa540c289f483b7 0x21220c2c0f3125e 0x238210fc8e90096)) (q (w 0x110422183bd01ae 0xf40998284848f 0xc1c12f86fd02fe 0x1dc406680d9116a) (w 0x227a01ec13900c2 0xf2099c447077a 0x11a41c683810722 0xf630081090c0e)))) (q (q (q (w 0x2c3418683f70e4d 0x234c14882170096 0xf43b58a891162 0x4cc06c843d07d2) (w 0x135412385c30842 0x139c267877307de 0x1244280877b09a6 0x1843b881510272)) (q (w 0x29c27480e0807b 0x1dfc61f87270e8e 0x1db409c849100ca 0x29e0308771007a) (w 0x162c26a86d512d5 0x14b40b987790d16 0xdcc0ee80270b7e 0x3641c58443088e))) (q (q (w 0x4e42488501014e 0x1843b880650efe 0x29e01e876d0ee6 0x29a070c58b0e99) (w 0x1db40c08781000e 0xf60308771007a 0x29e03082e90ee1 0x14b43bc8477089d)) (q (w 0xf43ba80a70ee6 0x21d42b482c10612 0x12443bd88f511a2 0x1de43bf858b0272) (w 0x1e0a0bfc53b0a5a 0x1dd409c817f0982 0x12bc606417f807a 0xf43ba8139097e)))))) (q (q (q (q (q (w 0x23d42b3897e848f 0x12443bd80650efe 0x1843b8817f01b2 0xf6c09c84c10f06) (w 0x29c01e8775048e 0x1dc4260878306f2 0x1dd409c849100c2 0x1e0a01ec17f007a)) (q (w 0x228c62840658346 0x2c4c5278aa9075a 0x135426784e7149a 0x29c44bd40a782a2) (w 0xff432e80690232 0xf43bb877b1556 0x1db40a884cf0b4e 0x144209cc4d500ba))) (q (q (w 0xd5c1e084410b7e 0xbdc20981670272 0x3440538783060a 0x1e3427380cd01b2) (w 0x1ddc3bd849115d2 0x1db40a885a7007a 0x150c030877100ba 0x5fe4cf84128273)) (q (w 0x33406c830505ee 0x1dec053878d0f06 0x5442d3803d0eee 0x150c09c805d0eda) (w 0x5fa053c0610ee2 0x864628417f819a 0x1b41d68c490347 0x13341ad82150086)))) (q (q (q (w 0x133c06c883f0236 0x26d412e421582a2 0x6e463489eb0316 0xcd410b82e5041a) (w 0x1ddc3bd83ad18a2 0x1b1434f8151007a 0x5440c4418b8e36 0x7c40f080a88313)) (q (w 0x2a244b980990e4e 0x7540d9808d0312 0x3b402183770316 0x169c3a381150236) (w 0x8541f486750db2 0x2aa45df8aab0cde 0x1e0c47384df09aa 0x12640a884570936))) (q (q (w 0x1ddc02e876d014e 0x1dec0308771007a 0x19bc10a82f702fe 0x2aa45558bbf03da) (w 0x126c24c878309aa 0x1ddc3bd84cf014e 0x1743b68151007a 0x4e42a180610ee2)) (q (w 0x1dd426081c2811b 0xaec1404099811a 0x234408484e905a2 0xcbc23388e5121a) (w 0x30c24884af06be 0x1dc43a38b5318da 0x11dc02e876d00c2 0x1e0c04687750832))))) (q (q (q (q (w 0x16a452b405d8132 0x104c36e816712d6 0x58406681d105ee 0x28643bd84e7113e) (w 0x1843b884fb114a 0x1db40a8803d0eee 0xac459689f8811b 0xbf41468ab70842)) (q (w 0xddc0768c2f136a 0x74436b8115116e 0x2efc35e86df0d42 0x294452808d0926) (w 0x1ddc3a3877b09f6 0x1dc450c8457007a 0x18743b6815100c2 0x2361ed83b1074e))) (q (q (w 0x19b42d783e70d79 0x2684249806d033e 0x45408d878d0086 0x10fc2c640999432) (w 0x104c26484b503ca 0xc1417b8bc5161a 0x33406c8b7f07d2 0x1d1c3ac80990e4e)) (q (w 0x195401e877f0eee 0xca426e805d0c06 0x1dec030877111ce 0x181c124876a8133) (w 0x17442ec843f011a 0x18c431684c9096a 0x1dfc3a3830505ee 0x137402e86030caa)))) (q (q (q (w 0x2363bd88e70652 0x1dc450c877b076d 0x157c04640a780c2 0x1743bf80a70132) (w 0x1ddc030877100ca 0x19602e877f007a 0x73a046c58b039d 0x13ec03087710ef6)) (q (w 0x1de42c5803d0eee 0x115c03287810a6a 0x232032c05d0efe 0x76c586409989f6) (w 0x281c393876b16fe 0x85c02e877f043a 0x2a3415f838e814f 0x27445c48bea8153))) (q (q (w 0x2ba40b0807d0ed6 0x1dc401e87770ef6 0x239c05340c380c2 0x126c26f87830b66) (w 0x2aac05488930186 0x1ddc3bd808b09aa 0x28642678125007a 0x1843b880650eda)) (q (w 0x1712045c05d0efe 0x46c129804311b6 0x30e06c883f0a1e 0x95c1478c970521) (w 0x1dec061807d0ed6 0x1843b8803d0eee 0x12d4055823080fb 0x1c9c4db848b0136))))))) (q (q (q (q (q (q (w 0x1e0c57c85b507d2 0xdf41ec816b10b6 0x224c5318a4903aa 0x1d1c31d863700fa) (w 0x1ddc22b8099024a 0x1a642c98589007a 0x1dec04585910d7a 0x133c02e877f1432)) (q (w 0x1843b880650eda 0x18ec281836680fb 0x4942c4852b0306 0x1dfc04c87790bfa) (w 0x17043bd845700ba 0x1ddc03e808709f2 0x1db40308771007a 0x2c34393408b80ca))) (q (q (w 0x16bc10b822307de 0x2e2418b8a490b62 0x140c3b580a907d2 0x21c26a808b0c7a) (w 0x133c50c807d0b72 0x1ddc3bd80650eda 0x1dc402e877f007a 0x1594113406580c2)) (q (w 0x1acc2d985af014e 0x53c3bd8aa909c6 0x1e0c4738577024a 0x1dfc0a8876d1596) (w 0x19401e877700ba 0x21e30b826080fb 0x4ec11880c51619 0x2dfc6068083027a)))) (q (q (q (w 0x1e0c17f88e7096a 0x18dc27089b71282 0x1c9c092807d0b12 0x1940a8814f0eda) (w 0x1dfc01e87770e8e 0x23743c1406580ba 0xf43bb84910982 0x259c0868c6c80fb)) (q (w 0x158417a858b0ef2 0x1f439e86490f06 0x1dfc01e87770ef6 0x22e032877500ba) (w 0x2ca401a8c7510bd 0x1dec46e8c53093e 0x11dc22b80610ee2 0x22c3b680650eea))) (q (q (w 0x1dfc01e87770ac2 0x1dfc03e878300ba 0x1f6032877500ba 0xd41f7814d0549) (w 0x130459484ef0e4e 0x11dc045876d00fa 0x1743bf80650eea 0x1760f18512806b)) (q (w 0x1843b880071271 0x722032c0350ee6 0x1e0430586230922 0x1943bf8561000e) (w 0x1dcc018803d0eee 0xf60308771006a 0x1dd411e87630f01 0x18401a82af007a))))) (q (q (q (q (w 0xf62a48180806b 0x1863d6812d00ed 0x1eb4030803d0f41 0xd201ec6490c56) (w 0x2843ff4061845a 0x1de10f8bf480cb 0x1f631689f10c5d 0x23a2045c3d70275)) (q (w 0x1f7204cc3171196 0x171c17785cd08f2 0x97c3b285850ec2 0xbba04dc2a90cb2) (w 0x38c15c85f305d6 0xaa43b2809b059e 0x162c3d788448137 0x29e15480348143))) (q (q (w 0xd2054c1950069 0x126c49240ab8a66 0x3bc07986568187 0x2bbc0228808818b) (w 0x1a2c34b80c5127a 0x23544c941258d2a 0x1c3d2412d862e 0x94409241398f46)) (q (w 0x4ee2a48034824b 0x5441288adf01d5 0x3f4001806c81d7 0x5862978034827b) (w 0x2a5a0bfc5470069 0xe940a483b9146e 0x54c3f584cf0dbe 0x5dc01a41498c16)))) (q (q (q (w 0x5de5e6839682a7 0xd20c0c71504f9 0x65c01a417582ea 0x62e0d880348313) (w 0xd20cac5410069 0x14dc01a41978b36 0x6c62a384a8833f 0x10fa0d9c2bf1519)) (q (w 0xe042168b4f0d76 0x7261f388a08387 0x84a0e7c5bd127e 0xf042be40df81be) (w 0x76e2b38a1c83ab 0x29a414e818f05dd 0x1cc20f0c2a904be 0x7963998741000e))) (q (q (w 0x7b617085fb0705 0x83612f88950069 0xc9c53c81050331 0x118c459845302ba) (w 0x97c25d80e70bb6 0x333a0ccc5d30b8e 0x1cc40ce807f005a 0x414003814d0e0e)) (q (w 0x4dc0f2419d81fe 0x1c640a6802d0066 0x180c08280ff033a 0xbbc65889af172e) (w 0x7a42e5872f05a2 0x97c19685ad02ba 0x174c2e889d90b8e 0xfea019c6010332)))))) (q (q (q (q (q (w 0x4de082831d000e 0x6761fd80070e31 0x44095841510c1 0xa6402a81ef0286) (w 0x23c2e985d113b2 0x32c40da80348257 0x794095829b0287 0x4dc0ce800f029a)) (q (w 0x66401980e301ba 0x2182019c6030c02 0xa8c38381051336 0x97c0bd811f0102) (w 0xe7c0638134823f 0x2b343f640c780fe 0x31c16882ef1306 0x1c1c1d5807f0fca))) (q (q (w 0xa0c08280ff07f6 0x1cbc305811f1962 0x47e12f87510176 0xbbc4c18acd0ff9) (w 0x182c14180c705a2 0x1fc3fa872f1962 0x38c1d5838502f6 0x218209bc75304be)) (q (w 0x98c38c805580aa 0x83c65882ef0102 0x4dc18e82830542 0x97c08f80070ea6) (w 0xcc30181e50836 0x78401a411f829a 0x176c2318281064e 0x97c08f830101ce)))) (q (q (q (w 0x213c01a411f8066 0x32c40bd89270c0e 0x4241f48b770506 0xce12f8033023e) (w 0x202a08fc1510e69 0x25c4402823f0142 0x2040a887230e1e 0x60c1848cb102f6)) (q (w 0xfa45bb85f10506 0x47c12f86010212 0x1dd209bc033029a 0x5ec1318723036a) (w 0xa0c1078cb105de 0x100c05641998eaa 0x118c29880930412 0xa7400387e30602))) (q (q (w 0xeac0bd807f1962 0x97c0cc888701c6 0x2e643f140ad8eaa 0x57400382d10076) (w 0x171c44380e3052e 0x2774231403b8ba6 0xec12f80070fc6 0x1fcc056831f101e)) (q (w 0x47c09b81510eaa 0x26e2019c033029a 0x20439183610416 0xc9407180dd05de) (w 0x7b4150820f1962 0x1d5440685fb0476 0x47c019815104be 0x2bf414e403b829a))))) (q (q (q (q (w 0x1fc65882ef005a 0x38c0f4828104fe 0x203444382e10bf6 0x47c01d81510eaa) (w 0xb6019825f029a 0xa6049841b0051 0x8240148b15059d 0x2ba01dc0ff020a)) (q (w 0x38c1d5807f0806 0x276416781ad0136 0x18fc4ad85d10bf6 0xc9c049803b053a) (w 0x38c063403b84be 0x167c166805e815b 0xb842fd85450bc6 0xea41d783530a6a))) (q (q (w 0xb3c1da84a906a2 0x97c23182ef015a 0x26ec07f81050212 0xee01680330076) (w 0x60c4bb85430e7d 0x5ec39b8cb1053a 0x1ce400580e30756 0x3fc29a85fb002e)) (q (w 0xec0a68741020a 0xd201dc03304be 0x37400b805f8326 0x17ec0f682a101c6) (w 0xcc12f814d0e82 0x17c25440178076 0x152056c0dd01c6 0x151429c81a103d6)))) (q (q (q (w 0xbbc1b080ad083e 0x7b45bb82a1041e 0xb412f85350bf6 0x25ca02ac0170076) (w 0x107c3b2808f0e1a 0x2b3404187d0815b 0x17442e981a113b2 0x166414d81ef0136)) (q (w 0x2be056841f0506 0xbbc0bd82630fb9 0x2bc063c3271962 0x31a056c765015a) (w 0xa43ee40af8eca 0x174c0d08b0b116a 0xa0c2cc829b0136 0xa605682c5015e))) (q (q (w 0x14c09582110b59 0x6b40a182830536 0x1d94014808f028a 0xb401d801700aa) (w 0x196401a40178066 0xb60ba834c8053 0x262200bc0a7002d 0xd2019c7a50182)) (q (w 0xf1c273403b8362 0x15615b803480a7 0x432047c0310555 0x4c01d409b8832) (w 0x2b613482ec8027 0x17a2057c1090639 0x155413540c79676 0x43618085f481ff)))))))) (q (q (q (q (q (q (w 0x55a08fc25f0bdd 0x165c22c412b96ee 0x50e0fd836e826f 0x207a0a2c5930b39) (w 0x17b422541578c16 0x64e06b857882bb 0xd20ccc4fb1149 0x8e401a419d846e)) (q (w 0x6b612080348343 0xd20d8c2430069 0xacc01a41b5855a 0x796122803483c3) (w 0xd20f4c22f0069 0x1d401a407b80f6 0x1be037803480eb 0xd2039c0730069))) (q (q (w 0x1e401a418f831e 0x1e60038110806b 0xcd2088c54f0e41 0x1f720f5c3370eae) (w 0xa6a0f6c4a90de2 0x25b20fdc0a9036a 0x232414d8341031e 0xa240da81090642)) (q (w 0x53445d8b1c8413 0x84610181c68417 0xa5412b8201039d 0x197442e41cf8522) (w 0x73a10ac199014a 0x182c188893f00b6 0x45c00e827680b7 0x11457741cf81aa)))) (q (q (q (w 0x67c411421994e2 0x8b60f083428447 0x135426f826d1125 0x1002117c60b093a) (w 0x131c23988a71536 0x39c0c04231885a 0x2c6c28f893c8303 0x60211bc5bf01ee)) (q (w 0x13408b418183c2 0x57c5934239808e 0x8ee0bf880a82bf 0x33406c8b330fc5) (w 0x8fe5458130847b 0x484091809703d9 0x21b204bc1470296 0x2bc2012c027004a))) (q (q (w 0x1bc568424185ae 0x165c43a42438102 0x5ac28642458626 0x3c00942478ade) (w 0x5401d400b8016 0x1e8a006c00d0022 0x3e3dc803d0352 0x26a008c19d03a5)) (q (w 0x11ec27a84f10956 0x56053820c8027 0xbdc05383030059 0x83659c853c805b) (w 0x2cc04180910171 0x61c14a40918162 0x25400640b1821e 0x96e0ca88108173))))) (q (q (q (q (w 0x2e2a12ec09b18d9 0x98627d819906ee 0x178416283811699 0x20d2131c24b04fa) (w 0x5fc3c3426982fe 0x2824048803a84d7 0x10442184285835a 0xb7c0ac4285850a)) (q (w 0xa3e3ea886d0482 0xcda061c0d90185 0x1b7c48b84230146 0x28e0a883f3074a) (w 0x20604081a10169 0x2402051c3f70145 0xe240c4806f020e 0x62612c8768816b))) (q (q (w 0x78e31381e30c45 0x2c820bcc1790d4d 0x5441288adf041a 0x5443ad87d505a6) (w 0x96627f84e6841b 0x1f52148c9d11279 0x2ca14bc86d0bbe 0x32059c4170172)) (q (w 0x79420b80b30816 0x154449f827a8167 0x2ad42d940b98aaa 0x184084812a83cb) (w 0x18ec0f2412b833a 0x6cc0be41e58612 0x9d4302827682fb 0x9ec24c83b68367)))) (q (q (q (w 0xa660a884570512 0xa64151c13b1065 0x124c36f88c28533 0xc4426a81510932) (w 0xa6409d882b0f66 0x274214cc17f0546 0x364128883f178e 0x1ecc550882c8553)) (q (w 0x8c44af815d1136 0x10b44d184730cce 0x5fc0aec6550016 0x137419484910fde) (w 0xa6609d8299111a 0x11cc58f81c31545 0x5442fb42ab885a 0x2a6c45981ec855b))) (q (q (w 0x11cc59382ad0f66 0x126c3f7842d0922 0x7b609d8299106e 0x13ba14cc98d1009) (w 0x2034156c8e70136 0xabe09d849103da 0xaba041c0830019 0x4ec0f6880d08ee)) (q (w 0xace20c8c6c855f 0xaca037c06f0075 0x4ec0f6880d0922 0x7b41a5880c8567) (w 0x4ec15782b30ca6 0x17444ec41ed8652 0x1f2a157c43316d6 0xace3dc87bd0936)))))) (q (q (q (q (w 0x16ca15bc1e91925 0xc8c1a3421d843a 0xaee00588628573 0x24e04980ad03a5) (w 0x124400585ed0555 0x22c31942ab8276 0x22e30b812308ba 0x20ac27082a91555)) (q (w 0x24a091c8190932 0x6b451983d50102 0xfbc1fc87411776 0x48c40640938016) (w 0x22c4d880108247 0xbfc19081090412 0x48c3d9800b036a 0x7b43e487ef0922))) (q (q (w 0x4609d82ab032a 0x2c17f82b903cd 0x1244008819b0362 0x460f6813b0f92) (w 0x20dc24d84290fdd 0x4609d880d0022 0x25e403f80750cd1 0xbec4a6408b8016)) (q (w 0x460bf80108247 0x66e01e81a90f65 0xabc51a89551895 0x2edc2bf825d117e) (w 0x182c248847716a6 0x66c41b88190ac2 0x65441981ed0f92 0x6d435b41e78022)))) (q (q (q (w 0x124459242a98016 0x7b43e481e70c9e 0x972008c13b0022 0x2f8c16141e7855e) (w 0x6aa0f6c31703fe 0x1d450741ab8b1e 0x2540a58a3500fe 0x216c57a414b835a)) (q (w 0x484056812303a6 0x1d045dd82850202 0x239c04984e7029e 0x203400588330022) (w 0x216c03d81c4815b 0x53c3a080950296 0x20cc008809309ce 0x2c0568a9f101a))) (w 0x127 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,131956496589013),(3,8120885333),(5,163),(6,14631420108),(7,1139534415010627648),(8,118205553811509),(9,17181712597),(10,118209782014004),(11,100609676443681),(12,16107708528),(13,486444288650149893),(18,37936842579973),(20,104465954168967),(21,15101255893),(22,139100503253044),(23,7821982503732362354743),(24,8322211925),(25,1139528365683712054),(26,1122437),(27,309517049787042102961060036652),(28,132506252402881),(29,9798992004),(30,139103321989175),(41,490945691066671136),(42,16711622708),(43,16107044928),(44,9003002018649833783409),(45,37783064393052364340650006),(46,55529901105197),(47,12282290311),(48,12953460911),(49,1013416031312355440),(50,9150598488136793063510),(55,80274080735364),(57,1122439),(58,9731907717),(59,252558508393802167011315433476),(60,37783396483990237567705143),(61,1187977),(62,633901773896676373164203671724),(64,114360820310152),(65,119860593041549),(66,139101174423664),(67,139101174456372),(68,35738087759892),(69,990909028963065989),(70,279806489213186415080067735584),(71,68177841971287),(72,72543592894139377095082119),(73,626472622134664606015357386805),(75,7010537456216046600312),(76,67073900716079),(77,15101280465),(78,216057591799814),(80,62129319690278),(81,2150175605558665681360733757341713),(82,463926291318824992),(83,12416639028),(84,15503646887),(85,1974503),(87,100615448461398),(88,2150190459327131177590065713127445),(89,132505782067336),(90,127008022601863),(91,14942371664743256203296),(92,7181353025),(93,1139534415011127380),(94,155037179535383),(95,50583239319571),(96,139102516093015),(97,563009333559468085),(98,213858702778372),(99,1139534413736378420),(100,549493036447866899),(101,117661971939383),(105,50583239565331),(109,46733271146501),(110,10000425012),(111,4575342035962545569839),(112,9076770979989695553619),(113,10000310324),(115,14295408692),(116,117107988668468),(117,279806489213181904881961066549),(124,47832917008403),(125,139103723774005),(127,105561505751093),(133,123709353992340),(134,990910679573217332),(136,302090316503971466214373802028),(143,74356059173765447081541684),(146,3763586197732421181444),(147,9298240003519321784412),(148,20771662167918049804654354475398897710),(149,9076766464300205662385),(150,14905532219789083598901),(151,459414994439020564),(152,62129319755838),(153,32039928803547739469381652),(155,56631627276335),(156,963886880704634934),(157,249),(158,688374454119849186072822095878),(159,1139534415145738326),(160,12839366271999205343308),(161,6912614447),(162,4612194986215491715130),(164,4612163453319438147601),(169,11074052148),(171,68723839303727),(172,32040223829836485148057604),(173,14905532223640260059189),(174,2821381868268431602768471006556944459754905653),(175,118761551675525),(176,1892581),(177,179226167271430),(178,2535581006945007771494050823577620),(182,486444291670253573),(184,1315079681447600132),(185,1315106069726666756),(186,11611185204),(187,72845824385083929458180229),(188,262460819782234068283155349508),(189,101166680678452),(190,37480759169166469484625964),(191,241),(192,117110941712436),(194,262462633429285467302723420167),(195,262474421304563426528397156373),(196,549493036313665555),(197,828759099600830600),(198,1324114368627269638),(199,12282355879),(200,309518863323345464849779228692),(201,46732801024005),(202,229),(203,9076667382909312974900),(204,56631627087879),(205,1139547060267655288),(206,12953460909),(207,231),(208,11879686289),(209,436884902143975441),(210,8389492796),(211,14362214486),(212,139103321989303),(213,18777576767992760172817794803836575788),(214,12953460881),(215,1468287283748200454),(216,16174817457),(217,307041168638461093199873425428),(218,12953526455),(222,876646),(223,1806001728584532012),(225,9335025397028340949154),(227,32038895686787773938122796),(228,4132570628148563394604),(229,1035945576267456614),(230,62129319690299),(231,29140413759493),(232,224855832305670),(233,102266259734690),(234,37178490820792258635898958),(237,563012082741149773),(240,12953526324),(241,68727664771117),(242,7121289990344486289471),(243,1013430876934693014),(244,11879702673),(245,3911002511690755735574),(246,4169459600601525927983),(247,113812205387921),(248,53330676514864),(253,1040437629546848406),(254,563008234047676469),(257,68723033874452),(258,61026586763311),(260,118210453495984),(261,14905532219789217857553),(262,32040334685951758971609108),(263,9076626847213594787892),(264,2535563663089924968437507982475284),(265,67077793103919),(266,309516143387856815217352785924),(268,3800484189479333322759),(270,508967236401487889),(271,34088551882759),(272,1080981565763018838),(273,16643981414),(276,68725651234869),(278,9445602264933595480116),(279,309519165886895825922577350700),(280,9335169512216416673912),(281,563000535318700052),(282,1085481871150817416),(283,463925193283657781),(284,4764893191),(285,15033303136),(286,8449617710279448502293),(287,7969961796233367183422),(288,68723436593172),(289,96768634265735),(290,68726389481519),(291,563005485335617581),(292,4464589503479815872567),(293,9002857885867223318580),(294,563012082741026871),(295,139104395993301),(300,307041169856040792502164881440),(301,15435874404),(303,12282388532),(304,807225765462293804509336879136),(305,609140252658809120296938012724),(308,16912449648),(309,917604),(310,67077793251375),(311,454900949316952085),(317,7181353014),(318,846777896022474804),(319,9002839868169239298100),(320,9002857885867223187508),(321,9076653869361651695668),(323,869295341517537332),(325,563012079788138502),(327,309517050045161398259471777796),(328,1787959292192931844),(329,307041168638452087100130238486),(331,307041168638438576301449527316),(332,139103656788064),(333,855785096552431766),(337,16107110512),(338,508950742720446496),(339,1080982120351064196),(340,132506252222647),(342,1139534415548580055),(343,1013430327178879126),(344,35738289020960),(345,9298167936027263213632),(346,3800484172986658881542),(347,96216999362696),(349,139104395894977),(350,16175079637),(354,131951395651636),(355,9298122889581065871412),(357,563012080190849079),(359,1116993323036344440),(371,2231327530821881469382558644060164),(375,103915527094324),(376,508963385963290661),(377,139100905914530),(378,563012083211141226),(379,16980549684),(380,139101174472756),(384,16443416628),(386,16980090932),(391,508942495712141344),(397,1139537163924217958),(399,1139533865389334624),(405,272378848977420079788173148204),(409,563017027993190445),(413,16980336853),(414,563012082741321776),(415,1139536064412590180),(420,2535581006945598143874949244633132),(421,1153057859149947000),(422,9002857885867558862900),(426,270246217769164845),(428,382851053470777349),(433,222656809050118),(437,46733606740021),(438,14227914836),(440,508963389520404559),(450,1139511873076502580),(451,122407281429725955374882837),(457,139102516609076),(458,3910993503941745344556),(463,846777894210412596),(465,88255274419400942658158596),(466,1837526928123871308),(470,1819512527936544812),(471,932334193106534532),(473,14227996756),(475,34156065550747850269696032),(477,37782843005095836157313086),(479,37783064411067312606003260),(482,15101239504),(485,53330676514871),(486,968375087236694163),(487,869295895434543239),(488,1139547610023633080),(489,32039153918684608174850087),(496,56631426162767),(498,29140346839060),(500,14429610036),(510,33853834064321745236099088),(515,563012083211124837),(516,1008924528325951542),(518,64685390310944585299009569),(519,134698496589876),(532,16107888853),(533,14351972260597132320786),(535,117112150016204),(539,68726725025851),(541,56628540227631),(548,62129319837743),(554,9261364524272049627284),(560,179777265475660),(561,7859141735599918301236),(563,118761685827734),(566,123709488226454),(568,21441953300487),(572,9002857885867223064628),(582,1026922426577371188),(593,1567320846489067604),(594,62129320009773),(595,37480611536681379847323724),(598,60480052543567),(600,1130524467044843668),(613,279807698249605411214385856528),(614,454899300049461268),(616,68727664648261),(629,88255274473445787856699396),(638,213861857525859),(642,4501496501875354517541),(647,454917441991213061),(656,118211795263540),(670,2150190451166623604740542028767236),(683,123709488275639),(685,32040297616812779986280454),(686,563017031214809165),(696,37480832969673354212917292),(697,32039855012066195602448405),(698,1639378441399312433),(699,508967237811183693),(703,15101264077),(704,1112492474402897972),(707,626473526762809309505466318900),(711,508963389318815791),(721,103366643581068),(722,15101239429),(726,1112492474402766900),(731,2150187977402275921290232838062086),(743,139100570148916),(747,32989308706842),(754,959370087072161844),(760,7932928714642998607924),(775,463924641380319239),(780,3763342978061292347396),(783,4612100384781706362926),(799,1103486374659940518),(813,216055242866692),(814,218254266122244),(816,1751958533056086060),(817,222652312633348),(818,3318039),(819,139102718173317),(821,81073589989720068),(823,3252489),(824,3318025),(827,3252503),(828,3173083187703512612868),(829,1153060608666992819),(830,3350807),(834,3350811),(836,3318049),(838,3219749),(839,3252517),(845,3252519),(846,16643981412),(848,3350823),(849,1769972931565568044),(851,1783483730447679532),(853,1819512527466643500),(854,1842030525603495980),(858,3350833),(860,869298094524063793),(862,1769972933713313868),(870,1787938948811661318),(876,3252551),(877,3318087),(879,1824016129241759820),(880,14647120165776485146642),(881,1783483732595425356),(882,1801487135586017298),(883,27204004159657834113449988),(884,74356059178275094828253334),(886,508966138433347621),(887,3318097),(889,3318109),(890,3318111),(891,80273342496875),(892,20771479608896829021843539257555632174),(906,12953559092),(910,26939511439377),(911,120410818969748),(919,138552828133500),(930,1139533859148005463),(932,16107044966),(935,563003285440004149),(941,30240126795781),(951,60480052453383),(965,1080932088410931287),(966,32040260898990309553471508),(971,3726679202636424126496),(976,1139547059529613432),(982,139103322169537),(994,2535563673064669874986708757757996),(1000,1117012568181407864),(1002,32989040254996),(1003,292768064666263573),(1021,56631426015279),(1054,46733271162933),(1055,46732801212438),(1056,67077793480751),(1060,34088551882774),(1061,32039855016569795229425670),(1066,37782842964555741520175150),(1069,106115691282594),(1071,3911142138674447761484),(1077,12885737536),(1078,30240126828564),(1079,16107003952),(1081,62129655119919),(1082,8389509182),(1085,32040260876468462656159764),(1086,15033368672),(1091,1008906931979452512),(1093,5132068673494926788620288161873952),(1097,32039854985043497118449708),(1107,1139529467276443796),(1112,35737819283488),(1113,14295687315),(1119,1080977173958058118),(1122,62129320009798),(1126,4612194980716792520757),(1127,118761551667348),(1128,8389361724),(1129,35737819299878),(1130,68723168157741),(1134,68727060865116),(1135,32989040255012),(1137,508967235126427693),(1139,16980336855),(1140,34088551882790),(1144,563009331411722260),(1146,8389492828),(1147,35737819324454),(1149,62129655259183),(1150,8855464076159572877366),(1154,1153027619828400290),(1161,16107003984),(1162,58337607600906981700640817),(1163,1842018980529963016),(1164,46732935602212),(1166,562985691240636436),(1170,563009333223923732),(1174,1117010369560707136),(1175,33539064520726),(1179,869299194035675185),(1181,9999482902),(1182,30240126844950),(1183,67077591801911),(1186,120960574783635),(1188,563000534983155732),(1196,563017031214342189),(1201,113809185407112),(1205,12027772588649064611918),(1206,106115557081250),(1207,60480052568102),(1210,68727060881470),(1211,62129320009766),(1215,32040076382006127796781076),(1218,262462935623810849065494691844),(1223,56629546967087),(1226,16913473660),(1227,1080990368634101844),(1232,59380405968901),(1233,16644874360),(1238,62129655570480),(1240,101167352111254),(1242,56631627399206),(1246,1139534415213011092),(1248,68723436593188),(1250,14905478176593689354272),(1252,62126769496081),(1253,132504036884544),(1254,382843355748802580),(1255,869296994543485073),(1256,218256749289476),(1257,15053052129185513554001),(1260,137454054760658),(1261,32947139726638968994431054),(1263,7584178224),(1269,4161200147),(1270,16912449638),(1273,47833453936695),(1274,32038895677780574549164076),(1276,37480611392548597437677612),(1277,1139531666433941652),(1283,3691388975),(1284,114361021636741),(1292,508960089911697440),(1293,7584178256),(1295,14497276039),(1296,563012082607079492),(1297,563003285440167968),(1298,16912310332),(1299,68727060865084),(1300,60477502054422),(1302,8389484636),(1303,563003834994483255),(1309,127008090284242),(1311,1157564208629153856),(1313,7181475876),(1316,34156176249234388490338350),(1317,558508482644123696),(1318,68726255427661),(1320,68726255394893),(1321,56631425687559),(1323,59380540940324),(1326,6913015887),(1327,7382458423),(1328,59380540940356),(1330,55531578957860),(1331,2515281262251981704483687591100420),(1334,463918594536169494),(1336,56631627014151),(1338,68723839295520),(1357,972895731106373767),(1363,15503909077),(1364,222658218958924),(1365,217710416633932),(1367,125908847091925),(1369,436895898266763281),(1375,486444291670548557),(1379,32040113275490426790928390),(1387,67076786708530),(1391,463906499438460975),(1393,2150190451166623604740542028726276),(1394,35738154803217),(1396,55531511914501),(1399,46732801130504),(1415,855785096552300679),(1419,140753663434967),(1427,120960776315013),(1430,441397847553171511),(1432,123709823844559),(1433,125908511531156),(1435,139102718173331),(1436,292763115857379348),(1439,9335065929974743187604),(1449,15101255815),(1455,35738154885168),(1456,563017031214440493),(1457,35737819299862),(1458,35737819324438),(1459,47833118335029),(1461,1108005919353659542),(1473,8523251547150365376678),(1477,10847149439983603335174),(1482,224853684822022),(1500,2679109),(1503,15053020599040051159118),(1504,968379483134885942),(1507,454892702778163205),(1508,75566940623003356736667826),(1511,33539064520742),(1515,132506252386497),(1516,563017029335531597),(1517,14647264289761727758386),(1521,62127776063527),(1522,307043285955912527111399260236),(1525,60477300727830),(1527,3911101598579340722220),(1528,46733271195701),(1530,3763342978061292322820),(1536,97314363261008),(1540,56628540252207),(1543,32040076413534074370113612),(1546,7584186447),(1552,47832917008437),(1553,105011749986407),(1560,7231862348606625349765),(1564,2150190451166623618253540068524053),(1567,62128917282833),(1571,14430150839),(1572,15089914069593136472110),(1576,53330676531248),(1581,14905446628856040955950),(1587,100062404050998),(1588,7382507579),(1590,123709823836368),(1594,7583948848),(1602,68726724976693),(1613,17593662578695),(1615,563012080190865453),(1619,9335043388883439091857),(1624,105015642783906),(1625,10847149441632870776838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256300812b0411 0x48e3d980ad836a 0x1d040d68c23068d 0xb7c35580b7029e) (w 0x1fbc3a782d105ae 0x20ac4118c090852 0x20dc328819f1066 0x5fc091880d0126)) (q (w 0x1314259800c8127 0xb5c16f86a6816f 0xec41bd81768257 0x52e0af803506d2) (w 0x1f2426385ed02b9 0x574466883682bb 0x20cc00889a31032 0x88a0aec0930f92))) (q (q (w 0x1fbc419882b01d6 0x203404987c902ba 0x20dc466881881d7 0x20cc00882311346) (w 0x2fc07e415d8f92 0x20fc4e280430cca 0x1fbc06c81510236 0x20cc07587b302ba)) (q (w 0x1f24415801108ae 0x24e0bf880d0126 0x1974344806902a9 0x208c604812b0d56) (w 0x1084213801f1476 0x13744158443088e 0x252416f82d708ee 0xac3f7801101b2)))) (q (q (q (w 0x24c3e4819b106e 0x1fbc06c8117022a 0x1f4200fc0930056 0x7c076846d055e) (w 0x48c04984770afe 0x2dac006401f8f92 0x74a05fc47708da 0x2c42d40eb8016)) (q (w 0x55600589048247 0xbba0aec00b05e5 0x2c4b6415f8016 0x71600589ce82ef) (w 0x118a0e9c00b075d 0x2c2c341ff8016 0x8c60058cb08413 0x47a12ec00b194d))) (q (q (w 0x2c0e1411f8016 0x25e00580968387 0x32005c00b032d 0x1304156419793b2) (w 0xaae049828588ee 0x441558233106d 0xac3f780d9003e 0x48c1a240118126)) (q (w 0x5742d180ea803f 0x67400f4093856e 0xdac571401f82aa 0x1eaa119c25113d6) (w 0x287c0e942ab815a 0x20142ab87aa83a7 0x4609d8010855b 0x133c55489d303b5))))) (q (q (q (q (w 0xabe1e1850a83b7 0x1ffa15cc4a7078e 0xae215fc01109ae 0x443ff80311056) (w 0x1ffc1b882bf09f6 0x208c4d188190022 0x443ff883701f6 0x25dc0fa833c81f7)) (q (w 0x20ac2b0860b0252 0x135c2b084fb055e 0x1ffc0ca881906e2 0x20cc07d82230022) (w 0xf1419d809a81f7 0x1ffc3d084d3101a 0x1a72008c8370022 0x20cc07d801111ba))) (q (q (w 0x26e2e484548023 0xd02064c0c915c5 0x5fc00840fb82ee 0x4a60a78c9a8023) (w 0x107438f823502ed 0x23444ed862483eb 0x1ac33142358c16 0xcd457283ac855f)) (q (w 0x7c03081768573 0x674075415582aa 0x25e091809682ef 0x1f2212ec4c704b9) (w 0x420cdc8370336 0x101400640118276 0xec02f83ce801b 0x22e04582bf9166)))) (q (q (q (w 0xd601a80730075 0x1f12039c1050075 0x1d40374105893a 0x6e40c68bce80df) (w 0x1b0432d82e30d32 0x77414980c501de 0x1a9c2ad829080eb 0x94410281ec818b)) (q (w 0x125460a86de81df 0x23742b086ab093a 0x1f5c13a41ed85ae 0x4744e88680840b) (w 0xc5416484cf1092 0x33c46f80230c26 0x1bb208ec25104ea 0x8c0678ae303be))) (q (q (w 0x8e12888df04ea 0x10aa0efc1d911c5 0x1a2c27e85c5090e 0x1ad436e429182e6) (w 0xc6c41242c1844e 0x2ee05d87308587 0x20bc49f803d0f85 0xb262aa855104f6)) (q (w 0x5e209fc13f0f75 0xbc413c41798482 0x3c3f842cd87ca 0x2fc40ac8278801f) (w 0x148c1e9852482b3 0x9d42e0825305bf 0x4fc400425382fa 0x162c0ef82cc827f)))))) (q (q (q (q (q (w 0x1860308176859b 0xc8414e834104ca 0x263c0e34177836a 0x99612089750406) (w 0x237c06a80cf0521 0x2354128860b0faa 0x15b424283ba8523 0x8a66428229062a)) (q (w 0x1fdc14ec2ab0f81 0x71c0e488748557 0x3ea170c2030482 0x3ee19081b503e6) (w 0x7f40f9c0ab1009 0x2cb2172c32901fe 0xba64f584cf0dce 0x30e216bc2d70239))) (q (q (w 0x2b43d342eb84a2 0xaa615487a285db 0xbbe0a1831318a1 0x2d8c10f89850409) (w 0x354128843b0622 0x2b7c29e4205819e 0x1d1440742f184a2 0xce01987b485e7)) (q (w 0x3dc43682930fa9 0x184426d429384a2 0x1f540ee886c85f7 0xb641aa8b5e83bb) (w 0x40c13386e885fb 0x13ec12342678c02 0x200c0d4881a848f 0xa6614c88248607)))) (q (q (q (w 0x217a12dc19f04b5 0x3bc2d88c750782 0x73a077c593140e 0x87c03a430781fa) (w 0x21b43ea8bc70366 0x1dc474407584a2 0x18ec2bb8aa880ef 0x33c03b83150d56)) (q (w 0xaaa03ac07501aa 0x96c03a8077833e 0x454021811a80eb 0x2a42ff81768087) (w 0x9ce282827282ef 0xa62186c13f0fe5 0x1d603a8319833e 0x87218dc00f0fc5))) (q (q (w 0xc07e421d87f2 0x1b141718274863b 0x84c26786df0b7a 0x143a191c1b909aa) (w 0xc965e385c109c6 0x19bc08d804300d9 0xc94193caab09c6 0x15dc19181f70b66)) (q (w 0x81a192c593043a 0x81a024c04b0092 0x12408c80450082 0x142020c2590aea) (w 0x138c5f185b303f2 0xdd40208113021e 0x142c3898b950db2 0x16e436f83a50dc6))))) (q (q (q (q (w 0x135410984cf0ae6 0x10606c85930aee 0x9bc171863904e5 0x1b8c2b986c50dc2) (w 0x133c06780d90dbe 0x7dc2d885b307e2 0x6e42bb83250082 0x2a9c15640418b26)) (q (w 0x16bc28484450636 0x16ba024c30d07be 0x217a025c563157e 0x12612d82770092) (w 0x36418d8aa70531 0x1844077804b0092 0xc342de85b90b76 0x1d42c9804101be))) (q (q (w 0x27ea020c01104b6 0x1d6c3354049898e 0xfe4152404b8236 0x10c09e4051844a) (w 0x265a03ac1150236 0x3be16188111666 0x5843fa8c470fc9 0x16ba077cc6701de)) (q (w 0x3bc1db83f500a6 0x265a029c5a70022 0x67c16187ab188e 0x3bc2bb83b681df) (w 0x1d406680d900a6 0x2714338866500a2 0x442d381510492 0xc18340538632)))) (q (q (q (w 0x84c62881d481df 0x164c18985b318ea 0x102089c21b11f6 0x2143d2404180a6) (w 0x1ec05940538f76 0x1f0401c8804827b 0x6e60bf805682c3 0x2aa462d41d58082)) (q (w 0x7dc18981a283ef 0x95406982750932 0x64c05986790e72 0x46c08a804300ce) (w 0x311c47387e701b2 0x54416188250f56 0x1d2405580110492 0x1060ea80410632))) (q (q (w 0x24f457781cf0c31 0x11bc3f480ed0312 0x17f42e28421154e 0x9ec3fc825106fe) (w 0x15540dd8553103a 0x138422340418082 0x36409280250eb6 0x2ce50c83b680cf)) (q (w 0x115c069c19f0585 0x1f9a020c0110082 0x49606680d90092 0xa7416c81f10531) (w 0x209409281dd07ca 0x64e0a680ba824b 0x106020819f0249 0xec03f80e50125))))))) (q (q (q (q (q (q (w 0x10406940e59166 0x104400640418022 0x8c0ef817c801b 0x94421d858b14be) (w 0x25ac1fc82c081a7 0x15442a9891310de 0x34c1d081b70376 0x6cc17441258b4e)) (q (w 0x68e12887d5052e 0x68c17582710239 0x183c15a816b02de 0x476128843b09f6) (w 0x10e408e82bb0f7d 0xd745dc896a82d7 0x204c52b8a6102de 0xe841ce85510aa6))) (q (q (w 0x15c29d816b0a9e 0x94a092c439024a 0x2a6c16687a9064a 0x229c5578059019a) (w 0x11cc216858b098e 0x104092827b0bda 0x138c02540598372 0x62430780d907f2)) (q (w 0x15542a987e91226 0x12e12885a701a6 0x49602080590372 0x5ae2c582cd04a5) (w 0xdda0b7c0ad0f45 0xc8c230898f0472 0x5ac22483f507e2 0x1ee20c4c27b059a)))) (q (q (q (w 0x1040c480d902de 0x1a8436b82608347 0x21ec24c8bbf0d7a 0x13ec13d84cf14ba) (w 0x1640d181b88367 0x34c02b4059824a 0x1fe408e87f50a76 0x12c444541258872)) (q (w 0xd041b483f9042e 0xc8415f8733081a 0x33426382ff0116 0x17b400880530312) (w 0x10409287a5036a 0x69a045c0590f76 0x62402941258096 0x22c3f080d9024a))) (q (q (w 0x14e269804100b2 0xbc202cc08f04f5 0x2d9417e833505a6 0x22e3ad80b90622) (w 0x982092c45702a2 0x95427584fb14ba 0x1a6c03a80fd00d6 0x19c433286db0d1e)) (q (w 0x46c02186ab0d4e 0x5440448b39022a 0x1d4066804880eb 0x164092845705de) (w 0x440208053024a 0x24c0f780828093 0x1ec00680810462 0x1cc4066810911ce))))) (q (q (q (q (w 0x2cc02880750f46 0x49422b81510226 0x20e62d82b88103 0xbbc03a80d90765) (w 0x164024808108ae 0x1040298011024a 0x544269808a8093 0x9740e080e48103)) (q (w 0x1443318733007e 0x22e00880c1138a 0x19b408c808300d9 0x66404e86790cc6) (w 0x22c3fe853b0fea 0x1d406680d5019e 0xd4040815105de 0xd600880c11166))) (q (q (w 0x134c3f080d900e9 0x204019803505de 0x12402080530022 0x104008808100b2) (w 0xb4c175403580a6 0x1261288adf05b2 0x237c0eb830b05d5 0x8340248339066a)) (q (w 0x1261288adf02a2 0xea029c08f0ff1 0x287c23381010cce 0x6e202cc4730386) (w 0x77421d817d0b16 0xc6c06c8251107a 0x1eb43d3406d80b2 0x2c5c3de40818f3e)))) (q (q (q (w 0x20402b8085147e 0xf841e0897e8103 0x37c22488730b72 0x44040816b0286) (w 0x8644da408188ae 0x202042c0d90472 0x16418d80d900da 0x206164880680db)) (q (w 0x3a036c45700da 0xc7c18680070182 0x1b6008806d0117 0xf241d2861115ad) (w 0x9442ca851d07fe 0x16e4256409391ee 0xc4405c893f0656 0x24c0a6875a8167))) (q (q (w 0x128c059858b0ae2 0x1bcc0128bc70042 0x316c62486630dde 0x10ec4f5821f0112) (w 0xbf4102886d0faa 0x115c05c82510622 0x16541bb402180da 0x1704049c2df1716)) (q (w 0xc00080fd039e 0x1a6435586db0cca 0x37e05c80890d46 0x8e452984710a4d) (w 0x170412a866301cb 0x198434580df09d6 0x37e04480b90d56 0x39433c866b022d)))))) (q (q (q (q (q (w 0x9e42e0825502d2 0x2ce416c814d04ea 0x1b6c04940df81be 0x24e35186990d56) (w 0x1b422b802101bd 0x3f611e880281cb 0x1e8c23b810903cd 0x3f4089c4c1137a)) (q (w 0x39601080e5019a 0x8e408b80451369 0x224266809314e2 0x13ec03684570172) (w 0x44e0668112824b 0x49408980590fc5 0x10401a802101ca 0x136c36c87028043))) (q (q (w 0x184429183e312d6 0x165c189863d0b72 0x111421284da81cb 0x1aac01385950dea) (w 0xbf448c82330166 0x36407280b90622 0x1334049402786d6 0x37c27d80850127)) (q (w 0x8406c836b004e 0x1b422b80b901ca 0x882010c041006a 0xbf43f080b3049e) (w 0x22404940b396ce 0x6bc659409389f6 0x233c34c86d7085e 0x24c066809d167e)))) (q (q (q (w 0xec01f81950fea 0x1f8423d8b370b4a 0x4418f80b300a6 0x3c4157409d80da) (w 0x2ce08a811b0086 0x33c33180f51935 0x64c04180b301aa 0x1b404e80c10176)) (q (w 0x20e008831f00a6 0x39419b80c10325 0x1b404181430626 0x24a041c011063e) (w 0x9c07280df010a 0x20c003802781b2 0x1b4008802100a6 0x622010c041006a))) (q (q (w 0x2ccc02b80cd01a6 0xd622b882f0a76 0x474029cc470f69 0x10441780351036) (w 0xd601087f108ae 0xd4417804900a5 0xd601087f10082 0x8401a84d31001)) (q (w 0x134c02581a2806b 0xd421c872f0082 0x12e01082690042 0x12c02482ef00e9) (w 0x134c06c8021105e 0xafa01ac041006a 0x77c0114049836a 0xa4c52f843b05d6))))) (q (q (q (q (w 0x162c02487b504a2 0x1f2c5eb85a500ae 0x203c0158801105e 0x4c0bf86528047) (w 0x180c01183290097 0x1043f88011101e 0x15a011c021006a 0x10ec0be80390b16)) (q (w 0x20bc128883d03ba 0x1f2c21c872f01b2 0x110c0a18a4a80a7 0x180403180e102d6) (w 0x20bc3e580530f6a 0x10e4397847701b2 0x20bc0138011101e 0x10401a80230062))) (q (q (w 0x1c404840218042 0x714011ca090076 0x11449e4027801a 0x904062817913a2) (w 0x2f6a01ac7d50256 0xd40018bc70dca 0x80c120812b037e 0x182c04c87d504a2)) (q (w 0x8421c81bd0007 0xc0f680668083 0x182c04c87d50406 0x153c06187e8808b) (w 0xc022819080a7 0x8402080530406 0x8bc47a404180ee 0x11643a84cf028a)))) (q (q (q (w 0x10c08a86770639 0x8742718aab064e 0x71c2c9826d0aba 0x80c120860b008a) (w 0x5bc3f0404384f6 0x289c14840678f72 0x169c328834705a2 0x4426e861d0c06)) (q (w 0x4a43dd8733035a 0x10a4079821f0612 0x4040a3406d8b4e 0x11cc0a5803b0242) (w 0x1ec0fa813c80e3 0x15c03887bb0e66 0x3cc094830900da 0x6f4062803f043e))) (q (q (w 0x182c04c82d711aa 0x10406680d901aa 0x10406c836d0042 0x904108404180ee) (w 0x106269804080db 0x1c619480ff03f9 0x452020c0210082 0x76c0dc407593a2)) (q (w 0x94421d86ad0d56 0x1bda03dc2d711aa 0xb445938945143e 0x289402984730922) (w 0x187403d87f9145a 0x1040dc804300a7 0x11c08c40438042 0x11244c784e3009a)))))))) (q (q (q (q (q (q (q (w 0x19740b989c1038e 0x2aa455585610d26 0x25d44ac855d05ea 0x33c0dc860b0b16) (w 0x14c13d804301aa 0x19a020c0210082 0x1c4020404381b2 0xd2020c4d30042)) (q (w 0xd6101860b0132 0xd401281650005 0xe01080770faa 0x1eea012c1610fed) (w 0x9201ac7f300ca 0xc012c0570156 0x143f340038082 0xe43dc40058fee))) (q (q (w 0x1360cf8804808f 0x2cc404d842f032d 0x14e25d847b0216 0x169c026819f0009) (w 0xc06c8041004a 0xa340b185288007 0x4b400081cf0db6 0x16128843b051e)) (q (w 0x1a3433e80ef02e5 0x170436b86dd04ee 0xf8c11c87fb06ee 0x80c002826500da) (w 0x162c17a856112ea 0x960158046800b 0x1ef2002c0050371 0x3024173404785da)))) (q (q (q (w 0xac07e406584a2 0x1262d2804880cf 0x19c3f987bb0f4a 0xbd42b080650086) (w 0x354305858b12b2 0x840208005019e 0x8a417540438006 0x3f40238247026e)) (q (w 0x10c02b8035004a 0x180c001800501b2 0xe02080210022 0x319c0ca81fb1021) (w 0x5cc00e811701da 0x44437183090d1e 0x1243d540058c16 0x159c26c8004803b))) (q (q (w 0x80c0978279034a 0x67c00e40058482 0x1972012c12f003b 0x27c08b80f501e2) (w 0x1abc2da82270166 0x1aac353866114a2 0x6c60a8841181e 0x904101856111ba)) (q (w 0x5dc09c401b8c16 0x1401282d10fce 0x4bc26b84570036 0x4a002c011000e) (w 0x14496801b8ca6 0x115c30e8603009a 0x3ea002c5a70022 0x963de87a70362))))) (q (q (q (q (w 0x18c32780130f45 0xb8401280071396 0x1402b8011025e 0x308431d8078800b) (w 0x7400d40258022 0x941b680110c06 0x1406c861d009a 0x169c01080410006)) (q (w 0x32c15e81f28037 0x7600280d908ae 0x7cc02982a90f71 0x6c02b801d00ae) (w 0x8400280cd01b2 0x322002c0030082 0x302446a8315039e 0x94461080f7046e))) (q (q (w 0x73c1d1401b8c16 0x9943fd845b0b82 0xa2c3478b950d5a 0x1dbc2b086e3074a) (w 0x162c4ac82f50aba 0x1364305897509ae 0xc00281b90036 0xfbc48940038042)) (q (w 0x24942488c6d000b 0xac01c87e901b2 0x6e3e1854f0ff2 0x28b4248800509dd) (w 0x1fa423d80130c9e 0x1f0c403801b000e 0x10401080110006 0x36406d81588007)))) (q (q (q (w 0x159c37984d70942 0x289c0d2815b12b2 0xb6c305815711a2 0x14a002c32901fe) (w 0x1c1b68013819a 0x1bfc0a0401b8022 0x6c04482030d5a 0x55c19480ff000e)) (q (w 0xb6c46881a5078e 0xb94405401b8022 0x10400180050036 0x4f4398401b8042) (w 0x8d41c384830416 0xca407f80130fda 0x23440d283c709b2 0x14008800705b6))) (q (q (w 0x80c26b8892803b 0x91419480ff0112 0x23440d283c709b2 0x4f439a402585b6) (w 0x8d41c384830416 0x9406c801d1016 0x23440d284d9078e 0x1419480ff05b6)) (q (w 0x8400180410036 0x4242bf80be800b 0x1e8c23b801b8c02 0x4c00ec02f0fc2) (w 0xc00280d90022 0x8143d340138042 0x1fcc3f1804d188e 0x10406c8013100e)))))) (q (q (q (q (q (w 0x562009c0050006 0x273413c850902ae 0x36c101827b11e2 0x72012c2db107a) (w 0xca430e86030096 0x4c00280250022 0x1022008c0210006 0x443f987e3123a)) (q (w 0x840018041004a 0x8a001c013000a 0x67c3fb4005801a 0x460bf87b0801b) (w 0x27e2009c45b0261 0xc441e58249039a 0x3b411f401d8006 0x862c583111452))) (q (q (w 0x1e2011c0030301 0x74c05b40258b16 0xc216810d07d2 0x1ac2c5822a806b) (w 0x19743598917031a 0x2aac5548bbf0d36 0x27e452f8bcf09aa 0xc0ec849b0932)) (q (w 0x274c359822a8073 0x4cc05181d106c6 0x3cc01c84e709aa 0xcd44f58a0703b2) (w 0x2e445884cf03d6 0x55201cc1510622 0x78426e80418ca2 0xc04340438006)))) (q (q (q (w 0xfa44738027008f 0xc12540498006 0x136001827e8097 0xa0a031c00302f5) (w 0xc14040658006 0x1b6001827c80cf 0x3a2038c00301cd 0xc0b840778006)) (q (w 0x1ee00182f680f3 0x97a041c0030601 0xc17c40858006 0x2260018304810f) (w 0xe12048c0030699 0xc0af40938006 0x26e001839e8133 0xfa204ec003041d))) (q (q (w 0xc207409f8006 0x2ae00187148147 0x1232059c00303fd 0xc23c40b78006) (w 0x2fe00185208177 0x822061c0030b01 0xc2d640c58006 0x32e00189f48193)) (q (w 0xe52067c0030b9d 0xc2f240d38006 0x31e00180c681ab 0x17c206cc003023d) (w 0xc30f40db8006 0x38600182c681bf 0xe4a072c003050d 0xc06e40e78006))))) (q (q (q (q (w 0x3a600182c481bb 0x612071c00301c5 0xc02a40ef8006 0x3c600181e080ab) (w 0x5a07ac00302a5 0xc05340178006 0x3ee0018174814f 0x98a07ec0030459)) (q (w 0xc01640ff8006 0x560018014805b 0x722001c0030015 0xefc43a82d505ba) (w 0x38e071803a8017 0x8623b80210531 0x1c2432d81d106b1 0xf8c42f84db0e02))) (q (q (w 0x16e42dd86110a46 0x2fac31e89eb01e6 0x31d401b40f38b16 0x182c05580df122a) (w 0x2f45b140df8ad2 0x95c16a85d70d0a 0x20da05ec893074a 0x26409a4101932a)) (q (w 0x2fc23980348217 0x2fe0d383b3006b 0x4363f980350fc5 0x20c06a80bb0075) (w 0x13607a804c81ab 0x35203bc08300ee 0xa6c0c7805f02ba 0x29c042802d0462)))) (q (q (q (w 0x327c21b804480bf 0x93412440458ac2 0x544158830f003a 0x1fbc3d1801d8622) (w 0x35605f80350fd2 0x1e943ff87f90039 0x7608680bf01aa 0x743dc80350f75)) (q (w 0x1f9a06acc47003b 0xc240c180a90142 0x29c084829f0542 0x21405f860101aa) (w 0xc4c08240a1803a 0x23745b08a7509aa 0x17c400860b008a 0x5c0538077015e))) (q (q (w 0x1eec3f087f50fe6 0xa24042827b0142 0x760ca80bf003a 0x7a403e861701d5) (w 0x1160ca807b0342 0x212a03ec4990f2d 0x13ec0cc81b314ba 0x4203ec07d099e)) (q (w 0x4600e823b0072 0xadc1b288bf0215 0x3d403f8c3112c6 0x1bc05a803b01d2) (w 0x1cac3d5806f813e 0xe43d4805100fa 0x6542d380b902a2 0x1cd42d3806e80a3))))))) (q (q (q (q (q (q (w 0x3cc3d388051392 0x4402887a70622 0x112008c01d0172 0x1cb409e80050caa) (w 0x299c03a40058112 0x1b8c48b806900d6 0x140a784d5177e 0xacc24c849311ce)) (q (w 0x1ef404f84390936 0x3bc32e40458f86 0x29340f180d31556 0x146574860b11a2) (w 0x2aac4e881290cb9 0x1f2c47380051566 0x2ba43c680d100a2 0x1ef404f80450f7e))) (q (q (w 0x27aa037c1950f86 0x23440f1805101a6 0x239c00240518c16 0x1bc0a780510f96) (w 0x1ef404f87bf008a 0x443cf81950f86 0x18c1184005803a 0x42404f829f0076)) (q (w 0x540538601010a 0xea002c0050023 0x1fca022c0cf0126 0x143dd801d0072) (w 0x8c40578b0e8073 0x29c0168093008a 0x13540a483fc808b 0x126c52688dd1446)))) (q (q (q (w 0x5c26780450e5e 0x1fe43f980390f4a 0x10e400287bb0fea 0xd02002c195003a) (w 0x62a00ec0ab0246 0xe6078819d01f6 0x21c0d8864701f9 0xec07a806c80c7)) (q (w 0x19440d8801c80df 0x2b1a03ec01f01f6 0x1fe27d88c514ba 0x59c044c0c301fd) (w 0x13541fc825914ca 0x9c398814f187e 0x21c3f487e50146 0x1fc4473809f008e))) (q (q (w 0x1ba013c1950fda 0x191c013406f81d2 0x1fc404380f1003e 0x1f200fc005006a) (w 0x8e07880230156 0x3ec07a82670075 0x10a013c01501e2 0x1400f861d02fe)) (q (w 0x1f8c02c8022803f 0x194200fc005003e 0x10e078815502fe 0x1660d583e10995) (w 0x162028c49b00a1 0x163c2528a5f029e 0x2f9202cc58b011a 0x162c2678a1909aa))))) (q (q (q (q (w 0x1cdc408814f07f2 0x13ec02c407d832a 0x245c03486cc80b3 0x79455583a513d6) (w 0xfe42678a1909aa 0xca402c8739029e 0xfe439d405981e2 0x12403e80591436)) (q (w 0x5fc00c80870c3a 0x1ac0e880748033 0x2efc555891700d2 0x53c61f8ab309aa) (w 0x10c0cf801880b3 0x12a00cc01f000a 0x48c07d857b0cf6 0x1ec078864700c6))) (q (q (w 0x3740714063810e 0x53c559807e80d3 0x1bc39582ab007e 0xca404f8049033e) (w 0x1ec4043827b01e2 0x65405687a900c6 0x1260cf87aa807f 0x7c00c803f0085)) (q (w 0x10c0024019800a 0xd041f08c00807f 0x3cc52f83090356 0x201427d858b094a) (w 0x21c4038803033e 0x65407880631016 0x64002801f007e 0x9c034806c803f)))) (q (q (q (w 0x7c04a87a6804f 0x6600280f10032 0x3c407380230009 0x90c399401f800a) (w 0x1bc030801d00b2 0x191c06780470ffa 0x14405581550e5e 0x1fe43fa801f0fc2)) (q (w 0xca400c87f301e2 0x10200ec195000a 0x1e9407880e50b4e 0x11400c8005003a) (w 0x6600c801d0f4a 0x41c04b80fb0111 0x33c037800900f6 0x1ffc03180f1010e))) (q (q (w 0x4ec002803f0032 0x26c2004c4d3000b 0x760598019814e 0x1f2a00fc0a70051) (w 0x20da011c7c90182 0x1e2c419402981c2 0x206419f881a807f 0xbcc43e4041832a)) (q (w 0x72021c009000a 0x2140538077110e 0x2411d401d8012 0x17045b180ca808b) (w 0x1be42688a2100ba 0x10e407b84d7125e 0x21045138c15100e 0x200c02280050ac2)))))) (q (q (q (q (q (w 0x654021860b0012 0x10c00e87a68087 0x1c43e401d8012 0x24002801d0fc6) (w 0x2602a83d0800b 0x43c2e18bd912fd 0x80419b88d3052a 0xc4400284dd140e)) (q (w 0x76305893f07ce 0x62021c07100a5 0x1dc05988b300e6 0x1ea405b8045810a) (w 0x2c410a4047832a 0x121427d80d7145e 0x2f4005897f084a 0x1426e801d149a))) (q (q (w 0xccc43a855107ce 0xc4413589eb0c16 0x2c015802e8017 0x2a45e4400b800a) (w 0x10d408183cd018a 0x5401680bb0076 0x1ec0428601014e 0xac18d401d832a)) (q (w 0x2f0404e402d89ba 0x1804053801d02ba 0x1ff200ec7cb0f3e 0x20d4002817f050a) (w 0x6c3d8403b82fe 0x1ff423b803b0016 0xa8c002817f00ae 0x29b402d400b82fe)))) (q (q (q (w 0x9ac00580f70622 0xee02180048037 0x3c04580290045 0x3e003845709ba) (w 0x8e03b82cf00bd 0x1b403280f5059d 0xa600f80690192 0x63c167863f0099)) (q (w 0xa403480990032 0x11200cc085003e 0xfc00d87b1014e 0x2c41980070fda) (w 0x4ec0bf805702fe 0x6e03880668017 0x2c26e819f0041 0xa14002401f800a))) (q (q (w 0x49a00fc01f0f6a 0xb2c16a8037033e 0x15442c985910666 0x14015802f10ea) (w 0xc44305861d0b4e 0x7c0ca800b049a 0xac1a487a28043 0x30542c982d505ba)) (q (w 0x1ea447e82f5034a 0x2c2d3800504f6 0x8600f8021032a 0x1874329834b0009) (w 0x84194800b0b4e 0x31a416f401f803e 0x162c27d80a5094a 0x4400f40218016))))) (q (q (q (q (w 0x3cc00640118276 0x1426e80430fc2 0xc4400887f90016 0xa61ee81aa803f) (w 0x7e008801f0f49 0xcd4168893b00cd 0x2e0c150830901da 0x843fb85ff0152)) (q (w 0x1fe43fa880100f6 0x5c04282890022 0xae0ca801f014e 0x1f8400dc0830035) (w 0xb4416a82dd0692 0xbd40d28c150b26 0x7c05380850ff2 0x1fd4005802b0ac2))) (q (q (w 0x1ea2008c1950022 0x206c3df8303007a 0xbea00fc19509ba 0x1426e863d07c6) (w 0x1c72015c00b0b16 0x1ac4113802d030e 0xa42d9402d8d46 0x23142c5813f005a)) (q (w 0x2c25284fb0b1e 0xa340028011003e 0x297c35586f50056 0x20425284fb0b1e) (w 0x7c4b788c509ba 0x2c2c580050022 0x1ed407880c68053 0x44014802b8f3e)))) (q (q (q (w 0x444354029800a 0x19843458078805b 0xb401e89ec805f 0x4401580050052) (w 0x26c01c4029800a 0xa9c00e800301b2 0xa2400585a701b6 0x2a001c0a70c02)) (q (w 0x6a4412401d92ee 0x60c054801d10d6 0x4fc00f80290006 0x101a001c011000a) (w 0x2c2c587bf0f86 0x37c3f2401d832a 0xbd452f8317006a 0x162c4ba88130f52))) (q (q (w 0xc00e80f10016 0x26b200fc1950022 0x7c2b08a27126e 0x25d4184801d01e2) (w 0xb4001800b0022 0x2ac04f806e803b 0x67c408401f81e2 0x169c5a9801e8053)) (q (w 0x7600e80050016 0x7400880ad0f7d 0x9c435401f832a 0x6941688015014e) (w 0xbd42c5800b0ac2 0xc008801f0ac2 0x74144827b0016 0xbd42c5800c8023))))))))) (q (q (q (q (q (w 0x443fa85610ff2 0xe0ca80030016 0xc51483110025 0x14007800b0b16) (w 0x82006c6030006 0x180c020808f002e 0xc22b800d0066 0x180c0018005001e)) (q (w 0x4626c8002801b 0x156c5fa8a4902d9 0x13c2c985c104ae 0x135c5148b63052a) (w 0x3404780f713e6 0x104005801101f2 0xc44301800308ae 0x180c0018005001e))) (q (q (w 0x12c07d82308023 0x5c184833505a2 0x29c054800f1706 0x180c00280070146) (w 0xb0c0088033010a 0x360018457001a 0xbc2e080010b6d 0x2fbc2688a650a16)) (q (w 0xb5416e85510b26 0x158447a81a510ea 0x2c126860b0006 0x9340148311001a) (w 0x60ca800d0016 0x1400080430271 0x1f92000c00308ae 0xa240018007008e)))) (q (q (q (w 0x460ca8001001f 0x21045218a6510a9 0xc00685610c16 0x268401740138016) (w 0x20c06687e90236 0x4c0b3809100da 0xb4416a82dd1082 0x442b088f5034a)) (q (w 0xc003800b014e 0x400b800d0c16 0x204c01280288003 0x65400680030016) (w 0x172008c1950f52 0x137437c80cb09a2 0x210460a8005000e 0xc00685610c16))) (q (q (w 0x3c435c40078016 0x15443e189df0c7a 0x4e006860b0016 0x3dc26b892f000d) (w 0x2c2b081a50002 0x162c0248003001a 0x694168801305ea 0x3400580110ac2)) (q (w 0x65400780078002 0x29c042801a801f 0x24b40bb81ca8023 0x4c17a858b0022) (w 0x3c2b081a505a2 0xc30184570016 0x60038001001a 0x404111824d0015))))) (q (q (q (w 0xc22b87a10f66 0x1e09d803b0002 0x4040cd80090635 0xc00284dd0062) (w 0x26b400540058002 0x85c61183408013 0x1f2407882d10012 0x1400588190ac2)) (q (w 0x289c0ca8001000e 0x1400088190016 0x41118195000e 0x29c01140058276) (w 0x1fbc0808005010a 0xe00180010062 0x2c0018c230031 0x88c0008005014e))) (w 0x13b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u100 Z2042 100),(R u121 Z3041 121)⟩,⟨(R u78 Z287 78),Z1337,(R u100 Z2266 100),Z3445⟩,⟨(R u79 Z551 79),(R u78 Z1543 78),Z2541,Z3752⟩,⟨Z932,(R u100 Z1800 100),Z2797,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4150,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1197,Z2064,Z3178⟩,⟨Z371,Z1391,(R Z2351 u14 14),Z3506⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1585 79),Z2613,Z3866⟩,⟨Z985,(R u37 Z1880 37),(R Z2854 u127 127),Z4052⟩⟩,⟨⟨(R u1 Z89 1),Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3302⟩,⟨(R Z429 u137 137),(R u21 Z1452 21),(R u78 Z2371 78),Z3598⟩,⟨(R u79 Z762 79),(R Z1653 u80 80),(R u116 (R u100 Z2689 100) 116),Z3915⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R u57 Z2927 57),Z4072⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2206,Z3323⟩,⟨Z495,(R Z1521 u14 14),(R u47 Z2439 47),Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1749 100),Z2764,Z4009⟩,⟨(R u21 Z1084 21),(R u37 Z1961 37),(R u121 Z2944 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2046,Z3105⟩,⟨(R u78 Z293 78),Z1341,(R u47 (R u37 Z2290 37) 47),Z3473⟩,⟨(R u79 Z557 79),Z1553,Z2560,Z3757⟩,⟨Z956,Z1811,Z2806,Z4037⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4155,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1204 u20 20),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1422,(R Z2355 u14 14),Z3522⟩,⟨(R u79 Z656 79),Z1606,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩,⟨Z1026,(R u101 Z1890 101),Z2862,Z4057⟩⟩,⟨⟨(R u1 Z99 1),Z1230,Z2161,Z3306⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u78 Z2375 78),Z3608⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R Z1657 u80 80),(R u116 (R u100 Z2693 100) 116),Z3984⟩,⟨(R u85 Z1065 85),(R Z1931 u166 166),(R u121 Z2931 121),Z4076⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1280 121),(R Z2219 u111 111),Z3328⟩,⟨Z505,Z1527,Z2473,Z3670⟩,⟨Z900,(R u100 Z1753 100),Z2768,(R Z4017 u20 20)⟩,⟨(R u85 Z1107 85),(R u47 (R u37 Z1973 37) 47),(R u121 Z2976 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u100 Z2050 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z333,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3493⟩,⟨(R u12 Z570 12),(R u63 Z1560 63),(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨Z968,(R u100 Z1853 100),(R u63 Z2814 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4159,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1216,(R u121 Z2100 121),Z3208⟩,⟨(R Z403 u80 80),Z1429,Z2361,Z3546⟩,⟨(R u78 Z714 78),Z1620,(R u116 (R u100 Z2679 100) 116),Z3907⟩,⟨Z1036,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R Z113 u131 131),(R u57 Z1239 57),Z2167,(R Z3311 u127 127)⟩,⟨(R u12 Z463 12),Z1500,(R u47 Z2387 47),Z3639⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u121 Z2935 121),Z4086⟩⟩,⟨⟨(R u100 Z174 100),Z1305,Z2250,Z3357⟩,⟨(R u12 Z516 12),Z1533,(R (R Z2484 u80 80) u111 111),Z3697⟩,⟨(R Z904 u20 20),Z1782,Z2775,(R Z4023 u20 20)⟩,⟨(R u85 Z1112 85),Z2019,(R u121 Z2980 121),Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4145,Z35,Z35⟩,Z1190,(R u100 Z2054 100),(R u121 Z3150 121)⟩,⟨(R u79 Z344 79),Z1385,Z2340,Z3500⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2592,Z3823⟩,⟨Z979,(R u37 Z1873 37),Z2829,Z4046⟩⟩,⟨⟨(R u65 Z70 65),Z1220,Z2117,(R u63 (R u47 Z3227 47) 63)⟩,⟨(R u1 Z408 1),(R Z1444 u76 76),Z2367,Z3557⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u116 Z2684 116),Z3911⟩,⟨(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4068⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R u47 Z2181 47),Z3318⟩,⟨(R u12 Z475 12),Z1511,(R u63 (R u47 Z2399 47) 63),Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),Z1730,(R u101 (R u85 Z2742 85) 101),Z4003⟩,⟨(R u21 Z1078 21),Z1957,(R u121 Z2940 121),Z4094⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2257 100),Z3427⟩,⟨Z528,Z1539,Z2488,Z3742⟩,⟨Z924,(R (R Z1788 u33 33) u36 36),Z2793,(R Z4027 u20 20)⟩,⟨(R u21 Z1132 21),Z2031,(R u121 Z3028 121),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),(R u100 Z2043 100),Z3052⟩,⟨(R u78 Z288 78),Z1338,Z2276,Z3447⟩,⟨Z554,Z1544,Z2547,Z3753⟩,⟨Z936,(R u100 Z1801 100),Z2799,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1198,(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z372,Z1392,(R Z2352 u14 14),Z3517⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1587 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3868⟩,⟨Z1016,(R u37 Z1885 37),(R Z2856 u127 127),Z4054⟩⟩,⟨⟨(R u1 Z90 1),Z1226,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3303⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2372,Z3602⟩,⟨(R (R u79 Z771 79) u80 80),Z1654,(R u116 (R u100 Z2690 100) 116),Z3916⟩,⟨(R u85 Z1061 85),(R u37 Z1910 37),(R u57 Z2928 57),Z4073⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2211,Z3325⟩,⟨(R u78 Z502 78),(R Z1524 u14 14),(R u47 Z2444 47),Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1750 100),Z2765,Z4010⟩,⟨(R u21 Z1085 21),(R u47 (R u37 Z1969 37) 47),(R u121 Z2945 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4137,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),Z2047,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z296 u69 69),Z1352,(R u101 Z2307 101),Z3488⟩,⟨Z558,Z1554,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3765⟩,⟨(R Z957 u20 20),Z1817,(R u63 Z2811 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4156,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1205 u20 20),(R Z2086 u33 33),Z3205⟩,⟨Z382,Z1424,Z2356,Z3524⟩,⟨(R u78 Z702 78),Z1608,Z2646,Z3902⟩,⟨(R u116 Z1028 116),(R u101 Z1891 101),Z2863,Z4058⟩⟩,⟨⟨(R u1 Z102 1),Z1231,Z2164,Z3307⟩,⟨Z455,(R u85 Z1487 85),Z2376,Z3613⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R Z1658 u80 80),(R u116 Z2695 116),Z3986⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),(R u121 Z2932 121),Z4077⟩⟩,⟨⟨(R u12 Z152 12),Z1288,Z2220,Z3351⟩,⟨(R Z509 u76 76),(R u78 Z1529 78),Z2475,Z3689⟩,⟨Z901,(R u100 Z1754 100),Z2769,(R Z4018 u20 20)⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z2977 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),Z2051,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z334 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3495⟩,⟨(R u12 Z576 12),(R u63 Z1562 63),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨Z970,(R u116 (R u100 Z1858 100) 116),(R u63 Z2815 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4162,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,(R u121 Z2102 121),Z3209⟩,⟨(R Z404 u80 80),Z1431,(R u78 Z2362 78),Z3550⟩,⟨(R u78 Z717 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u116 Z2680 116),Z3908⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),Z2168,(R Z3312 u127 127)⟩,⟨Z469,Z1501,(R u63 (R u47 Z2388 47) 63),Z3641⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2937 121),Z4088⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3359⟩,⟨(R u12 Z520 12),(R u78 Z1536 78),(R (R Z2485 u80 80) u111 111),Z3701⟩,⟨(R Z906 u20 20),Z1785,Z2776,(R Z4024 u20 20)⟩,⟨Z1129,Z2020,(R u121 Z2981 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,(R u100 Z2055 100),(R Z3155 u127 127)⟩,⟨(R u79 Z346 79),Z1388,Z2341,Z3501⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1580,Z2594,Z3824⟩,⟨Z980,(R u37 Z1875 37),Z2842,Z4047⟩⟩,⟨⟨(R u65 Z71 65),Z1222,Z2122,(R u63 (R u47 Z3231 47) 63)⟩,⟨(R u1 Z414 1),(R Z1445 u76 76),(R u78 Z2368 78),Z3559⟩,⟨(R (R u78 Z721 78) u80 80),Z1634,(R u116 (R u100 Z2685 100) 116),Z3912⟩,⟨(R u21 Z1052 21),Z1905,(R u57 Z2924 57),Z4069⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1254 57),(R u47 Z2188 47),Z3319⟩,⟨Z479,Z1513,(R u47 (R Z2404 u15 15) 47),Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨(R u21 Z1080 21),Z1958,(R u121 Z2941 121),Z4096⟩⟩,⟨⟨(R u100 Z186 100),Z1331,(R u100 Z2260 100),Z3428⟩,⟨Z532,(R u78 Z1540 78),(R u57 Z2490 57),Z3746⟩,⟨Z926,(R u100 Z1796 100),Z2794,(R Z4028 u20 20)⟩,⟨(R u21 Z1133 21),(R Z2033 u36 36),(R u121 Z3029 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R u100 Z2044 100),Z3097⟩,⟨(R u78 Z290 78),Z1339,(R u47 (R u37 Z2278 37) 47),Z3449⟩,⟨(R u79 Z555 79),(R u78 Z1545 78),Z2548,Z3755⟩,⟨Z953,Z1809,Z2802,Z4034⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1202,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z373,Z1393,(R Z2353 u14 14),Z3519⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1591 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3899⟩,⟨(R u116 Z1022 116),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2858 u127 127),Z4055⟩⟩,⟨⟨(R u1 Z91 1),Z1227,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),(R u78 Z2373 78),Z3603⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1655 u80 80),(R u116 Z2691 116),(R Z3981 u20 20)⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4074⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R Z2217 u111 111),Z3326⟩,⟨(R u78 Z503 78),(R Z1525 u14 14),Z2450,Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1751 100),Z2766,Z4012⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R u121 Z2973 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R u100 Z2048 100),(R u57 Z3111 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1358,(R u101 Z2311 101),Z3489⟩,⟨(R Z562 u76 76),(R u63 Z1557 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3769⟩,⟨(R Z959 u20 20),(R u100 Z1846 100),Z2812,Z4040⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1213,(R u121 Z2093 121),Z3206⟩,⟨(R Z400 u80 80),Z1425,Z2358,Z3525⟩,⟨(R u78 Z705 78),Z1609,(R u116 (R u100 Z2676 100) 116),Z3903⟩,⟨Z1029,(R u101 Z1892 101),Z2875,Z4059⟩⟩,⟨⟨(R u1 Z103 1),Z1232,Z2165,Z3309⟩,⟨Z459,(R u85 Z1488 85),(R u47 Z2383 47),Z3632⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1692 65) 101),Z2700,Z3988⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R u121 Z2933 121),Z4082⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1293,(R Z2221 u111 111),Z3352⟩,⟨Z512,Z1530,(R Z2482 u111 111),Z3690⟩,⟨Z902,Z1756,Z2770,(R Z4019 u20 20)⟩,⟨(R u85 Z1109 85),(R Z2009 u111 111),(R u121 Z2978 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2052,(R u121 Z3137 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3496⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u63 Z1566 63),(R u116 Z2579 116),Z3817⟩,⟨Z971,(R u116 (R u100 Z1861 100) 116),(R u63 Z2823 63),Z4044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4163,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,(R u121 Z2106 121),Z3210⟩,⟨(R Z405 u80 80),Z1433,(R u78 Z2365 78),Z3551⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u116 (R u100 Z2681 100) 116),Z3909⟩,⟨(R u21 Z1046 21),(R u101 Z1898 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),Z2169,(R Z3315 u127 127)⟩,⟨(R u12 Z473 12),Z1504,(R u63 (R u47 Z2390 47) 63),Z3642⟩,⟨(R (R Z801 u14 14) u15 15),Z1712,(R u37 (R u21 Z2720 21) 37),Z4000⟩,⟨Z1076,(R u101 Z1940 101),(R u121 Z2938 121),Z4090⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3390⟩,⟨(R u12 Z521 12),Z1537,(R (R Z2486 u80 80) u111 111),Z3703⟩,⟨Z920,(R (R Z1786 u33 33) u36 36),Z2777,(R Z4025 u20 20)⟩,⟨(R u21 Z1130 21),Z2025,(R u121 Z2982 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1192,(R u100 Z2056 100),Z3158⟩,⟨Z353,Z1389,Z2343,Z3503⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1582 79),Z2607,Z3825⟩,⟨Z981,(R u37 Z1876 37),Z2851,Z4048⟩⟩,⟨⟨Z87,Z1223,Z2126,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R Z1446 u76 76),Z2369,Z3560⟩,⟨(R (R u78 Z723 78) u80 80),Z1641,(R u116 Z2686 116),Z3913⟩,⟨(R u21 Z1057 21),(R u37 Z1906 37),(R u57 Z2925 57),Z4070⟩⟩,⟨⟨(R u65 Z127 65),Z1256,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u78 Z491 78),Z1515,Z2435,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1734 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),Z4007⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2942 121),Z4098⟩⟩,⟨⟨(R Z188 u76 76),Z1335,Z2261,Z3430⟩,⟨(R Z538 u15 15),Z1541,(R Z2511 u33 33),Z3747⟩,⟨Z927,(R u100 Z1797 100),Z2795,(R Z4029 u20 20)⟩,⟨(R u21 Z1140 21),(R Z2034 u36 36),(R u121 Z3039 121),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4135,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z1154 u151 151),Z2045,Z3101⟩,⟨(R u78 Z291 78),Z1340,(R u47 (R u37 Z2287 37) 47),Z3469⟩,⟨(R u79 Z556 79),(R u78 Z1546 78),Z2551,Z3756⟩,⟨Z954,Z1810,Z2803,Z4035⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1203 u20 20),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z376 u136 136),Z1421,(R Z2354 u14 14),Z3521⟩,⟨(R u78 Z651 78),(R u79 Z1596 79),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u116 Z1024 116),(R u101 Z1889 101),Z2859,Z4056⟩⟩,⟨⟨(R u1 Z92 1),Z1228,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3305⟩,⟨(R u65 Z441 65),(R u21 Z1461 21),(R u78 Z2374 78),Z3604⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R Z1656 u80 80),(R u116 (R u100 Z2692 100) 116),(R Z3982 u20 20)⟩,⟨(R u85 Z1064 85),(R u37 Z1913 37),(R u121 Z2930 121),Z4075⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R Z2218 u111 111),Z3327⟩,⟨(R u78 Z504 78),(R Z1526 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z883,(R u100 Z1752 100),Z2767,Z4014⟩,⟨(R u85 Z1106 85),(R u47 (R u37 Z1972 37) 47),(R u121 Z2975 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),(R u100 Z2049 100),(R u57 Z3112 57)⟩,⟨(R u79 Z331 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2325 u111 111),Z3491⟩,⟨(R u12 Z566 12),Z1558,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3773⟩,⟨Z967,(R u116 (R u100 Z1850 100) 116),Z2813,Z4041⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,(R u121 Z2096 121),Z3207⟩,⟨(R Z401 u80 80),Z1427,(R u78 Z2359 78),Z3545⟩,⟨(R u78 Z706 78),Z1614,(R u116 Z2677 116),Z3905⟩,⟨(R u116 Z1033 116),(R u101 Z1894 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2166,Z3310⟩,⟨(R u12 Z462 12),Z1496,(R u63 (R u47 Z2385 47) 63),Z3635⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u121 Z2934 121),Z4084⟩⟩,⟨⟨Z173,Z1296,(R Z2222 u111 111),Z3353⟩,⟨(R u12 Z515 12),(R u78 Z1532 78),(R (R Z2483 u80 80) u111 111),Z3694⟩,⟨Z903,Z1765,Z2771,(R Z4021 u20 20)⟩,⟨(R u85 Z1111 85),Z2011,(R u121 Z2979 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4144,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,Z2053,(R u121 Z3138 121)⟩,⟨(R u79 Z343 79),Z1377,Z2335,Z3498⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u63 Z1571 63),(R u116 Z2580 116),Z3820⟩,⟨Z972,(R u100 Z1866 100),(R u63 Z2824 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4165,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1219,(R u121 Z2109 121),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z406,Z1435,Z2366,Z3555⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u116 (R u100 Z2683 100) 116),Z3910⟩,⟨(R u21 Z1048 21),(R u101 Z1901 101),Z2909,Z4066⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),Z2170,Z3317⟩,⟨(R u12 Z474 12),Z1507,(R u63 (R u47 Z2394 47) 63),Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,(R u101 (R u85 Z2736 85) 101),Z4002⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2939 121),Z4093⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2254 100),Z3425⟩,⟨(R u12 Z522 12),(R u78 Z1538 78),(R Z2487 u80 80),Z3706⟩,⟨Z923,(R (R Z1787 u33 33) u36 36),Z2778,(R Z4026 u20 20)⟩,⟨(R u21 Z1131 21),Z2026,Z2998,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,Z2057,Z3166⟩,⟨Z370,Z1390,Z2346,Z3505⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1584,Z2610,Z3854⟩,⟨Z982,(R u37 Z1879 37),(R Z2853 u127 127),Z4050⟩⟩,⟨⟨Z88,Z1224,Z2135,Z3301⟩,⟨(R u1 Z421 1),(R u21 Z1449 21),(R u78 Z2370 78),Z3561⟩,⟨(R u79 Z761 79),Z1647,(R u116 (R u100 Z2687 100) 116),Z3914⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u57 Z2926 57),Z4071⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2200,Z3322⟩,⟨(R u78 Z492 78),Z1518,(R u47 Z2437 47),Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1735 u33 33) u36 36),Z2753,Z4008⟩,⟨(R u21 Z1083 21),(R u47 (R u37 Z1960 37) 47),(R u121 Z2943 121),Z4100⟩⟩,⟨⟨(R u78 Z284 78),Z1336,(R u100 Z2263 100),Z3443⟩,⟨(R u79 Z550 79),(R u78 Z1542 78),Z2537,Z3749⟩,⟨Z929,(R u100 Z1799 100),Z2796,(R Z4030 u20 20)⟩,⟨(R u21 Z1141 21),(R Z2036 u36 36),(R u121 Z3040 121),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
