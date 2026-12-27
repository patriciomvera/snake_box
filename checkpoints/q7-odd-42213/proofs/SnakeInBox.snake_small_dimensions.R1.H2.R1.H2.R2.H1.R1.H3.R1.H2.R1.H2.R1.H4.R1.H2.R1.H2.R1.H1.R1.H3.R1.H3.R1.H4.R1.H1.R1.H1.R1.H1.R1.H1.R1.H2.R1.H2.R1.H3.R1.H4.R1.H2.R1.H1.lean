import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2632530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874390) (lf 57349) (lf 57349)) (lf 12684992677) (lf 1080987069898653840) (lf 68727664902204)) (node (lf 84122371432581) (lf 32988906012692) (lf 53332690051153) (lf 3211553)) (node (lf 10268893331) (lf 1564847) (lf 1080992019110461608) (lf 3195235)) (node (lf 6641602578041397330052) (lf 1794255) (lf 62129856716849) (lf 1925283))) (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 4058562945784431820814) (lf 52232641470535) (lf 9445881521099734106334)) (node (lf 13892722831) (lf 1482905) (lf 1859683) (lf 3260715)) (node (lf 14563877001) (lf 811075) (lf 62129722662957) (lf 3219847)) (node (lf 783718705347707014) (lf 13758931085) (lf 9445818464107209818288) (lf 136350717116456))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 8255152219) (lf 141304224751857)) (node (lf 1543675923) (lf 12819341499) (lf 1062977070778040516) (lf 3178821)) (node (lf 122056126677134) (lf 47834058006599) (lf 130307497500845) (lf 139647641436176)) (node (lf 15637749897) (lf 14027448463) (lf 2056371) (lf 589891))) (node (node (lf 40133852209159) (lf 16174686377) (lf 69825498701911) (lf 3293443)) (node (lf 1220755) (lf 12685058221) (lf 9076870068535266394310) (lf 3178833)) (node (lf 1351717) (lf 360328107062231048) (lf 140203907735783) (lf 138548666662936)) (node (lf 1433763) (lf 53331750363153) (lf 8389615707) (lf 16912449603)))) (node (node (node (node (lf 286739) (lf 16643981398) (lf 286739) (lf 286739)) (lf 15906349229) (lf 6107586579) (lf 1153060609606910140)) (node (lf 1155085) (lf 12685058197) (lf 53332622934096) (lf 3326241)) (node (lf 18143619768341) (lf 17114325167) (lf 1925227) (lf 3178861)) (node (lf 1368103) (lf 1053962173398220994) (lf 62129789599792) (lf 17046986878))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 927837190414786694) (lf 2039977) (lf 1876069) (lf 3211569)) (node (lf 1269907) (lf 1859779) (lf 68726792429645) (lf 98965710602256)) (node (lf 26940786663433) (lf 5436465223) (lf 1007699) (lf 13087703092))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 4501428942933745877018) (lf 17249050865)) (node (lf 5570224147) (lf 16845856923) (lf 1062977070777794724) (lf 3342661)) (node (lf 999903581216882830) (lf 56629748359175) (lf 9298226494919463764140) (lf 98966247473176)) (node (lf 483373) (lf 16040845519) (lf 1126035161941164210) (lf 15033172035))) (node (node (lf 22541666164741) (lf 434227) (lf 12913153249393756520526) (lf 3211529)) (node (lf 12147957909) (lf 16980091053) (lf 9076870068535266164902) (lf 3277139)) (node (lf 55528894308389) (lf 647245) (lf 140203907735727) (lf 12080021539)) (node (lf 1053944579064430754) (lf 101553901283135817486237712) (lf 17114833147) (lf 704584)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 14564352197) (lf 2089087)) (node (lf 11610988677) (lf 4228276247) (lf 123710025179345) (lf 3309861)) (node (lf 17593863946260) (lf 1548465) (lf 1007723) (lf 3211631)) (node (lf 6912548903) (lf 7315529805) (lf 141303419347177) (lf 11274879016))) (node (node (node (lf 13221601413) (lf 131956831289446) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 16711950553) (lf 141304359002337)) (node (lf 2951695233922430500872) (lf 1531963) (lf 59380406698052) (lf 3244349)) (node (lf 12684845197) (lf 55530236715013) (lf 110016824868412175078228012) (lf 9664380944)) (node (lf 26391030841352) (lf 7449731143) (lf 679987) (lf 125356405981236))) (node (node (node (lf 13355835527) (lf 139654620758136) (lf 13355835527) (lf 13355835527)) (lf 132503030849681) (lf 68725987057755) (lf 17249018081)) (node (lf 10403111059) (lf 68723570810925) (lf 56631493189671) (lf 3293511)) (node (lf 303139) (lf 98531217785703672605851654) (lf 62129856897071) (lf 10201251864)) (node (lf 876591) (lf 53331750412361) (lf 2039929) (lf 15436636262))) (node (node (lf 40133852274697) (lf 417811) (lf 15101321435) (lf 3227925)) (node (lf 1677910035) (lf 16980091061) (lf 128108608659625) (lf 3277149)) (node (lf 55528894275589) (lf 876623) (lf 131407143362735) (lf 589859)) (node (lf 7315267629) (lf 132506252353741) (lf 17114816699) (lf 876616)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 14497235092) (lf 69827176546398)) (node (lf 1216014783430647814) (lf 4161159190) (lf 140752589668568) (lf 3326247)) (node (lf 10268893333) (lf 1597507) (lf 2056427) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 132506789224625) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 16107044971) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 136354476007576) (lf 17249067257)) (node (lf 936845489248256140) (lf 8254890043) (lf 130307766132933) (lf 3277119)) (node (lf 12617728140) (lf 13758931077) (lf 139104396091597) (lf 15771762704)) (node (lf 128104984289447) (lf 4058707078566841466894) (lf 2023635) (lf 131953475846196))) (node (node (lf 7305658333200028598407) (lf 11879686289) (lf 1826911) (lf 3187075)) (node (lf 1243006692703223812) (lf 1548475) (lf 56631426072614) (lf 3244363)) (node (lf 1351843) (lf 44535120453701) (lf 69826438291503) (lf 10201423896)) (node (lf 1433773) (lf 62127843418185) (lf 16712016089) (lf 16107044931))) (node (node (lf 79791760533807327459983364) (lf 33538661834773) (lf 17114587355) (lf 3195163)) (node (lf 5838675991) (lf 8523341871) (lf 136905372803301) (lf 3277151)) (node (lf 125906229469349) (lf 1679555) (lf 9372026984762365821102) (lf 15033720928)) (node (lf 11879686309) (lf 1080987069898670284) (lf 68727732019261) (lf 16912449608))))) (node (node (node (node (node (lf 155653) (lf 876630) (lf 155653) (lf 155653)) (lf 11611185293) (lf 1728595) (lf 68727664771132)) (node (lf 92918464454789) (lf 29140413874196) (lf 53332690051105) (lf 3244321)) (node (lf 10268893319) (lf 17114325167) (lf 1117020816129425576) (lf 3228003)) (node (lf 8412526040113757855906) (lf 1925327) (lf 62129722499121) (lf 16107462768))) (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 52232641470487) (lf 9445881521099734106302)) (node (lf 11745222791) (lf 2039989) (lf 6913040483) (lf 3309867)) (node (lf 972861642219094152) (lf 1614019) (lf 68727060930637) (lf 83572547584016)) (node (lf 1384489) (lf 15906480269) (lf 9445818464106941382832) (lf 138549740404776))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 6241869851) (lf 141304224751841)) (node (lf 1812111379) (lf 12685107379) (lf 1062977070778040484) (lf 3195205)) (node (lf 122058542629014) (lf 56630151028807) (lf 139104127393965) (lf 10200834072)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1859795) (lf 1597512))) (node (node (lf 40134925950983) (lf 132503030800529) (lf 69825498701903) (lf 3326211)) (node (lf 10268876933) (lf 1548469) (lf 9076870068535266394278) (lf 3342673)) (node (lf 29140078370853) (lf 40136872591368) (lf 132507192058063) (lf 139648178307096)) (node (lf 1532079) (lf 62127843385361) (lf 8389615675) (lf 16913031292)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449622) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 12470404365078690807826) (lf 140754468946108)) (node (lf 9731940485) (lf 12148056213) (lf 53332622934048) (lf 3178789)) (node (lf 13745439023113) (lf 1564861) (lf 893035) (lf 3309933)) (node (lf 3154452519) (lf 1679437) (lf 62129655382064) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 1187857) (lf 2039961) (lf 59930162520101) (lf 3260721)) (node (lf 1532059) (lf 1613893) (lf 68726792429613) (lf 9664225296)) (node (lf 26940786647049) (lf 6376005711) (lf 1007667) (lf 12080185396))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 14967070875) (lf 17249050849)) (node (lf 3025491222364862709779) (lf 9224227824150620029082) (lf 1892455) (lf 3162439)) (node (lf 53328528744465) (lf 56630687948871) (lf 1957999) (lf 10201096216)) (node (lf 876589) (lf 16040714383) (lf 17114800375) (lf 15033983072))) (node (node (lf 40133852209157) (lf 3959857203) (lf 12913288357932669026382) (lf 3326217)) (node (lf 1220741) (lf 2072765) (lf 9076870067985174806694) (lf 3342675)) (node (lf 55528088969221) (lf 630851) (lf 132507191861423) (lf 12080930868)) (node (lf 1417261) (lf 132506252353743) (lf 16980599003) (lf 15033172040)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 14161584277) (lf 69827243663455)) (node (lf 13758472325) (lf 3422871575) (lf 141302345490649) (lf 3211559)) (node (lf 13745371906056) (lf 2105533) (lf 1941739) (lf 3244399)) (node (lf 56627600613383) (lf 6241755205) (lf 132507057856721) (lf 11274993704))) (node (node (node (lf 11074183301) (lf 136354877866086) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 15101272217) (lf 17249067261)) (node (lf 97316511015053) (lf 4228358203) (lf 59380406698020) (lf 3162431)) (node (lf 103364428988556) (lf 11953832472922519257092) (lf 139104396091621) (lf 123154966773776)) (node (lf 26391030824968) (lf 5302181903) (lf 67076786634802) (lf 126455917625396))) (node (node (node (lf 11208417415) (lf 139654889193596) (lf 11208417415) (lf 11208417415)) (lf 11879686313) (lf 68725987057741) (lf 17248952545)) (node (lf 1220629) (lf 1423171021246464044) (lf 61029808136231) (lf 3342663)) (node (lf 319523) (lf 98531217821735768159698950) (lf 69826572574799) (lf 123155503644696)) (node (lf 483363) (lf 62127843434569) (lf 16712130777) (lf 1925187))) (node (node (lf 40134926016521) (lf 12550840499) (lf 140202833862863) (lf 3277077)) (node (lf 47830433718291) (lf 16980091053) (lf 136905372803303) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 876635) (lf 140203773255855) (lf 1335368)) (node (lf 4094009381) (lf 123709085556881) (lf 16846119099) (lf 1925192)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 118761350267028) (lf 69827176546366)) (node (lf 9731956871) (lf 3355754518) (lf 140752589668560) (lf 3162411)) (node (lf 14563877015) (lf 565315) (lf 1941613) (lf 3342703)) (node (lf 127005338443943) (lf 15906513101) (lf 9445818464107210014928) (lf 11275165736))) (node (node (node (lf 1543577607) (lf 16108052592) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 1794139) (lf 141304358904033)) (node (lf 936845489248256136) (lf 4228341811) (lf 130307766132901) (lf 3309887)) (node (lf 12617678988) (lf 15369543813) (lf 139104396091565) (lf 131951059927056)) (node (lf 11879653541) (lf 14027448519) (lf 2023603) (lf 136351522422836))) (node (node (lf 1122313) (lf 16174686381) (lf 53332690034775) (lf 3195139)) (node (lf 1243022085866012676) (lf 16980091067) (lf 60480052314150) (lf 3260747)) (node (lf 1368227) (lf 44535120453641) (lf 110620845065368920025317422) (lf 15771828248)) (node (lf 1417379) (lf 44535388905489) (lf 1153058410315186392) (lf 16107724912))) (node (node (lf 79791760605864921497911300) (lf 29140480991253) (lf 17114587343) (lf 3244315)) (node (lf 5838659603) (lf 1432213954964701230) (lf 132506789388457) (lf 3293535)) (node (lf 125905424130181) (lf 1794253) (lf 1974385) (lf 15302156388)) (node (lf 12685025453) (lf 1008921229322190992) (lf 68727731888189) (lf 17046683720))))) (node (node (node (node (node (lf 286725) (lf 1925206) (lf 286725) (lf 286725)) (lf 15906218149) (lf 6107619411) (lf 68726725247036)) (node (lf 684626317392527492) (lf 32988905898004) (lf 53332689952801) (lf 3277089)) (node (lf 83573018345606) (lf 2089151) (lf 1117024664621465768) (lf 3309923)) (node (lf 8412490009117514285188) (lf 1794243) (lf 62129789829200) (lf 16644333688))) (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 47834326425623) (lf 9445881521099733975230)) (node (lf 13892706439) (lf 16711590057) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 155037179535378) (lf 1630403) (lf 68727060930605) (lf 10939924496)) (node (lf 26940786663461) (lf 1062963875027648652) (lf 9445818463007429755056) (lf 139649252048936))) (node (node (node (lf 4765048839) (lf 17046683755) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126800) (lf 6376087635) (lf 17249050873)) (node (lf 5570207763) (lf 12819325083) (lf 1044961022799544484) (lf 3227973)) (node (lf 122058542629006) (lf 56630687899719) (lf 8855504637150434525356) (lf 10939990040)) (node (lf 385069) (lf 16040714439) (lf 1859763) (lf 704579))) (node (node (lf 22541129293829) (lf 16174686353) (lf 69825364451415) (lf 3350935)) (node (lf 1253525) (lf 16980091061) (lf 8781695141208057757862) (lf 3162451)) (node (lf 55528357437477) (lf 43985364631560) (lf 132507192058031) (lf 11274616867)) (node (lf 1925295) (lf 62128917192721) (lf 8523833435) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 17046683734) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 1794259) (lf 139105000063164)) (node (lf 11611021453) (lf 846776247694688404) (lf 53332622835744) (lf 3195173)) (node (lf 18143619768329) (lf 1564849) (lf 909419) (lf 3342701)) (node (lf 56628003282983) (lf 5436448837) (lf 132507192107217) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 15435915366) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 47834259308566) (lf 141304359002361)) (node (lf 26940249612297) (lf 16711491737) (lf 55531981545509) (lf 3309873)) (node (lf 1794203) (lf 55530505183301) (lf 110016382146554406048989228) (lf 13087408144)) (node (lf 26391030841380) (lf 7449747535) (lf 811091) (lf 12080300084))) (node (node (node (lf 10134610055) (lf 139654083887216) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 14698569883) (lf 141303956250849)) (node (lf 10134659219) (lf 1548349) (lf 61029808365639) (lf 3211591)) (node (lf 158331889188880) (lf 56630687883271) (lf 69826572574823) (lf 13087473688)) (node (lf 385059) (lf 8781650092566125265038) (lf 16712130791) (lf 15302418532))) (node (node (lf 40134925950981) (lf 3557187603) (lf 12913288357382577635406) (lf 3211535)) (node (lf 1482901) (lf 12685058221) (lf 132506789404901) (lf 3178845)) (node (lf 29140078338053) (lf 876621) (lf 140203773452495) (lf 1335363)) (node (lf 3288703013) (lf 123709085573265) (lf 16980598971) (lf 15301640264)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 14564237461) (lf 69827243532351)) (node (lf 13758734477) (lf 4228177943) (lf 141302345441489) (lf 3227943)) (node (lf 17593863946248) (lf 2105521) (lf 1958123) (lf 3260783)) (node (lf 6912598055) (lf 7315497029) (lf 132507057856689) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 138553901154406) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 16711884953) (lf 141304358969585)) (node (lf 792713258540826760) (lf 4094124083) (lf 55531914428452) (lf 3211583)) (node (lf 10335977612) (lf 11953940561512599404548) (lf 132507057823949) (lf 126453501706256)) (node (lf 11342766245) (lf 7449862223) (lf 2056439) (lf 12080472116))) (node (node (lf 13355901063) (lf 97318390276241) (lf 1567305453124927564) (lf 9482770506747171700960)) (node (lf 29138736029715) (lf 1423205656064114732) (lf 60480052543558) (lf 3162443)) (node (lf 417827) (lf 127007486173319) (lf 69826572574767) (lf 125354526933016)) (node (lf 876603) (lf 62128917192783) (lf 17249018089) (lf 1597547))) (node (node (lf 40134926082057) (lf 837768498751226002) (lf 15101321423) (lf 3211543)) (node (lf 1677910023) (lf 1564735) (lf 132506789404841) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 12175328519692063703106) (lf 9372026984762366017742) (lf 704547)) (node (lf 7315234853) (lf 132505178579089) (lf 2072701) (lf 16107044936)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 14094467220) (lf 69827176415294)) (node (lf 113809185431687) (lf 4161060886) (lf 1153045214564909264) (lf 3195179)) (node (lf 10268876937) (lf 581699) (lf 68727060930661) (lf 3252619)) (node (lf 127004935774343) (lf 14027432077) (lf 9445818464107210014896) (lf 15771959336))) (node (node (node (lf 2617319431) (lf 16643981419) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 6376104027) (lf 17249067249)) (node (lf 936845489248239752) (lf 4228341787) (lf 128108474179749) (lf 3326271)) (node (lf 12819062927) (lf 1026932878448541828) (lf 139104127590605) (lf 136349106503696)) (node (lf 15637749925) (lf 14966989007) (lf 2056419) (lf 138550545711156))) (node (node (lf 40133315338247) (lf 132503030833297) (lf 69825498701915) (lf 3227907)) (node (lf 10268876947) (lf 139100906021045) (lf 128108608413863) (lf 3293515)) (node (lf 1466531) (lf 44535120437257) (lf 110621361578709332567638062) (lf 131951596797976)) (node (lf 1532077) (lf 62128917192781) (lf 2056315) (lf 16643981379))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 1144037465621479630) (lf 3326235)) (node (lf 5838659591) (lf 1564859) (lf 136904835899561) (lf 3318163)) (node (lf 125906229502117) (lf 1925325) (lf 62129856946257) (lf 15436374118)) (node (lf 11879686285) (lf 1080978823360118928) (lf 68726792364093) (lf 15033172054))))) (node (node (node (node (node (lf 155655) (lf 16107044950) (lf 155655) (lf 155655)) (lf 12684992653) (lf 5839151123) (lf 140754468946156)) (node (lf 756688309476966532) (lf 12685058213) (lf 53332555735073) (lf 3293473)) (node (lf 1253401) (lf 17114325179) (lf 1117024664621449384) (lf 3342691)) (node (lf 8412526037914533249156) (lf 1925339) (lf 62129789829168) (lf 16912769148))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 13892968591) (lf 1384601) (lf 15504023779) (lf 3178801)) (node (lf 155037179789339) (lf 1728707) (lf 62129722466349) (lf 92368640737296)) (node (lf 22542605918217) (lf 1695823) (lf 1007715) (lf 12080144436))) (node (node (node (lf 10134560903) (lf 17047576702) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 6376087579) (lf 141304224686305)) (node (lf 3422740499) (lf 12550824091) (lf 1062975421309026468) (lf 3293509)) (node (lf 122058542596238) (lf 47833655336967) (lf 9298240007368015970476) (lf 92369177608216)) (node (lf 368675) (lf 13893165199) (lf 1728691) (lf 1597526))) (node (node (lf 40133315338245) (lf 1466419) (lf 69825364418639) (lf 3178761)) (node (lf 10268876933) (lf 1548461) (lf 9076843046387410583718) (lf 3227987)) (node (lf 29139809902597) (lf 43985364615176) (lf 140203907735759) (lf 11275624488)) (node (lf 1925307) (lf 101553310987325458780586000) (lf 8523833403) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 1728659) (lf 140754468831420)) (node (lf 13758505101) (lf 4228276263) (lf 53332488618016) (lf 3227941)) (node (lf 18143619751945) (lf 2105535) (lf 876643) (lf 3162479)) (node (lf 2751782919) (lf 6241787981) (lf 132507192107185) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 15772467302) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 51682885550102) (lf 141304359002353)) (node (lf 44533509529617) (lf 136351522816152) (lf 59930162274341) (lf 3178813)) (node (lf 14698373275) (lf 42336097181701) (lf 110016824881924623630434348) (lf 9664266256)) (node (lf 22542538801160) (lf 6375989319) (lf 811059) (lf 123157382692916))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 16174686383) (lf 1126021967331868826) (lf 17249018097)) (node (lf 10403094675) (lf 68723570860085) (lf 61029808365607) (lf 3227975)) (node (lf 158336117121040) (lf 98530627489893313900199942) (lf 62129856897103) (lf 10201137176)) (node (lf 483375) (lf 1712209) (lf 17114783975) (lf 15435874371))) (node (node (lf 22541666230281) (lf 483379) (lf 140202833862875) (lf 3178773)) (node (lf 1237015) (lf 139100905971885) (lf 136904835916005) (lf 3195229)) (node (lf 55528894341157) (lf 745551) (lf 140203773452463) (lf 1597603)) (node (lf 4094042157) (lf 132505178595473) (lf 17114816731) (lf 15435874376)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 14497235140) (lf 69826438225983)) (node (lf 918828891648401540) (lf 4161159206) (lf 123709958062288) (lf 3309863)) (node (lf 17593863929864) (lf 140750240579760) (lf 1925347) (lf 3285391)) (node (lf 6912532487) (lf 7315628109) (lf 132507057660081) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 136904298930329) (lf 141304358969569)) (node (lf 936828446616682632) (lf 4094124059) (lf 59380406452260) (lf 3244351)) (node (lf 12617728148) (lf 15369609413) (lf 132507057823917) (lf 9664552976)) (node (lf 11879653543) (lf 7449731087) (lf 2023651) (lf 15772057652))) (node (node (lf 13356032135) (lf 132503030833321) (lf 1567320846287716428) (lf 3162371)) (node (lf 29138736029701) (lf 12685107381) (lf 60480052543526) (lf 3195211)) (node (lf 811043) (lf 113263053914246) (lf 69826438291535) (lf 126454038577176)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 17249018073) (lf 1925315))) (node (node (lf 79790579942186610048679940) (lf 1482805) (lf 17114603743) (lf 3227927)) (node (lf 47830433718279) (lf 8523341883) (lf 136904835915945) (lf 3211615)) (node (lf 125905692598437) (lf 1695949) (lf 8855513644349823500462) (lf 1335382)) (node (lf 7315365933) (lf 132506252353681) (lf 68727732019293) (lf 16643981384)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 14497120404) (lf 69826371108926)) (node (lf 11745239183) (lf 1482921) (lf 140752589619408) (lf 3244331)) (node (lf 14563877013) (lf 680003) (lf 62129722662989) (lf 3187075)) (node (lf 127005338427527) (lf 15906480325) (lf 8892402629997261095088) (lf 131952670539816))) (node (node (node (lf 4764803079) (lf 16644923512) (lf 4764803079) (lf 4764803079)) (lf 62125695672337) (lf 6241869907) (lf 17249067233)) (node (lf 1204243) (lf 4501284810151336230938) (lf 130307497435301) (lf 3350935)) (node (lf 104463940632718) (lf 1630279) (lf 139104127590573) (lf 138548129792016)) (node (lf 15637815465) (lf 16040730831) (lf 2056403) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 11879653521) (lf 53332690001999) (lf 3252619)) (node (lf 10268876947) (lf 16980091067) (lf 131407143297191) (lf 3342667)) (node (lf 1859747) (lf 43985364631620) (lf 110621361574202983892762670) (lf 136349643374616)) (node (lf 1925293) (lf 62128917192777) (lf 8523849851) (lf 16644595832))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 1843297) (lf 3178785)) (node (lf 10256777027746147745798) (lf 17114325179) (lf 136905372803241) (lf 3162467)) (node (lf 125906229436549) (lf 1695939) (lf 62129856946225) (lf 1335403)) (node (lf 15906250925) (lf 1080987069898670224) (lf 68727664902236) (lf 15301640278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187242ac3450851 0x80c09948578bbe 0xc0c0f448598402 0x187217fc2ff0607) (w 0x18fc24f485b8b52 0x217e1d0809690bb 0x218626c85af0535 0xa5a431c345085d)) (q (w 0x75c17c88658316 0x197c345869f02e6 0x2c32b865d0cb2 0x21a62a6861a90cf) (w 0x106429980350679 0x10342f58607082e 0x21b6038811490d7 0xe22437c5ab0531))) (q (q (w 0x10aa438c47508e2 0x16fc20c48738b62 0xa6243bc60710eb 0x17a4303487984d2) (w 0x404081801c90f7 0x21fe316887a90fb 0x220632286511035 0x220e17e830103d1)) (q (w 0x182a442c4a309a9 0x1062443c5e90c66 0x1914429488981d2 0x1c8436b488b8c72) (w 0xaac15387a0911b 0x22462198794911f 0x1262449c5e90c15 0x225e23b88958c7e)))) (q (q (q (w 0x214244cc4330fd5 0x226e445884f0c66 0x223c3a382a90ebd 0x227e2d48618913b) (w 0xa7c3a348a18852 0x1c8433c48a38542 0x19d633a80fe8cf3 0xa5a452c25303d1)) (q (w 0xa0a10cc21d0432 0x172c406421d84d2 0x22a6299860e914f 0xa84455c2a70f15) (w 0x1a8c37e86dc915b 0x2282457c1d706ea 0x182a1d9c3b3076e 0x199435243b785ca))) (q (q (w 0x39409146a583ae 0x22c618281469143 0x7a2459c5af0969 0x1c7433b48b58bda) (w 0x1e143ef801c8cef 0x22de29c860e8fbf 0x183a45cc51d0ea9 0x179430e48bb8a36)) (q (w 0x1a8e35181d6917b 0x187a45fc4770939 0x11dc45848c18a9a 0x1ddc3e3887c9163) (w 0x230e28e860490fb 0x180a462c2690501 0x5a413f48c78bbe 0x232e225847c9193))))) (q (q (q (q (w 0x23360a3813f0786 0x10a2467c5ab0c05 0xf7c24648d188c2 0xdd4446871091a7) (w 0xc941ab48d58ab6 0xa5a46cc05711af 0x17a431048db84d2 0x237e077814691bb)) (q (w 0x1d2411482690536 0x22740d182a30342 0x23860c4815b0ba2 0x1972471c0730e45) (w 0x2396005869f0e3a 0x130426282050a8d 0x23a617781e891cf 0x23a2475c1690359))) (q (q (w 0x62414d42dd85ba 0x23b628e858a91d3 0x1b62477c26904fd 0x169c25948f18e3a) (w 0x23d6166860091e7 0xd5c1e383c311c1 0x113a470c057064a 0xbcc0f448f7825a)) (q (w 0x5a425a42df85be 0x198e332866285e7 0xc5a068c0d10209 0xf7c2474665859a) (w 0xf0c182862891f3 0x137c02b832506ae 0x6dc0d048fb8b9a 0x17c40f441b78446)))) (q (q (q (w 0x56c15481a091fb 0x24061ef836491ff 0x1e4c403890380ea 0x23fc111819b0b46) (w 0xc941ab87e90776 0x137426f8057067e 0x241603a836491ff 0x10ba483c33f1205)) (q (w 0x242e230890981f2 0x3e4486c2690535 0x1eac483878a921f 0x242c4264907921e) (w 0x241c1ab83bb0b46 0xc9415181a10446 0x15c0c4815b067e 0xaa447f84dd09be))) (q (q (w 0x1232111c8fb11c2 0x197400548fb87ca 0xe6c2a4465d8cbe 0x50a32fc59d0b46) (w 0x1bc08a48ff8256 0x243e03a8362920f 0x7a2488c3950bfd 0xbd430d49138336)) (q (w 0x245e0958138922b 0xd7a472c8e503ad 0x1a7c0eb491987be 0x246e2d782968d3f) (w 0xdd248ec5a70961 0xb5c0f446d98db2 0x1704146491f85da 0x17bc23c88f69243)))))) (q (q (q (q (q (w 0xf7c1f2872e9247 0x249e045813a924b 0x24a603a80710e4d 0x1872495c53f0985) (w 0x195c005492d8b56 0x3e421646578cb2 0x23f628c88fc8cb3 0x1cc2497c4790c55)) (q (w 0x3d408a493180de 0x24d62f486229267 0x45a0dbc15b036d 0x234c3c8493781ae) (w 0x24ee06984189273 0xa6a49ec0f90535 0x3e449fc42d0b62 0x250e19d84c49283))) (q (q (w 0x4524a2c5b10859 0x5a40d7494780ea 0x252e481884a9293 0xa6c17a80ef1199) (w 0x4a409b494d852e 0x23641e3894c929f 0x624308847f04d2 0x254604680b8929b)) (q (w 0x2032467c8cf0501 0x23840c4833f1282 0x12224a6c94d0c72 0x24409d495388c2) (w 0x255e1f0848c92ab 0x45a4acc33b083d 0x34c20e495b80ea 0x257e03a894892bb)))) (q (q (q (w 0x25863c984610f49 0x3460a280d1028d 0x1eb24b1c3070c55 0xcfc0c4894d1282) (w 0xaac11182a311c2 0x2ec04783f88447 0x19042d148e1816a 0x25962078418929b)) (q (w 0x259e03982410361 0x4da4b4c4350bb5 0x14742ff496b825a 0xb2416385c892db) (w 0x14941688600858f 0xdd444686f68593 0x17c44b1446d88da 0xd5e1e18356911b))) (q (q (w 0x18a24b1c5550c31 0x176a1abc32506ae 0x68221bc81d086e 0x10dc1ab8229055a) (w 0x1ff21abc05702b6 0xcfc21887531282 0x137411181890bb6 0x17342ed44378b9a)) (q (w 0x88c1ab843692df 0xd5e2e684dd09be 0x6c221bc4310bb5 0xe7c26144dd80ea) (w 0x107a4b8c4c509bf 0x194440e49738656 0x130a4bac3570446 0x18e44ba49778a36))))) (q (q (q (q (w 0x16bc259435786ae 0x16724bcc28312eb 0x13524bdc5a30736 0x25fe216897d8b5a) (w 0x2ea4c0c3e306c9 0x153430c4983813e 0x13bc25384e6930b 0x23409d49878b9a)) (q (w 0x262e2b781e89313 0x263603a806f0e5d 0x263e1728843123d 0xb6616c82e703d1) (w 0x131a4c8c4770c49 0x128c26b49938656 0x1b0e39086c2932b 0x4ea4cbc3c50af1))) (q (q (w 0x156445749998406 0x16b426c499b8aae 0x267e0c884da933b 0x18624d0c54d1329) (w 0x1edc43849a38bbe 0x147430048718f52 0x269e19f84ea934b 0x1cc4d4c3e306cd)) (q (w 0x26b604f82349357 0x26be0c4833f09cd 0xb2a4d8c99d0859 0x4ac09b49b38256) (w 0x201c1a287f4936b 0x26e602584e6936f 0x106a4ddc459028d 0x15344d149bd81d2)))) (q (q (q (w 0x27062de8622937f 0x127a4e1c32b06cd 0x198c00549c58736 0x271e2e784e28cc7) (w 0xd9a4e4c5df0bfd 0x9043a049cb80e6 0xd1426d49cd909a 0x274628d85a0939f)) (q (w 0x162a4e9c54d0b0d 0x128c26c49d587c6 0x18324ecc34513af 0xf324edc51b0bba) (w 0x23f431149dd8142 0x20c4120873493bf 0x1fd4120872e93c3 0xd142a684da93c7))) (q (q (w 0x279e25384e093cb 0x23f24f4c5df0c35 0x27ae31486250ad2 0x177414c82f50c49) (w 0x23c436249ed8b56 0xc0c4f548f186ea 0x22362e78561111a 0x189e31385b50c51)) (q (w 0x61601782030309 0x612314c03110bd 0x57413a418582b2 0x15d628a857484eb) (w 0xcf22bbc5150aed 0x56c0d0433d8646 0x15e628a85788343 0x151a2a2c5130a89))))))) (q (q (q (q (q (q (w 0x144c2a445478a26 0x6060ac81808a93 0x60a0c3c159030d 0x14544cb418382b2) (w 0x14c6285853090bf 0x14b2297c50b0a5d 0x54c0cc452d8a16 0x102e18f840a8333)) (q (w 0xd3a19ac31b0669 0xc741a9434f863a 0xd4618e835086a7 0xcca2aec50d0ab9) (w 0x14342af43338636 0x156e286855a8abf 0x5ca252c50f0949 0x5440ba417382a2))) (q (q (w 0x21ae1c2886a82eb 0x266a1d9c4670765 0x54443349978a1a 0x1986330800a90cf) (w 0x75a005c65b0015 0x1a740eb465b8d36 0x75e35081d68d37 0xdd234ec6d506e9)) (q (w 0x1b6c1ba46a18dae 0x1b5e36e83748dab 0x102a1bac6df06e9 0x1ba420546db8dce) (w 0x1b7e375840a8dbb 0x1292205c6e50815 0x1c1c25246e58e06 0x1ba638084a48dcf)))) (q (q (q (w 0x1292375c7050949 0x1c7c35944a58dfe 0x1b2e38f86ca8d67 0x196a37fc71f0e1d) (w 0x1c7c34e465b8e3e 0x102e38f840a8d3b 0x1a32252c71f0949 0x1c84377468d8e42)) (q (w 0x2e390800a8ddf 0x1a8234dc7210d35 0x1c8437446a18e42 0x19c638e86708dd3) (w 0x1a52347c71d0d1d 0x1c7436246958e3a 0x1b3e38e86ce8d8b 0x1b9236dc71d0db5))) (q (q (w 0x1c5c38a46e58e3a 0x1aae38b86aa8e03 0x1b520ebc71703ad 0x1bf434346d58e2e) (w 0x1b1e37e86c68d0f 0x1bca368c6fd0da1 0x1bf437d46f38dfa 0x198637e86608df7)) (q (w 0x1af236bc6fd0dad 0x1afc33e46bd8d7e 0x1a6635f86988cfb 0x1a22335c6bf0cd5) (w 0x1f5c00e46898d7e 0xdfe1bf801c8d7f 0x72193c3270039 0x1f5400e43238646))))) (q (q (q (q (w 0xc6618c801c8dfb 0x72192c3250039 0xde400e43298652 0xe161c2801c86f3) (w 0x72381c78f0039 0x1f0c00e47058f9a 0x1c3e3f1801c8e0f 0x7238ac7e70039)) (q (w 0x1f1c00e47178fb6 0x1c7e3e8801c8e3b 0x72390c74d0039 0x1ea400e474d8f96) (w 0x76396801c8f1f 0xe2200dc01b0711 0x441c4472d8ede 0x5e00b83888023))) (q (q (w 0x1afa1c4c7810e59 0x1dfc37e46bf8f02 0xc663b683188dfb 0x1b9a194c15f0651) (w 0x55c37546e782ae 0x12960ab84a48dd7 0x1b92374c1570dd1 0x1d9c381415782ae)) (q (w 0x1c0e3bd87048dcb 0x1c3a382c7730e0d 0x1e2438a470f8f0e 0x1c5e3c187168e2b) (w 0x1c7a38ec7770e39 0x1d14390471f8efa 0x1cb63bc874c8e43 0x723a6c76b0f1d)))) (q (q (q (w 0xdec435401d8e4a 0x1dbe0b489788e4b 0x12da3c7c51b098d 0x22cc13f47a982d2) (w 0x6c3ef47c382d2 0x1f1e41f8011002e 0x1f2e2a282090c15 0x106420f839f0b7e)) (q (w 0xd143d947cd90ee 0xd1c32e47d18f56 0x1f56215842f080e 0x1f5e3dc854d0f65) (w 0x6ca3e5c7cb0c0d 0x10723edc24100de 0x16ac46447e38656 0x99c14c47e7934a))) (q (q (w 0x12cc2d385fe84cf 0x21ae1ef8366907f 0x22d243bc3dd091d 0x22d6307860b03fe) (w 0x7a24bcc5e90c49 0x19724cdc259049a 0x117445e49ef81e2 0xf541ee8374917b)) (q (w 0x11262f2844893e3 0xa342a285c10c19 0x4ec0c2808d011e 0x27d60c8899493e7) (w 0x6c24fbc2731365 0x161a4fcc115052a 0x6b24fdc50b0a1a 0xa324fec15302a2)))))) (q (q (q (q (q (w 0x27fe069810904ce 0x14c636b870b0a61 0xa62500c55306e9 0x28160788a0384e2) (w 0x182a503c5b10531 0x26c0a34a098bda 0x283619984b69417 0x283e34e86ed08ad)) (q (w 0x64426c4a11887a 0x285618286269427 0x3b420c4a1788b2 0x128c2a684d49433) (w 0x276e4ed86189437 0x16ac14b4a1d8b0a 0x28860c7829a943f 0x211c00880170e29))) (q (q (w 0x289628d85849447 0x2d2513c305062d 0x28ae04d8a29811a 0x28b6285850d0b09) (w 0x25724f7c0f513dd 0x15342c24a2f8656 0x28ce28e84b09463 0x142c28886011081)) (q (w 0x28de2ef89a4946b 0x1a7451cc6af05a5 0xbec0eb86b89477 0xbd418b46b98566) (w 0xe84018833c947b 0x3b409d8a3f883a 0x290e28885fe9483 0x180a522c26f0b65)))) (q (q (q (w 0x171c5204a478bc6 0x292609d8185051a 0x68c0768a4b85c6 0x84c10a861a949b) (w 0x29462a585a0949f 0x142c34e87090a5d 0x294e44183168a5f 0x7c42974a558a76)) (q (w 0x84450f8a4e8a5f 0x18f45134a1f8426 0x91432d86a694af 0x296e01484b694b3) (w 0xfa61f4869d0dc1 0x1b8613782f7052d 0xa419986630d91 0x19bc06d4a5d8636))) (q (q (w 0x143c25940db8cae 0x84c108829c94bf 0x298e109829694c3 0x6ba521c50b1485) (w 0x1812532c15302a2 0x24742ff4a6783de 0x16ca534c529071a 0x10c26c44ab8956)) (q (w 0x854108899494d7 0x29be25184b294db 0x29aa538c3b509a9 0xa425a4a6b8082) (w 0x29ce1c68332896b 0x294e3c4884714a5 0x12c253ac5610b45 0x5ac52d4a778946))))) (q (q (q (q (w 0xe4c1cb84b694b7 0x295652a860e94f3 0x29ee14685c10c15 0x29f6288850d0c31) (w 0x213253fc5e70c39 0x214a540c6330c92 0x2a06540884b0c7a 0x1862541c5610c4d)) (q (w 0x2a16231848d075a 0x180252fc50b14bd 0x215a543c52b03de 0x17dc2554a8985ee) (w 0x2a2e48e86008957 0x36a546c3d106c9 0xdc1914a8f8182 0x2a4e1f083669523))) (q (q (w 0x2a5629588f3150d 0x1c0a54bc027035d 0x2a66008801b002e 0x299a54dc52d0bfd) (w 0x1a40d94a6783e2 0x69c14d4a9d82d6 0x2a860b081b2953f 0x263e1728787131d)) (q (w 0x2952551c0ed0839 0x1fcc397864904ca 0x29563fc87f50ee6 0x12da548c1591521) (w 0x1c4c2ad4aa582c2 0x2aa62f3861a954f 0xc5a46ec56711b9 0x18f418289eb04b6)))) (q (q (q (w 0x1b5c385852c9557 0x2abe38d855a955b 0x6c00880170e39 0x2ace23d8ab1900a) (w 0xd9a55ac0ed1491 0x2ae61958ab780ea 0x96c12782ff13bd 0x16fc20b49df8c7a)) (q (w 0x2af60c881ae9577 0x17fa528c51b14a1 0x99418b4abf8722 0x2b0e2a586189583) (w 0x139c270822d03d1 0x182c29d85bd0bda 0x15942744ac58c1e 0x2b26008833c958f))) (q (q (w 0x158431085bd09c5 0x1382565c4f30c6a 0x158411186210b7a 0x2b2e31a84f31596) (w 0x2b36231845d0dad 0x2b3e231845d0db1 0x1232568c3d706cd 0x6c5114ad387a2)) (q (w 0x157c2c34a23908e 0x96c12781e895ab 0x2b66366835295af 0xa3256dc2910b65) (w 0x17842ff4add81da 0x138411681a095bf 0x6440d64ae189ce 0x2b96118857695c7)))))))) (q (q (q (q (q (q (q (w 0x12cc4ca81a50b0d 0x2ba6047813a95cf 0x2bae128809f0171 0x2b9a576c1910abd) (w 0x15e2573c4a30a9a 0x1c45494aef877e 0x2bc603081149527 0x12c2538c34314e1)) (q (w 0xcf2579c32d0a52 0xebc1af4af5873e 0x2be61a1835e95ef 0x19844f781970535) (w 0x135257dc6a30d3e 0x1f0257ec3ad0752 0x2bfe18e831b06be 0x138a580c3990f8d))) (q (q (w 0x2c0e270835786ae 0x255a582c5cb0c22 0x12fc20e49578296 0x2c2628e8586960f) (w 0x2c2e08081030dc9 0x181a586c6470c0d 0x15844ef4b0f8a66 0x1244dc4b118b9e)) (q (w 0x2c4e31989349373 0x162a58ac09f027d 0xf942474b1787ca 0x2c6e1a184d49633) (w 0x103420e4b1d8a9e 0x2c864ce8854963f 0x2c8e29b817d0985 0x138a592c51d1391)))) (q (q (q (w 0x130a111c4e10446 0x129c2604b27894e 0xbac4434b2989de 0x13bc25382229657) (w 0x3e42154b2d8b9a 0x2cc62a98618965f 0x1f5407980f70cc5 0xee2599c6d906ea)) (q (w 0x154c1a083b38766 0x2cd619584168773 0x25e259bc34506c9 0x18e43124b398b96) (w 0x2cf603889a89677 0x2cfe228845b0915 0x2d060a98155052d 0x2d0e18f831d0cb1))) (q (q (w 0x12625a2c4a70b91 0xd420c4b478ca2 0x2d0c3e24035882e 0x2d2606783189687) (w 0xc8418f82690b65 0x2d362b486269697 0x1f925a4c0e71691 0x13543e74b4f91a2)) (q (w 0x22225a8c54b0ac2 0xc7448c48898866 0xbac30549198636 0x2d5648c87c096a7) (w 0x126a5abc433092d 0x177c2d94b5987ee 0x173c2b0862096b7 0xc7c18e88d096bb))))) (q (q (q (q (w 0xae615c8a4496bf 0x2d8618f831d0859 0xc6c18e805b06c5 0x2d96239862696c7) (w 0x1f025b3c3c1028d 0xd8a5b4c12316c6 0x6025b5c31b063a 0x3bc5b44b6d840a)) (q (w 0x2d2418f831d085a 0x2d443134b498f8a 0x11643f283050c7a 0x2d543ec842911a2) (w 0x2d2421987c90f8a 0x2d26190831f063a 0x189a5a8c2eb0c1d 0x11ec3134b5588ee))) (q (q (w 0x18222b3c56716d3 0x2dbe29f85e905d2 0x2d265a48b430e95 0x176a59cc62d1671) (w 0x25ba5b8c5cd09e6 0x17e42584b7389de 0x67c1e4857896eb 0x6025bbc4e709c2)) (q (w 0xc742144b798a82 0xa1c2614b7b863e 0x14cc29c833c850f 0x1884572862496fb) (w 0x2dfe07c829895cb 0xc0a5c0c0f90229 0x51c05d81fd058a 0x16c395809b016e)))) (q (q (q (w 0x2bfc1b183cf07c2 0xc6c3e9876d063a 0x10a407784590f82 0x2d3c18f831d16c2) (w 0x7f65a4831f063a 0x1062162c14b11f5 0x7f43e2430381ca 0x1cae2df860a83fb)) (q (w 0x183a226c44d0831 0x2d843e24aff938a 0x2d8c4504b4981de 0x10cc5a1874b1692) (w 0x1f065a1874b0f82 0x4da0fec1fd0f92 0x11dc24d4b4985c6 0x2d8e13085a4969f))) (q (q (w 0x12725c1c653093d 0x82c2a34b8588ea 0xef41df8626970f 0xc8418f8b5a9713) (w 0x105c2df860696b7 0x151a5c5c3990736 0x23c05e4b8d8412 0x16725c8c3f5171f)) (q (w 0x19c43584b93877e 0x2e5606988c48d63 0x50a2b5c56b0b39 0xa843a54b97860a) (w 0x11645cb4b999686 0x1f145b0842901de 0xc7c18e8b5b0fca 0x2e643d3826903fa)))))) (q (q (q (q (q (w 0x39409b4b5b8fc2 0x1db40a1830905be 0x2d0c3a581fd0fa6 0x3bc46887e516b6) (w 0xc74214845916c2 0x1f1418f87c10f92 0x1d2e072841a83fb 0x1f062628b6d0981)) (q (w 0xf3c24d4b438b86 0x2db632388a896b7 0x17a4299862f0c0d 0x2e66318887a972f) (w 0x60246ec47311b9 0x21cc14d4b9b8406 0x27de18389f6973b 0x22925cfc08f0269))) (q (q (w 0x92c2ce48a5848e 0x2e8630782df0aca 0x13925d1c5cf09c1 0x10f41ba4ba591ae) (w 0x173c2744ba7872e 0xbe44574ba98ac2 0xdc0c04bab85ee 0x130c2608201175b)) (q (w 0x22a43038baf8b7a 0xd7a5d8c6410a66 0x148c1ec85ff0726 0xd94086848c9767) (w 0xbac324860e976b 0x5c00d8720976f 0xa625dcc75b0022 0x2ef607c8bbb90e6)))) (q (q (q (w 0x8245dfc2c103d1 0x2e9a5e0c60b0c0e 0xa0430080270cc6 0x48a5e1c27f0c06) (w 0x1a945574bc58206 0x186417c82f7075a 0xb443014bc78c3a 0x3f451081729793)) (q (w 0x1a8c34f86610d1e 0x2f360fa86049797 0x2f3e11983cb0aed 0x2f361688bcd04fd) (w 0x3f414d80450859 0x5540a9829a97a3 0x2f5619f842e97a7 0x1d943b8807514c9))) (q (q (w 0x26f621a89bc97af 0x10aa5ecc51d107d 0x146c2594bdb88b2 0x227e44f842a97bb) (w 0x54e0aa81531279 0x2f5a5efc237062d 0x2f5e1508743053e 0x189a5f0c39506bd)) (q (w 0x2c9a5f1c54b08b2 0x118430c4be58a36 0x173c3124be78bbe 0x2b1e0cd8ac697d3) (w 0x2e9627283bb1749 0x2fae31e85610cbd 0x138c5f6c3c511ad 0x10cc2bd865497df))))) (q (q (q (q (w 0x18440918245062e 0xbec02d8073046e 0x2d0453289fd05ea 0xa9c3b28bd301de) (w 0x74c0e681c70556 0x19cc35986ab0bea 0x9fc16680d90cde 0x41c07287710506)) (q (w 0x1da40a88009000a 0x16120e6c15517ae 0x54c3a146738a96 0xe6c26041cd839a) (w 0x1d0e07c8b9c8d67 0x22ea3b2c5611609 0x82c2a24771859a 0x1b341a848bb8746))) (q (q (w 0x29961a2890893fb 0xb343054b4188c2 0x2fc61a2890297a7 0x25ca5f9c5bf0839) (w 0xb3413f4bf581a6 0x10cc395841897ef 0xb5435880d88e57 0x74c0e38009000a)) (q (w 0x55413f8283039a 0x165eb876902a2 0x115a004c3bd093d 0x54c0024151871e) (w 0xea42d488d0800b 0x13cc3b24153950a 0x14e41f885a482ab 0x73617588b6838f)))) (q (q (q (w 0x1baa002c0050ee9 0xc840ab41d38642 0x1ac619086e682af 0x1ba2252c3210949) (w 0xe8c5c346e78642 0x1bae3198b6e8dd3 0x295a0e6c6490399 0x173c565476584ca)) (q (w 0x88e2e682228ed3 0x2e9a3bac5cb1675 0x13d456348b78a16 0x14c62858530958f) (w 0xee254ac1ed1529 0x13d45d043b988ce 0x10041bb83fe9597 0x13942db84e887ff))) (q (q (w 0x139631688928803 0x29a2274c4f91761 0xf4c1dc4a69871e 0x2cee0b4821c8773) (w 0x2962179c4a305e5 0x2dbe00282cf05a2 0x183c53d85bf160d 0x2c1e07682f10c16)) (q (w 0x16fc20e803715e9 0xbc41db8a7b0c1e 0x238c3a74b8781da 0x22ec09d48e3931a) (w 0x23925d0c60f1177 0x84c15980c114d6 0xa6c0d6828304fe 0x140c8826911b6))))))) (q (q (q (q (q (q (w 0x6b40f7827e91cb 0x23960c8826911ca 0x9a447280210505 0x6440d788e583fa) (w 0x27d428681690946 0x1b643628332974f 0x27d428688e48667 0x23962518191035e)) (q (w 0x198c5d8c6b10b65 0xd1c1a280fb0522 0x7f4214842b10ae 0x5c41414bd7800a) (w 0x64c02f81ae97f3 0x2ff631d8b5897f7 0x183a5ffc1910535 0xf3c1b24c01873e))) (q (q (w 0x30160c889d89807 0x10b2603c1911739 0xd14604c40701e6 0x6541598afa9817) (w 0x3036002829b0532 0x101c30c86631401 0x280600285a9080a 0x303e15982b5052d)) (q (w 0x854109891b09ad 0x12f625e833c9823 0x128c609c34509a9 0xd7c20187e2982b) (w 0x3e40894c178852 0x17a43198be89833 0x2a664118a9897d3 0xbbe29d82ef0c1d)))) (q (q (q (w 0x11aa60dc0f30855 0x10b2235c6a10dee 0x147c2584c1d868a 0xa6a60fc5ad065a) (w 0x157a610c0fb04e2 0x7b40ba4c238436 0x230e461882682eb 0x2692612c56f0c55)) (q (w 0x262a479c51d11e6 0x262e2e784eb0a2a 0xf943f9899b0e5d 0xf843fa4c2787be) (w 0xa41b34c2987ca 0xd04599806b0226 0x30ae00280f9085e 0x5c008801b0039))) (q (q (w 0x2424c4c2d8e72 0x30be1f8849a8013 0x30c621f84450911 0x30ce108821b0b11) (w 0x2642598c5a91661 0x7c42984991860a 0x1b7261ac5850b12 0x81c5df4445888a)) (q (w 0x50409a8137045e 0x119430c42078286 0x21bc30d422f8bca 0x2efe36983508dbb) (w 0x142328467115d 0x30e62e1841c986f 0x30ee246838f0915 0x195a4cbc005132d))))) (q (q (q (q (w 0x140054657800a 0x198e00286628017 0x198232ec0050cb9 0x143514661800a) (w 0x1a9600286a48d47 0x196a34fc0050d3d 0x1434d465b800a 0x75e00281d68d37)) (q (w 0x22ba3eac0050fa9 0x1452c48af800a 0x29760028a5c94b3 0x2a3a06dc00501b5) (w 0x1435c4a8f800a 0x27be00289ee8d73 0x2cca57dc00515f5 0x145e34b33800a))) (q (q (w 0x2eae0028baa978f 0x2f2a5e1c0051785 0xf444574005800a 0x154c2ab88309797) (w 0x30fe21a875c987b 0x310633086970331 0x5460a886d50de1 0x1e4a36ac6610d45)) (q (w 0x199a378c7ff02d2 0x198434846678cae 0xf7c2c44c4382e6 0x172c2e68836988b) (w 0x4400b872c988f 0xdd2624c8150036 0xd041af4c4b8cc6 0x16bc26b4c4d87a2)))) (q (q (q (w 0xbe446d4c4f8536 0x5a41414c51832a 0x82c104813a98a7 0x244e0ad891298ab) (w 0x315e34e86ed08a9 0x9c62144438886 0xc5a621c27f0502 0x16120ffc20903fe)) (q (w 0x31662a986190756 0x316e23383410851 0x1b6262ec16f04fd 0x21a262fc45f08b6) (w 0x6244d348698bbe 0x2dfe1348b7e934f 0x1d4630c1690365 0x144c28c860898c7))) (q (q (w 0x319e0c484ea98cb 0x20ea634c46110ad 0xf7c635c73904ca 0x12c46b4c6d87c2) (w 0x86c32d86c08097 0x162c2c3802514e6 0xb3c47581b3096e 0x5a428e87e705a2)) (q (w 0x31c627684e298df 0x1454271805709c1 0x1d460c4c738a2e 0x31de03a87f298eb) (w 0x31e636c86cf06a1 0x31ee1348191052d 0x6c263ec4c31045 0x13743f94c7f8322)))))) (q (q (q (q (q (w 0x264a641c1911903 0x6cc1b38c8582c2 0x31fa643c5170a26 0x8dc3f98c8980e6) (w 0xe0c1328c2d0f3a 0x130a645c37d070e 0x323628b85130a0a 0x2b8a647c2eb18c9)) (q (w 0x132c11b8c8d02c2 0x2b8e3ce88231916 0x2ee2645c525115d 0xdf411b82ab1906) (w 0x2b8c3ce83870706 0x320e0c8890c95c7 0x31143f94c9181f2 0x18e42e586229927))) (q (q (w 0x325e15087b6992b 0x1d6c11b81ad02d2 0x116440281910e86 0x1454186879d0c4e) (w 0x6443a14c9995c6 0x1e04613858a9937 0x18cc421851d03ce 0x18fc624863d1076)) (q (w 0x32641c3837d0706 0x23aa613c23715c6 0x1bc0d84c998322 0xa7264fc191193b) (w 0x8dc64c4ca18c2e 0x31aa64ccae30f3a 0x2ee464f81911342 0x211c64c87b70542)))) (q (q (q (w 0x8dc3ce8ae3184e 0x26861c3838306fa 0x15342c483e30fe5 0x10bc269858695c7) (w 0x2a6407c851d173a 0x182426188051086 0x2b8c423862708b2 0x6fc0dd83111772)) (q (w 0x146411b82a7062a 0xc3428b85130a2a 0xe1c1c1825f185a 0x2684130883b06fa) (w 0x263c3198c648377 0x1fca4c7c1e51086 0xb3c46249a190c6 0x309e03887f295c7))) (q (q (w 0x1eda635c34506bd 0x2a6411b82a318c2 0xe0c1be838709de 0x20bc27b879d00ea) (w 0x6da64cc7f30376 0x145464c84e318e6 0x6ec41785cd0a2e 0x327e2e786229933)) (q (w 0x68412f80a901a1 0x346186838303ca 0x13c651c053028d 0x34622c80d1194b) (w 0x1d0a653c33f0801 0x6244028ca988c2 0x1ce2655c5150802 0xd943ce807104be))))) (q (q (q (q (w 0x101c06d4cad920a 0x20140b486591832 0xcac2648a99195f 0xd8c0c781610056) (w 0x1e7403a84dd0366 0x20ec1f1873904be 0x1fcc65683cf0b36 0xe1c1c1837d046e)) (q (w 0xcfc28a87d30a26 0x3e40688b9c8b37 0x166c2008189100a 0x145418681bb105e) (w 0xdf41c183871772 0x68422c8ca481a3 0x7940c481b9173a 0xa320dcc0f9061a))) (q (q (w 0x122cdc5bb0622 0x58c06a8cb185ee 0x1edc1348b7f02d2 0x58406980270b36) (w 0x62c63b81b31832 0x142411b825f0f3a 0x20bc64f88470fa6 0x146428a830d0376)) (q (w 0xf6c55c819898ef 0xdd434b87f3083a 0x35c17c86630cc2 0x1f4c2848b7f01aa) (w 0x309c60c4cb381a6 0x7c25e4c279966 0x1edc06d841d0b36 0x1c460c80d3184e)))) (q (q (q (w 0x16e40dd87d306fa 0x101c2028b9d008a 0x10bc3f983410856 0x9c50044bd81f2) (w 0x321c60c81b307b2 0x1e74283883b00ea 0x12f439c825f04ca 0x10bc21580450fe6)) (q (w 0x1f4c2848237173a 0x6ec4178c9f108e 0x326428c8515061a 0x31dc5dc44bd81f2) (w 0x166e1be8383070e 0xe0c24d859907f9 0x32043ce4a0186fa 0x1164500825f0b36))) (q (q (w 0x8dc0dc84eb097a 0x14540dd882f0a2e 0xe0c1c38bb901a2 0xe0c1c38ab106fa) (w 0x198c5df41b986fa 0x32640dc8438897b 0xdf41c183871772 0x166e63687f28373)) (q (w 0x6c40d9818f195d 0x1e7454c8071153a 0x99413084ed185a 0xe1c1c1837d046e) (w 0x28060dd882f0fa6 0x1d40d98c8506c5 0x97c3ce8bbf8a0e 0x280441d83e30e72))))))))) (q (q (q (q (q (q (q (q (w 0x6e419f87f3195a 0x34428b8513046e 0xe0c1c38bb91932 0x148c55741b986fa) (w 0x1d46434a018d4a 0x97c3ce8507184f 0x127c1e7859907fa 0x32641c1837d046e)) (q (w 0xe1c5dc80d10fe6 0x3460dc837d0706 0x30ac22986071085 0x14243f9859b0912) (w 0x10ac20287d30a26 0x327c423846101f2 0x145418681bb105e 0x34462488050a32))) (q (q (w 0xdf41c183871772 0x6e61668a3681a3 0x145c2898bbf0fe5 0xc5406845998f3a) (w 0x166e0b487b681a3 0x2efe14d85b10cb1 0x30ae28b85130981 0x1fcc54c807318c1)) (q (w 0xe1c1c1837d09da 0x5840b48c7c98db 0x8dc0398c778366 0x1e741328c2d0a26) (w 0xe0c1c3851704c2 0x144c63b4c7d86fa 0x2eb42604c778a2e 0x144c0ef8c878986)))) (q (q (q (w 0x31f43f94c998a2e 0x32b615380d098fb 0x14742c5835d0f51 0xc54304884318de) (w 0x9a40b4827f059a 0x1e7463b8c991532 0x8dc63e883b195a 0xe1c1c1837d0a32)) (q (w 0x182613b85130a12 0x141e2bd84a90a0d 0x1984637c4070b65 0xb3c35286a30d62) (w 0x69c036827f05a2 0xa6417b8c3698ef 0x142420380c117ae 0x2a2263ec5df0fa6))) (q (q (w 0xe5c63e80051786 0x142413e88c70c02 0x2a262ef82690fa6 0x1a7c20381570b65) (w 0x2a2414082cf10ce 0x31dc0d9816302ce 0x1fcc42183b90bbe 0x62c0c7850718ca)) (q (w 0x9a43ce87d30a12 0x59c17c8cb08a0f 0x23ac14b8c2102c6 0x1f4c2848507035a) (w 0x8dc55882690f3a 0x141e1c3838306fa 0x20ec1328c6d1859 0xaac64f88470a0e))))) (q (q (q (q (w 0x146411b83150622 0xe1c1c1837d0a2a 0x3440dd882f061a 0x16ca0ddc79d0c12) (w 0xcec263430d8c2a 0xe1e07d842a862b 0x6ea283c5cf1625 0x51a0ddc609037e)) (q (w 0x325a0dfc05500a2 0x125a068c0d10376 0x24b414b41bb88b2 0x3e450386588c13) (w 0x2c4e20284289513 0x30b60f981f70965 0x19d2636c637086d 0xd1459046758016))) (q (q (w 0x1e633380789643 0x199e1a680fd1361 0x20144d8c1911641 0x31de28a862708b2) (w 0x22fa63ec68f0d3d 0x8dc63048bf8866 0x32b60c8829c992f 0x1c6a657c0750365)) (q (w 0x15444574cb18d4a 0x138c63981a09967 0x323c4214c738b9a 0x32de0b48a6e996b) (w 0x145c0f2851518e5 0x31ce28e8cb683cb 0x7944178c991046 0xa8c15487b70f3a)))) (q (q (q (w 0x167441d8cb503cb 0x3266289851501a2 0x25fa65ac5df0c01 0x2ed42174cb981f2) (w 0x20ea5dac3df068a 0x1914421864f03ca 0xd1448241e59932 0x286e1a28a1a9933)) (q (w 0x105a4f2c19113c9 0x6444e74cbb867a 0x32fe1ef8952997b 0x1ea2660c0e5083d) (w 0x5a428e828317ea 0x1edc0c889489987 0x20bc41180750546 0x13fc27984f90f3a))) (q (q (w 0x1d6c0f2883b0fe6 0x17545fb8c6489ff 0x1e740b4826903ca 0x2fde15187b70552) (w 0x17645fb8cc31085 0xaa43ce84ff03ca 0x13fe15187b704d2 0x20bc0c8893d1009)) (q (w 0x9a427f882309de 0xa8c15487b70f3a 0x796155875b03ca 0x18f428c8305193d) (w 0x299440244ff8a2a 0x1fcc182862708b2 0x18f427f882f0a2a 0x24f607c880489ff)))))) (q (q (q (q (q (w 0x4ec17a818513fd 0x2fde06982e3062e 0xaba632c2f516fd 0x24f4089811517ee) (w 0x1e743ad807503ca 0x13b427a87f301a2 0x144c41d85150b3a 0x1ac4f7493d81a2)) (q (w 0xa642698acf06ca 0x142446d89e910b6 0x2bea5fbc2690fa6 0x3174661c0d701aa) (w 0xbdc18b82cd0502 0x31442d98bf705ea 0x323c42185df15e6 0x128c14f87b704d2))) (q (q (w 0x1f4c28484fb1046 0x13fc42387f3079e 0x16842ce882f102a 0x323e06885130a2a) (w 0x1aa417b8a050015 0x3044122802b14b2 0x6bc1b3834903da 0x64403a89050362)) (q (w 0xfec0558c8f0f3a 0x14241c1837d0fe6 0x20bc2d083cf0fa6 0x211c289851501a2) (w 0x2012122c83b09fe 0x20bc1e78365068a 0x1fcc1fb873900e2 0x34428985150b42)))) (q (q (q (w 0xe0e019818086fb 0x20ec49e837d0489 0x7cc34f42458eb6 0x42c4f7821d0502) (w 0x9a43e9850900d6 0xcfc485880486fb 0xfee27f88471956 0x317249ec4510911)) (q (w 0x265c58d4c5d85a2 0x2fdc17b8c5d115e 0x128c2d98af31862 0x314413487d30a12) (w 0x2b8c1be4b1b8bbe 0xb44606437d8216 0x58410e827f01aa 0xdf414d81890386))) (q (q (w 0xcac1b3805b00d6 0x1fcc58d88231856 0xa7c3db826918a2 0x167c1e787d30a12) (w 0x211c289851501a2 0xdf61fd882f09fe 0x13244118a4d0b35 0xd9c0d7832b02c2)) (q (w 0x1e740c887f300ea 0xf3c1fd882f06fa 0x144c28a80d10b3e 0xfee189813a86fb) (w 0x210c329837d1029 0x20121bec83b0c92 0x166e41788471682 0x2c6e05f809b0d7d))))) (q (q (q (q (w 0x205427f84f50b35 0x354625459b8ca6 0x3d407888669683 0x6bc14d816302ce) (w 0x9a463d819105ee 0x142426585030952 0x79427f88470fa6 0x20ec2cd879d00ea)) (q (w 0x9ac13f4bf78f6e 0x2dbe5b78a59181b 0x2b3c02186cf06a5 0x2a1408a832d08c2) (w 0x52c5498957120a 0x293c54a8b6f07c2 0x13b441181690366 0x14243db8bf7105e))) (q (q (w 0x192442185df0fa6 0x194c40a84ff108e 0xdf42cd879d00ea 0x1b8452c4bf79076) (w 0x131c1958a930dc3 0x30440d7816103da 0x132c281819118fe 0x211c28b85130a12)) (q (w 0x1d40f2883b09fe 0x13b452644ff8f3a 0x1e745fb84ff105e 0x194c40a837d0b36) (w 0x155c30c437d9076 0xdf43f944ff88c6 0x1b52122c75b048a 0x1194625437d952a)))) (q (q (q (w 0x101423284288b37 0x196c3844bf7868a 0x2ec58d86629857 0x1f4c02d806900be) (w 0xd344eb4b1b81a2 0xe4c24741938326 0x181a4ebc3d706ce 0x317628985190c96)) (q (w 0x2012647c277055d 0x142462b843f165e 0x177c2ff8c590fa6 0x210c28e858b14d2) (w 0x9143ad881518ba 0x331621e8c569957 0x14242c58a691956 0x14742ff8c590fa6))) (q (q (w 0x205462e88430bbe 0x1a1c0a74cab848a 0xacc664c6a3198f 0x177c4d2850910ae) (w 0x90440a8c5d1086 0x1e74655823d0472 0x142462b4ccb848a 0x69448d4ccd8fa6)) (q (w 0x33341c98a791466 0x10f462c85850c2e 0x210c2ef851d0bfe 0x246e122881518ba) (w 0x160445782b313d1 0x332c21e891b14d2 0x14246558239047a 0x17fc62c89a50fa6))))))) (q (q (q (q (q (q (w 0x317442185df0a3a 0x246e3ce8245102a 0x26564ca81a514dd 0x1d6c613cc270fe5) (w 0x6cc0f98cc89957 0xacc3f9807513aa 0x1554655857d0c02 0x177c28488570c32)) (q (w 0x91440a8c5d1086 0x246c411875b0f3a 0x74c13885b29993 0x9c36b83750cc6) (w 0x201460c84650842 0x5842618599008a 0x137403a83d90366 0x332465583ab0fe6))) (q (q (w 0x1f4c28b85130a12 0x317442185df0af6 0x1e7412281e5102a 0x166648d88230eb6) (w 0x2f4371802f1635 0x1d4037873907ce 0x32340b081b300b6 0x162429183cf0756)) (q (w 0x132c2a689d3130a 0x177c2bd80d10b32 0x79440a8c5d1086 0x208c3ad879d048a) (w 0x24143f945999236 0x257460c4739875e 0x13ac2dc88051637 0x131c0b081af0312)))) (q (q (q (w 0x24141b3833f0656 0x145441787f300ea 0x208c3ad85170a26 0x326664c87f29957) (w 0x1f4c2848cc5118d 0x6bc03a834e9993 0x30dc369819109b6 0x142466482b30d4a)) (q (w 0x1e740b08bfb0fa6 0x16142918c8d0e72 0x132c2a6898510d2 0x210c2ef857b1956) (w 0x1d6c0f2881518ba 0x8f411c891b1046 0xd3e122879d0b32 0x17fc369c38f1989))) (q (q (w 0x16042c1861918b2 0x1f4c2848599069e 0x205462e88430bbe 0x1bc1f3434f848a) (w 0xeac2a9858887cf 0x15f461388228b03 0x1666122875b0a3a 0x104013827d151d)) (q (w 0x1d408a81170366 0x166430087f309ba 0x210c2ef87d30c32 0x246e3ad879d18ba) (w 0x33121f3c07507cd 0x27e2547c7d30a12 0x142435286e307ce 0xf9c10b8c8087cf))))) (q (q (q (q (w 0x162454788c70566 0x1494291859913d2 0x246c2c08c5d1086 0x1e743ad8815069e) (w 0xe3c62b43e7848a 0x17fc369858a8dc7 0x142448d858107ce 0x317442185df0fa6)) (q (w 0xd3e1a78245102a 0x16cc3f984211209 0xaec2348c9903a6 0x1b5c35088af0dee) (w 0x1f4c28488c7087a 0x148c2c1823d0472 0x15fc30c89e90a3a 0x317442185df069e))) (q (q (w 0x9143ce875b102a 0xabc13b82d28577 0xb4e159865b0d5e 0x8f411c85090576) (w 0x210c1a7857f13d2 0x1e74122881518ba 0x160c30c873903ca 0x317442185df0afe)) (q (w 0xd3c3ad8245102a 0xb4c30042bb8f3a 0x79462e88430bbe 0x8f411c88570a12) (w 0x1e741228c5d1086 0xe3c55b87f285a7 0xb4c21e8ccd0726 0xd3c15d8c590bfe)))) (q (q (q (w 0x1e7462e88430bbe 0xaee40a82450eb6 0x1972169c2170361 0x18321a7c69f031e) (w 0x144c28c83e785d6 0x15fc2cc45819086 0x1b4e2ef82450c32 0x166612285991925)) (q (w 0x15fc45782f713d1 0x117423185990472 0x142429285230da6 0x215a2bfc2450fa6) (w 0x17d432a80d1147a 0xb342bd847f0c22 0x177c122857f0c02 0x1184402457f83ca))) (q (q (w 0x1e7415d85810afe 0x64464f882e8577 0x3e45de8b9d05ea 0x145428c863f100a) (w 0xaec423875b0f3a 0xa740c8882e8aff 0x15fe2bf88148b33 0xbd4369c63f0c4d)) (q (w 0x116415d88470a2a 0x17fa37bc8150afe 0x166239cc5e1087a 0x20142ccc5cf01f2) (w 0x146437b863f0c42 0x116415d88470a2a 0x20543ce875b0afe 0x123422889f08aff)))))) (q (q (q (q (q (w 0x262c41746218916 0x2e7419f81890322 0x1e040ef80f9085e 0xaec423851703ce) (w 0xaba37bc79d0eb6 0x79415d8847131e 0x3cc07b86629237 0x1bde37b8804931f)) (q (w 0x162c10f81f50d45 0x16bc13789f109ae 0x308414d86610cc6 0x644034805f035a) (w 0x20bc22d80f918fe 0xbd431585cf100a 0x1f4c28485150a32 0x1e743ad82bb108e))) (q (q (w 0x1bdc22c82450afe 0xc142cc862a951f 0x166622c85150a32 0x211c37b8a8f100a) (w 0x2a3e3ce875b0576 0x18025fdc4390831 0x22bc613c5e3059e 0x180c22988ae9903)) (q (w 0x64414d85ab04de 0x18ac2e7882f01f2 0x116c2cc86b905ea 0x142428a851908be) (w 0x201422c88470fa6 0x8e411e86f71236 0x1e7415d857f151e 0x1a7a15dc2450eb6)))) (q (q (q (w 0x7bc457457f8aaa 0x208c60f87f28b33 0x100434984f10d42 0x2614598882f0332) (w 0x9143e985090a2a 0x16a40c482bb0346 0x262c4d0882e8def 0xcfc20286f7108e)) (q (w 0x10ac0c48217008a 0x77c07c8b9d085e 0x1d6c28b81e70f02 0x161237bc75b177a) (w 0x201248dc58903e2 0xd1c32e46f78dee 0x2a3e1a383649343 0x3e401f803d177d))) (q (q (w 0x326634d86929927 0xaea133c2f504cd 0x32ae3db82bb853e 0x148c2ff838f0b09) (w 0x33141648baa998b 0x119c2328cc98c2e 0x1bdc3e985090bbe 0x1d6c5bf82450b02)) (q (w 0x332c36988469997 0x116428a8b7f05ea 0x1d6c40288150dee 0xeac57b46d39956) (w 0x326664c819895ef 0x3322655c5230b09 0x14242ef845d08c6 0x9142c086f70fa6))))) (q (q (q (q (w 0x231406a8bc29993 0x1f4c28482c90d72 0xa6c0cb821708be 0x20bc40280f904d2) (w 0x116417a862b0b9e 0x211c28a85190dee 0x1d6c15d87b71992 0x91636982450b02)) (q (w 0x1a8434d84531799 0x9142f182fb0d6a 0x117c22d829b042e 0x3324402826901f2) (w 0x1b4c37b87d30a12 0xaec3db85810eb6 0x9145bf8804848b 0x9163ad82bb0f6e))) (q (q (w 0xaee2d686170851 0x912369c2a10489 0x192c5a846f78866 0x332607589588eb7) (w 0x2eac36c8c7b02ad 0x16cc5eb8c5b087a 0x5a420c84030fe6 0x9a42ef87d30a12)) (q (w 0x1e725ebc02701a6 0xe5c37b8bd7054e 0x2314300827f03ea 0x9a42ef82450c06) (w 0x1b4c3db8c5d1086 0x2f1603e8bc497af 0x4a401886290d7e 0x39420f81370276)))) (q (q (q (w 0xb3437b824503be 0x1afe40a880517ae 0x4ea37bc1890539 0xc145aa4bd78062) (w 0x205431f851518bb 0x135a35fc6bf108e 0x15344c288158b4e 0x196c35782d49997)) (q (w 0x144c28c860c999b 0xb3418b8655059a 0x79435f847f01a2 0x1f52289c57b05ea) (w 0x1fcc002869f01f6 0x9fc013816902c6 0x11843e98509118a 0xbe417b82690d7e))) (q (q (w 0x5340398364999f 0x2f1c2ad848d0682 0x118412281070a12 0x1c6c3f989b10d7e) (w 0xb4435186a50d0e 0x192442185df17ce 0xb3428983171076 0xbd417b82f9199e)) (q (w 0x211c23080d10a12 0x144e36987b70d7e 0x118428988570b01 0xa9c3ce86bf108e) (w 0x2f544c54513848a 0x1e040ef8189052a 0x16220efc51703ce 0x1b4c3db41e7843e)))))))) (q (q (q (q (q (q (q (w 0x6440ef882e8b03 0x1b4e22d837483bf 0x5840b48c8d1045 0x141c18b82cd04fe) (w 0x79406885150c66 0x3f432e40d18f3a 0x16241f2807883cb 0x91408387d3188a)) (q (w 0x41c06c47818d7e 0x3f432b866f048a 0x1ede3e98c21173a 0x13ac19f89010fe5) (w 0x6440d3882f0b9e 0x9fc0b387b70312 0x144c28b8515118a 0x145e35f858104d2))) (q (q (w 0x6c40d681670f01 0x2e7411c821f01fa 0x14240ef86b91842 0x77e28985810c22) (w 0x59c12080650365 0x1a8c3408661029a 0x3f407d818b0d36 0xb440ef8299052e)) (q (w 0x1f4c2848517059e 0x16041348245020e 0x1e0635c8bc280cb 0x136426d85a7043e) (w 0x199c610829b084e 0x173c4178c7b0322 0x117c241862b179a 0x145428c806508b2)))) (q (q (q (w 0x9a430887d30a12 0x19635f85130b02 0xb440ef88650d49 0x11441ea8375059e) (w 0x122c2468c3b0a2e 0x160413487d30a12 0xb243c041df8d7e 0x136426d85a7043e)) (q (w 0x199c610829b084e 0x173c4178c7b0322 0x77c22c845f0c56 0xc14068884300ca) (w 0x142428a85191076 0x1e7413486110fa6 0x19628986bf0b02 0x327c4178c770fe5))) (q (q (w 0x145428c83050c7a 0x19603285130f3a 0x34632b866f01b1 0x19603282a70489) (w 0x135a0efc1970ccd 0x162a122c217043e 0xf7c244450983ee 0x19603288048a27)) (q (w 0x14561da83ab0b11 0x10b228bc0fd0cc5 0x14664c78663069a 0x268a2c0c4410b65) (w 0x119c21486678762 0x1afe23b8bfc8cdf 0x6ba3cec2f513d1 0x1ad417d47b7808a))))) (q (q (q (q (w 0x1fce1828be88fa7 0x201630685dd0c31 0x20e2411c5e30c01 0x7bc2c5482f8b0a) (w 0x6bc0ba81b09077 0x210e095813e82eb 0x27aa423c1ef1999 0x16ca432caab05ce)) (q (w 0x146c552498b899a 0x2a5a4f5c60f14f6 0x9c0d94a7b8042 0x1f402c4a978042) (w 0x143c2d94aa58136 0xec42c24aab8a22 0x17941ba4bc78752 0x7c60f881b297ab))) (q (q (w 0x5a4134816310cd 0x2fa6159861c90cf 0x129c5d14bfd8bce 0x2a25d1c4ed0ac2) (w 0xfac1fb83f1002e 0x2a6032849b028e 0xd1463bc6d703a5 0x74c2d94c8d8682)) (q (w 0x8f411c869e999f 0x30361678c0c99a3 0x17fa669c2eb062d 0x18fc5a74cd58b56) (w 0x33661e789ca99af 0x4ea3dbc03f0f6d 0xec0d74cdb812a 0x1ede3db842d0082)))) (q (q (q (w 0x162a66ec533176d 0xbc5cd4cdf872a 0x27c466f83749737 0x18cc325881c99bf) (w 0x338e07d80ca99c3 0x136a672c0fb0859 0x339e0c88c7b0c2e 0xa640c886151761)) (q (w 0x158464f4bb18536 0x129c2b08c7099d3 0x18c1b14c718b9e 0x15346674ceb868e) (w 0x1b1c34846138c26 0x33b62de84c0999f 0x280a677c4ed0981 0x14fc0c04a0381f6))) (q (q (w 0x33ce0c8835099e3 0xbfa677c4a719dd 0x1940f442ff80ca 0x220e032888283d3) (w 0xb7a32fc0650cbd 0x19448f42df80ca 0x239e03288e6923f 0x223216cc06505b1)) (q (w 0x19416e488d80ca 0x46032801085bb 0x266a45ac0651169 0x19400b499b80ca) (w 0x6e032801a802f 0x277a562c0651589 0x19456449df80ca 0x2b5e0328ad69593)))))) (q (q (q (q (q (w 0x2f02588c0651621 0x1944524bc180ca 0x2b2e0328aca914b 0x2faa103c065040d) (w 0x1944894beb80ca 0x1efc3f987b280cb 0xa3e14785b28fe7 0x1e243c18c710ef9)) (q (w 0x162a489c15b0ef6 0x33d62c2855f0472 0x1d32522c5e31489 0x196c51c4cf78022) (w 0x33e65d5846a9473 0x151267dc2eb1741 0x33f630683a318aa 0x4ea67fc01b0e1d))) (q (q (w 0x5c38f4cfd99fa 0x205a680c0110036 0x2ea2681c63f0c7a 0x9a45e84ba989ea) (w 0x341e2f18a389a0b 0x189c52b856905b1 0x3426182863d04c2 0x33de00d801719ed)) (q (w 0x532685c05d06c9 0xec1b2423b8476 0x1a0c11d869e9a1b 0x4400d86e48477) (w 0x34461848b4c9a1f 0x1ac2689c5ab04fd 0x5c67f4d158d4a 0xd1c2164cff8022)))) (q (q (q (w 0x173c1848c249a2f 0x34662a58626984b 0x12da68bc0fd1a2d 0x27c05a4d1b8a3a) (w 0x92c12b81e89a3b 0x347e09581e884af 0xb7c09d8137011a 0x348e100860e9a43)) (q (w 0x3122103c129040d 0x33fa692c47908f6 0x343a693c3ed07e6 0x26d40f44d0f802e) (w 0x85c0cc4d2985be 0x34b66108a031a57 0x81a697c06509c5 0x155430d42078202))) (q (q (w 0x81e00c82069a63 0x9fa699c38f06cd 0xfac24d4d3583ea 0x161a69cc6471a6f) (w 0x14cc6764d3b8aaa 0x1b62676cb0f09f6 0xe3c1af4d3d8d2a 0x350656b83169a7f)) (q (w 0x139a6a1c2691555 0x351627b8bef97de 0x22126a3c85f09c5 0x21aa6a4c7b30fa2) (w 0x28e26a5c0210052 0x353e10f8d4d83ee 0x4126a8c1771255 0x40c3ef4d53808e))))) (q (q (q (q (w 0x15942714d558202 0xfb41f987c69aaf 0x7a447e89f69ab3 0x356e07c811093ef) (w 0x34e26aec4750f8d 0xe6c24d4d5f88ea 0x18c423b87cb0c0e 0x11e43e34d618bd2)) (q (w 0x35960a5873c9ac7 0x28aa6b3c39106bd 0x191c5874a2b80fe 0x14cc27d84c29ad3) (w 0x35b629f81e89ad7 0x215248ec91d12d9 0xe7c2a34d6f88b2 0x197462f4d718986))) (q (q (w 0x1f2c4e286069ae7 0x1ac2aa8c40938b 0x9545154d758c36 0x117c1a5842e84ab) (w 0x35de31c88369457 0x1d32645c5231915 0x26e46a24d798202 0x1dd618287749af7)) (q (w 0x31026bec54b1449 0x15cc3154d7f9866 0x11bc23987c69b03 0x358e23d8d629b07) (w 0xb6417385690cbd 0x361e03081129b0b 0x162a6c4c54b0801 0xd1c6254d8b846e)))) (q (q (q (w 0x363e2db84c49b1b 0x25fa6c8c2370b11 0x1ae26c9c54d068a 0x365e14d8d95842e) (w 0x30ac2964d9996fe 0x2c660a58b189857 0x127a47fc30711fd 0x11dc24c4d9b87e2)) (q (w 0x367e09681349b3b 0x317a6cac2d11b29 0x17346a24da18d2a 0xd341a58c4a9a8b) (w 0x36960cb86d49b47 0x5ca6c4c33f1b11 0x118440c4c7d98fa 0x369e2fa889b0c96))) (q (q (w 0x24d26d4c8d709d5 0x36ae2e7856f0612 0x22d26d6c2cd0275 0x7cc6664247848e) (w 0xd926d8c2b31b5f 0x217c5964db387c2 0x2b1c16f8ac49b6b 0x3dc1a6897e958f)) (q (w 0x5646b587829b6f 0x2b0e56182229ad7 0x10a2433c16710cd 0xeec24d4ce799ce) (w 0xf844e54db98786 0x1bae37582fe9b77 0x25e26dec0731201 0x36fe2f486230792))))))) (q (q (q (q (q (q (w 0x241a5f6cbed15c1 0x93445a49078296 0x220c18b48b5862e 0xa143b8876e9b83) (w 0x370e29d88828ee3 0x2b5a6e2c2010301 0x28c0f44dc79366 0x372e07e842a9b93)) (q (w 0x33c62608cf10989 0x139a283c56f0a0d 0xbfc2834d479a8e 0x3502283c2df05d2) (w 0x5c3824d419106 0xc5a6e6c01b0022 0x3bc0a44247848e 0x158c1c481e88293))) (q (q (w 0x17ac2f682230aca 0x373e29c853b0b7a 0x37462b085631445 0x1fda6e9c53b03d1) (w 0x9444c14dd589e6 0x4b404a87c69307 0x6026ebc1370276 0x7e42614dd9801a)) (q (w 0x6246c441f9990e 0x5a447288369b13 0x2c9e2768b2691cb 0x2b0a099c20b0265) (w 0x24d2561c5bd0bba 0x17b46b649358aee 0x376e29e86069adb 0x377623c847b1b99)))) (q (q (q (w 0x321e30385bd190d 0x4526efc86704fd 0x36ac16f405f80be 0xe6c3e54dab8c16) (w 0x182c6b6860e8f97 0x36fc49a4d6d85be 0x1f2e3e58606926b 0x348e29f8d231255)) (q (w 0x32ca6dfc201098d 0x23c1d24cb38a9e 0x378e0b1827e9bc3 0x6c2493c0e3124d) (w 0x8cc6d44de580c6 0x29726d4c0a70146 0x18c446e4a5d8726 0x264631f899091bb))) (q (q (w 0x35aa0e3c647038d 0x7f403c4d6b82be 0x12f618e84bc80f3 0x27da671c27119c5) (w 0x13cc6e749f7923e 0x31e618e8c789b9f 0x322a190c3211919 0xc746d14c8b8a16)) (q (w 0x32362868cb2863b 0x3042115c22b1b51 0xc144324c11832a 0x1e0038d2c90cb) (w 0x337a659c63d1b09 0x13d4563431b8636 0x2c1e5838b86958f 0xc825c3c40719c5))))) (q (q (q (q (w 0x37410343218a1e 0x81e31e886481bb 0xc6a432c2eb1965 0xeec270431b93f6) (w 0xf640368c4a9967 0x183c2f68dd299bf 0x2712671c2df0c16 0x11c46ae4d2d8bd6)) (q (w 0x154c2a684bc9abb 0x368e0fb85869b0b 0xd8a63cc18f18f1 0x27f266fc35f19be) (w 0x32c42af49fd8d36 0x374e09681429b53 0x27ca6f3c1670505 0xc246c049f385e2))) (q (q (w 0x2040914d8188f6 0x13bc2b68b049bd3 0x15c45814deb894e 0xfb424d4b039446) (w 0x37be6ae849a9bdb 0x12626f8c64116e1 0x14cc5654df388e2 0x37d6323857b1ad6)) (q (w 0xb7616e8a0903d1 0x57c3c48561138d 0x16f430549c782b6 0x35e60818d789413) (w 0xa0a3b8c1690ee1 0x3dc2154df784da 0x37ee32184369bf3 0x2a626fec7a10f2a)))) (q (q (q (w 0x127c0048b8b1be6 0x38062df8b349bff 0x125a701c5eb0c0d 0x3844b24e0587da) (w 0x116423087f29c0f 0x141e28388868fe7 0x107a704c5650b45 0x382e19d89430066)) (q (w 0x27c2706c2eb1169 0x234418f84050cc6 0x29f424683d5097a 0x93c18b431f88c2) (w 0x2092707c2eb19c6 0x1232708c7b90ede 0xe4c19a415382a6 0x146c2be88049c27))) (q (q (w 0x1abc10f865a8afb 0x2ff416a892d100a 0xa14141851b0a42 0x14862fa81690ede) (w 0x18be323862f1039 0x24b604580eb0275 0x11d470ac0a1028d 0x51c1de80ba9c2f)) (q (w 0x7b42c54e198142 0x8940f44e1b83ea 0x38762a5889e844b 0x2fca6e7cdcf0c15) (w 0x5ec4a14e1f8062 0x10142244e21894e 0xcc4459444988ca 0x1b62459c17117f2)))))) (q (q (q (q (q (w 0x10ac3ea8405183e 0x388e23083b9183f 0x383a712c3990679 0x19246e1cb511b86) (w 0x111c33c81269c1f 0x35d460c44478856 0x2a241a3829d1406 0x19e607c886f03fa)) (q (w 0x1b742a58ca71511 0x1bde07c86f701f2 0x19e633c87b909ea 0x101c5c384470d25) (w 0x1ac1598c410332 0x3064462821700c2 0x7f41348b7f0536 0x1dac706444781f2))) (q (q (w 0x111c33c4ca78c96 0x310233cc4cb0346 0x2e742158d75880e 0xbe465387af0fe6) (w 0x1c4394867905ea 0x7f460c806100d6 0x132c0d1844701f2 0x1fce59587be8cf3)) (q (w 0x68c26584470cf2 0x101c555869a888f 0xacc0cc8c410d26 0x85c0118c9303e6) (w 0x2dfc14d8c19118a 0x3e40fe8269043a 0x329e6c4889e8cf3 0x1d326c4c90b173a)))) (q (q (q (w 0x19e43d54e0d81c2 0x111e22384cb0346 0x9a410e8a9f0cf1 0x31d43d54a9f81f2) (w 0x111c60c8a9f0f16 0x3844a744478996 0x10ac17c8d74929f 0x3e40fe8bbd173a)) (q (w 0x118407c8d88953f 0x8d468f81449aeb 0xef61fc83bf077a 0x86c3aa8bf91881) (w 0x280c30d853f0082 0xbd444188db0532 0xabc2ee81a3048e 0x2314166860b0c1e))) (q (q (w 0x1d24134874503fa 0x132c32585070ec6 0x34ba68fc4470e8a 0x2bd425c854b1aa2) (w 0x17b401a84170c32 0x28242da85bf0bba 0x118421c860b0c1e 0x231416682af0ea6)) (q (w 0x34be22387491a3e 0x1d1469785070ec5 0x30cc1104d2f888e 0xbe410c8a1f0aaa) (w 0xf7c16a86af0cb6 0x10ba6c4c46117fa 0x3f414d8e27808a 0x1d8c6c4874e9c53))))) (q (q (q (q (w 0x34bc32486330eba 0x1d4c10e88c503e6 0x9a43ac85f51a3e 0x2ee268fc4470e92) (w 0x37cc004849f1716 0x362632184311a5f 0x2b0c5e9cbd30501 0x9a4629875509de)) (q (w 0x1d1c6c4875308c2 0x347c32287490552 0x348c6434d89888e 0x1d241348bd29c57) (w 0x36243b1862d0bd2 0x1002223c4471a3e 0x165c2c681c30096 0x12e27a849b1a72))) (q (q (w 0x2b2400a8257038d 0x139c20e856311ae 0x16fc2f685eb09c6 0x2f4e27a85b50b7a) (w 0x138c1e2801711ad 0x1074032833709ce 0x16d42df85ed0bd6 0x162269cc4f1094e)) (q (w 0x2b2420e4d8987b2 0xc8a716c5bf0bd6 0xcdc1c480170036 0xc9c20e4e2f8676) (w 0x44564801b1c63 0x3632564c389002e 0x36361b38365065a 0x2dae5b5810b16c1)))) (q (q (q (w 0x227c3ea83b1154d 0x14fc69c4aa7885e 0x34e63ad860b1742 0x35c07b8109063d) (w 0x100c215431f81aa 0x38d636083349c67 0x2adc32b8e230726 0xf7c65f83470212)) (q (w 0x35406b890311a6 0x25ca711c46114fa 0x1d471bc86b0872 0x38ee1c683629c73) (w 0x2bc202fc0f700bd 0x87c42d40f781ee 0x2a9e553889f0856 0x1dcc123c2eb048d))) (q (q (w 0x192c20e832b06c2 0x2fec325849b079e 0x114201842f08b2 0x68c6208d05007a) (w 0x9a407c829b03fa 0x2bc65bf82f905ea 0x160b481630009 0x35c0698af1055d)) (q (w 0x192c69c4e3d81aa 0x1144854d3985d6 0x118407c8b9d153e 0x111c2658e3c9c7f) (w 0x2e747138a9e9c83 0x34c69c4a9f81f2 0x8443587aa9c4f 0x68c2658e3f0052)))))))))) (q (q (q (q (q (w 0x389e3dc8e270f5e 0x37d4305819b17a5 0x2f4e32482eb19c6 0x389c27a8d750f5e) (w 0x3904157876b01a6 0x3446b4df5888e 0x253461c83bb067a 0x92c6ab85390a66)) (q (w 0x10c45b987cc8497 0x373c5db494d8c86 0x22d43144dcf85d6 0x1de409d8c551106) (w 0x182c2df841d05d6 0x17d444082eb16a2 0x25342238df501a6 0x389e22380d31bea))) (q (q (w 0x19146ba84ef1741 0x37d471380d305d6 0x66c1254e27888e 0x13cc2e68acb158e) (w 0x92e3208ce30aca 0x2b142d183bb1c59 0x734175824f0c16 0x338c2b2824b09d2)) (q (w 0x13cc32085cd0ef2 0x373a0e6cdf10862 0x35d40e6424b8c82 0x37d40698e2709e6) (w 0x37c44a641cd888e 0xc0445a494d8862 0x7f41348004958b 0x2b1e69c82ae800b)))) (q (q (q (w 0x36aa565cb2b103a 0x34c5654d398bd2 0xaba565c447039a 0x2b2c069878917a6) (w 0x2b225e9c1cd088e 0x23745cb853908de 0x17a42e78b9916ba 0x2b2c31780d317a6)) (q (w 0x207246ec1cd088e 0x18bc46e87791a72 0x2fea317c1cd1596 0x1f6c39e48dd8806) (w 0x2e5e1d48a0e9597 0x237623f88dd1a09 0x237462081a3055d 0x9a45bf829b042e))) (q (q (w 0x35c06984cb01f2 0x7f4317844701aa 0x13bc5818d6c8c5f 0x4ec5d085eb0746) (w 0xbac5a8860b1412 0x1e242e685f51116 0x73422380d30c5e 0x25340e6881d0496)) (q (w 0x2cac22380d30c5e 0x18bc0e687f28c5f 0x1fce1f18d0a839b 0x1194445c4050855) (w 0x111c0698ac691bb 0x342504c1cd0ea6 0x19402540d183fa 0xba457a8037055e))))) (q (q (q (w 0x181c6b4841d025e 0x17ac206844f0c16 0x191c24d83f11772 0x15942d0404b9abe) (w 0x183c2f682df15ae 0x12445dc8539161a 0x34bc6af804b08e2 0x7343a2844701a6)) (q (w 0x7343a98a090c8e 0x1624293857e8097 0x1b6466883d90b16 0x344013827e825f) (w 0x30401080d08a4f 0x100c195842b10d6 0x305c20c841f068e 0x11fc06983df0872))) (q (q (w 0x101c1c3457f88c2 0x1d742bf874e870f 0x73422387630096 0xb345be860c8aff) (w 0x9c20f85bf04fe 0x34c0688419003e 0x38a41c3847f0872 0x12c2bf826908c2)) (w 0x7343a48763088e 0x97 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150837085292667578302660231172),(3,1324114371378741267),(4,140752589619407),(5,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(26,14497235077),(37,76776124715049962888691799),(47,391835709717291015),(50,1040433780048076967),(60,21761550277852453192908804),(84,633898146196781234302221664406),(104,108097937136992260),(109,2435204416456364179460),(110,14899421331),(123,391853301903335431),(151,65799361937179488204363274760380432425),(153,1067456477390913684),(164,999903581216817175),(168,307041169708493862060008505410),(169,4685909895568966672416),(170,1148554810352263394),(171,218259904036963),(185,10773348923201055662084),(186,88255274414892394825711620),(192,810742502202318980),(193,1026919682631073957),(194,125355601207437),(195,1026919682362613892),(201,463926292795170823),(204,10847144907794660253702),(208,95668787273862),(219,11879637126),(220,851250156950921317),(221,123709555343455),(223,122059146903687),(227,9335137996365679403184),(230,9335092931777203462169),(233,222108194734179),(235,1806001728584532012),(239,6912925703),(242,14647106643978392584196),(243,508950742586228783),(244,102266259734690),(248,490917101146767368),(252,71335183677961894102442152),(254,67),(255,140753394712749),(259,1148553161084747938),(268,3355828239),(270,3557064724),(273,9187550532977523703905),(274,860289795288826018),(277,1108012517094187151),(279,69826371084375),(285,980482667179396270340092207128),(290,56631426015279),(291,1153060605579829410),(293,1139547611097522273),(298,95119098388615),(299,1085469776657326242),(307,12819259414),(314,102266662445202),(323,8707908163813707849909),(327,549493036112404519),(348,53881573187643),(349,4685972948712528855103),(354,508960090515251217),(355,1108009767241474203),(356,563017031214342189),(361,283753167957860360),(364,12685000866),(366,9445872475962495828130),(367,139100905914530),(375,1153060609002479789),(377,463926291520200745),(383,140200551743650),(385,14497235097),(390,4685914399718014181426),(394,1062975421308764293),(396,80273342496835),(397,123314603001751481291939888),(398,262474421489161483201370275844),(399,21103786597939839796506831095622459413),(400,30226798351064124178899015),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(409,262470492037476336092465086468),(410,1459221259950268420),(414,125358017388676),(423,2150098843603384418182525842767876),(424,12027736546106405347334),(425,12027736550504854511622),(427,616568497283720817802066059390),(442,15053020595190753755202),(444,923326993851793540),(446,20771337619641134942900394858547036164),(447,932334193106534532),(449,810742502202318997),(450,986377388634980484),(451,6308945939),(452,119860593524899),(473,38387453479846891496267846),(475,140754468946101),(476,572019280922140745),(478,39881383650819292809933953101630554254),(499,16980590828),(500,2271892346101135253292025345753104),(509,17248190604),(511,131956429430928),(512,1071984270166769830),(517,1751949738842415122),(539,1153058410315186401),(545,32040076413527476763377691),(546,1801492083522560018),(547,9335092931777203462164),(548,572007736318550042),(550,120411020026004),(565,311992929976338370547801489474),(566,311992929939422362203222278210),(594,213861857525859),(597,37782953708079925550268453),(602,454917440850272261),(606,30830486416546749686530052),(622,328789163828887577),(623,8560320698774472663204),(626,140204713124028),(628,9335174030110768922792),(639,572024229798355023),(643,140204712976546),(644,508950742452011053),(649,508960090515800137),(650,62128782958640),(651,15089828501747421822980),(652,1012666085185398941849200246788),(656,42040648774174377038677962332563644436),(659,18135842874284427750555654),(662,13429734148748914294828),(663,307042983687519092713074475057),(664,307042076661112988414421516332),(674,1080994217999302828),(675,1135039063399170220),(676,1135037413527748780),(685,13503521126143398363182),(686,13503584177088541343790),(687,13503584176538181550126),(691,1153061708514320574),(693,77380144848956864486310063),(698,1144046262788341966),(699,1080995317645164718),(700,1144046262788145326),(702,76471494638416292490231889),(704,441403896880578610),(716,2150158270771006118243477641109550),(717,21103644603738431038246131261432184836),(772,69825297104934),(777,1000293939306824141793743487026),(784,1010196855158174857030877593632),(787,1153061708313116862),(788,108313439240333),(791,76473081297118850762317849),(811,1751936540138848260),(812,47834259308569),(813,1751958533056086060),(814,1787965337157812228),(815,633901471333153050184327233708),(816,1823994134176776196),(817,1842008532686258180),(818,140750240481341),(819,572025878461669447),(821,3350793),(823,572025877991931983),(824,3252501),(825,131399223705680),(826,25994340200031293565616132),(827,3252503),(828,3763527633344072458260),(830,3350811),(835,3318049),(836,3350817),(838,3219749),(839,3252517),(842,3252519),(844,3350823),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(853,3285297),(856,224307217989731),(857,8560320698774741164228),(860,4649056922774018572332),(862,3350847),(863,140203907621009),(865,3219781),(866,3252549),(867,3318085),(869,3187015),(871,3252551),(872,3318087),(873,1010191112170186332089059213378),(874,262463237744553761983627837444),(875,14942340130748496445506),(876,14610298737421724516418),(877,1787978535861379090),(878,69826370846742),(879,1837518131762454546),(880,314470623812366244741155962896),(881,32040076413534074168787010),(882,756685010740740136),(883,216060880781411),(884,138554573168781),(885,1148557008569884834),(887,3219805),(888,1026913079789002789),(889,3318109),(891,8560329651539981877273),(893,3318111),(894,80273342496875),(895,3187055),(896,3285359),(897,1026900988382969956),(898,80273342496840),(899,729663412976517192),(903,1134987379439861884),(906,1143994578694602878),(907,1080944183911415920),(910,80273342496854),(911,1035908187637710950),(912,684627416702812184),(914,1153060609002791128),(917,9445872500152691007636),(918,1008886589873487968),(924,68726725271643),(929,51682885287961),(933,118761350267033),(934,810728206269186100),(941,16980476129),(946,140203907317905),(948,9408961006405741690977),(951,486444288650321940),(952,9445872431973909471252),(954,140204511797470),(960,94295812969522609358311713080224275525216212688715782),(967,1031448572636463213),(974,105011884302446),(980,486444289657053225),(987,391858250309730311),(992,70126147164355531113824388),(993,454900949786730537),(995,1117012568181407864),(997,9445872513900076630225),(998,9445872508401713086612),(1000,1035926876180766772),(1001,1765480327390117934),(1002,119989355976491107170304004),(1003,8855473082259450224692),(1005,508929300297359377),(1007,1116972980930379896),(1009,14094073925),(1011,4612194980714644938793),(1017,508946894765039623),(1026,9335115454171709292638),(1034,67627347927078),(1041,68726724984891),(1047,1080924390957080656),(1053,508966136889974829),(1055,563009333827960868),(1057,104466155225230),(1059,4575269945379467436078),(1066,463922444504809545),(1067,69827377741886),(1068,95118830026900),(1069,69825297276990),(1070,140202833805520),(1071,1144046262788087982),(1072,56629546762262),(1073,463922444504735766),(1074,77077913376036608451936418),(1075,2576128482901506729126833940480006),(1076,572025879736934462),(1077,508960089106317320),(1078,328780366661992465),(1079,8254898198),(1080,1013432525396541492),(1081,51682885394454),(1082,16846094484),(1083,508960090381459488),(1084,4161183766),(1085,140754603188460),(1086,84122774044758),(1087,140204713124076),(1088,141303955292256),(1089,12819202210),(1090,60480052568134),(1091,17114833084),(1092,123709152469145),(1093,51683154124822),(1094,77380661380308377741394082),(1095,10268639272),(1096,977373488384573480),(1097,140754603188412),(1098,140202833854680),(1099,17114603736),(1100,119307280056392),(1101,141295700902008),(1102,8053391384),(1103,572017632124526614),(1104,118757524684936),(1105,12147032088),(1106,102266461036706),(1107,136905774579798),(1108,1153060609002873020),(1109,98966314582056),(1110,10268082216),(1111,262470492037476332793191841836),(1112,140202833264782),(1113,454903698095767557),(1114,9445872480911237595281),(1115,15053034108739421585474),(1116,8412399913481976782872),(1117,1080994217999171732),(1118,69825498669118),(1119,1153061707440586905),(1120,572019281996005438),(1121,74961813094420552090353724),(1122,4026966036),(1123,69827377725500),(1124,454896551270432809),(1125,1144037465621381275),(1126,9371954905175142088846),(1127,563000534983155732),(1128,572010484829143110),(1129,508960090515644448),(1130,2271904730338006202848682145497134),(1131,13826056326),(1132,13826056359),(1133,4161183782),(1134,69825095983126),(1135,122058542530583),(1136,72543814246061062355009672),(1137,83572547723273),(1138,9371981886634758414377),(1139,76171182117838041390874820),(1140,11207589910),(1141,454892702644117542),(1142,563012082606932016),(1143,4026966052),(1144,11990861078954968186946),(1145,563012082606768164),(1146,103912238432364),(1147,137453853434066),(1148,508960090381426720),(1149,508960090515308561),(1150,1148555905367113890),(1151,140202632241302),(1152,508960089106333704),(1153,4169401049959085973529),(1154,360328107062009881),(1155,436871705521209361),(1156,51682885550105),(1157,572010484829044761),(1158,3557081110),(1159,328801260268757017),(1160,563017029805252677),(1161,734156016010969188),(1162,105011884277870),(1163,12617998476),(1164,62128917127235),(1165,62129789599789),(1166,4612194984565687418948),(1167,103915996954786),(1168,1130506872711053460),(1169,17114554578),(1170,79172421296209),(1171,103364361855109),(1172,756683907134595081),(1173,9335097462319832473764),(1174,12617654405),(1175,9408965512754617868478),(1176,648565628093014025),(1177,17593863831559),(1178,633902378470275652120437309614),(1179,238708374114467845),(1180,6198614968856924717088),(1181,14497234965),(1182,563003286044237904),(1183,47833453740054),(1184,47833453740057),(1185,1044961022799282309),(1186,47833453846550),(1187,328785314934104086),(1188,454892702174330888),(1189,623994319924237955880337088537),(1190,1139547610426384532),(1191,1540243),(1192,936845491127328910),(1193,572010485164728400),(1194,103365704056965),(1195,436900845800595473),(1196,125908578107525),(1197,328785314934104084),(1198,14094467093),(1199,3726571094801937383449),(1200,1144006670839177256),(1201,572024230469419055),(1202,14496727187),(1203,508946892819054609),(1204,1153058410315186329),(1205,14698381460),(1206,563017031214735452),(1207,1153058409375654104),(1208,1044961022799618212),(1209,14496727109),(1210,59380406312996),(1211,1044961022799282285),(1212,9445881522749001416894),(1213,9445818464106941358256),(1214,60480052420678),(1215,495452589698629654),(1216,508946894765039624),(1217,1085481871150817416),(1218,572024230469492830),(1219,1121523316177813670),(1220,103365704056977),(1221,4501505510174121058354),(1222,79167588868105),(1223,15089828501747556081668),(1224,140204511772897),(1225,1062975421308764229),(1226,4058770141607484596265),(1227,314470321470415540720478142508),(1228,103365704196244),(1229,102266460979345),(1230,56630419439654),(1231,60480052314153),(1232,119989097659022580941733892),(1233,69827377872990),(1234,563017031214735420),(1235,9076870067985173766183),(1236,508946894630821896),(1237,508946894631018513),(1238,8781505959783715618961),(1239,9076843046387409543207),(1240,463922444504735785),(1241,1126004373065261234),(1242,12617998484),(1243,131948912369735),(1244,9076843046387410083975),(1245,104463672131679),(1246,1121511769090990233),(1247,572025879736934494),(1248,9445881518900173889726),(1249,108307264643080),(1250,77380587633869427754934488),(1251,1085495069048594558),(1252,69827377856604),(1253,360328106927792145),(1254,9372026932528314458153),(1255,495452589698654246),(1256,9445818464105330507885),(1257,572019282331623472),(1258,508966136420106257),(1259,436891499951816712),(1260,463926292795432998),(1261,9334899247853350002782),(1262,8781650092566125265041),(1263,9408947495607328972962),(1264,8855473062466562695209),(1265,1080943080238358569),(1266,4685981958110806876201),(1267,9076870068535266418886),(1268,69827377872958),(1269,77380587354613809895219268),(1270,9445881518899099295766),(1271,1787965337627713540),(1272,123314603042287727034376258),(1273,76473413554700908003229841),(1274,60480052568105),(1275,1148517422460141730),(1276,2324505948611653345288),(1277,7584178224),(1278,2150187981331801415933833607741446),(1279,56826191981866680032894997),(1280,20771439051508284711458845205685714988),(1281,5838979091),(1282,4160954387),(1283,5570543638),(1285,999903580948406407),(1286,97926976340410233052758020),(1287,37480611536681379444654146),(1288,37480611545690227966836802),(1289,56631426072617),(1290,140754603065566),(1291,140754603065439),(1292,14497235125),(1293,4685981958111746515017),(1294,76471494638416292557340752),(1295,8523227183),(1296,27490542338055),(1297,1144034165945630846),(1298,130299712094288),(1299,140754602655920),(1300,792728651904958600),(1301,463924093772226582),(1302,7584178256),(1303,14093426709),(1304,572019282331623504),(1305,563012082607079492),(1306,16912310332),(1307,572025879736918076),(1308,3910984495093021786156),(1309,2150158270771006118243477641134124),(1310,140750106263615),(1311,125358419640461),(1312,125358419968181),(1313,8389484636),(1314,68726054076475),(1315,68725651243067),(1316,1026924081281564820),(1317,125356473647252),(1318,15302303785),(1319,69827176046639),(1320,9445818447610508075117),(1321,9445876983410548113534),(1322,846744907183357968),(1323,140203907317936),(1324,33853833920188962826453008),(1325,486444287844851717),(1326,3431418694817707868166),(1327,7181475876),(1328,3288719382),(1329,27491079413798),(1330,463922444504735769),(1331,68725651152941),(1332,68726255394893),(1333,56631425687559),(1334,56631627227183),(1335,59380540940324),(1336,463924644064911433),(1337,1459210814321369092),(1338,77380661380308928101482672),(1339,59380540940356),(1340,55531578957860),(1341,22542538678277),(1342,8523702366),(1343,69825297104955),(1344,141295700902000),(1345,9445881516150925017278),(1346,572024229395554336),(1347,563017030409003053),(1348,47833453936665),(1349,563009333827764284),(1350,436892599463755784),(1351,391857152945356807),(1352,108312969494662),(1353,436889300592959505),(1354,68726255132717),(1355,26391030702085),(1356,1026940575633997924),(1357,901258132033129809413424119852),(1358,454889953395154949),(1359,38387158331941709458644996),(1360,90712930852872),(1361,14094467253),(1362,7305658334849832984711),(1363,2576143349063638848935083852873732),(1364,69826370846779),(1365,7181320242),(1366,2271899778577775274351287710793772),(1367,15053047628335000698926),(1368,119860593524822),(1369,1148540515157377110),(1370,125356943515816),(1371,360328106927792153),(1372,887253111956381721),(1373,16846094532),(1374,56627600588808),(1375,563017029805285453),(1376,1153054008510218385),(1377,75869282704328803736100958),(1378,9445872479810853552273),(1380,1026940575633997972),(1381,74958714018894317625835545),(1382,122408425186410819356295234),(1383,119688342092277903713206338),(1384,436891499952111624),(1385,436900846203641888),(1386,906210194089666827543604756526),(1387,132503634845858),(1388,14462706768234515324934),(1389,549493036112404503),(1390,103366241173668),(1391,68726725247067),(1392,74357498236005667501834374),(1393,68723436593172),(1394,633902378359595187678180262094),(1395,4685981960860659916841),(1396,112712559526033),(1397,1085481871150817420),(1398,110621361574187586971574311),(1399,1144046262788169902),(1400,2821381855805134102044765684870913364693499908),(1401,563005485335814217),(1402,130307430326404),(1403,52232104517700),(1404,463914747386470468),(1405,17614360195764927892965315670062546948),(1406,56631426162767),(1407,9445872500154570481852),(1408,9150566960191495512184),(1410,9408961004756541432034),(1411,17181941941),(1412,563012083211083824),(1413,756688860172288040),(1414,1139548160853377249),(1415,1153060609606951141),(1416,1148550411634221218),(1417,51683154124870),(1418,855780146803818641),(1419,508966138030718993),(1420,508960090381033489),(1421,945863679726002184),(1422,508963389319012425),(1423,14698446996),(1424,463922444504735782),(1425,8892375604550803300525),(1426,572025879736918108),(1427,1085497268072390820),(1428,1121526065091354820),(1429,2089213),(1430,1121527164602982497),(1431,51682885648409),(1432,572019281391935567),(1433,17614177713508382658974751463701684228),(1434,14497235013),(1435,463918595744276488),(1436,1148557009912316094),(1437,55528894308372),(1438,508946894630887441),(1439,563003285842878496),(1440,17614096554156082120614521895129235460),(1441,70126147096801536703266948),(1442,9224480049372071608498),(1443,136904298971352),(1444,12147966100),(1445,8187830325),(1446,9445881516150320775343),(1447,140754602959056),(1448,17181941996),(1449,17181942010),(1450,1153061708313141438),(1451,123709957996697),(1452,1153054010859307153),(1453,140752589668433),(1454,9445881521099398504670),(1455,69825498636355),(1456,5839020054),(1457,9445818463007429755049),(1458,9445881514501254799550),(1459,999914030134444182),(1460,1153061708312993982),(1461,391853304252145685),(1462,1139543212245655740),(1463,2535578531063748523536143618441232),(1464,1153058409979633880),(1465,1153058409308528856),(1466,4612240016713468903485),(1467,5152341178370962201361577613508743),(1468,71637304344289428509073540),(1469,6308945987),(1471,47832916992025),(1472,47830903496712),(1473,132506252411088),(1474,1153045214162190543),(1475,47830500802579),(1476,1153061706366836926),(1477,1153060607324987597),(1478,1135039063399170237),(1479,936861434247258248),(1480,1085480221950484616),(1481,77380144848956864620781744),(1482,9999712309),(1483,307041169708493862059874246722),(1484,140204713017569),(1485,98967322140813),(1486,51682885287958),(1487,112710277824657),(1488,9445872508401712857236),(1489,1148550411634647238),(1490,71939646596776409890603142),(1491,56631627259945),(1492,9408924972108949561510),(1493,314468809833471633322033012780),(1494,887308094182588581),(1495,75868803088981791937560744),(1496,1010197459141419770583825326102),(1497,4612235519709502054470),(1498,34155954870293305093595161),(1499,16980517100),(1500,981897982155882520),(1501,51682885484566),(1502,51682885484569),(1503,391851653038546966),(1504,9445872513896787853474),(1505,170161456337575601869779096912309474443270),(1506,972861642084851847),(1507,62129655373895),(1508,563017029805056045),(1509,17614238560735380151456110419145769004),(1510,563000534513369133),(1511,131957436235919),(1512,47834259144711),(1514,123315119627687931564097602),(1515,108314513014917),(1516,563012082607030308),(1517,122601385639958),(1518,130298906689572),(1519,140750240579633),(1520,490936345016475718),(1521,1153061705090981983),(1522,1044962122512236653),(1523,572025879535558743),(1524,572024229194080315),(1525,631425591254555267487008948396),(1526,74357756494929049721045126),(1527,9076843046387410321542),(1528,34155954870289455863111705),(1529,16845930644),(1530,14496079893),(1531,572013783632502857),(1532,454892702778163205),(1534,69825297096763),(1535,56628204609558),(1536,1153060606586691772),(1537,114903864623112),(1538,463926292795433001),(1539,463922444504473622),(1540,47833453633555),(1541,463918595274121235),(1542,68723436593188),(1543,4094124070),(1544,6912614447),(1545,495452590436966473),(1546,495452590638293065),(1547,5460659632017125220422),(1548,47830433693704),(1549,423386199231766547),(1550,463918595878494230),(1551,18777495625972224684323762183325532164),(1552,5838782483),(1553,13503584176538181550119),(1554,1148555359436914863),(1555,68726724976693),(1556,131947905556497),(1557,277331515939669825596911108140),(1558,55531914371117),(1559,1153054010859307213),(1560,53332421533776),(1561,62127776063527),(1562,2515298598550835422096582739853378),(1563,2576128491667288936085707345477676),(1564,15235317908),(1565,53332622811168),(1566,1080990362929848399),(1567,1121528263174127640),(1568,252559716987521837668862312452),(1569,2028404386586195586886435954900998),(1570,508967237542551600),(1571,136905774579814),(1572,1008926177124515936),(1573,262470492037476332790507159556),(1574,436896997912944708),(1575,60480052051990),(1576,69825901010991),(1577,454892702778335252),(1578,15906218132),(1579,32040076413534073967444034),(1580,572024230469533775),(1581,572004986935435337),(1582,140754603065569),(1583,119687567288493311217205314),(1584,454892702644117512),(1585,3726571094802407170073),(1586,105009199357977),(1587,9076870067985174806567),(1588,572025878663061566),(1589,463918595744276548),(1590,1148554810687815905),(1591,549493036447842323),(1592,1148550411634647206),(1593,4612194981816908029993),(1594,391853302507315220),(1595,262474119626695511910847709250),(1596,2150187984958800258232302042423335),(1597,56629010014249),(1598,262473513614020486333089488900),(1599,56628070391816),(1600,20771378196846996932004104412875571244),(1601,56628405936150),(1602,1062975421307985957),(1603,633901773380113489854272471208),(1604,463910897015136273),(1605,309519165997544756919495245870),(1606,279808000370424893023302664236),(1607,136350717378613),(1608,463918593932075033),(1609,47830433603591),(1610,1148555360645005502),(1611,797192662938886152),(1612,262474118076930293647676858374),(1613,463922444504473625),(1614,216195324652494865),(1615,9445881521099197178046),(1616,572018181947047958),(1617,999903582089232519),(1618,122058542735495),(1619,574473998380395573308752715798),(1620,572010484828782617),(1621,563012083210911821),(1622,56629009915926),(1623,328789163828871193),(1624,1652879341253935148),(1625,74357719601440902302277839),(1626,69827377856572),(1627,486445391383273513),(1628,495452589698629657),(1629,1026939476390805636),(1630,495452589698654249),(1631,4685981954812607651913),(1632,14497120409),(1633,17614360195764928003663795611616092181),(1634,563017031214809165),(1635,222657547345936),(1636,15369699461),(1637,572019281996005414),(1638,4575269945379467411500),(1639,2662693),(1640,14610330271413866733609),(1641,140754468454576),(1642,68726725247027),(1643,17114603728),(1644,941292458858586129),(1645,112712559730836),(1646,16980517093),(1647,153825243944818340661019213899207897399302),(1648,141304223744096),(1649,1153060609002422434),(1650,47834259308563),(1651,38387195193901912720580649),(1652,9445881521099398504638),(1653,391853304319385607),(1654,9445872508951535845545),(1655,1085497268072390852),(1656,626467786025566774630070681732),(1657,98530332314965985013850118),(1658,906210194089666827543739220009),(1659,981897982156111924),(1660,2150173131189928839054456693186604),(1661,1153060608935755924),(1662,9335178533160573436052),(1663,1135026966690889852),(1664,1035947774888738918),(1665,141304357847136),(1666,47834259169287),(1667,37783470239414393355223084),(1668,1148550411030175906),(1670,360328107061862407),(1671,981897982156013608),(1672,1153061708514443439),(1673,67623992074276),(1674,32040297805993102333558828),(1675,47834259333127),(1676,1153061707239112815),(1677,563012082606833700),(1678,792729751416569992),(1679,76473708716116335408111636),(1680,1139506374109200529),(1681,9445872504003733766317),(1682,1148541065248735328),(1683,9298172442926566744188),(1684,1139506374780403860),(1685,10847144917140509089798),(1686,77380587588826834210087128),(1688,572024230469156911),(1689,418877101442629640),(1690,490925348289396781),(1691,1153054010859307215),(1692,1153061709319823522),(1693,572019282331172911),(1694,10884056434532395089986),(1695,418877101442646084),(1696,9445818436616063385762),(1697,7181320245),(1698,9187519004477435986054),(1699,628947897750361596845895303334),(1700,8486312982319238668340),(1701,508960089105932293),(1702,4021867623168180912174),(1703,33551713361930227492012084),(1704,9335097462319832473769),(1705,83573018345609),(1706,1116976830361927800),(1707,74357830281905344559308966),(1708,9150598490336890331256),(1709,47830903496724),(1710,1117016417612955768),(1711,139104395993295),(1712,1148557009308385505),(1713,1148554259388268664),(1714,9150233644883486449689),(1715,490934695480574020),(1716,1139548160853319905),(1717,1139536611148849264),(1718,1153060608197116066),(1719,1004359347591594057),(1720,623994323909329235073576566948),(1721,2150175607069896720337864199553028),(1722,8560329651540653170713),(1723,1157562008867946598),(1724,810732055700734004),(1725,616568497062355382565319524489),(1726,131407545245776),(1727,2292164849161604518157858751168516),(1728,1148555360443424943),(1729,9408956494009484279928),(1730,314470926228392185669124931588),(1731,328776518169952263),(1732,508967236200374320),(1733,97314363244624),(1734,144296506903556983148246651605430898327556),(1735,1112516666678870180),(1736,97314363261008),(1737,4685981958110806876182),(1738,38085775481295445602770983),(1739,38085074311364760412979222),(1740,2555846079644826292149080385855510),(1741,1153054010859258061),(1742,140754602959064),(1743,14698053772),(1744,89162190343223924555874370),(1745,508967235126427693),(1746,2150190453584585906418744278794244),(1747,9482766000939929952343),(1748,311994441502579288907440308268),(1750,9933258813),(1751,4575269945379467411493),(1752,4575269946479180365861),(1753,436889300727111688),(1754,628948804444721803116825395297),(1755,495452589698260999),(1756,140752589545671),(1757,436889300593090577),(1758,4169401049959085973521),(1759,8707894651363545030829),(1760,1153024870512427170),(1761,140754468872354),(1762,851279296895164548),(1763,75566755912345146663248034),(1764,837764099563708551),(1765,51682885648391),(1766,119860593524808),(1768,8892407130847169839230),(1769,122060489080982),(1770,1085495618804056136),(1771,9150512905448879980664),(1772,810742502202318983),(1773,1153060609606852813),(1774,140202699489352),(1775,21103644531929747772438322035992707078),(1776,1062963875027648657),(1777,270245118056177705),(1778,328789163828887559),(1779,238718270792957957),(1780,7969682573058819367045),(1781,1148554809681158351),(1782,1153045214564835473),(1783,9445849982155896750200),(1785,140752589643992),(1787,29139474219027),(1788,423386199231766535),(1789,1139547611433074913),(1790,76473634933637040980099112),(1791,9445872501804441993316),(1792,16846094405),(1793,140754468831451),(1794,1013431976446255249),(1795,1769619),(1796,77380144830941916288123055),(1797,1044961022799708293),(1798,810729855536627764),(1799,16980517026),(1800,72543961702884874863845396),(1801,1459221261091119108),(1802,999912929481638033),(1803,1013423728363749521),(1804,7637807827212045525128),(1805,62127776047141),(1806,1076430136238858262),(1807,137998642552965),(1808,1044962122512277637),(1809,21103786585557416572568136113136541717),(1810,125358352932996),(1812,51682885386247),(1813,633901773380113489857359544488),(1815,125908712800453),(1816,7231853341407437701252),(1817,116004785676310),(1818,1747451636101980164),(1819,614085964939923828865220812808),(1820,5030592224787856006063888898793497),(1821,364833905914200072),(1822,42041865849984028104662701788539068437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632530,get4 s2632530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0a2bfc0c101a1 0xbac3058ba109de 0x25343a984610c8a 0x734223876301a6) (w 0x62c46d4a098096 0x2822581c2f9158f 0x12c4a687530496 0x12e0e6844701a6)) (q (w 0x12c0e687450a0d 0x4ba283c0e5088f 0x253621584050faa 0x38ba05bc09b016d) (w 0x107c32587cd0012 0x141c2198419081a 0xefc00b4507888e 0x36245d54a098732))) (q (q (w 0x1a925bec4650c2e 0x280c1c38bb1042e 0x219c20380fb1842 0x23140f982691676) (w 0x3f45104bd3843a 0x2f4e1348bd31443 0x63c21186610c25 0x2aa45fe82991406)) (q (w 0x59c5e982f7181e 0x2fee134821d1676 0x34a405389bb070d 0x24462480d11106) (w 0x1cb4096801f0126 0x2fec09d894f026e 0x1de440981fd059a 0x184a053c2691442)))) (q (q (q (w 0x2aa414c861d0846 0x219c33082f70bce 0x2df2309c2691442 0x280c1c389bb834a) (w 0x9c0b186131842 0x342e46488c504fe 0x7f41538795014e 0xee41348813020e)) (q (w 0x368a053c89901ca 0x31025becb7d0c2e 0xe1c4a6842f068e 0x26ee0b189ba929b) (w 0x1cb2053c11b014d 0x90439980811c0e 0x7f45fd827d0366 0x16c15387951026))) (q (q (w 0x119c4dd4d298246 0x308450183870fd6 0x9fc46480270c26 0xa9c3ca8d29118a) (w 0x394134881303fa 0x2df2053c817014e 0x7f41dc894d108e 0xbdc17c829b1026)) (q (w 0x1fac4a6c2690532 0xe1a4ddc01f0bea 0x1435284071762 0xa9c3ca88c902c6) (w 0xbdc00f89bb04fe 0x40414c872d05f2 0x204c26580a701de 0x342053c81704d2))))) (q (q (q (q (w 0x41c2fa894d01f6 0xcfc5528732929b 0x29ec1b189a90312 0x2fec4a680290042) (w 0x40c01c881303fa 0x204c0fe83b91a16 0xa9c3ca87eb04d2 0x1ebc40e8817014e)) (q (w 0x29e22384cb0a0e 0xc9c283c323082d 0x5c008801b0712 0x127c004872507e2) (w 0x29c4a6c6470866 0x28bc3e149bb888e 0x34c20f4aa58ee2 0x1f0c5fa828496fb))) (q (q (w 0x1a945574bb182d2 0x9a429388c4955f 0x17b429d8d408a4f 0xb3429dc60b0c1e) (w 0x2c9a694c7791a17 0x23240b0880f0a66 0xa9c3ca8d2904fe 0x26ec22382690c92)) (q (w 0x25342234d29814e 0x29e0538d290f5e 0x2e824c9c51b1325 0x9a44644ba181ca) (w 0x34be16688c89a53 0x34e26a0c2ab0ec5 0x103420b4d398f0a 0x36ae68c897e9b13)))) (q (q (q (w 0x57c27583c311ad 0x370a1e1c01502b6 0x28bc3d44dcf8f12 0x4fc4658146945f) (w 0x14ea465c09f1c32 0xa843b54df18f0a 0x386607c89069beb 0x1fda713cb070f7d)) (q (w 0x1722716c73d00e2 0x57c1c48e3f881a 0x241c3974e4182ba 0xc1e18382749c87) (w 0x2f062f483091781 0x181c01a8af5082d 0x1dec65b877c95eb 0x2edc29d851b0ece))) (q (q (w 0x92e274824b05d6 0x16d42dc85d315e9 0x33b42f58e2e8ba7 0x17ac5874bb7961e) (w 0x2cb459485631c5e 0x14cc5a84ced8a66 0x391e19587a89c8b 0x183c2df851b083a)) (q (w 0x343a724c2cd0c16 0x127c004872507e2 0x16bc5ee8b0c8e4b 0x5a455288c90b7e) (w 0x2a963b880d31c92 0xe0e26383830839 0x2ef25eec46f16b9 0x343a724c2f508b2)))))) (q (q (q (q (q (w 0x392e1db85eb1abe 0x17ac1508d5f1771 0xb943078539076e 0x14ee1c4853a9773) (w 0x31d4089806f14a9 0x1f8c4f5406f81f2 0x1f8e1db85bf05ca 0x34c2bd85f500dd)) (q (w 0x14e47258bb90fc6 0x159a037c2e50c1e 0x15ac0f447e3860a 0x16f42f68d5104ae) (w 0x1d3a12bc4fb0a66 0x334a2b5c757182a 0x23da4f5cb7f05ea 0x17ac2068a5588e2))) (q (q (w 0x3546620829a9773 0x32ea725c6950e25 0x95c5db4cbb806a 0x3936595881c84af) (w 0x2502727cbe312fd 0xd144a04e518322 0x5c2834e538322 0x39c06f8b8b0712)) (q (w 0x1f3424f8d2d0b7e 0x33ea283c433138a 0x10cc00447cd81a6 0x67c1aa84ea9a5b) (w 0xa7c3df4e558ae2 0x17a43e588be9caf 0x100c5ed89788f97 0xbd4069841d0b72)))) (q (q (q (w 0x22fe07c8b7f118a 0x34624bcce330839 0x3e4544897f05ea 0x39662dc841c9c67) (w 0xa1a283cd2d0a0d 0x2c3c45484e90b7a 0x32ea143c4f90a66 0x183c30585390b7e)) (q (w 0x2e2c24f453985d6 0x22a64e285bf1976 0x32dc3d545398a72 0x2a943924cbb8f22) (w 0x10c46ff47258862 0x396e2da8dfa9bff 0x2aea587c4f9161e 0x2aee307860b0972))) (q (q (w 0x5c72ec389064d 0x381c66485bf1bb6 0x396a6edce2f082e 0x2aee218860b1576) (w 0x44a5c2c3eb1709 0xbbc16e4e5b81a6 0xbbe22c842e85bb 0x6441a2899d19cd)) (q (w 0x3e41778e32933b 0x339e17b86a285df 0x216a5f1c2f517c5 0x2c844318855052a) (w 0x1e543c887a512c2 0x342c4644e33974e 0x397e13487990efa 0x2a5a730c7671b85))))) (q (q (q (q (w 0xe1c423c0d1108e 0x28842308b0317fa 0x1e246854e6384d2 0x2cec4648a5f1cc6) (w 0x12c0838e6102d2 0x9a413b85f51cbe 0x342c05388109a17 0x2d42685c2771c66)) (q (w 0x2cac6854e338a36 0x342c3bd8dc29a17 0x4fc22581469a17 0x2c1c3b58dc28897) (w 0xcac45f4d0b9a16 0x342e7228d0a917f 0x28841c382f71bbd 0x29fc4334ddf84d2))) (q (q (w 0xe1c6ef827f1442 0x7a253fca7d04d2 0x15cc5b4425184a2 0x2e84583804a96d3) (w 0x182c2ee89850f32 0x221c4b087a50f3e 0x1dc651787709743 0x20ac28d85bf1c4e)) (q (w 0x2e84443860f0c16 0x38444c2881e945f 0x47c68f87d70ee2 0x300420e841701a6) (w 0x186417a81ff0a8a 0x146c23085d10c3a 0x182c2ee85bf0c1e 0xbac5178ba1160e)))) (q (q (q (w 0x39420e411f9a16 0x64461080d08a8b 0x29ec1348a211922 0x342517c191118a) (w 0x221c3d24ba1870e 0x347e17588929803 0x21344e68b170e81 0x14fc44188b51bbf)) (q (w 0x38463c4860f0a36 0x3842722c3df1385 0x342c1758c011a3e 0x16a442a4c01823e) (w 0x30a439d4d1f930a 0x187417a88b51853 0x1e0c246860b0bba 0x397e03a8b809c23))) (q (q (w 0x11847084e618fea 0x38466858c0105d6 0x2d7c53f8e6317f5 0x1cba5afc46114fa) (w 0x111a5fdc773116a 0xbd45fd4e65960e 0x23ec30585dd0c3a 0x30042308e1111a6)) (q (w 0x398c5e948fb85d6 0x29fe2308a7f17fa 0x1e7c41c87d90bea 0x384615087b897f7) (w 0x35b25fdc10717f6 0x1d740a5873b158a 0x2f7a562c78317f6 0x146c29f858b1106))))))) (q (q (q (q (q (q (w 0x1d9c3c883df0c1e 0x28f611b8a3c97bf 0x146c2ee858b0c3a 0x11841ef860f0c16) (w 0x17d45af8bde97f7 0xa843d54bdf820e 0x1cd25efcbdf17f6 0x1df417a814b116a)) (q (w 0x17744c2861d0eae 0x1184308804b0c16 0x35b60c88cca97f7 0x2b145ef8b0717f5) (w 0xbac600811f1a16 0x644627411f91f6 0x21ee512887a91f7 0x321a562c3df0ff5))) (q (q (w 0x132c4e9851b0a0a 0x273c3f54bdf8ba2 0xbac449881c97f7 0x32843a14c01823e) (w 0x186a650c189190f 0x20442a68bdf147a 0x182c29f85dd014e 0x342c08f88170c1e)) (q (w 0x28f6600861105d6 0x203a5efc0d318e9 0x1ebc2df8771147a 0x2d445838b530a36) (w 0x28fa08fc11f0f2a 0x22ec09d860d0b7e 0x227a3b8c2eb01ca 0x183251ec54d01f2)))) (q (q (q (w 0x4ec45d81851242 0x1e6422388bb81da 0xbac3b88747147a 0x19243d289610f3e) (w 0x248623f811f0c66 0x47a51fca79141d 0x398e23f8c018c92 0x20aa733ca210cb9)) (q (w 0xcc44354e698c66 0x398c3b84e6b80da 0x263e034898e9cdb 0x145e5bd83870a2d) (w 0x198c28b88731c51 0x24da28bc38716f6 0x2b142444e6f80d2 0x39c61a58884958b))) (q (q (w 0x3b44f94e738a9e 0x39cc41b844713e7 0xf54246814b0e82 0x27cc3df4e738ec6) (w 0x28fc28f81691bbe 0x39d642285f5141e 0x39d473bc405165d 0x2a043b18ac51ce6)) (q (w 0x2dec4908e6d0bea 0x11fc08f86331cc6 0x2a7429784b6958b 0xfa4599833102d6) (w 0x283c24584890296 0x30f473843e996f6 0x1cec4f9804b1062 0x14be3ae81530296))))) (q (q (q (q (w 0x5a4179839514dd 0x27cc02587b91062 0x248461d814b0e76 0xbce7318e6d0eba) (w 0x14bc1798e7707d1 0x248473685f50eba 0x29f423f811f0c66 0x22ea179ce63158a)) (q (w 0x276c57343e985d6 0xfa402587570a9a 0x29ca297c63305d6 0x1ecc29087a901ae) (w 0x12c175857d15ce 0x32fc36083e914fa 0x17d4507869d0912 0x14bc53e863316f6))) (q (q (w 0x398c7368ac505e6 0x15f623f811f1242 0x8f42f3865b0dd9 0x162430c84570472) (w 0x15f41ea85530912 0x2b1453e89210bea 0x388c18f43d585e6 0x12c3eb82eb0a42)) (q (w 0x10ac1178a7d16f6 0xfa42f28985080a 0x2b14179852f0c66 0x47c4908e631cda) (w 0x3cc6c2431f88fe 0x16b4468842b0086 0xe4c0b58ab70962 0x147c2448585147e)))) (q (q (q (w 0xc7c1ea836907ba 0x2b1453e82f30a5e 0x47c4908e6d0bea 0x3ce7318b7b08fe) (w 0x12c3d88c91103d 0x3cc3aa863307d2 0x47c4908e631cda 0x23943df40f388fe)) (q (w 0x118431983e90096 0x3cc4908e631cda 0x1184734847f023e 0x3ce23f811f01e6) (w 0x305a179ca7d1089 0x34c3b7431f81ca 0x10b222bc51b07ab 0x258449c4521880e))) (q (q (w 0x47c324879f0c66 0xa5444f452f88fe 0x186410f855a8afb 0x23462d4885b1177) (w 0x24041af806d0669 0x71429848e587be 0x23941a28cf50abe 0x1a7435086c10e22)) (q (w 0x7161ef8c350a1a 0x712298c6330ff5 0x234c29841c583fa 0x3842472c5f51502) (w 0x24e6083892194fe 0xf7c49c8e610eb9 0x398c24688e514fa 0x2dec23f811f0a5e)))))) (q (q (q (q (q (w 0x2d7c3d549398bea 0x276e08385f50542 0x276c4f9c0f90e9d 0x101421589390fea) (w 0x239453e815302a2 0x17d45bd848b091a 0x11fc08f852f1cc6 0x14c6230853082a3)) (q (w 0x117c22d8a81038a 0x47c2fa815108c2 0x14bc07984a908fe 0x1c44610800a82a3) (w 0x1b40d4834519ea 0xda44eb835f19d6 0xe5c2c5839306d6 0x118454083dd091e))) (q (q (w 0x30ec29885f51876 0x14bc23f811f02a2 0x27c0cf823482a3 0x249c690899b0dca) (w 0xbac09b812b0ece 0x8fc03380b086d7 0x19b434f86610132 0x16cc373815703a6)) (q (w 0x1c9c1c3826905ee 0x22f417a894f06d6 0x7f425484050bca 0x1e641ef83b90f36) (w 0x4ec04489611a3e 0x19243cf86330f4a 0xbac072847f023e 0x3482044c2a10f16)))) (q (q (q (w 0xbd408d80999196 0x1d9c201885b0606 0x262058c0e50f4a 0x2c421580ef061e) (w 0x8dc02d80ad0e4e 0xe5c1c9858b10d6 0x15541a38089141e 0x39450e8c170a96)) (q (w 0x32fc1dc83df05d6 0x19243d289610f3e 0x17d43b3879b0c66 0x544079847f023e) (w 0x2484540408983fa 0x192408381fd0bea 0x1c4a04cc63305e6 0x21ac67a806d0faa))) (q (q (w 0x10740e2832b072e 0xd042018405084a 0xf7c2448c17068a 0x16cc37386808163) (w 0x41c0558269029a 0x146c64281b2847f 0x1d046ef80731396 0x1b428b4303939a)) (q (w 0xe4c67a886b0e36 0x110430681c50a36 0x2c4181823f0bba 0xd041a28837094e) (w 0x3941508c170f7e 0x7f425485f505d6 0x2eaa058c3df0912 0x21ac01581b3047a))))) (q (q (q (q (w 0x101c42d866300da 0x1a0c0a641c586ea 0x21ac4d5806d0cba 0x101c507839319d6) (w 0x6c211fc1fd080a 0x2c34d806d047a 0x1a044b3814c8607 0xe1c14a82f70606)) (q (w 0x129c282430383fa 0x146c0b084c70992 0x272c2c581b30656 0x18221b5c24100e6) (w 0x21ac2aa81a90606 0xe5c1c985850b16 0x10a41a381fd141e 0x12241dc823f0856))) (q (q (w 0x41c31982f307be 0x87c18145178bea 0xd1c28b88bd045e 0xee411f84290856) (w 0x2641ef84890162 0x54407985f505e6 0x19243198089020e 0x33d204cc47f023e)) (q (w 0x162c38881a909b2 0x1b403183950016 0x101c210890106be 0x2c622f84610b5a) (w 0x40c0df8ca500b1 0x1c54180809f00fa 0x39449680dd1a42 0x1e241b5874105d6)))) (q (q (q (w 0x116423084851502 0x17d431986490132 0x3cc23f811f0ba2 0x1a0a044c08902a2) (w 0x195c36040998cba 0x100c59a8362837f 0x2cba181c855068a 0x145e2238a190806)) (q (w 0x118403a83031062 0x17d43cf8a810eba 0x19242e880890872 0x1e62181c47f023e) (w 0x1d1c4b08bb50a2e 0x14be07684468a2f 0x1d8c5da8e39106e 0x2ae420b453188fe))) (q (q (w 0x8fe1ef8403047e 0x107c27084b90c19 0x3b42a585b90b7e 0x129c2238a1d1432) (w 0x2d0a25cc75705d6 0x14bc2828cc901da 0x2adc71c832b082e 0x8fc214833f0972)) (q (w 0x122429883b91a3e 0xf7c32485f505e6 0x10e408f86330a2e 0x38e211fc47f0ba2) (w 0x1d448184271cb6 0x145c11f84610ec6 0x3cc08f86330606 0x1744044843902a2)))))))) (q (q (q (q (q (q (q (w 0x19243fa408988fe 0x276c044847f023e 0x47c31987fb0f22 0x35b2079c08908fe) (w 0x100c50c415188c2 0x27cc3f7842b088e 0x1fd421c846102a2 0x18cc2e887910ff6)) (q (w 0x22423f811f0c92 0x3ce153808981e6 0x3420a8c341183d 0x19245b1423f9a96) (w 0x79607d81e48607 0x20ba25ccdd10b45 0xcd228bc50b0a1a 0x14be1b2835f004a))) (q (q (w 0x14c629786c518bd 0x1796247835f0726 0x317c32e81e50a41 0x77c1af8331065a) (w 0x101c6724521868a 0x9403b86690016 0xd140ef835f06ca 0xd14177407783fa)) (q (w 0x16141cb8a0e8c13 0x35c06a86628cd3 0xbec15988c50cdb 0x2b4235ec1fd0d7a) (w 0x1a4c60c86a10052 0xd04620819900d6 0x20be02281fd068a 0xd140fe85210bc9)))) (q (q (q (w 0x19a6334848e8bcb 0x1104117898b0851 0x12c3ab8a0f080a 0x7f42fa827704d2) (w 0x30ec24581530eb2 0x3cc595876308c2 0x1106451874882a7 0x3cc04481a302a6)) (q (w 0x30ec2028b9682a7 0x10bc215848d0916 0x133c258485b85e6 0x19a46218393116e) (w 0xf740e482b3091e 0x1ad436c8a8105f6 0x19743318317042e 0x229414d82f50016))) (q (q (w 0x20dc1348b7f01aa 0x4dc02587bf0256 0x21143c482eb053e 0x216c230845f08b6) (w 0x4540698c930042 0x17d40a980f90222 0x7f407980890346 0x1d1470741539656)) (q (w 0x15342be88c087bb 0x1d5c1ee875d1996 0x1d8c23082770096 0x68c22080f31656) (w 0x373a220c0f30112 0x35c33c44b19502 0x1141d884d3097a 0x227c258884c897b))))) (q (q (q (q (w 0x2240d185f5097a 0x12c607c842f070e 0x15f62fa8a811c4d 0x134c4688e4b0331) (w 0x12c42be889f0762 0x11421580890346 0xdd2258c0f9085e 0xd2c2448585072e)) (q (w 0x227c35e883713e2 0x7f413b84bd0096 0x10ac202882f008a 0x2e745de8217085e) (w 0x12e179838701f2 0x6641a886d10d2d 0x12c72b8b31130a 0x16a4202882f0962))) (q (q (w 0x10bc2158217008a 0x2ef41798b9d070e 0x2cac07980890346 0xef2025c44101f2) (w 0x2ec05a8649073a 0x95404d8189116a 0x1c5414d82f500fe 0x97c496826916fe)) (q (w 0x1d0472b82eb129e 0x52c02584610f12 0x11fc0a9844101f2 0x1352025cb2b0112) (w 0x1d3a044c5ad0842 0xf7c3d540f3868a 0x8c01284b682a7 0xd46223875684ab)))) (q (q (q (w 0x34c06b80d515e1 0xe6c1cc84c0877b 0x1d221fcc3f90883 0x25343a38755154a) (w 0x1bc3aa44b18c92 0x192468584b1129a 0x12c62e882ae80df 0x14ea037c06f020e)) (q (w 0xc5c11885a307d6 0xedc12785eb038e 0x342c03782dd05ca 0x2a943aa406f8c92) (w 0x191c58341c78e8e 0x1df4602877285bb 0x140c03787670ef6 0x357c717406f8ba2))) (q (q (w 0x16f430782e90706 0x14cc58685bf0bd6 0xb94600864700de 0x1bc29986470c1e) (w 0xd14487406f9802 0xe0e6df8382876f 0x47c670854d133d 0x12c3f583450f2a)) (q (w 0x1bc0258811102e 0x2cac50d87a4897b 0x347a29dc79f0f2e 0x12643d2857d88b2) (w 0x192c3cf84331656 0x1af632582ee8cd3 0x12841e78a251c55 0x153422c8c130936)))))) (q (q (q (q (q (w 0x1d1c35e87a51a3e 0xd14325853b0cd2 0x14143cc87910f3e 0x14ee25e85d100de) (w 0x21541958403082d 0x12641e7845906be 0xabc1a28433093e 0x146c70146698ba2)) (q (w 0xf3c5c585851b9a 0x15346968433093e 0x19a43fd87f50e9e 0x41c15746699656) (w 0x3402334c5d10cd2 0x127c5c586bd9be6 0x31d2417cd2d0866 0x20bc1a885d11c7a))) (q (q (w 0x1fbc3d98b2b106e 0x14ec25e806f0cd2 0x192c58384bd0c96 0x18c44e2406f897a) (w 0x103449144bd8bd2 0x19a632585068a77 0x203c3f58a1b1c99 0x1d4a42dc04b102e)) (q (w 0x22de037804b054e 0xf7645b894d07b9 0x15aa334c8b70cd2 0x1d7459587630a9a) (w 0xf761ee86690eaa 0x146c16688bf14ed 0x91a2b5cb99110e 0xbd42b582478f12)))) (q (q (q (w 0x9844f5456b96fe 0x22fe3e882ee8cd3 0x19a46e1829f0ed5 0x19a632483dd00de) (w 0x218a2b5c64b0ad5 0xc32460cc150c2e 0x1fd42a68a3d0112 0x2dfc2b584a31182)) (q (w 0x1ee22b5c0f904d2 0x395c14f87ab1436 0x15ae42d856b1656 0x20ac2a683451971) (w 0x2cac2b588250fda 0x1b7430a828e8ad7 0xf742b5806e851f 0x281c60e43dd8cd2))) (q (q (w 0x18560f689d28ad7 0x35a2334c4071835 0x95e2bd8d6b04ae 0x2cac42dc2a70ec5) (w 0x239619a83629183 0x136a490c8c100dd 0x95a491c97f052a 0xa9c03742578c92)) (q (w 0x153407989229273 0x95c49089390eba 0x3ce03783dd116e 0x186c2d38c130e9d) (w 0x3cc49c875d0a9a 0xf7403788b704ae 0x2e4c5db40f39242 0x14cc32482610606))))) (q (q (q (q (w 0x1084186430389f6 0x1534491889f09a2 0x9a414d8b2b103a 0x205c02580f916fe) (w 0x1eba181c04b0606 0xc0e0258303053e 0x2dfc17782f5048d 0x25fa123c04b19c2)) (q (w 0x3e45bf88630c2e 0x91e1a28247068a 0x1fd2177cb2b0ff5 0x224147425784ae) (w 0x1534491889f09a2 0x9a45bf829b04ae 0xc0c12382ef01f2 0x2245958e568113))) (q (q (w 0x91e03783dd01e6 0x2a244bf8617085d 0xa3e1a2825781f2 0x91c147829f0f55) (w 0x1bc1ee80f30112 0x2044325882e8113 0x3ce04487570096 0x19e2123c6310f95)) (q (w 0x41c0d185d1077a 0xbbc14f87b285df 0x2240378b2b106e 0x16fc520406f81e6) (w 0x1dc43a940f399fa 0xbbe08f86490096 0xbbc08383e90399 0xbbe037811f0c92)))) (q (q (q (w 0xc0e0258753054e 0xc0c083829f0399 0x138a0e6c06f05de 0x10ba177c4e111b2) (w 0x91c4dd415182a2 0x1bc223804b129a 0x73416e8247839a 0x91c17880f2839b)) (q (w 0x3ce12380ed039a 0x12c0538633023d 0x12fc146411f80de 0x16fc2e3860d039b) (w 0xa8421c8419083e 0x47c07985d105ca 0x3a463a875281e7 0x47c3ca80f301a6))) (q (q (w 0x2302074c04b0fd6 0x111c05381070c22 0x3a4025806f053e 0x12c59580a681d3) (w 0x3a43258b0700de 0x1be0bf83148097 0x1fda053c2270385 0x301441940e98556)) (q (w 0xaac02588270f42 0x347a074c04b01d2 0x1fdc41988491b4e 0x191432485f51136) (w 0x1fbc65d87ec81e7 0x1e7c68f87a4823f 0x92c3ca879912c2 0x1e543d087911656))))))) (q (q (q (q (q (q (w 0x1d72113c04b01e6 0x1d8c2308d1f0496 0x12c729875f0ea6 0x31d412587cc848f) (w 0x91c41988110eae 0x47a123c04b1656 0x3a411382471c66 0x1e2a08fc04b01e6)) (q (w 0x89e3a487ab1ca6 0x3a6074811f0f66 0x347a08fc2eb1be1 0x2584532424788c2) (w 0x25340e3424b8e8e 0x286c42441c78c8e 0x190c16ec82710a2 0x12c21984bd0a0e))) (q (q (w 0x10c42e985da85e3 0x1404178875f0c86 0x71e074804b038e 0x12c3d087250f2d) (w 0x2a9441342f18c8e 0x37fa181c6470096 0xbc41818647154a 0x174c6fe42f181d2)) (q (w 0x12c729847f0f42 0x190c31882dc8607 0x71c17885010606 0x14020e3c0e90096) (w 0x190c2e98dfb0e4a 0x71c419881f05bb 0x1fb20e3c0e90096 0x12c0e387f705ba)))) (q (q (q (w 0x10c429c41c781d2 0x71c3dd82dd8c86 0x3cc583804b01d2 0x12c08f40e98096) (w 0x47e3b8844681e7 0x3ce07480f3160e 0x47e07483e9023d 0x3992079c0f30c92)) (q (w 0x173432084f312d2 0x3a607480f3023e 0x3ce2f382f70c39 0x47e18b82cd1469) (w 0x71e410816914bd 0xbc641c83df0a2d 0x20e428b83df0fe1 0x143c28684d48607))) (q (q (w 0x143c28684d6861b 0xef62b189e6862b 0x107a1eec6530935 0x190467643e997ae) (w 0x141e06b865c897b 0x125a1a7c18b069d 0x11d4702451788e2 0x11d45b384968ba7)) (q (w 0x18ce1ca852c8c63 0xd3c323c9ef0535 0x1c9613480d501ae 0x138c27080570341) (w 0x16d42dd89b28ee3 0x5740af85c88f97 0xba6174860e8f9b 0x6ca307c04b0eed))))) (q (q (q (q (w 0x5a403a89490422 0x24a44718790905f 0x118c2a9861e916f 0x149428e8c428c3f) (w 0x45401081109183 0x65c1a6894091b3 0x129c27784e0869b 0xaac3dd48e38b9a)) (q (w 0x2e8c02b8c709243 0x259e71784169273 0x10aa4b4c2d11bc5 0x1a7c21f815715b6) (w 0x3cc2a9821f1916 0x177c4d18857130a 0x108c14c498b8a4a 0x55c351826f148a))) (q (q (w 0x1b6436b8d3110d2 0x262c233843d1756 0x262e29283970bbe 0x315a4ddc45106e9) (w 0x341c2ff49c588ce 0xf8c1b549cb8c0a 0x274e27784c4939b 0x275e2f185e11915)) (q (w 0x1eb24edcc8d0b09 0x19345b849e78096 0x1f0627c87c093d7 0x7840ad8db5130d) (w 0x172c316893493e7 0x56c00a8bee926b 0x10f42144a0782be 0xe4c69f4a19880a)))) (q (q (q (w 0x14742c1852e943b 0x28f61cb8c56944b 0xcdc51fc5ef1c81 0x290628d84c71c5e) (w 0x29ce0af81590985 0x2be253fc29510c5 0x14cc2634aa595fa 0x22ba55cc15f02b2)) (q (w 0xd2426d4ac5875e 0xf1c0a34ad1832e 0x3c00c871c878f 0xa9c3a24adb802a) (w 0x267c10f86b895e3 0x28bc3828345133a 0x2bc43728c7b12d2 0x3c00c80890f0e))) (q (q (w 0x9a4265877f002a 0x1e1415587448113 0x1d146fa8adb0112 0xc1423b8daa8113) (w 0x57c0ac8970933b 0x10ba2a3c4c30a8e 0x1db40a849718682 0x35143c24a2f8efe)) (q (w 0x56c00a804b01d2 0x28cc3c34af982be 0xd14198877d15f2 0x10ac2178a2f0b5a) (w 0x37ac46b4a2f8952 0x56c00a89f3130e 0x27cc431871e93e7 0x5400780190af6)))))) (q (q (q (q (q (w 0x151a519ca2f0ef6 0x151e0af815903b6 0x7141b3899319e9 0x151c27886e500da) (w 0x1b6436b87d50e32 0x12241a0834708a6 0x10ac3be8405085e 0x5642bd85f510c6)) (q (w 0xf7c3bf876d02be 0x1dec00a8019001e 0x12c3c341c5945e 0x6451987df038a) (w 0x3a20e2c015001e 0x12c3c282a913e6 0xa8459d874c8fab 0x3c00c87030dca))) (q (q (w 0x16ca4c9c2a7002a 0xc8446282690bf6 0xa8460b874d084a 0x8fc07289930952) (w 0x1e1c244845308a2 0x1d14044877d0faa 0x71407c80fd01f6 0x5400780190af6)) (q (w 0xb8c56e41c587be 0x3c0e2871c847f 0x25b20e2c0150032 0x18ac35085dd08a6) (w 0x157c18285cf0e22 0x1dfc3b685210efa 0xed42a5873908b2 0x162c2c28215038a)))) (q (q (q (w 0x1c74308851d07be 0x148600a800f0032 0x17ee3c484610e39 0x3c00c87030a42) (w 0x14863c381c5002a 0x116400a83c711ad 0x264e71784c6878f 0x17fc00e851b0142)) (q (w 0x64241814b028e 0x57c0ac8015001e 0x24ec6ad49f388b2 0x1f342ee85ef13e6) (w 0x15b428d89928f9b 0x152c3be89938b0a 0x100c206862b183a 0x41407c87cd0b7e))) (q (q (w 0x3c00c87210872 0x11fc0af8159002a 0xc14290845907be 0x1e1c56d85d1038a) (w 0x152c52085848f9b 0xf1c0a384eb0796 0xf7c0af815b02b2 0xdec51f43c788b2)) (q (w 0x152c4c94a2f8702 0x35ca4c9c15f02b2 0x1b403184070162 0x13ac19f8365085a) (w 0xf1c0778a2f1326 0x2243be84f10dca 0x3c00c87cd020e 0x1db40af815b002a))))) (q (q (q (q (w 0x14842a383df0efe 0x2b6c0e283050af6 0x16a429d89f28163 0x17940838659020a) (w 0x173c38f8089068a 0x5400780190162 0x14843c383df0efe 0x2c60e28adb060a)) (q (w 0x1c7c3728e530111 0x2c43c284ef09fa 0x54007801915b6 0x17ec2bd85210a8e) (w 0x71400a800f0032 0x1e1418289348163 0x7843bb804b0faa 0x13f617b8aa8878f))) (q (q (w 0x15ec05883c70bf5 0x71400a800f0032 0x7162288ade8163 0x35c0b8897517f1) (w 0x2c60588772878f 0xb3c06b80d50da9 0x23bc6298969031e 0x1dfc3b6882f1292)) (q (w 0x1486134807502d2 0x19442ec85390f0e 0xaa437280b10ef2 0xa8c3a682ab0e42) (w 0x6400787030e0a 0x1de43288437002a 0x31cc38f45478162 0x151c29c85cd0f0e)))) (q (q (q (w 0xaa43a686e50862 0x3c00c87030546 0x2c43bc8651002a 0x1b94729871c8a8f) (w 0x2dcc38f80890552 0x2c43bc86510862 0x5400785470e0a 0x10c46ce45478032)) (q (w 0x1bcc22a45e58c6e 0x5640ae823e8bf7 0x10142328df8847f 0x35c06a84550cc2) (w 0x262c30046378de6 0x1dfc3b689a50c06 0x12c3c387890bbe 0x6400785470fbe))) (q (q (w 0x174c1c446d5802a 0x10cc20f83a10c52 0x4ec09b8745025a 0x2f4c34f80d30e4a) (w 0x1dfc3b681db1606 0x30dc30b8cc483b7 0x19e417c80d7153e 0x1d9c153872116fe)) (q (w 0x177c3bf876d03b6 0xb3c16882cd0f12 0x1e1c11f874d0daa 0x542a387df0096) (w 0x2c43bc800f0032 0x136c1a2877283b7 0x26fc6628c37042e 0xb3c0ed854d10d2))))))))) (q (q (q (q (q (q (q (q (w 0x1e242ef86d505a2 0x8fc3a6877f0eda 0x151c3ef804b0f0e 0x76e00a8019001e) (w 0x76c31f86090111 0x235a11fc0b10ef2 0x28bc4c946d59b72 0x1e1c2c2851d0ef6)) (q (w 0x152c2a387df0096 0x173c31f86d509d6 0x1de4382823f0efa 0x6400a800f0162) (w 0x57e0ad815f03b6 0x18fc0af83cf169d 0x1c74058877903b6 0x2c600a8019001e))) (q (q (w 0x1c1a0afc5230bfd 0x8b42bc41db8162 0x2a62116c4e709c2 0x5bc689423f8f1e) (w 0x106a2a3c2c905a2 0x2f7c20d470781da 0x1c8415286e50862 0x76c1918327137a)) (q (w 0xe141bc837f1562 0x1764383476d8162 0xa94192832915c2 0x17340588323064e) (w 0x1c1c59b871e8e0f 0x1d43b68c4907be 0xc9c19189bd0e42 0xe141bc837f1562)))) (q (q (q (w 0xa9437281db0162 0x1db610089988e0f 0x111a3a5c4350e95 0x10c420b477b855a) (w 0x1dfe05883270646 0x173411685d9082d 0x15ec38a82470e3e 0xc9c19283230652)) (q (w 0xdfc3bf8c491562 0x76c058838506f2 0x1c1c1ea874c8f1f 0xc8c20e82a90dca) (w 0x1f3628e80b1064e 0xd143a589030e41 0x2a6447384ef0e3e 0xca42bd85f50f9a))) (q (q (w 0x1dfc62483270646 0xaa437281db1562 0x2c41c2837f06f2 0x24d40f182748e97) (w 0x33c42e484ef060e 0x1d2c38780e90bd2 0x1c1c154878f0b96 0xc9c19183290af6)) (q (w 0xe141bc837f1562 0x10e420b43078162 0xc1c05883270646 0x18fc30486788b93) (w 0x18040b0823e8e0f 0x304a11fc285134a 0x19e4558474b8a9a 0x2c41c2837906fe))))) (q (q (q (q (w 0x331410b8c368eff 0x15344c284db10d2 0x8fc167877f068a 0x1c1c38a85df0592) (w 0x1bf4194841d01a6 0x1c3c19383230632 0xde41bf8ab10096 0xc1c3ef80b1070a)) (q (w 0x8fe2e4872103b6 0x2c419383231545 0x31d211fc23f0e9a 0xc9c191823f12ba) (w 0xe141bc837f1562 0x76e39081db0162 0x8fe20287390851 0x1222183c4331981))) (q (q (w 0x15121bfc3df08b6 0x76c05883270646 0x299c10a89ca83b7 0x15162fc85850b16) (w 0x38fa2e4c5a90859 0x1acc47347078bde 0x129c6c784e68d67 0x1f438e477f89da)) (q (w 0x354005478f8102 0x280c5bf80da8f9b 0xfcc51147d583fa 0x36841c3493587da) (w 0x5a46fb495d800e 0xd0436b497581aa 0x264e229848e9317 0xa8c3df499987ae)))) (q (q (q (w 0x394c62349bd90a2 0xdc20f49f3914e 0x394c41b84ef030e 0x10c413b8437101a) (w 0x20da01bc7a513e6 0xcc0c384ef157a 0x27cc3288437006e 0x1e9403a827702c2)) (q (w 0x2eb201bc7630ff6 0x34c20f876d8eda 0x1e9413b880d18ea 0x20da4f9c7fb0ec6) (w 0x8145948a2f9ca6 0xcc20a81870302 0x1d8c3fd880d04ee 0xf0405a40338f4a))) (q (q (w 0x374447340b5817a 0x28bc59684ef094e 0x1d8c3d2841d081a 0x20743b6880d0ff6) (w 0x13e429a84c0830f 0x2f412682d88783 0xbc3ed8741125a 0x1e245a183f9005a)) (q (w 0x17643d2884d02c2 0xcdc20e8c390782 0xb63b1818706ee 0x60c0c3c2010275) (w 0xdc13b802d030a 0xd14480402d8066 0x3a41438837109a 0x1d40168645088e)))))) (q (q (q (q (q (w 0x20744f987fb101a 0x9dc4288763006e 0xb642882ab0f4a 0x23ba019c45f085d) (w 0xaa40164037859a 0x20aa016c9bd10a2 0x60e429884d11e6 0x584069821d0f7d)) (q (w 0x1d455e418581da 0x18402081148403 0x141e06a85068edb 0x1d8a479c3990b41) (w 0x18449949bd81ca 0x1b4e369848a9267 0x23ba4f9cba50b45 0x9a45bf829b1b2a))) (q (q (w 0x584422829f0f7e 0x203407c804b10a6 0xb3c1a74a2f805a 0x25a406a80d71467) (w 0x9a414d821d11de 0x1f9442287bf147f 0x3e4025885302c2 0x103420c4a418f4a)) (q (w 0x113418782ca9533 0x16ec21c891f03d2 0x194c2b28dd10b6a 0xcfc2d2859f09ce) (w 0x12fc55b8363079e 0x1d4083832b066e 0xb2e25384ed02fa 0x41c2e88439083d)))) (q (q (q (w 0x2c7c1fb84b8889b 0x13b43a0844d0ca6 0x4ea226ccef0a6a 0x1134055809705c6) (w 0x5fc1658cef0a6a 0x34c0c48a4b02fa 0x31d441b81af046e 0x1fec7298075195e)) (q (w 0x1e942e881610f12 0x2d22165c80d1482 0x1c5472a81e90256 0x1e2420e85b9081e) (w 0x3782226cb1f1446 0x10b419f822d0976 0xddc20e85b90806 0x3e458f8935089a))) (q (q (w 0x1136253817f02fa 0x12e632a82e314a5 0x315c20287390855 0xea42c183d91396) (w 0x11341958ab706c6 0x21140be84b908fe 0x1d0413b85d10fca 0x214c72988370fb6)) (q (w 0x3e453082370096 0xb2c4268caf047a 0x290403a8c7501a6 0x203451781610f4a) (w 0xb34524444d805a 0x31d4069844d0306 0x29043d281610ff6 0x20340258a2f0596))))) (q (q (q (q (w 0x365c14c4183805a 0x11360c1885a8597 0xa845cd81870301 0x61e22681830ec6) (w 0x3084501818b0d71 0x9fc4b48a2101a2 0xa843df821d04d2 0x5844228187003e)) (q (w 0x11343d281830ec6 0x2034016804b10a6 0xe3419a402d830a 0x61632585388307) (w 0x2dd20c3c4a713a5 0xd5c471438d8b4e 0x10ba1abc4a7188e 0x113607c8743135e))) (q (q (w 0x13bc25384b98b9a 0x12fe19b841e8977 0x14e61f983ed19ed 0x2dca2c1c5d11241) (w 0x2bd22cfc447086a 0x216e3de862d0bd2 0x1d24471c0f91839 0x3a43bd82ad0f66)) (q (w 0x1eb442d84030f56 0x1f4448442ad8f7a 0xab421a8749088e 0x1eb43de8b3908b2) (w 0x1ef4316876b1782 0x1dee72987aa855b 0x1ecc2c182a9044d 0x18b43d682ad0b3e)))) (q (q (q (w 0x190414342ad8f7a 0x1efc12387b9050f 0x1eac3de80e9055a 0x167e15584468b07) (w 0xaa43de85830f66 0x18b603183528b07 0x33da2c1c5830f59 0x1eba320c3eb07e2)) (q (w 0x12a43de858305ba 0x347c22c849890b7 0x1eb42188b0f0f72 0x190c3d582ad0f7e) (w 0x1ec42c187af0f7a 0x111c3d642ad90b6 0x1ef415582ad0f66 0x1eb41558226855b))) (q (q (w 0x2b9a113c2a90f66 0x23d418b45838a3a 0x23d61f187aa90b7 0x2cca48fc34906c5) (w 0x3e421783411cd6 0x1ecc25d87b11243 0x1eac3da87a71ca6 0xab4244845308a2)) (q (w 0xaa43c581530f76 0x12ee3dd82ab0e92 0xb6418b82371889 0x1eac72987b30ade) (w 0x116418286270a96 0x1e2c31c876b0976 0x1eb415587490552 0x270411144bb8f76))))))) (q (q (q (q (q (q (w 0xb6418b49358b96 0x12ec2f287ae935f 0x219452b44bb8f76 0x55458884f3094e) (w 0x1dec3d949c18ed6 0x1eb425d87b91382 0xaa43c582ab0e92 0x90464e44bb8f76)) (q (w 0x27066ba87b28ef7 0x12ec3df85d51ae9 0xaac3a48e530f66 0x17563dd82a90f16) (w 0x32fc22984511241 0x2dc45b987b90f62 0x1eac72987b30baa 0x1e2c15687b50f4e))) (q (q (w 0x12ec3df84610552 0x17563dd82ab0e92 0x248632784f90bb5 0x1eb24e5c64f16e1) (w 0x8f42c545d58baa 0x288e1ef858493a7 0x1eea517c3b90dad 0x159432f4a418552)) (q (w 0x2702524c2d905ce 0x1eb43a485d91ca6 0x175425d87bf086a 0x1756520878b0f76) (w 0x33da4e0c12d0289 0x17543d54a4187ea 0x138c02b81b68bab 0xf3c2c5405789c2)))) (q (q (q (w 0x2dc43dc851d093e 0xab42188b730f62 0x1ebc3dd82270ca2 0x8dc42d41b78baa) (w 0x147442b82f5036e 0x2dcc5b887b10f72 0x194415685df0862 0x1eec2ea87af044e)) (q (w 0x2d1a0dbc4bb0f7e 0x6dc22c82278862 0x6de3dd85d50f5e 0x9943d98c890e51) (w 0x12ee3b582371622 0x1756717853519dd 0x216e03580610cb9 0x292e5d1893911ad))) (q (q (w 0xa6c14c86931a55 0x22ee45d861c9547 0xf4430c83b106bd 0xfc1a94aa988c6) (w 0x122255ec35f06ce 0x268a56dc46307a2 0x231c15985ff1a9e 0x338a56ec5df10ae)) (q (w 0x17440db4adf8c92 0x2bd60758e0c95cf 0x2f257cc1f3096d 0x194c6cd4afd84ca) (w 0x21b60a5886c961b 0x23c09d8aeb05b1 0x2e257ac76b15ea 0x23c57a8b0f8136))))) (q (q (q (q (w 0xb6448b4af584ca 0x2b92126c24d1336 0x19cc31549178bde 0x18f45414ae5860a) (w 0x2c7e42d86d89507 0x1f32594c2310af1 0x7ec11247cd81ae 0x101c66f41fb8582)) (q (w 0x8c10e4225880a 0x210a160c93701ae 0x44a17ec99b05fa 0x87c6584843916e) (w 0x8bc42b88bb17fa 0x1f8245bc5df08ca 0x76c38b49378096 0x1e0e05887828e2f))) (q (q (w 0x1c1e2b68707002d 0x61a598ce2f0981 0x129c7178b3116f2 0xacc6a64b3589de) (w 0x16a42ff86031673 0x2ef43a1842b042e 0xf449f4b4381f2 0xaf45c3403d807e)) (q (w 0x1a5408786b705f6 0x302c1ad8d2b091e 0x11846108a03042e 0x150c17442bd870e) (w 0xd5e277835685d3 0x956198825506cd 0x1f522a1c5b11a2d 0x356c14e88d9008a)))) (q (q (q (w 0x2f2a49fc0f91512 0x30ec245848d08a2 0xa64695829a968f 0x27241978d66969f) (w 0x265c3518a1d0cc2 0x133c14b432f8ab2 0xcbc211826f148a 0x215c501856b08ca)) (q (w 0x77c1a281fd0a1a 0x2154202832e899f 0x133c17b8617070e 0x7f4286834503be) (w 0x14b4198835e899f 0x143436b83b9075a 0x15ac1b48a008ad7 0x1434352870d0d46))) (q (q (w 0xeb412a852e9403 0x28044e48a1d0dae 0xbe435186c70cc2 0x3f4211832f10ae) (w 0x95620381fd0a1a 0x28744e4839117c1 0xeb4686865c865f 0x101420388af0ad6)) (q (w 0x1c344d1842f0852 0x1a8c352869f186e 0x280610f89a28ad7 0x4ac0a24b5f90ae) (w 0x2c6058891296c7 0x1e0a489c9c70f05 0x18f43f149c79572 0x2ae62788e208fc7)))))) (q (q (q (q (q (w 0xd5a5b3c4771a49 0x190c55d43578996 0xef627683bc9577 0x23da450c4331141) (w 0x142c59c48f7881a 0x2abe2868aae9673 0x37da019c3410065 0x41c4214b7181aa)) (q (w 0x5465bd81509087 0x27322a2ca2d0a89 0x17bc5ee49cd8346 0x4438b4b758c76) (w 0x2aac63b85b296f3 0xdd423288ba9557 0x23ba5bdcbd50e36 0x2e1e1688cb503ea))) (q (q (w 0x1bb464584551391 0x315c4e44b938d3a 0x178421e8602972f 0x298e53181ac975b) (w 0x2ede15a82b30531 0xf0400b83550779 0x334a1dec5cd094e 0x23409c4bc18c96)) (q (w 0xc0444182d91797 0x10c400486bc97ab 0x200402588330c86 0x20cc21886431716) (w 0x190c24f88010096 0x200402588330862 0x199e1d786668c87 0x268a35ec39302bd)))) (q (q (q (w 0x28ea1d5c3ad0756 0x17fc5db81f70a46 0x12c3d14a3b8c06 0x85c10f84da9717) (w 0xd940c1836289b7 0x2f7623c8dd297af 0xd361ba834d0cc5 0x23f25f0c2a90f45)) (q (w 0x394c4054bef8ade 0x30065f082ab0ec2 0x1fe260ac2a30559 0x10345644c019802) (w 0x2420c841f0732 0x9a462980d3093e 0x22045b98c151052 0x2f84600883508fe))) (q (q (w 0x134c44f48818862 0x3e412b84611803 0x235c02a88cc84af 0x217c1e2822b0462) (w 0x217e46b8ae08463 0x2b8607c8461180d 0x301e31a85611269 0x30562f784790c49)) (q (w 0x67c20080510469 0xec01e405189da 0x29d631e8a74807b 0x45a444c40d1111) (w 0x264a4c7c111131e 0x117c22d837513e2 0xe8c2a446218c42 0x2c34438420b8416))))) (q (q (q (q (w 0x30b465a45498932 0x114456e49938a56 0x11845af4add88c2 0x307e1828a829837) (w 0x1ee42c581530f71 0x216c71d836482a7 0x157438887130d42 0x30d64f387ba985b)) (q (w 0xe32156c7bd055a 0x18140b585e10666 0xcce28e883f12da 0x28e20dbc4b1036d) (w 0x6da1c6ca3717fa 0xd9c3d541b78346 0x29e453486bd0356 0x177c4e4846718ae))) (q (q (w 0x147439c87a70f6a 0x2d5c3d744b1855a 0xf7c24083328d7b 0x1e9c3da84590d7a) (w 0xab453483cf036e 0x5941958d1a8667 0x34ec5fe8a39060e 0x10cc42e87bf146e)) (q (w 0xf3c19981530f5e 0x1ed4584858b075a 0x6dc156851d0af6 0x33440f2829a82a7) (w 0x33540b581a50bc6 0x1e9c3da883f12da 0xab43d681530a3a 0x2f1c48087aa8667)))) (q (q (q (w 0x178c25988af0356 0x8e43d387b50b4e 0x14740e28153047a 0x6ae156833308a6) (w 0xa5c2b781891359 0x2ff2199c76b05fe 0x7a419987bf08c2 0xac415982b5011a)) (q (w 0x26941668a390276 0x1ed43b580e50356 0x8f411c82370f66 0x1eb40a982410e52) (w 0x14e20d5c2ad036e 0xac642e889508de 0xac43df84b10719 0x1eb40d587af0866))) (q (q (w 0x90411c823d0e52 0xab43da81b702a6 0x6ae21982b082a7 0xd144ec81a71201) (w 0x6ac3d787ad0f56 0x147453785830f7e 0x2c220d5c2ad02a6 0x162a0dbc51d132a)) (q (w 0x6ac394824111ea 0x312a0d5c2ad0a3a 0xd1460582b1847e 0x1ed419687ad0326) (w 0x29dc0d587490f4e 0x153c28e8a6f02d6 0x1eac0a982ad036e 0x5ae326843682a7)))))))) (q (q (q (q (q (q (w 0x64e2a585611a91 0x6ae1968a6906cd 0x5aa0dbc3411519 0x251414c42b589e6) (w 0xe3619c841e8667 0x126a128c25d04a1 0x16bc509425d9ade 0x12c66f58a4a875b)) (q (w 0x88e111854b17cd 0x301a2c1c2f51779 0x198a35ec7691c92 0x117c56940f781ee) (w 0x272459c86028ed3 0x39409d485d8bbe 0x38c6f448958e92 0x114c55f848881c7))) (q (q (w 0x251611b8cae91eb 0x19740c7806302e9 0x274a4cac7a70d1e 0xd142af49a58a4a) (w 0x1b5c36287190a5e 0x26b622f845b18be 0x208c38c8aed181d 0x1d2238cc8af0dae)) (q (w 0x1c641a08903063e 0x8544d6848908a2 0x1e9c3da858b0b0a 0x6fa18fc3df134a) (w 0x14bc01e806d070e 0x6fe1a081b708be 0x30645cd8dc51129 0x129c1958029098e)))) (q (q (q (w 0x7c03687d110d6 0x1b6436289950a5e 0x1ed41c3848908a2 0x1e2c1ef81bf0f62) (w 0x87c14e47198f4e 0x322c11c818b188a 0x10841908427148a 0x116c62f86c50a5e)) (q (w 0xc7c28d81bf0e32 0xf7c3c587a70f6a 0x15162a28604863f 0xc7c22985230bfe) (w 0x152c4cf431f87be 0x189c3d987d10e33 0x11643f183051496 0x1f42411c63d0f5a))) (q (q (w 0x292a3e8c33f1746 0x284c3d988958fc6 0x208c3e884290b5a 0x1efc3c5831f0f72) (w 0xc7e3d587b10f5a 0x39428d88f30839 0x18f451382cd0c02 0x208e49d8c748fa3)) (q (w 0x1f443a488f38872 0x327c67b85bf0bba 0x1eb43f18305182a 0x1e2c3d584bb0c7a) (w 0x30143d985cf15ce 0x54c3dc87ab0326 0x1e2c3d787ad063e 0x199c46a41938f7e))))) (q (q (q (q (w 0x12ee4d28baa863f 0x6fa3e8c3df0aa6 0x16b421782551326 0x235462d834107a2) (w 0x23d43d587d11362 0x2f9c56e885701e6 0x177c3d684611836 0x1ebc3d387b50326)) (q (w 0x2b9c61a41938f16 0x6fc0c987bc837f 0x6fe6ba87488327 0x90a12ac2571739) (w 0xfbc5204257815a 0x2eac41d8cb48fa3 0xbe41dc88f51916 0xf7c42b8add05ee))) (q (q (w 0x1eac3d387b50f72 0x2c8241dc5df08c2 0x22b40df490394fe 0x64c0d187b309ea) (w 0x1eac42b883b1206 0x1eb423089e70f7a 0x6fe57387bb0f5e 0x1eaa41dc2a70325)) (q (w 0x1d2407c842f0682 0x24ee3d7845f1076 0x72424382430b11 0x134c0a582fb1686) (w 0x1aec3318d2b11b2 0x1b5c1ba86a70d2e 0x16a420288f50d3a 0x10bc2158217008a)))) (q (q (q (w 0x1ed45ce8bbd070e 0x6fc0c981a30f4e 0x1ebc3a480f91276 0x2b9c3dd89e70f7a) (w 0x16144eb85b28d4f 0x302426984d1042e 0x101c0038c2104e2 0x236434b803d01b6)) (q (w 0x1b5c49f81150222 0x1ed422984830902 0x24ec0c981a30f4e 0x279c3de874901f2) (w 0x1a9c22d8ae70f76 0x275c2a242718f5e 0x16ac437829b042e 0x24ec3d387b51476))) (q (q (w 0x279c3de874901f2 0x1a9c22d8ae70f76 0x1ea2a2c2710f5e 0x45446c866b007a) (w 0x15141ef848513e2 0x1a9c22d82711632 0x64c0d187a70f6a 0x9c63d7874901f2)) (q (w 0x198c03d82bd1811 0x45401e88d90cd6 0xf5c3d5407b81f2 0x1e9c3da807b06ea) (w 0x2cfc49d81930346 0x279c3de87af0e92 0x1eaa03dcae70f76 0x1ee3d7807b07c2)))))) (q (q (q (q (q (w 0x1ed403d84851685 0x279c3de87af0e92 0x342203dcae70f76 0x1dac03d848908b2) (w 0x1ebc0df87bf0326 0x33da03dc2710f72 0x1ca43f187d115ea 0x14ec3a487af0296)) (q (w 0x1eaa0dfc1bf0f7e 0x36c4ae8c09068a 0x45408888d9007a 0x1ee403d8453037e) (w 0x1ed43a480f904e2 0x1ef40c981a30f4e 0x1ebc57387bb13ce 0x101c60e895c80f7))) (q (q (w 0xd920c9c1e50cc6 0x6fe0c98347007a 0x1ee3d6883b00f5 0x9c613084f514e9) (w 0x1eca15ec43300f5 0x9c41574545917e 0x194c2a28b750c82 0x1eb4573810700f6)) (q (w 0x101418f42718f7e 0x268c4318b5f0716 0x1164438842b085e 0x279c07c87bd0936) (w 0x15ec3d387b50f5a 0x1eec138807b0ca6 0x2c6c3d6427195ce 0x1c41b3832b081a)))) (q (q (q (w 0xf3c1fb86410e52 0x9c603d87ab04e2 0x1e7218fc0f51b0d 0xaf42a446418a96) (w 0x9c43a4807b0ca6 0x152644b807a84e3 0x19ae3df8cd700f5 0xdd41208699169d)) (q (w 0x14e466285890e52 0x189431385ef0a96 0xbd41a38341080a 0x2ef421788730856) (w 0xf3c03d87a70f6a 0x3e413887b913da 0x33140f58cf88d4f 0x17c42a5856f03d2))) (q (q (w 0x1dac17a86250c4e 0x1ec23f87a70f6a 0x1dae2e782710f72 0x162c61181ef1961) (w 0x9bc64586010b0a 0x1dac14e82991866 0x27b41e787a70f6a 0x132c2e786a701f2)) (q (w 0x125424887b90a8a 0x1d243d582710cd6 0x1ef42a4807b0866 0x1eb457387bb13ce) (w 0x1ac6a8476b8f7e 0xd9453085b1007a 0x14542168c09120a 0x1e2a3cec0f90682))))) (q (q (w 0xcac26089cd09e2 0x1ca43d88b3d094e 0x1ce429c896d0a36 0x1e743b5843b087a) (w 0x132c2e789ed0d4e 0xf3c24a84910a8a 0x1d243d580f90cd6 0x279c3de85490866)) (w 0x2b9c3dd87a70f5a 0x1efc13887b900f6 0x923 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085292667578302660231172),(3,1324114371378741267),(4,140752589619407),(5,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,17047003262),(25,436896997912944662),(26,14497235077),(27,12684009508),(30,5838544903),(37,16979533911),(40,596759038545247553771170816135),(43,9076870068535266394289),(47,391835709717291015),(50,1040433780048076967),(55,1062975421308903557),(59,31133049948873631759269904),(60,21761550277852453192908804),(61,15033860148),(68,10939588632),(76,1301576577401798660),(83,72241877799447149084442760),(84,633898146196781234302221664406),(88,89618654216292),(90,932341889620869256),(91,936828446482432135),(104,108097937136992260),(109,2435204416456364179460),(110,14899421331),(113,972861642219069573),(116,139103523110999),(121,8523595835),(123,1012661248965539572982898376708),(143,1153060055824072811),(151,65799361937179488204363274760380432425),(153,1067456477390913684),(164,999903581216817175),(168,279806489139381418888288976900),(169,810710062112079913),(170,1148554810352263394),(171,218259904036963),(175,563017031214661709),(181,1121531563320606945),(185,10773348923201055662084),(186,88255274414892394825711620),(192,810742502202318980),(193,1459221260285812740),(194,139103523578072),(195,1121523316177797284),(201,556767917372121757327912948411926040330244),(204,10847144907794660253702),(208,95668787273862),(213,563005483926495240),(219,436896997912944648),(220,851250156950921317),(221,123709555343455),(223,556767917372121757328060535879164634660868),(226,68726725288027),(227,125351506649129),(230,71637304308265030409142420),(233,222108194734179),(235,1806001728584532012),(237,80273342496881),(239,6912925703),(242,1787976885251268612),(243,508950742586228783),(244,102266259734690),(248,490917101146767368),(252,71335183677961894102442152),(253,105016045478050),(254,67),(255,140753394712749),(256,463910896545333273),(259,1148553161084747938),(261,138554371768461),(268,3355828239),(270,3557064724),(273,616564265785070670788873166935),(274,153825243883983492761725020421144304754694),(275,16711950558),(277,1108012517094187151),(278,628947897750361596845895565510),(279,69826371084375),(280,628947897750393122043287306439),(285,980482667179396270340092207128),(287,563009333156831302),(290,56631426015279),(291,4685981958111478079561),(293,628924320449671116575568633896),(294,97317651882124),(296,1085469776657268881),(298,38387195238944507204673558),(299,91880170278820815613206537),(302,77379554426974789660459081),(307,12819259414),(312,16174710836),(314,102266662445202),(323,1139547611097505960),(327,572013783363952665),(342,12080611380),(344,170159130188563171226741929090170740588548),(346,1121531563320598753),(348,53881573187643),(349,4685972948712528855103),(350,119309092462644),(352,29139205824517),(354,508960090515251217),(355,1108009767241474203),(356,563017031214342189),(357,4649056921673768730646),(361,283753167957860360),(364,12685000866),(366,139104932888801),(367,139100905914530),(372,140754468577453),(375,9076870068535266394318),(376,131948576776265),(377,17046528094),(382,797226204553945230),(383,140200551743650),(385,16107004001),(387,15101100185),(390,7181492294),(394,7181492262),(396,80273342496835),(397,123314603001751481291939888),(398,262474421489161483201370275844),(399,40133852299271),(400,30226798351064124178899015),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(407,572025877320769606),(409,47833453936662),(410,1459221259950268420),(414,125358017388676),(422,17614360255194815524008563137921040388),(423,262463237744544753136515039236),(424,9334863232799689334808),(425,12027736550504854511622),(427,1121527164602982526),(437,5030631862141673035567899817091089),(442,15053020595190753755202),(444,923326993851793540),(446,20771337619641134942900394858547036164),(447,4169401060405856100425),(449,584376917884746612275928268968),(450,986377388634980484),(451,6308945939),(452,119860593524899),(454,118761014329477),(469,69827377635407),(470,56629546868777),(473,38387453479846891496267846),(475,3800421132488487018521),(476,572019280922140745),(478,75264524642111616764641415),(480,9187564042126802657476),(481,1108016365720821923),(483,486444288650190853),(490,671095724884533289),(494,132506252460240),(499,16980590828),(500,118759873478789),(508,72544109497576526230200526),(509,17248190604),(511,131956429430928),(512,1071984270166769830),(517,1751949738842415122),(539,1153058410315186401),(544,1044961022799651021),(545,32040076413527476763377691),(546,1801492083522560018),(547,1139537711398584407),(548,572007736318550042),(549,120409275154574),(550,74357498236005660521848857),(555,1067435032081506345),(565,311992929976338370547801489474),(566,311992929939422362203222278210),(584,12080627764),(594,213861857525859),(597,37782953708079925550268453),(600,1148554810352263397),(602,454917440850272261),(604,75264192600716632402878489),(605,172884213875445634454658452788479907061801),(606,9335174030110903541857),(607,125908578574484),(615,38388006958739093010849836),(621,56629546967087),(622,328789163828887577),(623,8560320698774472663204),(626,140204713124028),(628,9335174030110768922792),(638,8523726907),(639,572024229798355023),(643,14647012061239526465542),(644,508950742452011053),(649,508960090515800137),(650,62128782958640),(651,123709756735696),(652,1012666085185398941849200246788),(656,49268339290218264353120281),(659,270245116311126022),(662,13429734148748914294828),(663,11953940563712092479558),(664,17614299425299583302691257629165535298),(668,8302016732799110881332),(669,2089179),(673,47833655173127),(675,563012082606710829),(685,13503521126143398363182),(686,13503584177088541343790),(687,13503584176538181550126),(691,1153061708514320574),(693,1416267479403036632131254762764965254745407532),(698,1144046262788341966),(699,1080995317645164718),(700,1144046262788145326),(702,8227819876156455968841),(703,108099036849946628),(704,441403896880578610),(705,105009669398553),(716,2150158270771006118243477641109550),(717,21103644603738431038246131261432184836),(719,1139547610426015831),(740,67625804152854),(745,123709555335313),(746,8892371100950639263949),(754,17114800353),(765,1824010631885045836),(772,9445881440274957803545),(775,16979878009),(777,172882219891460233667604993392690105303044),(778,4685981960860659458085),(783,572019281593229374),(784,1010196855158174857030407831584),(787,1153061708313116862),(788,108313439240333),(790,807167736395659413864101257225),(791,76473081297118850762317849),(792,1013428677307252886),(793,13429734148748914237484),(795,67294743390343628106073905321132367893),(800,131404458352765),(801,139103657795686),(803,14647012059591131471876),(811,1751936540138848260),(812,47834259308569),(813,1751958533056086060),(814,1787965337157812228),(815,633901471333153050184327233708),(816,1823994134176776196),(817,1842008532686258180),(818,140750240481341),(819,69827377619015),(820,51682885181459),(822,15089733919008555704326),(823,572025877991931983),(824,3252501),(825,131399223705680),(826,25994340200031293565616132),(827,3252503),(828,3763527633344072458260),(830,3350811),(835,3318049),(836,3350817),(838,3219749),(839,3252517),(842,3252519),(844,3350823),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(853,3285297),(856,224307217989731),(857,76171182117838041390915780),(860,4649056922774018572332),(862,631424684560190556506335928345),(863,140203907621009),(865,3219781),(866,3252549),(867,3318085),(869,3187015),(871,3252551),(872,3318087),(873,8275485590898055752009130818682912),(874,140752589480070),(875,14942340130748496445506),(876,14610298737421724516418),(877,1787978535861379090),(878,69826370846742),(879,1837518131762454546),(880,314470623812366244741155962896),(881,32040076413534074168787010),(882,756685010740740136),(883,216060880781411),(884,138554573168781),(885,1148557008569884834),(887,3219805),(888,1026913079789002789),(889,3318109),(891,8560329651539981877273),(893,3318111),(894,80273342496875),(895,3187055),(896,3285359),(897,1026900988382969956),(898,80273342496840),(899,631423777792034362898391646343),(903,1134987379439861884),(906,1143994578694602878),(907,131951194325124),(908,131398552305705),(910,80273342496854),(911,1035908187637710950),(912,684627416702812184),(914,8052379075887457743594241323638805),(917,9445872500152691007636),(918,1008886589873487968),(924,68726725271643),(929,51682885287961),(933,4685981958111545188425),(934,810728206269186100),(941,16980476129),(946,140203907317905),(948,436896997912944672),(950,328784215422476295),(951,486444288650321940),(952,74357719601440902301991080),(954,140204511797470),(957,508929300431577105),(959,72846304058976641062584484),(960,94295812969522609358311713080224275525216212688715782),(961,1966243),(967,689131017068421206),(980,486444289657053225),(987,391858250309730311),(992,616566985794377865346520776836),(993,454900949786730537),(995,1117012568181407864),(997,135802438254779),(998,14499438108649850052614),(1001,1765480327390117934),(1002,3210012705747663634436),(1003,8855473082259450224692),(1005,508929300297359377),(1007,1116972980930379896),(1009,17114734799),(1011,4612194980714644938793),(1017,508946894765039623),(1026,9335115454171709292638),(1034,67627347927078),(1041,7969939243597929193497),(1047,3726571094802340061209),(1055,563009333827960868),(1057,756683903913345044),(1059,20605184021130399021559869065257959430),(1066,463922444504809545),(1067,69827377741886),(1068,95118830026900),(1069,14647043593583743614985),(1070,4686035995257410584622),(1071,74357498236005668038705286),(1072,56629546762262),(1073,463922444504735766),(1074,77077913376036608451936418),(1075,2576128482901506729126833940480006),(1076,572025879736934462),(1077,508960089106317320),(1078,436889297707253777),(1079,8254898198),(1080,1013432525396541492),(1081,51682885394454),(1082,16846094484),(1083,508960090381459488),(1084,4161183766),(1085,9445881522740075020368),(1086,84122774044758),(1087,140204713124076),(1088,138555177050236),(1089,12819202210),(1090,60480052568134),(1091,17114833084),(1092,123709756448921),(1093,51683154124822),(1094,77380661380308377741394082),(1095,10268639272),(1096,977373488384573480),(1097,140754603188412),(1098,140203907670245),(1099,17114603736),(1100,119307280056392),(1101,141295700902008),(1102,8053391384),(1103,572017632124526614),(1104,123705327009928),(1105,12147032088),(1106,102266461036706),(1107,136905774579798),(1108,9445872508401713160408),(1109,98966314582056),(1110,10268082216),(1111,262470492037476332793191841836),(1112,140202833264782),(1113,454903698095767557),(1114,9445872480911237595281),(1115,21104030011616605038841566175724806188),(1116,8412399913481976782872),(1117,110621398517234025747955790),(1118,69825498669118),(1120,20771479616315401206964439781539463174),(1121,74961813094420552090353724),(1122,4026966036),(1123,69827377725500),(1124,454896551270432809),(1125,628941246813427076643920421000),(1126,9371954905175142088846),(1127,563000534983155732),(1128,110621398472192531379150926),(1129,508960090515644448),(1130,2271904730338006202848682145497134),(1131,13826056326),(1132,17593863946245),(1133,4161183782),(1134,69825095983126),(1135,122058542530583),(1136,72543814246061062355009672),(1137,463918595878494233),(1138,97926681079913413613780996),(1139,76171182117838041390874820),(1140,11207589910),(1141,454892702644117542),(1142,563012082606932016),(1143,4026966052),(1144,11990861078954968186946),(1145,614085967079764141518776246297),(1146,563017030140936269),(1147,16779034843),(1148,508960090381426720),(1149,60480052076566),(1150,1148555905367113890),(1151,140202632241302),(1152,508960089106333704),(1153,463922444504735807),(1154,360328107062009881),(1155,436871705521209361),(1156,51682885550105),(1157,572010484829044761),(1158,3557081110),(1159,328801260268757017),(1160,563017029805252677),(1161,127558852305022),(1162,105011884277870),(1163,633902378211994207992644591822),(1164,62128917127235),(1165,62129789599789),(1166,4612194984565687418948),(1167,463910898357043207),(1168,1121531563320582360),(1169,495452589698629695),(1170,79172421296209),(1171,103364361855109),(1172,756683907134595081),(1173,9335097462319832473764),(1174,12617654405),(1175,9408965512754617868478),(1176,648565628093014025),(1177,40134322102279),(1178,633902378322665666335762530401),(1179,68177841807427),(1180,1148550411634647175),(1182,563003286044237904),(1183,47832916819993),(1184,47833453740057),(1185,1044961022799282309),(1186,797177268970749977),(1187,328785314934104086),(1188,454892702174330888),(1189,623994319924237955880337088537),(1190,139104395993241),(1191,1540243),(1192,936845491127328910),(1193,572010485164728400),(1194,103365704056965),(1195,436900845800595473),(1196,125908578107525),(1197,328785314934104084),(1199,3726571094801937383449),(1200,1144006670839177256),(1201,572024230469419055),(1202,14496727187),(1203,1031444175932506318),(1204,562979093835259945),(1205,14698381460),(1206,563017031214735452),(1207,1153058409375654104),(1208,423386199030833174),(1209,14496727109),(1210,454892702174224403),(1211,1044961022799282285),(1212,882786897134018582),(1213,9445818464106941358256),(1214,60480052420678),(1215,495452589698629654),(1216,508946894765039624),(1217,1085481871150817416),(1218,572024230469492830),(1219,1121523316177813670),(1220,103365704056977),(1221,1002763471676183598563062243394),(1222,79167588868105),(1223,123615875086324776118198292),(1224,140204511772897),(1225,572025878931587117),(1227,314470321470415540720478142508),(1228,563003284903239712),(1229,102266460979345),(1230,77380661308180405898756118),(1231,60480052314153),(1232,119989097659022580941733892),(1233,69827377872990),(1234,563012081197359145),(1235,9076870067985173766183),(1236,508946894630821896),(1237,508946894631018513),(1239,1153025970024071330),(1240,463922444504735785),(1241,1126004373065261234),(1242,12617998484),(1243,131948912369735),(1244,9076843046387410083975),(1245,1010196854899879905402200621122),(1246,139647976980504),(1247,572025879736934494),(1248,122060489080974),(1249,108307264643080),(1250,2576128491969815615468933743214658),(1251,139103590449315),(1252,69827377856604),(1253,136905372786904),(1254,74962256284648831390654481),(1255,495452589698654246),(1256,9445818464105330507885),(1257,508966136889843753),(1258,508966136420106257),(1259,37783470270965980770877486),(1260,463926292795432998),(1261,2292179711394285029385142635282476),(1262,8781650092566125265041),(1263,9408947495607328972962),(1264,8855473062466562695209),(1265,1080943080238358569),(1266,4685981958110806876201),(1267,139100301500468),(1268,69827377872958),(1269,1121528813870391512),(1271,1787965337627713540),(1272,123314603042287727034376258),(1273,5192893617573409778599405383106694),(1274,60480052568105),(1275,1148517422460141730),(1276,2324505948611653345288),(1277,7584178224),(1278,2150187981331801415933833607741446),(1279,56826191981866680032894997),(1280,572025878461538351),(1281,5838979091),(1282,4160954387),(1283,135255501365411),(1284,1076480171736342663),(1285,999903580948406407),(1286,97926976340410233052758020),(1287,37480611536681379444654146),(1288,37480611545690227966836802),(1289,56631426072617),(1290,140754603065566),(1291,140754603065439),(1292,51133398310982),(1293,4685981958111746515017),(1294,51132458672198),(1295,8523227183),(1296,47832111587335),(1297,508967238280945737),(1298,802222928558244470100425490481),(1299,140754602655920),(1300,792728651904958600),(1301,463924093772226582),(1302,7584178256),(1303,8214690360404970527517162078806082),(1304,572019282331623504),(1305,20771337532983820851159295846537904132),(1306,16912310332),(1307,572025879736918076),(1308,3910984495093021786156),(1309,20771662167917444825235713096273002518),(1310,32947139726638968994381890),(1311,309517048790773787450226712598),(1313,8389484636),(1314,68726054076475),(1315,68725651243067),(1316,5192920853160968421677525428994210),(1317,1148550411634647246),(1318,15302303785),(1319,69827176046639),(1320,9445818447610508075117),(1321,9445876983410548113534),(1322,137454054760658),(1323,140203907317936),(1324,33853833920188962826453008),(1325,486444287844851717),(1326,3431418694817707868166),(1327,7181475876),(1328,3288719382),(1329,225205822643552292),(1330,463922444504735769),(1331,68725651152941),(1333,56631425687559),(1334,56631627227183),(1336,463924644064911433),(1337,129757943210147),(1338,9408924972660920287408),(1340,55531578957860),(1341,22542538678277),(1342,8523702366),(1344,141295700902000),(1345,1148550411634589886),(1346,572024229395554336),(1347,563017030409003053),(1348,47833453936665),(1349,563009333827764284),(1351,391857152945356807),(1352,108312969494662),(1353,436889300592959505),(1354,68726255132717),(1355,26391030702085),(1356,14698610836),(1357,901258132033129809413424119852),(1358,454889953395154949),(1359,38387158331941709458644996),(1360,90712930852872),(1361,14462706748440755486726),(1362,463924642991120452),(1363,2576143349063638848935083852873732),(1364,4686022487208381456452),(1365,2474706541639984282934696663859250),(1366,2271899778577775274351287710793772),(1367,33854018585804027250196524),(1368,119860593524822),(1369,1148540515157377110),(1370,125356943515816),(1371,360328106927792153),(1372,127008962322565),(1373,1139547610292166844),(1374,98531217821736868141146180),(1376,1153054008510218385),(1377,75869282704328803736100958),(1378,2150170653798176453410861072367660),(1379,34088417615913),(1380,1026940575633997972),(1381,74958714018894317625835545),(1382,122408425186410819356295234),(1383,119688342092277903713206338),(1384,60480052338695),(1386,906210194089666827543604756526),(1387,132503634845858),(1388,14462706768234515324934),(1389,572010485164662857),(1391,139104395575458),(1392,4685936918815998025753),(1393,68723436593172),(1394,77078245480477026371338320),(1395,16711581748),(1396,112712559526033),(1397,1085481871150817420),(1399,1144046262788169902),(1400,11342733336),(1401,563005485335814217),(1403,52232104517700),(1404,486444289657118765),(1405,17614360195764927892965315670062546948),(1406,1085481869137510536),(1407,9445872500154570481852),(1408,9150566960191495512184),(1409,69822545518633),(1410,9408961004756541432034),(1411,17181941941),(1412,563012083211083824),(1413,756688860172288040),(1414,132506252411085),(1415,936845489248239751),(1416,1148550411634221218),(1417,51683154124870),(1418,855780146803818641),(1419,508966138030718993),(1422,508963389319012425),(1423,2150158270771006149771421596925961),(1424,463922444504735782),(1425,8892375604550803300525),(1426,572025879736918108),(1427,1085497268072390820),(1428,1144046262788145343),(1429,2089213),(1430,1121527164602982497),(1431,51682885648409),(1432,8707908163813708087502),(1433,17614177713508382658974751463701684228),(1434,5050891988826462662457761843183748),(1435,463918595744276488),(1436,490926998093725742),(1437,55528894308372),(1438,508946894630887441),(1440,17614096554156082120614521895129235460),(1442,9224480049372071608498),(1443,20771337609746077662833545067477958688),(1444,12147966100),(1445,8187830325),(1446,9445881516150320775343),(1447,10847144909993683369990),(1448,17181941996),(1449,17181942010),(1450,1153061708313141438),(1451,123709957996697),(1452,1153054010859307153),(1453,140752589668433),(1454,9445881521099398504670),(1455,69827377741871),(1456,5839020054),(1457,122058542899342),(1458,9445881514501254799550),(1459,140202699489376),(1460,1153061706232479919),(1461,391853304252145685),(1462,1139543212245655740),(1463,2535578531063748523536143618441232),(1464,29139474259987),(1465,1153058409308528856),(1466,1148550411634614491),(1467,5152341178370962201361577613508743),(1468,8855419053362740609158),(1469,8275537588913694137928542201675842),(1470,14497120277),(1471,47832916992025),(1472,47830903496712),(1473,132506252411088),(1474,1153054010859258063),(1475,69827377405997),(1476,1153061706366836926),(1477,756672915240050728),(1478,1135039063399170237),(1479,936861434247258248),(1480,1085480221950484616),(1481,172884213875445636268416117091897860112430),(1482,9999712309),(1483,2576175537318491760643687322320962),(1484,140204713017569),(1486,51682885287958),(1487,112710277824657),(1488,3468379712220525805572),(1489,1148550411634647238),(1490,71939646596776409890603142),(1491,56631627259945),(1492,9408924972108949561510),(1493,314468809833471633322033012780),(1494,68725852823612),(1495,75868803088981791937560744),(1496,972833048876195881),(1497,4612235519709502054470),(1498,34155954870293305093595161),(1499,4094124054),(1500,16980386011),(1501,51682885484566),(1503,391851653038546966),(1504,139103321964720),(1505,170161456337575601869779096912309474443270),(1506,972861642084851847),(1507,62129655373895),(1508,563017029805056045),(1509,103365704106129),(1510,563000534513369133),(1511,131957436235919),(1512,47834259144711),(1513,314468809722737115787770011668),(1514,105014233350289),(1515,11953940559863398596612),(1516,563012082607030308),(1517,122601385639958),(1518,140202430939286),(1519,671084178133295129),(1520,138555176222760),(1521,1153061699789250623),(1522,1044962122512236653),(1523,572025879535558743),(1524,572024229194080315),(1525,631425591254555267487008948396),(1526,74357756494929049721045126),(1527,9408970012505484394658),(1528,34155954870289455863111705),(1529,16845930644),(1530,14496079893),(1531,572013783632502857),(1532,454892702778163205),(1533,8264636797612181872678),(1535,56628204609558),(1536,38387195225429858958237718),(1537,114903864623112),(1538,463926292795433001),(1539,77078208564476386293039201),(1540,47833453633555),(1541,463918595274121235),(1542,68723436593188),(1543,4094124070),(1544,6912614447),(1545,495452590436966473),(1546,1153061708849963198),(1547,5460659632017125220422),(1548,47830433693704),(1549,572025878663061551),(1550,463918595878494230),(1551,140203907670238),(1552,5838782483),(1554,1148555359436914863),(1555,68726724976693),(1556,1080943082923106385),(1557,277331515939669825596911108140),(1558,1405099412452998438134860474997095350292127762),(1559,1153054010859307213),(1560,53332421533776),(1561,62127776063527),(1563,2576128491667288936085707345477676),(1564,15235317908),(1565,53332622811168),(1567,1121528263174127640),(1568,252559716987521837668862312452),(1569,2028404386586195586886435954900998),(1570,508967237542551600),(1571,136905774579814),(1572,1008926177124515936),(1574,436896997912944708),(1575,60480052051990),(1576,69825901010991),(1577,454892702778335252),(1578,15906218132),(1579,32040076413534073967444034),(1580,572024230469533775),(1581,572004986935435337),(1582,140754603065569),(1583,119687567288493311217205314),(1584,454892702644117512),(1585,3726571094802407170073),(1586,105009199357977),(1587,9076870067985174806567),(1588,572025878663061566),(1589,463918595744276548),(1590,1148554810687815905),(1591,549493036447842323),(1592,1148550411634647206),(1593,4612194981816908029993),(1594,391853302507315220),(1596,2150187984958800258232302042423335),(1597,56629010014249),(1598,262473513614020486333089488900),(1599,56628070391816),(1600,20771378196846996932004104412875571244),(1601,56628405936150),(1603,4685972942112170385430),(1605,309519165997544756919495245870),(1606,279808000370424893023302664236),(1607,136350717378613),(1608,463918593932075033),(1609,47830433603591),(1610,1148555360645005502),(1611,797192662938886152),(1612,262474118076930293647676858374),(1613,463922444504473625),(1615,9445881521099197178046),(1616,6161784538800400310294),(1617,999903582089232519),(1619,574473998380395573308752715798),(1620,572010484828782617),(1621,563012083210911821),(1622,56629009915926),(1623,328789163828871193),(1625,74357719601440902302277839),(1626,69827377856572),(1627,486445391383273513),(1630,495452589698654249),(1631,4685981954812607651913),(1633,17614360195764928003663795611616092181),(1634,563017031214809165),(1635,222657547345936),(1636,15369699461),(1638,4575269945379467411500),(1639,2662693),(1640,14610330271413866733609),(1643,17114603728),(1644,941292458858586129),(1645,112712559730836),(1646,16980517093),(1647,153825243944818340661019213899207897399302),(1651,14905541226988338266156),(1652,9445881521099398504638),(1657,98530332314965985013850118),(1658,906210194089666827543739220009),(1660,2150173131189928839054456693186604),(1661,1153060608935755924),(1663,1135026966690889852),(1665,141304357847136),(1666,47834259169287),(1668,1148550411030175906),(1671,981897982156013608),(1672,1153061708514443439),(1674,32040297805993102333558828),(1676,1153061707239112815),(1677,563012082606833700),(1678,792729751416569992),(1679,4685981958111276752969),(1680,1139506374109200529),(1681,9445872504003733766317),(1683,9298172442926566744188),(1684,55529364168745),(1685,10847144917140509089798),(1686,140752589545625),(1687,851235858467405865),(1688,572024230469156911),(1689,418877101442629640),(1690,490925348289396781),(1691,1153054010859307215),(1692,9445881522749135708280),(1694,10884056434532395089986),(1696,139654687866904),(1697,7181320245),(1698,9187519004477435986054),(1699,628947897750361596845895303334),(1705,83573018345609),(1706,1116976830361927800),(1707,74357830281905344559308966),(1708,9150598490336890331256),(1709,47830903496724),(1710,1117016417612955768),(1712,1148557009308385505),(1713,1148554259388268664),(1714,9150233644883486449689),(1716,1139548160853319905),(1720,623994323909329235073576566948),(1721,2150175607069896720337864199553028),(1722,8560329651540653170713),(1723,1157562008867946598),(1724,810732055700734004),(1725,616568497062355382565319524489),(1726,131407545245776),(1727,2292164849161604518157858751168516),(1728,1148555360443424943),(1729,9408956494009484279928),(1732,14698610884),(1733,97314363244624),(1734,144296506903556983148246651605430898327556),(1736,97314363261008),(1737,4685981958110806876182),(1739,38085074311364760412979222),(1740,2555846079644826292149080385855510),(1741,1153054010859258061),(1743,14698053772),(1745,508967235126427693),(1746,2150190453584585906418744278794244),(1748,311994441502579288907440308268),(1750,9933258813),(1751,4575269945379467411493),(1752,4575269946479180365861),(1753,436889300727111688),(1755,495452589698260999),(1757,436889300593090577),(1758,4169401049959085973521),(1760,1153024870512427170),(1763,75566755912345146663248034),(1764,837764099563708551),(1765,51682885648391),(1766,119860593524808),(1768,8892407130847169839230),(1770,1085495618804056136),(1771,9150512905448879980664),(1772,810742502202318983),(1773,9445872502353728045262),(1774,140202699489352),(1778,328789163828887559),(1779,238718270792957957),(1781,1148554809681158351),(1782,1153045214564835473),(1783,9445849982155896750200),(1785,140752589643992),(1786,10939998260),(1792,16846094405),(1795,1769619),(1796,77380144830941916288123055),(1797,1044961022799708293),(1799,16980517026),(1801,1459221261091119108),(1802,999912929481638033),(1803,1013423728363749521),(1804,436896995362414609),(1805,62127776047141),(1806,1076430136238858262),(1807,137998642552965),(1810,125358352932996),(1812,51682885386247),(1814,1116971880478351369),(1815,125908712800453),(1816,7231853341407437701252),(1818,1747451636101980164),(1819,614085964939923828865220812808),(1825,5313099181977376071702),(1826,887271255509114888),(1827,887268506998317097),(1831,633902376145341804362129260566),(1832,463918595072925721),(1833,463918595274252313),(1836,16577495188),(1838,65894242622850078675615876),(1839,391853302507372569),(1843,119989097627485837000327172),(1847,238713322386694149),(1851,51683154124825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2632530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef22a2c381122d 0x54c455454993ce 0x12fa0a9c2710f72 0xaf40a987b101ca) (w 0x101421580f90e92 0x21c4079838b1726 0x11fc3d387b508b2 0x1eb403d85530aaa)) (q (w 0x124415682710f72 0x26c1878146857b 0x1e2c3d589cd0e52 0x1ee45738499054e) (w 0x2592335c07b04e2 0x37e071874d01be 0xa9c3c589cd0f55 0x2b9c33580df0e52))) (q (q (w 0x256206fc2710f72 0xaf406f8d7901ce 0x1eac411878a81bf 0x13ac20085b909e2) (w 0x32843d684a70a96 0x1eb406f874901f2 0x3e464340df8922 0x14e44ee8e2e8cd7)) (q (w 0x34c39488f7083a 0x13c43c58c75139a 0x13ac20085b50b72 0x1d243d5866b0312) (w 0x152c25380df0866 0x124415e87ad00f6 0x37e57382710f72 0x162c25b83590cb1)))) (q (q (q (w 0x264c54a81f30b5a 0x1eac07c8bb71472 0x28dc03d84330e92 0x1ee424887b50a3a) (w 0x54c3a4435984e2 0x2a1c51c8bb701f2 0xd6424b83cf0b16 0x37c3d88a370a3a)) (q (w 0xab42ef87b5057a 0x9c43dc84910aaa 0x2e5a06fc07b0f5a 0x30dc11784670a4a) (w 0xbe44d182bd8f5a 0x37c4f48cc505ee 0x1ec23f87a70f6a 0xab42ef82710f72))) (q (q (w 0x1ed415e40df8922 0xaf603d847f0f4e 0xbe417b85df198a 0x1f5c3dc89a313d2) (w 0xab406f849104e2 0x9bc0a98aaa81bf 0xccc5c987490846 0x11943d5832f1512)) (q (w 0x11fc3d387b50f5a 0x132c06f833f00f6 0x1ee42a985550bbe 0x54e248885704e2) (w 0xcbc5c98b130f59 0x1ec23f87a70f6a 0x154c2aa80df067e 0x1eac13887b90922))))) (q (q (q (q (w 0x12440a9861705ee 0x1ee415e89a280f7 0xbdc17c849104e2 0x177c03d89e9198a) (w 0x152413887b90922 0x1eb203dcae70f76 0x13542d3861b1246 0xcfc03d87b30fae)) (q (w 0x1ee138849101be 0x1ea06fc18b14c5 0x24c463f41538542 0x2db2138c23704ca) (w 0x2fcc5a942ad85d6 0x146c3d4832b057b 0x1ffc62980d30eb6 0xab61348793055a))) (q (q (w 0x98418b830115bd 0xab63bb82eb055a 0x2442172c2e500f5 0x1ddc16c43598726) (w 0x11bc2398ab08923 0x9bc17b82be88e7 0x197409744d58bce 0x152653d80da8a73)) (q (w 0x1a9e25384ed1645 0xb861708259062d 0x1ca62e785ef0c49 0x2e822a1c5431441) (w 0x93468e47499c52 0x2cc17e474d85b2 0x4c458a82d88167 0x1d6e18082d88263)))) (q (q (q (w 0x266c12c888316c5 0x1e2e02587e88ed7 0x2dba3cec2a300f5 0x1e9e48381b312d2) (w 0x6443d5cca90fd1 0x29223d6c7910fde 0x31a43f447af8622 0xc5c1328e428f63)) (q (w 0x1ebc3d882f5052a 0x17d43b9864f0952 0x7e23d9c5d11baa 0xbd43d841f98b1e) (w 0x159416c81f9062e 0x1ecc3f68b2d094e 0x17443d68dd50f56 0x1fd43b9864f04ee))) (q (q (w 0x37322c7c7910f3a 0xbfc64a8b890bde 0x16742d1897b0a6e 0x172c3b9864f13be) (w 0x1dcc16c47ab89f2 0x23f42e289b28f5b 0xc5c12d8ad703f2 0xc142b4877304ee)) (q (w 0x13e43d585690f5a 0x1dce3fd864f0fda 0x9a41828d2f062d 0x1fa23d5c64f04ca) (w 0x1eac39747ad9c32 0x163c3b987fb0f5a 0xaa43ce87f50f22 0x1fa414380e88b1f)))))) (q (q (q (q (q (w 0x1fd42c787f90552 0x1fba143c2ab0e9e 0x9a407c89eb17fe 0x1fac21882a90f22) (w 0x1fd415582870e9e 0x6ba143c7e90f3a 0x219c10e858f8216 0x320c17b80f101ea)) (q (w 0x2eaa3b9c19111b6 0x177c5c3885711ea 0x65460882208f57 0x156617c82190ab2) (w 0x8823d6c2c113dd 0x2b8c17d4221943e 0x1b5c18e86bb01ae 0x16a4202834b11ea))) (q (q (w 0x2dfc2158669085e 0x9a407c829b032a 0x1ec61678a468d77 0x1ece3018bcd0d71) (w 0x36ba3dac169147d 0xa6c14c8bb7042e 0x1eee0138ba08f73 0x1ef62fe8e47083d)) (q (w 0x21e414d82171b49 0x12c42547bf84d2 0x1f5e1368c6e8fa3 0x168c2d085350a05) (w 0x208e0fa82848a07 0x26d241dc2d1196a 0x93e1278ad705b2 0x1ff2438c04b1001)))) (q (q (q (w 0x12c3ff48ab8096 0x129c6b88186917f 0x2542488c18109de 0x76457785790796) (w 0x130c1048132922f 0xa8c223413390b2 0x15602a81468413 0x88a42cc0d71681)) (q (w 0x382a111c4ef094e 0x310a498c4ef094e 0x206a49dc28101aa 0x11bc39449599102) (w 0x24b44a781da88df 0x35c06a80f68e53 0x257619e8d8881ef 0x20fc3b780d30f79))) (q (q (w 0x258c45747bd82d2 0x14743de87e692cb 0x265653c8c569327 0xf441ba80f7131d) (w 0x122c2468c3b08a2 0x263e0db8d8c81ef 0x1ea310c6630c41 0x191467d49ad949a)) (q (w 0x28ba4dac0d31016 0x1224351845308a2 0x258e1ef85df12c6 0x5542b085bd193d) (w 0x27761a0856a82ab 0x48c071807d064d 0x279e22d888a93bf 0x1ec4f6c51d0f51))))) (q (q (q (q (w 0x20ac07482a310a6 0x68c328843116e6 0xd5c6be84c2943f 0x27b441584a709de) (w 0x1fec1ef802d10a6 0x287c40e82770b3e 0x167e195884d0f3a 0x167e2cf82a90f49)) (q (w 0x7642b28b2d0cbd 0x37c3d349ed89e6 0x1d40b487a784d2 0x11642264a1f81f2) (w 0x7a42f982c7089e 0x13cc32785cd13da 0xcdc29b8dd103f2 0x20ac25383570986))) (q (q (w 0x207420887a5143e 0x25bc154876310a6 0xaac03d8447086e 0x15ec27982a30c9e) (w 0x21143c485cd0b3e 0xd5e40687fb005a 0x3502227c51d1239 0x1e943fd841f17be)) (q (w 0x14de1ab82a9101a 0x234095899b14a5 0x34c3a0813b026e 0x1f9c63a87db059a) (w 0x1d8c3ce878902d2 0x3a44298537086a 0x61c41587fb101a 0xaa43d2802d06ae)))) (q (q (q (w 0x3a43d388528b3f 0x207403a80f902d2 0x10dc6a0807b101a 0x167c42684f30546) (w 0x21142e682a90f4a 0xd5c0c3882b0ff6 0x175c29b4357805a 0x216c4c7435786ae)) (q (w 0xdd433e81270196 0x16a4215845f18be 0x25b4302827d065a 0x20fc2278c27038a) (w 0x7f41ef851d078e 0x2cca065c26901f2 0x14741e3812792e2 0xf1e1c68010838b))) (q (q (w 0x113e07e8347085d 0x227229bc3b91755 0x32022cfc1a30ba2 0x15542a985d78592) (w 0x1224228845317ce 0x11842ef81fd07be 0xaac3a8467d8a3a 0x24760058ad88f4f)) (q (w 0x1940f480a709c5 0x129c0fc8056814f 0x10de328843683f3 0x10dc4b7c2ab0ea5) (w 0x27b6155875c931f 0x10c42cf89930e8d 0xaac3aa82a300f6 0x13cc4f6896f09de))))))) (q (q (q (q (q (q (w 0xb724b7c5cd131e 0xaac3a9898f09de 0xb762e6896f12b2 0x2d92076c0ed00f5) (w 0x76432f496f8ada 0x28ca02bc0570ee2 0x9fc32fc1fd05a2 0x258e23089628ee3)) (q (w 0x1ec22389930ec1 0x1d742cf87470546 0x328a4c7c2ab1396 0x15e46a383c90796) (w 0x2fb431c830f03b2 0x2cb44988b731222 0x263c3aa84a709de 0x17344e582a3088e))) (q (q (w 0x24c616e82ab0b3e 0x2cd2111c22305b9 0x9d44c7c70706f6 0xa8c48889cb83ba) (w 0x17d411183571bd6 0x2cb45f6800d0026 0x13bc253859f05ba 0xd5a111c57b0b9a)) (q (w 0x88c3ae84b117ce 0x2cb42a582090ec2 0x371a104c2dd0556 0xbd402b83170b8a) (w 0x2f9c56188570a96 0x11843b0859f0b9a 0x1d1432787af05ba 0x167c10480e90556)))) (q (q (q (w 0x88e1828c0680af 0x15e16e805706ae 0x18e418286731269 0xf7c28e867d06ae) (w 0xb743ac80570eba 0x1d5403d80e90ec2 0x17642cf82ab0412 0xaac3a882a31262)) (q (w 0x2a2a02bc2ab0e9e 0x61a104c51d12e6 0x2fb458242dd89be 0x284424644b18b9a) (w 0x137e0088e5c891b 0xef62b18e2f0779 0x7362e384130399 0x2de20d9c2410365))) (q (q (w 0xb72209c01b002e 0xdd216ec4ef094e 0xcc425b459f87b6 0x139c11884e28b8b) (w 0x24d622d893c9263 0x52226fc01709bd 0x9a446d829b05ea 0x9a44da8c528293)) (q (w 0xaa43c987ff0bea 0x41c3ce82770c5e 0x18bc3bb8e0f00ae 0x15c083879d04ee) (w 0x6d46ec81a092e7 0x9dc1e28571130e 0x2ae442f49b58f3a 0x1c1a508c4a7001a))))) (q (q (q (q (w 0x21fc272853d0586 0x348c2e681e90af2 0x2d12383c4ef094e 0x2ac243fc40d0bd6) (w 0x9d443f8b310a7a 0x3514009870703c6 0x26d45088181036a 0x18bc3bb85cd1a46)) (q (w 0x15c083879d04ee 0x2cb432284ef094e 0x25cc21887fd097a 0x41c3ce82770c5e) (w 0xb1c0a441b580ae 0x15c44c381e90312 0x17341e483c50796 0x10c43fe8b2d0eee))) (q (q (w 0x41c3ce82770c5e 0x129c277892b00ae 0x25cc0da81870822 0x191416d860a8293) (w 0x173442f801304ea 0x13bc253879d04ee 0xb0c2728578830f 0x35ec05341e383c6)) (q (w 0x21fc0c381e300ca 0x24ac0a48ab10bd6 0x2cb425e81b505ba 0x129c27784310ffa) (w 0x18bc2e6877712e6 0x15c083879d04ee 0x19145b9897280cb 0x35c629406580ca)))) (q (q (q (w 0x9a43b8829a814f 0x61e4f788788293 0x35c694865f1291 0x6d603a8b3b01aa) (w 0x1ffc71283d5083d 0x3ac20683c683c7 0x1ffc28e81e3006a 0x127c0048793100e)) (q (w 0x10c415489eb16e6 0x1944032880b0f3a 0x3459a8ab0806b 0xaa41828bed182a) (w 0x9dc2e68deb0c72 0x2cb427784a70f3a 0x1e4a0f1c0350ffa 0xb0e3f48057128e))) (q (q (w 0x152c1e48915028d 0x202c0f183570bbe 0x13c16180ef00ca 0x2cb427782a917da) (w 0x173425380350ffa 0x10544b583bc809f 0x15e449087c10587 0x9dc0cf82d9009e)) (q (w 0x340f187770f3a 0x2cb427782a917da 0x173425380350ffa 0x1f0416c82c2809f) (w 0x24c4161c9210aca 0xaa45f6800d009e 0x1e7413b85cd03c6 0x2cb427784a70eee)))))) (q (q (q (q (q (w 0xb0a027c0350ffa 0x343bb879d04ee 0x2cb427782a917da 0x173425380350ffa) (w 0x24443b589168587 0x26c161823116ee 0x78c1548bed001a 0x15c2e6814b0e62)) (q (w 0x1ddc032879d04ee 0x1ff459684ef094e 0x1e4a01ac04f006a 0x202c3ce82a9036a) (w 0x1fa402b880300ca 0x1e7201ac0350ffe 0x1f34551404f921a 0x4540888061036b))) (q (q (w 0x397c07c826903fa 0x1e7402b80350996 0x29c4ba814883c7 0x8c60b480f904d2) (w 0x1e42161c4310f79 0x78c3f882a90462 0x78e01a80570f3a 0x13bc163c5cd086d)) (q (w 0x351c1e2898e85bb 0x77413a81d9130e 0x9dc032800d1222 0x13bc5f680130f3a) (w 0x23a40ecc5cd094e 0x1fac13acb2d03bb 0x1e7413481a305ba 0x15ec02b803501f2)))) (q (q (q (w 0x1e421dec1e30fda 0xef61de83c58552 0x9a415482750f2d 0x78c2bd80f90f3a) (w 0x1e5213ac057006a 0xaa43cb83c785ba 0x31d20f1c1e304ea 0x62c0fe869f0e4a)) (q (w 0x9d613480f90536 0x78a1e4c2dd1025 0xd407c83bd128e 0xe5419a41e380ae) (w 0x9041f189ab0b16 0x32ac36c43bd829e 0xef41ef81b70abe 0x74c3608a45080a))) (q (q (w 0x198432b86810e22 0x288417b87cd0cba 0x1d413481fd16fe 0x73c63a80d701aa) (w 0xf2e34e8e34877b 0x9a44b483bd04e9 0x208451183c8877b 0x132c1de850b0a1a)) (q (w 0x78c3ce803500ae 0x14c17e80ba877b 0x7644dc809b07f2 0xaa42588deb0e4e) (w 0x13bc5968d7506ae 0xef43c185cd094e 0x52c01a847f0af6 0x1e5a1e4c05703c6))))) (q (q (q (q (w 0xef41e483d58552 0xf561de83d48793 0xf241ea82a9078d 0x120c06543bd877a) (w 0x1e6c16387950972 0xd402b879d0552 0x7121e3c3bd03c6 0x32c22c81c588a6)) (q (w 0x19f449a83570eea 0x1e7407c81fd07be 0x16f41de8057006a 0x1e52065c79b078e) (w 0xaa42e680cb086e 0x107c1cc84128197 0x34c6f9849f0012 0x104c1f98842878f))) (q (q (w 0x3e46f9849f0012 0x194421883c70af6 0x13dc02b80350af6 0x71424443c78196) (w 0x7161ef893508c2 0x18041668d8b062d 0x1dd21e4c51d07be 0x3e42ee85a917b6)) (q (w 0xc141e48057006a 0x1e540e283570c72 0x3e41de879b078e 0x7f402b879d006a) (w 0x290a065c0cb09ee 0x297c1a741c588aa 0x29c62982cf01aa 0x5a43f3895f12d2)))) (q (q (q (w 0x9a40fe83bd0196 0x1e72065c79d00ae 0x16b46e542c38586 0x12cc06a848314ba) (w 0x1fac3b7883f0f52 0x5a402b80350586 0x78c28e87e70f3a 0x28a2161c0cb0f3a)) (q (w 0x26c029891105fa 0x2fb40ec800d1372 0x1fac0a58b2d0e5e 0x1fb425384ef05ba) (w 0x9dc2e681a30586 0x1e0c03280570f3a 0xf1406581e30af6 0x3540a4400d8196))) (q (q (w 0x14e62980a702d2 0x217c48880131395 0x772009cdeb1422 0x3e43ce82690346) (w 0x2cb401a80570af6 0x2f84032800d12b2 0x3632065c065001a 0x6dc1ef81fd13ce)) (q (w 0x7761668a2683b3 0x314c05380d503b1 0x20a415487a300ea 0x25643fc88410196) (w 0x1943ce8269001a 0x3602b803501f2 0x15c4ac86bd0069 0x194006884b09e6)))))))) (q (q (q (q (q (q (q (w 0x25ac2b18cfe8197 0xcfc3d7838b0802 0x242c2538189024e 0x7f4226874313ce) (w 0x1184420878701f2 0x1e8c63a80d301ae 0x32c1ab864f0552 0x25643fc884b09e6)) (q (w 0xd4032879d0b9a 0x2a9a065c00d00ae 0x13bc3fa8825014e 0x7f42658d7509e6) (w 0x118400680f904d2 0x29e02b879d006a 0x3427984f70f3d 0xb4469a8600824f))) (q (q (w 0x29c0938d7483b3 0x204a053c03500ae 0x342e68839056a 0x9a44b4827483c7) (w 0x5ae2e6816a84eb 0x25a446287250d3d 0x26ba161c26903fa 0x7e625381f91aae)) (q (w 0x203c3d78c97062d 0xa6c17a818903f2 0xaa43ca807516fe 0x9a413b816b0c9e) (w 0x15c07c80650f3a 0x17345038357014e 0xb1c40b416b806a 0xd5c053800d02d6)))) (q (q (q (w 0x14e029882482d7 0x5ac27984ef024e 0x3e43ce826903c6 0x32c0068057006a) (w 0x1faa0b5c357014e 0x29c0b587f5056a 0x29e1ab800d0b9a 0x13bc093883900a5)) (q (w 0x3e43ce826909e6 0x15c01a80cb001a 0x1e7c41c8a1e80a7 0xd402b879d0552) (w 0x2cb2065c00d0196 0x32c41284a70026 0x3403282770b9a 0x29c154879d00a6))) (q (q (w 0x4e02980a70446 0x1e7431a8c6502a9 0xd602b8035014e 0x4c01a8c6d102d) (w 0x29c00685cd00a6 0x1ea006c00d050e 0x347c3c94013854a 0xb8c03d403588b2)) (q (w 0x10bc22c820680a7 0x1e641a285cb0ece 0x3e42bd8287001a 0x15e2e8889d0f26) (w 0x1e64155824b0f25 0x15c2bd8287001a 0x2e1468740578f2a 0x10c4032cdf3161a))))) (q (q (q (q (w 0x1e9202bc0570c9e 0x10c424c8477006a 0x15c3cf800d0f32 0x1e4a01ac7910ca2) (w 0x343cc8791048e 0x15c3cf80350f2a 0x188c2a5887a814f 0x1d9c2f480e90dd6)) (q (w 0x29c3d285cb0c72 0x1e543c883df0f26 0x32e02b879f006a 0x49e28e85230a5d) (w 0x177415185d700f5 0x11442298305192a 0x15442a78a170912 0x18e43cd85850a96))) (q (q (w 0x1e8c1ef80a70f4a 0xd43ca87910196 0x343cc80570f3e 0x16f459841558f1a) (w 0x189c64a85d908f6 0x172c31c8305182a 0x1e5c28d80a70f4a 0x32c3d181550a3a)) (q (w 0x1e4a0b5c0570f3e 0x1e6421a874714ca 0x2eba0f1c00d0f22 0x289c3ba82a30bb2) (w 0x311411b81e308b2 0x14743cb816b0a96 0x32c3d181550a36 0x1e5402b879f0f22)))) (q (q (q (w 0x29c3d28639006a 0x1e7c47c8790814f 0x32e02b80350f2a 0x1e4c07c8a2b0699) (w 0x9fc140802701aa 0x343cc879b0f1a 0xb3c4ed415584d2 0x1e643c685fd05a2)) (q (w 0xf7c2298451001a 0x114c228879102aa 0x1e7c01a87950196 0x1ec2e8889d00ae) (w 0x60426340cb8546 0x140420b8cc90b86 0x27c05c839b0732 0x93418b82e705b2))) (q (q (w 0x354c05d4155811e 0x2845c481470ed6 0x381c0aa8d0f08f6 0x176c02b800d0ece) (w 0xa8c15585cb0c72 0x1c9c29d8305014e 0x174444e80cb0296 0x2612053c0350f2a)) (q (w 0x1e7c006879912c2 0x1e9401a879500ae 0x29e05387a50bbe 0x29e0538b2b0f45) (w 0x29c3d282470f21 0x15c3cf800d0f32 0xd63c980350f2a 0x1e7a02bc265171d)))))) (q (q (q (q (q (w 0x120c3938a3b0eca 0xa843a3893f0296 0x116c22f879b0f1a 0x21e403d82e310de) (w 0x1e7a053cb2b0f46 0x9a43cc8a3b1506 0x85c10f829b189e 0x180c2ff81f70d72)) (q (w 0x1e94182879b0f1a 0x55653081e68197 0x2f340b984ad15e5 0x87462f869104d2) (w 0x3440f28661115a 0x1d1c1af8365004a 0x3e407e80fb084e 0x1ae20b5c79b0f1a))) (q (q (w 0x275c302858b14ce 0x5ac05381550196 0x1e6c3c6879f07be 0x1e443d28b2b0f46) (w 0x1e4c22d845f08b2 0x32e56b8a56814f 0x16d42dd82d91366 0x29c31e82071a22)) (q (w 0x1e94182876708b2 0x18142b489d0814f 0x1d9413282cd05b2 0xf843cf87270c7a) (w 0x29c24483cf07be 0x1e9459587a30ece 0x41c3dd40a78f22 0xabc13488c504fe)))) (q (q (q (w 0x5ae16682e300f6 0x255c0f1c0e50e8d 0x1d9452b8727049e 0xd4227876702d6) (w 0x326435c88da82d7 0x16142c58c8d042a 0x149c2fe82cf05a2 0x79e08382a100f6)) (q (w 0x21cc5a783411a79 0x1d1c07c8bb5085e 0x5ac3cf83df03ce 0x1e6c3c68387089e) (w 0x114c22887910f26 0x1e9459587a3014e 0x45401e819282d7 0x6fa0f3c0f911b2))) (q (q (w 0x336c68741bf8002 0x28c05282d903d2 0x1b94585814711fe 0x3740df8193003e) (w 0xdd40f3874701ca 0x117c240848318be 0x114c29d816b08b2 0xc143c880a708a2)) (q (w 0x1e3459587a30f26 0x28e3d287670f36 0x3852053c0b30499 0x16fc20d40b388f6) (w 0x1ac06b811282d7 0xc5c17182ae8327 0x152c4488d91037f 0x11dc31f83050c4e))))) (q (q (q (q (w 0x1e940518795112e 0x18fc23b8b5b006a 0x79e3d280a30f2a 0x1e6424d83451805) (w 0x18fc23b83051506 0x1e4c0f3879f0f4a 0x22443a389290f2a 0x28c3ca86bf0146)) (q (w 0x1e440f3879f0f4a 0x28c3ca863f00ca 0x28e0f3879f0f4a 0x25a0f3c8a300f5) (w 0xdec4b58d9f05ce 0x88e62b8b2483f3 0x331423382f91725 0x8bc4d189e909fa))) (q (q (w 0x1c4445d424b8bbe 0x9361e884810d42 0x1841ad8c090561 0x302c58f42a180d6) (w 0xa96605885a8547 0x4ea157c6350acd 0xac6047876705b2 0x4ac09c81fb027d)) (q (w 0x2dc05c804704a2 0x3ac07086e50136 0x23c3b38aeb0562 0x10cc073838c816f) (w 0x10bc604859a81d7 0x293c2c44139865e 0x28dc49d413f8aaa 0x177c16482cf04d6)))) (q (q (q (w 0x946025884083f7 0x9644a8813d17a9 0xf7c4d2413d9106 0xd9a12cc8af1726) (w 0x10b2158c35907b2 0x136c1128aab018e 0x2c241ad835d0cba 0x34c409f812f198a)) (q (w 0x177c0e88555149e 0x7f403680630772 0x11645ab8812818f 0x28b417982f1079e) (w 0x89603a857b0eb2 0x1a943d486b10fad 0xf642a689d31472 0x96432e8359198a))) (q (q (w 0x322c65a8225025e 0xee42ef8611018e 0x18e0fe806d00c6 0xd6c4d281e50d3d) (w 0x11942148b5f0856 0x1b40318373080a 0xbb403d406383fa 0x4be16b807a818f)) (q (w 0x1ea112c28d00f5 0xa2c03d42598512 0xa2e14f807a8513 0x1ea139c27300f5) (w 0x5f403d417982f2 0x5fe0bf807a82fb 0x1ea0c0c2770301 0x2d2403d428d93fe))))))) (q (q (q (q (q (q (w 0xad613b84e8853f 0x1ea163cb0700f5 0x9dc31742d793ee 0xb8e13b835085bb) (w 0x1ea176c2770705 0x1bc03d42f3956a 0x9de13b844680df 0x1ea17ec88900f5)) (q (w 0x1a9c03d42e185c2 0x1ee0e6807a869b 0x7361d5866706c9 0x27321a7c9ef0225) (w 0xd921a8c57b0ba2 0x32d21abc1b1134e 0xe0e166831113a2 0x1a8c21d86fb08d1))) (q (q (w 0x2f0c1f582cf1562 0x11641da8c2f0936 0x177c4f488570436 0xab4441880b03d6) (w 0x21e414b880d01ea 0x11fc17a8305140a 0x194c3e287771006 0x1d441458269100e)) (q (w 0x155c5e141eb854e 0xab62ef89e910ae 0xab440684771a11 0x21e414b80f51882) (w 0x9a43e287771006 0x231406a88ef004e 0x202c248820f059a 0xa9c3a8828b05d6)))) (q (q (q (w 0x98432981eb062e 0x2d32156c8070f26 0x1eba1c6c65308ee 0x2bec40084f5164e) (w 0x2e1c65a82f70a36 0x83c156838d101a 0x58401380d50922 0xbac47788c51016)) (q (w 0x200c0f58317059a 0x98432987c50eee 0x1d441458269100e 0x323a0f5c793054e) (w 0x7ac156c1a30ba2 0x15121dec107071b 0x131a1e2c57b08f2 0xf1471783c79872))) (q (q (w 0x9fc069816116d2 0x3416684910502 0x9a440688a70c72 0x18e418283170f3a) (w 0x8dc26e43c5901a 0x6444068639144e 0x3440082a90f26 0x5842ec84c48793)) (q (w 0x9fc069841f1872 0x2e341cf8269118a 0x15ec1e482cd05d6 0x1f6c39843c98f3a) (w 0x3c407a8867116a 0x236c14d82f505ee 0x9a43e287771006 0x201c1758887101a))))) (q (q (q (q (w 0x146c65b87ff056a 0x1e4c0c8879d16a2 0x191400688010552 0xf4617b8866856b) (w 0xabc2b4897b1561 0x124417b880d182a 0xbd410983170d3e 0xaa43c989691006)) (q (w 0x9a415a880b0c9e 0x27bc63d82370f3a 0x3440087c502ce 0x13e43ce82a90f26) (w 0x1e4c1438201100e 0x6c400688010552 0x1d400688010322 0xabe1548793050e))) (q (q (w 0xbdc14180d715f5 0x9a446d8b0307a2 0xf5607a80f10322 0x1f1440182af114e) (w 0x1e4c006880112d2 0x9a415a880b0552 0x257c3ff42af8f3a 0xa6a1fcc7930322)) (q (w 0x64414383f9055e 0x1e4c134800d1002 0x27e2157c79d0552 0x4241e483c5046e) (w 0x200c46d829b07aa 0x202c4b481910f8a 0xabc3ce8269056a 0x1e4c03a800d1002)))) (q (q (q (w 0x334426e43c58552 0xa0c16781670c8e 0x200c3f483c5118a 0x3440081910f8a) (w 0x1e4c15a880b04d2 0xabe157879d0552 0x344008191009d 0x379a027c2a90f26)) (q (w 0x6442c742b581ae 0xaa43c9800d1002 0x13c3ce82690506 0x13c15786f0809f) (w 0x2312027c79d0552 0x1ce411142af859a 0xf162ef851d18b2 0x1ce41598a4f0b31))) (q (q (w 0x27a465a8c590b0e 0xf262ef8cc51346 0x103417e8b950831 0xc4c00442fd8866) (w 0x10cc25f84130866 0xf5646280d30af6 0x824405864b1151 0x34c2bd84330ffe)) (q (w 0x192c39543f9918a 0x13542658d14886b 0x130c58180c30a0a 0x16cc28d879301a2) (w 0x177c5c38cb5054e 0x18fc38e880d0072 0x2420185c3081e 0x202c20f833b0832)))))) (q (q (q (q (q (w 0x12fc1ea8413086a 0x58401383f90952 0x9a446280d304fe 0x1d4421985d11006) (w 0xbf43a881530af6 0x2420940c38ea2 0x89217ec64b15fe 0x10ba097c273025e)) (q (w 0x313a139cb9d194e 0x9ca1eac1910cd6 0xfe607c86f70c2e 0xa5a21acbe70495) (w 0x2eac4f44297875a 0xa5e0c88296875b 0xa5c17a8d19133d 0x58e0b181f0886f))) (q (q (w 0x7c62e889cd100d 0x14b2223c04f0f4d 0x2b345a3444d872e 0x12c622388088903) (w 0x12e610d821f11b5 0x113225ec2390b12 0x7246068c2702d2 0x13b469487fe889b)) (q (w 0x295c55882cd12f6 0x2a0c588856108f2 0x1f8c182863d0eee 0x1fa4601850289cb) (w 0x267c23c854b1562 0x19d401d8043086e 0xc444628a7b0182 0x41c31e87c5059a)))) (q (q (q (w 0x64448687e30ba2 0x12c40a984e51002 0x1fa2188c2a70f26 0x1cc411b8c7f00e6) (w 0x2004188876514ae 0x54c153879309ca 0x124418b4311900e 0x201c130863d060a)) (q (w 0x2ac2272c8070ad2 0x25ec23ccb8908f2 0x11e2274c6270b46 0x260c248447987ea) (w 0x11e413083170382 0x1fa44ab873109d2 0x1ff4182862708b2 0x68c13084e503d6))) (q (q (w 0xc443a888070c7a 0x174418281be8383 0x9c440041bf8c7a 0x6fc3c987771622) (w 0xc4440381c10ea2 0x16ac30041bf8962 0x103c20684de8383 0x199c26988d483d7)) (q (w 0x1d0c4858a7d113e 0x272417c845308a2 0x3e423081fd18d2 0x242c6008a9e84e3) (w 0xc4623080f90e86 0x3e41ea447981ae 0x124617f862287ab 0x107a1e3c51b078d))))) (q (q (q (q (w 0x25f421444d381da 0x137e22f854f0696 0x227a272c8d90c41 0xe0c18b44e988c2) (w 0x19632980648707 0xb2443c82f71931 0x22840a980ef121a 0x31ac4d4805b00ba)) (q (w 0xf8c2ef83070656 0x2cf45fa811280bb 0x1743a3892901f2 0x194c3cf83e3027e) (w 0x28c3c885df0012 0x1c9c3c98b8b0f36 0x7ac20c405d8ba6 0x3102277c41f0732))) (q (q (w 0x2a7c33586171406 0x18409c83450496 0x1e6c07c811300d6 0x1e441dc847f0f1a) (w 0x177c032879f027e 0xf3c3c98b8b0146 0x17427781e301a6 0x1e5c6d6820880d7)) (q (w 0x10340f58e2f0742 0x1e7c02e841f0832 0x4e63c98b8b00ca 0x10ac07280f90e8d) (w 0x1e6c11183c5080a 0x28c1dc847f0f1a 0x1e4c5c580650f3e 0x2cba09fc1390f22)))) (q (q (q (w 0x39424b874708b2 0x4fc3cb89670806 0x1e4c02e838b06f6 0x104a09cc13900d6) (w 0x19402e81390a2e 0xa8408a405d80d6 0x27542c5814f07b2 0x1a5c0f785250d0e)) (q (w 0x155433581991932 0x2edc14783b90496 0xd346e0406581f2 0x194c07682f3049e) (w 0x1e6c032879f191e 0x11fc2e8878d0ece 0xa3c3cc8b8b059a 0x1d1c05187910f26))) (q (q (w 0x2e5a032c05d0866 0x11942338bab03ee 0xd1c227832f1512 0x11fc3c6879b00ca) (w 0x1743c884330e8e 0x19605187931716 0x2e4a035ce7711a9 0x268c03580f91116)) (q (w 0x1e6c3c68b8b0146 0x315a09cc3450682 0xe5c09c813f975a 0x19465a85df0c06) (w 0x2e2c21987470146 0xd043cd878d08fe 0x4e63c9805d0f22 0x2d7a0f1c2f70145))))))))) (q (q (q (q (q (q (q (q (w 0xd040f18139027e 0x32d42ef8603072e 0x2e2c3c880a300ca 0x1e6c3c6847f0f26) (w 0x1e343cd89c48273 0x242409fc0a308fe 0x10cc3a38cb5072e 0x19430181391432)) (q (w 0x2e2c02e80a30bbe 0x2eb409f405d8f26 0x180c1cb805d10ae 0x28c2ef8065196a) (w 0x1d0a02ec7931716 0x114436c86951a56 0x215c3c6879b197e 0x1e5423085df11ea))) (q (q (w 0x1ac3c88b8b00ba 0x1e6c3c88345068e 0x23d460d8be70f1a 0x2e2c33384610bbe) (w 0x1e54485805d0f2a 0xfc331406580ba 0x4e60be8224807f 0x79c032c0650145)) (q (w 0x2de1fa80b6827f 0x1eaa051c6110145 0x25843c6879b0772 0x78e3d28b8b0f2a) (w 0x1a8a104c90311a9 0xec033866101e6 0x101c21781d9036e 0x82462d83410b62)))) (q (q (q (w 0xf844a9845103c6 0x4fc3c6879b0f22 0x23d442b8c1b17ce 0x1e544b087a50bbe) (w 0x4c201dcb8b00ba 0x10bc4b58d9f01de 0x1d9c1d383411a1e 0x1e44032874701ca)) (q (w 0x180c15b8aae80cb 0x114422488551792 0x2dc0328209080a 0x4fc3c6879b0f3e) (w 0x177c47a8c1b17ce 0x1743ca885705ea 0x78a032c7911716 0x1e440328cbf08a2))) (q (q (w 0x25843d2813f1716 0xec393805d0f2a 0x280445e403b8146 0x1c2c556865b159a) (w 0x17f42968adb0e12 0x19625c861a80bb 0x24b201dc03b0f25 0xd43d040a385d6)) (q (w 0x30407f40358076 0x293c10888148077 0x236c0208878816f 0x4fe55486d881ff) (w 0x220f1c1f715f1 0x11d46f642098c96 0x153427586428423 0x186c57783bb0312))))) (q (q (q (q (w 0xbd4180849b11b6 0x323c4528bc108ea 0x1ddc1de880d0af6 0x8242188d2d0096) (w 0x17742de85b51656 0x88e3258b530bda 0x20cc7078d931091 0x202442880f905ba)) (q (w 0x2cac11187f70f0a 0x824218864b1a5a 0x1fdc43188088413 0x192c21880088447) (w 0x1d7c02587508497 0x192c69682090496 0x92e02287f28413 0xbb2150c2a70069))) (q (q (w 0x16f42df85eb1c5e 0x3a42998b6d1ad2 0x383a074c2090962 0x3a607482a90f0a) (w 0x3a4025894d0719 0xba46e040e98af6 0x17b46478ab1114a 0x12c175860b1772)) (q (w 0x1e0c104864b0ba2 0x364c41942a781d2 0x9dc3fb8849056f 0x10c46ed88a885d3) (w 0x192c07c82e905db 0xdec15380e90412 0xbb632582ec85d3 0x21445cc853d1ac1)))) (q (q (q (w 0x3a41bd82ed05d2 0x1d7c15384b10412 0x3a4104837b05da 0xf3c33942e9854e) (w 0xbb66c1849b0c4e 0x116404f83fd0935 0x15d442882351a3e 0x624424830b05da)) (q (w 0x20cc3fb83451282 0x20cc7298035114a 0x12c413b87f70ebe 0xb6c303851b054e) (w 0x104c2f5860b05be 0x1e0c325820905d2 0x10c46f942a781d2 0x192c1748413054e))) (q (q (w 0xbf2104c0e90412 0x192c30585eb0866 0x3a6175820901d2 0xb1a104c3bf1965) (w 0x3072074c0e90c96 0xbe403242a7880e 0xe041bd83fc80cb 0x68c2e8836a85b7)) (q (w 0x155c23383b285bf 0x8401f42e98756 0x195a01fc36706be 0x339a176c0f101ea) (w 0x1a8a179c2f9170e 0x2acc31542fd984e 0x5e401a436b925e 0xe06044877c82f3)))))) (q (q (q (q (q (w 0x6ca1d9c9251851 0x355450543bd80e6 0xeac60b43c58fbe 0x1474407444988ce) (w 0x13be120835113aa 0x13ce0c884611641 0xf4c0c1842519bd 0x197c25e86c1121a)) (q (w 0x59c0b480050cae 0x101420382691442 0x262c1b14183859e 0x1a8c03680290562) (w 0x60c10e80df01a2 0x101c2028527059e 0x25a451081fd0b52 0x178436b418384d2))) (q (q (w 0x1ac41a083d90b66 0x6441b183671a36 0x13de0368a7b0052 0x17e436b83d919e9) (w 0x265227cc5df0bc2 0x1ac428e896d0e72 0x30741d784f90b66 0x19740f28387085a)) (q (w 0x1a8c352871b09ee 0x37c4778c0d0d3e 0x9a44b48a21043a 0x177c4eb8ad489ef) (w 0x55c38d81a50b66 0x1434f86a51842 0x13e60b4816704d2 0x2e84291843d0641)))) (q (q (q (w 0x309c52288c50c06 0x9a451082cf0bc6 0x8e41ad81b08a03 0x140427c84bd0316) (w 0x9a44b481fd068a 0x14060b481670306 0x32d4613827d17a5 0x2e8c593881d0a36)) (q (w 0x7f419f83451022 0x5a440781611026 0x18f421b88108a07 0xbd41e8881d1506) (w 0x1b045eb81a711b6 0x10b422c80fb0cae 0x59c0b485030852 0x9a4510881303fa))) (q (q (w 0x2ffc53d81e48853 0x168a299c1fd0322 0x15845258b110776 0x1516276863d1746) (w 0x15ac4e4823f08a9 0x1a9437a881d065e 0x2c4452b423f9026 0x14a43d4455f8ef2)) (q (w 0x10841ac85b30d62 0x177c1a088bb16f6 0x20442af881d047e 0xb3434f871b0a66) (w 0x37c4778c0d0d4a 0x15ec40981fd043a 0x207211fc26912d2 0x69c46d83d10a8a))))) (q (q (q (q (w 0x1b045098bd71022 0x16b420386570a06 0x59c0b48429101e 0x204c0fe8a21047e) (w 0x312211fc2690ef2 0x2c444bd8a751712 0xc1431185ef0ef2 0x10a631e85610b9e)) (q (w 0x8fc0a988f30ea5 0x16fc455881b006a 0x15842e783050c46 0x20643fe87eb0c7a) (w 0x10a621484f5001a 0x138c19f8189177d 0x28c20c4c0f909c2 0x9c2bf44e18a46))) (q (q (w 0x4ea281c0ff09c7 0xd04224453381da 0x272411786e28893 0x13b4058851b07f2) (w 0xfe63be84a9164e 0x14842a2c0530449 0x34c1d483f90e06 0x1d463a8ab706c6)) (q (w 0x1bf438b87051ca6 0x2a4419580350632 0x1c7423f832302ba 0x116432980a88753) (w 0x13d437b827305ea 0x3e414781050efa 0x1c740f08717020e 0x1d142198b828153)))) (q (q (q (w 0x78405483a883c3 0x3a4387839906f6 0x2a638b83230e0a 0xe0438f83b70069) (w 0x2a466b878883c3 0x70a054c3230732 0xea4042826109f6 0xcf45ba8381020e)) (q (w 0x335c1f583f70712 0x2a4191815b1522 0xe26074870f0e2e 0x1c7c038834506c1) (w 0x29cc2c68ba50702 0xc8c0ad832b0652 0xcf438283cf0e3a 0x1c5c1fb801d0152))) (q (q (w 0x13ec27681e08733 0x1c1419e839903c3 0x1c74191832b0e2e 0x78438b43998152) (w 0x1c3a0f0c3230656 0x4521d4c0e90752 0x2ac4f482f3198e 0x16c042854b01f2)) (q (w 0x98414581c30b46 0x2a4437e81070752 0x194c23f832302b6 0x1c3c38281e10e2e) (w 0x127a042c71d01d2 0xc8c04287450866 0xe2438a87170ca6 0x216054833d0732))))))) (q (q (q (q (q (q (w 0xcf46dd8ae90039 0x1f0c07282cd0e0a 0x2bc401a80850e5a 0x1d146fa832b0e06) (w 0x2bf400e40a98646 0x389404383a11526 0x1c5c0d18705067a 0x41c042872d0656)) (q (w 0x35d438a41e18152 0xd143be8ba909ea 0x56c05e805b06c6 0x78401a82610646) (w 0x741d08e250e2e 0x2a419587051526 0xddc46b80850e5a 0xfa054c71d067a))) (q (q (w 0x9e41ba8aab018a 0x32d42298451049a 0x177c554851b1392 0xe046fa80b1164e) (w 0x31625487450112 0x244c28d82710e39 0x76c38b84ed164e 0x1cb405483231522)) (q (w 0x247c33141e1810a 0x89406a80d710b6 0x114416683750db2 0x13fc4e48cb508a6) (w 0x1d92138c0d30bbe 0x45213cc717059a 0x198c42d848714d6 0x11441ba86d9007e)))) (q (q (q (w 0x169c3028aa508a6 0x35406b82790c02 0x9c43c48a93003a 0x3140f0871f0a36) (w 0x2a4382871703b6 0x2a440ae80850e5a 0xc8c37e83190656 0xc8c069815d0a8a)) (q (w 0x2a442a2403f9522 0x2a6a0aec32302ba 0xdd422885e11792 0x35406b86630e1a) (w 0xd0c1a483d702ba 0x13ec01a890f156e 0x78438f803f14e6 0x76c38b80d3018a))) (q (q (w 0x2a4419583190dfa 0x12a4042872d0e0a 0xd201fc3230152 0x29cc1c884fb156e) (w 0x1c544e4851b00ba 0x233c1688279059e 0xc6437e81db0e2e 0x1c14549801d0952)) (q (w 0x1cb419580a90646 0x121c4ad405d810a 0x121c1b340c5956e 0x98c0e1805b022e) (w 0x174062803509f6 0x740ad8a910e2e 0x2a419187051526 0x176042872d0656))))) (q (q (q (q (w 0x572062c28b0069 0x18b202ec05d01da 0xd9c1af8c1b0d9e 0x114412688af0db2) (w 0x146c4e48c2708a6 0xd42ef883b1552 0x2bc46fa80b1164e 0x1743a280890702)) (q (w 0x1bf40ed8717007e 0x12a4548832b0632 0x1cb405483230e0a 0x33743c3403f810a) (w 0x2a41918717007e 0xaa430787de807f 0x115c15e405d8e1e 0x271c38182c716a2))) (q (q (w 0xd438b8649007e 0x1c5c707870f00ba 0x346bb405d8e1e 0x22608382dc810b) (w 0x15a054c3770ba9 0x1594028405787ea 0x2c62868da880a3 0x23520aec50b1855)) (q (w 0x142c55641c38a1a 0x4c63ad813083c3 0xba205bc215016d 0x59c002424d8696) (w 0x9c62918a24800b 0x22da13cc3130f5d 0x1ef45d8428b86de 0x94e1298034857b)))) (q (q (q (w 0xd212fc25f0069 0x13ec01a426184c2 0xb762788034858f 0xd2174c4f50069) (w 0x98c01a42a98552 0x926124803484c7 0xd2041c0830069 0x6f401a407f80fe)) (q (w 0x66e0cd8034837b 0xd20cec19d0069 0x5ec01a417782ee 0x4e009803482f7) (w 0x60201ac1a30341 0x68c28241818346 0x21e0d180868343 0x27320d1c1a3191d))) (q (q (w 0x143461643238af6 0xb7e2bd82de8697 0x58e16881631969 0x6020bcc1790989) (w 0x81626084c5040a 0x23121c0c2c70989 0x1e021c4c8ef09c6 0x169c61084b908be)) (q (w 0x267c4d88c7b12d2 0x77c1a28a130322 0xc1c396439984d2 0xede56688ba8753) (w 0x9b401487b701a1 0x23243e182850b62 0xe62136c10702d2 0x1c7c37e831909e6)))))) (q (q (q (q (q (w 0xca401f820509da 0x17415087170e0a 0xe6601f83a90e3a 0x1c0a1d4c03f060d) (w 0xfe61508399174e 0xc5c01ac2290069 0x18f42e78b1109d6 0xca438b87151ba2)) (q (w 0x8a61c28379064a 0x20fc2948adb0385 0x316c2d684b286f3 0xa2c1bc8aaf0bfa) (w 0x28521bccc1b17ce 0x18f42e785610786 0x1c141bc87150452 0xb3416883f90e3e))) (q (q (w 0xea4396826d181a 0x1740ed86fd0632 0x1c0c0b4871d0e2e 0x8a60a982a10732) (w 0xdf2136c2c702f1 0x20bc6308c0d0082 0x10603a816912be 0xde659d81090f69)) (q (w 0x1c741148c650e41 0x8dc631826086fb 0x1c5c46282cd062e 0xe661be82290e42) (w 0x8140c08595098d 0x1c5212dc26104b6 0x146c2c98cb519ae 0xa140b084c5098e)))) (q (q (q (w 0x1c0c12d8317059a 0xca401f837d0732 0x1c1438b865300ba 0x32d452889a2850b) (w 0x2b0438a8459059a 0xfdc13286bf16b2 0xea638b865300ba 0xfe611b8c6104c1)) (q (w 0x11644d1854b0705 0x17466b849b0e2a 0x2b2222bc7170ca6 0xfe422b83eb07e2) (w 0xea400e81f900e2 0x34c382870306fa 0x8a439082850e2e 0x164c12e871e803b))) (q (q (w 0x56c26284c70efe 0x1074201832702b2 0x1c5c32986d5003a 0x1c1438e8329007e) (w 0x238a00ec28501a6 0x10e420b871f0806 0xfc38b8a4b0e0a 0x174438e82290e42)) (q (w 0x2df41cc415b803a 0x174401f87050872 0x56c3818229003a 0x56e38b863d0fc6) (w 0x2e1c34f87250439 0x1c840ad87151836 0x303418c86fd0452 0x74396871d00ba))))) (q (q (q (q (w 0x97423c821c84bb 0x74396815b0e2a 0x97611487210e3a 0xe0438181710621) (w 0x1c54194803f0e2e 0x74396871d02b6 0xa160b082290e42 0x96c2c985910705)) (q (w 0x5a43818205098e 0xbd412e8161050a 0x11845f388570a96 0xfc38b815b0e2a) (w 0x74396805d0652 0x394c154401d8e3a 0x34143871f02b7 0x1c840ed801d0fbe))) (q (q (w 0x4c00ec71d0452 0x4c72987048027 0x3438f82290e42 0x312009c71d0fbe) (w 0x2f8c14e425b803a 0x3e40c889f51936 0x1c5c5f98b5c84bb 0x319a142c0d3007e)) (q (w 0x11641e18743064a 0x173c3828c75050a 0x1c5c12e871f0ac2 0x1c8438e825b0652) (w 0x97638b863d0452 0x242c47a83b100d5 0x177c2308c1b17ce 0x70c579870480d7)))) (q (q (q (w 0x119c232821b0b5e 0x2eec36e829d0532 0x3e402e81db0632 0x1c7412e871507aa) (w 0xa16114872104b6 0x16b42028af30385 0x10bc21587050682 0x1740ed83190c2e)) (q (w 0x8a4390871d01f2 0x78c51c41db85f2 0x177c2948359196a 0x2a746578a0c83c7) (w 0x14ac54a81650d82 0x119c0f18c370d3a 0xbdc0ed822f1346 0x1c541ea828505f2))) (q (q (w 0x1bf418c825b04ba 0x1c8438e805d003a 0x38c202ec7030452 0x34c27684c502b2) (w 0x1c147298c750e3e 0x7438e805d04da 0xfc19482290e42 0xe4c507403f8e2e)) (q (w 0x270c5f9405d90d6 0x31020acc0d3021e 0x59602283450326 0x35c08980230505) (w 0x78e04f814483b7 0x8a600682ab0ead 0x8be039824118c1 0x98432982c70b49)))))))) (q (q (q (q (q (w 0x21442a5849084b7 0x9763c2874b1826 0x12842de85b71012 0x18fc3a5885084db) (w 0x2602142c4a11066 0x972163c73d1c5a 0x16f42508177050a 0xddc59884c90b6e)) (q (w 0xcdc404883306f6 0xe7412d88490fee 0x9b212ec4310746 0x96c42487f7012a) (w 0x25621883a3073a 0x2540dec1bd098d 0x10c41d183371066 0x6f412e409584ba))) (q (q (w 0x1d2a0dec3370746 0x18fc42881bd0942 0x1fdc4048833012a 0xe8c1ce825b1092) (w 0xb1c3fb40958862 0x21442be8142837b 0x3343c28cd71106 0x2124207841d019e)) (q (w 0x1fc29a8541007e 0xfcc05e83a50106 0x1fdc19b880904be 0x14d412d40cd8862) (w 0x2541d240cf87e2 0x35640de4095866e 0x10cc3af837b012a 0x1fdc4048833068a)))) (q (q (q (w 0x25621880cf1092 0x1fdc41983450379 0x25429e86e9019a 0x1d7c40480cf1092) (w 0x394c21888330866 0x20cc3fb84330ebe 0x2f5a04ac4311012 0x2e0440440cd8d92)) (q (w 0x10cc3af87f700ea 0x2fbc31240cf8862 0xdc09d41bd8c4e 0x1ba40b0821d01a6) (w 0x2cc40bc84c50a7a 0xcdc1bb80cf05ba 0x254253837b0152 0x1b2419f88e4806f))) (q (q (w 0xe40ce866309ce 0x10742dc840f064e 0x34c08780d701aa 0x1f743c282690506) (w 0x13140b0817b0fee 0x12a41c582dd02f2 0x2142067c4a7066e 0x2a820bcccd7196a)) (q (w 0xe6c39e84c70482 0x96e03a837b1ab2 0xe94101802f0301 0xb340bc402f898e) (w 0x1ba428d884f0276 0x22412d802f17be 0x2a442484a71012 0x25401b80cf06f6))))) (q (q (q (w 0x10cc3af87f7066e 0x2f7c3af40898862 0x5e4029813a82f3 0x1fdc404853d0dd2) (w 0xdc067837b0152 0x25404484330ebe 0x23c56541798862 0x33c1bd80a91092)) (q (w 0x10c4219875f006e 0x25425384c702c2 0xde19b8179074a 0xdc1ce80530a65) (w 0x134448640378112 0x2262d680f90cb2 0xcf42d984a902ad 0x1a7c1d080310806))) (q (q (w 0xb34167813b0832 0x33e02380ba812b 0x5ca0bcc04b0ec1 0x9ac6068281004e) (w 0x606346869b059e 0x4060818101007d 0xb74253817b1285 0x4ac6e480128207)) (q (w 0x50e0a181470252 0x19840d7806d0fd5 0x31ec61082f307a2 0x54c150819103be) (w 0x22ac40d88130f92 0x2f0a0bdc2ab1032 0x3cc17b82cf1406 0x101c2690bbe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,262469584605138265085242023954),(3,1324114371378741267),(4,140752589619407),(5,1769950938648330244),(6,2040039),(8,119860593524869),(9,80273342496888),(11,119860593524871),(13,119860593524883),(14,80273342496821),(22,17047003262),(23,584376917884737610024944574505),(25,436896997912944662),(26,105014568730665),(27,1031448024290271352),(29,10256777027746147770374),(30,5838544903),(31,9798992004),(32,170158797780117511030789220672765228630020),(37,16979533911),(39,16710811673),(40,72846304058972241673969799),(41,1548340),(42,999908531435061383),(43,132504909652104),(46,20605326109424016879892953072134537224),(47,391835709717291015),(49,314474553079705560948094083081),(50,69827176079407),(53,2576175538527417607283763155845145),(55,1062975421308510260),(59,31133049948873631759269904),(60,21761550277852453192908804),(61,8744788131264694026292),(63,79723788034088),(65,79723788017704),(66,141303955308646),(67,684622468900487209),(68,463925193283641369),(74,2408748648539694524105876703423217800541749292),(76,1301576577401798660),(81,16979730565),(83,97317651923089),(84,1085494519159013581),(88,38085258954455229361668140),(89,1148531717184864401),(90,932341889620869256),(91,69825900978223),(97,8301579830852388880408),(98,426024),(99,12684992564),(101,1148550408748613794),(102,15052993564246603268100),(103,7674638251220450525319),(104,108097937136992260),(109,2435204416456364179460),(110,14899421331),(111,27490945146916),(113,972861642219069573),(116,2072801),(117,123708816695429),(118,1220660),(121,8523595835),(123,170158797699039872445431060293658591100953),(127,4161183751),(128,10268893316),(129,127008962027560),(143,1153060055824072811),(147,97927603583770077184991302),(151,102815344263220),(152,851269400082391181),(153,8560320698772324827284),(156,8449455560357066211380),(158,114362028408977),(159,65799361959462409169808581585764122690),(161,67102393526068135242793080),(164,309517048311104395588531273732),(168,279806489139381418888288976900),(169,1253428),(170,508950742586220566),(171,218259904036963),(172,9260625853106773762069),(173,1121452937903153177),(174,33853944789819433645621292),(175,563017031214661709),(177,4686035973815725793288),(178,118430394334162628607013271436267014504466),(181,138003206406292),(185,10773348923201055662084),(186,88255274414892394825711620),(187,125905692565544),(188,684615321202122776),(189,8264830465590768173143),(190,125905692565556),(191,125905155432500),(192,973058653721331985961728704552),(193,2535581006945081626030937007792152),(194,139103523578072),(195,14647012066189207871492),(196,74357719601440902301278233),(201,328791911534084101),(204,10847144907794660253702),(205,127005338427432),(206,127004801294376),(208,1117024664621465641),(209,136349642825769),(213,563005483926495240),(217,508929300297293832),(218,2068969203677768017897844302323718),(219,436896997912944648),(220,851250156950921317),(221,123709555343455),(222,633902378211953671195803877538),(223,17113677910),(224,68726724984883),(225,277332120254960645426268094510),(226,12839496884085584511052),(227,125351506649129),(230,572025877454987272),(233,222108194734179),(235,1806001728584532012),(236,563017027187785773),(237,238718269719232517),(238,140754602557501),(239,6912925703),(240,277331515718263861816842534956),(241,999903582626201745),(242,1787976885251268612),(243,3489988632),(244,102266259734690),(245,14161658060),(248,72543998330646348268118033),(252,120406456533124),(253,2576175538828173128982547298197510),(254,67),(255,140753394712749),(256,463910896545333273),(257,2576175536713327793483583064547334),(258,70126147164355527891656745),(259,1148553161084747938),(260,9076843046387410673871),(261,138554371768461),(264,140752589545617),(268,3355828239),(270,3557064724),(272,4685968424769251753998),(273,1116958685198532630),(274,846774597487591476),(275,16711950558),(276,16710942744),(277,1108012517094187151),(278,628947897750361596845895565510),(279,4169419064356454604817),(280,37782843027612182811844633),(285,980482667179396270340092207128),(287,596754803393570123560432082985),(290,56631426015279),(291,4685981958111478079561),(292,97318524297256),(293,508946892684664839),(294,572025879065714767),(295,132503030743188),(296,68177841971287),(297,11879686184),(298,38387195238944507204673558),(299,91880170278820815613206537),(300,12684795956),(303,11879456808),(304,16174686248),(305,132503030603816),(307,12819259414),(312,97927603583770076715204657),(313,8560329651540451844118),(314,309517049565627119885565108249),(315,1139537709519003701),(316,76171219011327288455700642),(323,16711024712),(324,11074183220),(325,2576175538527417607280464620920876),(326,56825564333195514358210581),(327,572013783363952665),(331,56629546958889),(335,10335977524),(336,1253416),(337,17614360255194815524008566988963258377),(338,119989688017884433942257673),(339,463918595274096659),(340,2039848),(342,83571004317737),(343,12684009492),(344,4612235519709502054408),(346,238718270792998917),(347,614087777406189946333267828758),(348,53881573187643),(349,4685972948712528855103),(350,7969556449176353939497),(352,29139205824517),(353,309517048569435383161589932057),(354,508960090515251217),(356,563017031214342189),(357,4649056921673768730646),(361,283753167957860360),(363,1148513574035144756),(364,12685000866),(365,131956093886608),(366,128108608659496),(367,69215467793954101220679697),(368,1153025969822507060),(369,9334737104521325355032),(370,16980090932),(372,132506789404712),(374,1751936540608749572),(375,9076870068535266394318),(376,131948576776265),(377,14905541237436584550453),(382,122106119953543011462660140),(383,140200551743650),(385,16107004001),(387,15101100185),(390,7181492294),(392,4685909891717521416196),(394,7181492262),(397,123314603001751481291939888),(398,262474421489161483201370275844),(399,40133852299271),(400,30226798351064124178899015),(401,9150616447001911697425),(403,950348591616016516),(407,572025877320769606),(409,47833453936662),(410,1459221259950268420),(421,171520924371664293196915263360373226676242),(422,1085494519158644788),(423,14647012045846028025860),(424,8449153783441192722449),(425,12027736550504854511622),(427,4990062091780815136696132941717512),(428,68727664648261),(437,77078245480485828571938902),(442,15053020595190753755202),(444,309517050082104426002456518681),(447,4169401060405856100425),(450,986377388634980484),(451,6308945939),(452,270245116311166982),(454,8301719446840628920373),(469,69827377635407),(470,2576175537922954643422806941384748),(473,131951059804241),(475,551318249168895581599034108214585485525058),(476,572019280922140745),(478,508946892819038225),(480,9187564042126802657476),(482,614085361878989107295859802232),(483,1031432077814431853),(484,38388006967750141965844546),(485,262473514794756239832709087236),(488,2576128482901691196567571035996166),(490,572013783363690521),(494,132506252460240),(499,16980590828),(500,118759873478789),(509,17248190604),(511,131956429430928),(512,1071984270166769830),(517,1751949738842415122),(521,131956026753228),(532,1148550411634606176),(538,38388006967750141831471170),(539,9445881505696973373481),(544,1044961022799651021),(545,32040076413527476763377691),(546,1801492083522560018),(547,2039894),(548,5460808271696019185737),(549,120409275154574),(550,110016861775403971802210345),(551,51682885574663),(565,311992929976338370547801489474),(566,311992929939422362203222278210),(567,9445881510652964200638),(569,1148541615004549206),(572,38386973832957083273863189),(576,4516073786916184632641059841157147779404234784),(582,2515281263461018213571061480964128),(594,213861857525859),(597,37782953708079925550268453),(600,983126),(602,454917440850272261),(604,7449518127),(605,172884213875445634454658452788479907061801),(606,508950741915131945),(607,125908578574484),(615,38388006958739093010849836),(617,14497120308),(618,69823015378970),(621,56629546967087),(622,328789163828887577),(623,508963389251969103),(624,4686036006804967260237),(625,166646381895917574),(626,170159960956085298319662189667197290430470),(628,572017632325853206),(631,554634920996334345693578993681),(633,4685936918815998287913),(635,170159960956082822440174099387132988956708),(636,93546427826569781451740217099514396704659667100704805),(638,8523726907),(640,170159960956060536799051818001595504042008),(641,2287634976262810951701),(643,14647012061239526465542),(644,508950742452011053),(649,508960090515800137),(650,62128782958640),(651,123709756735696),(652,1012666085185398941849200246788),(659,270245116311126022),(662,13429734148748914294828),(663,11953940563712092479558),(664,17614299425299583302691257629165535298),(667,21103786607841244490623573090137268268),(668,1416251145350639387828178981908067832138088452),(669,2089179),(673,47833655091207),(674,97867541938228),(675,563012082606710829),(676,19949194669693524028571654),(684,69825900986415),(685,13503521126143398363182),(686,13503584177088541343790),(699,1080995317645164718),(700,1144046262788145326),(703,108099036849946628),(704,441403896880578610),(705,105009669398553),(719,1010191111911868859714204352529),(738,486444289992458245),(740,67625804152854),(745,123709555335313),(747,170161456479584663999728471862468642512942),(754,17114800353),(765,1824010631885045836),(772,9445881440274957803545),(777,172882219891460233667604993392690105303044),(778,4685981960860659458085),(783,572019281593229374),(787,1153061708313116862),(788,108313439240333),(792,1013428677307252886),(793,13429734148748914237484),(795,67294743390343628106073905321132367893),(800,131404458352765),(811,1751936540138848260),(812,47834259308569),(813,1751958533056086060),(814,1787965337157812228),(816,1823994134176776196),(817,1842008532686258180),(818,140750240481341),(819,69827377619015),(820,51682885181459),(821,572018181410177049),(822,15089733919008555704326),(823,572025877991931983),(824,3252501),(827,3252503),(828,3763527633344072458260),(835,3318049),(836,3350817),(839,3252517),(842,3252519),(844,3350823),(845,1769972931565568044),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(853,3285297),(856,224307217989731),(857,76171182117838041390915780),(860,4649056922774018572332),(861,20937876497287303204485386083500466201),(865,3219781),(866,3252549),(867,3318085),(869,3187015),(871,3252551),(872,3318087),(873,8275485590898055752009130818682912),(875,14942340130748496445506),(876,14610298737421724516418),(877,1787978535861379090),(879,1837518131762454546),(880,314470623812366244741155962896),(883,216060880781411),(884,138554573168781),(887,3219805),(889,3318109),(895,3187055),(896,3285359),(907,131951194325124),(908,131398552305705),(910,80273342496854),(916,103363824894065),(924,68726725271643),(929,51682885287961),(932,3468379726514378416132),(934,851269399746805896),(948,436896997912944672),(949,999896434928132238),(950,328784215422476295),(953,38387305946415151781847065),(954,140204511797470),(957,508929300431577105),(965,16979533896),(967,689131017068421206),(974,2039860),(981,2576175536713696800435846708215861),(982,14647012061239996260375),(984,68725651234869),(985,2555893131946080440841698588114990),(988,4575269945378930466838),(991,2150190453584585937943940529537028),(995,1117012568181407864),(997,135802438254779),(998,14499438108649850052614),(1000,1080932088410931287),(1001,1765480327390117934),(1002,3210012705747663634436),(1003,549493036447866899),(1007,1116972980930379896),(1009,17114734799),(1011,4612194980714644938793),(1017,508946894765039623),(1026,9335115454171709292638),(1041,490925348289355796),(1053,572025875709927444),(1059,20605184021130399021559869065257959430),(1066,463922444504809545),(1067,69827377741886),(1068,2150158270771006118239077379776518),(1069,14647043593583743614985),(1070,4686035995257410584622),(1072,56629546762262),(1073,463922444504735766),(1074,77077913376036608451936418),(1076,572025879736934462),(1077,508960089106317320),(1078,436889297707253777),(1080,139103656943718),(1082,16846094484),(1083,508960090381459488),(1084,4161183766),(1086,84122774044758),(1088,138555177050236),(1089,12819202210),(1090,60480052568134),(1094,77380661380308377741394082),(1095,10268639272),(1097,140754603188412),(1098,140203907670245),(1099,17114603736),(1100,119307280056392),(1101,141295700902008),(1102,8053391384),(1109,139103254290528),(1111,262470492037476332793191841836),(1112,140202833264782),(1113,454903698095767557),(1114,9445872480911237595281),(1116,8412399913481976782872),(1117,110621398517234025747955790),(1119,139103522725988),(1120,20771479616315401206964439781539463174),(1121,74961813094420552090353724),(1122,4026966036),(1123,69827377725500),(1124,454896551270432809),(1125,628941246813427076643920421000),(1126,9371954905175142088846),(1127,563000534983155732),(1128,110621398472192531379150926),(1129,508960090515644448),(1131,13826056326),(1133,4161183782),(1134,69825095983126),(1135,122058542530583),(1136,72543814246061062355009672),(1139,76171182117838041390874820),(1141,454892702644117542),(1142,563012082606932016),(1143,4026966052),(1144,11990861078954968186946),(1146,563017030140936269),(1147,16779034843),(1148,508960090381426720),(1149,60480052076566),(1150,1148555905367113890),(1151,140202632241302),(1152,508960089106333704),(1154,360328107062009881),(1155,436871705521209361),(1157,572010484829044761),(1158,3557081110),(1159,328801260268757017),(1164,62128917127235),(1165,62129789599789),(1166,252565762797351157964002607108),(1169,495452589698629695),(1171,103364361855109),(1174,12617654405),(1176,628947897750361596845895712934),(1177,40134322102279),(1179,68177841807427),(1180,1148550411634647175),(1181,2028404386586195586886435954958342),(1182,563003286044237904),(1185,1044961022799282309),(1186,797177268970749977),(1189,623994319924237955880337088537),(1191,1540243),(1193,572010485164728400),(1194,103365704056965),(1196,138555176222816),(1197,328785314934104084),(1198,1026941126060900484),(1201,21104030014092484932926863892531331116),(1202,172883715414947216320500868356935667630124),(1203,1031444175932506318),(1204,562979093835259945),(1205,14698381460),(1206,563017031214735452),(1207,9445881510652964102334),(1208,423386199030833174),(1211,1044961022799282285),(1212,882786897134018582),(1215,495452589698629654),(1220,103365704056977),(1222,79167588868105),(1224,140204511772897),(1225,7969556451925133008937),(1227,314470321470415540720478142508),(1228,563003284903239712),(1229,102266460979345),(1230,77380661308180405898756118),(1232,119989097659022580941733892),(1233,69827377872990),(1234,563012081197359145),(1235,9076870067985173766183),(1236,508946894630821896),(1237,508946894631018513),(1238,15301247017),(1239,1153025970024071330),(1240,463922444504735785),(1243,131948912369735),(1245,1010196854899879905402200621122),(1246,139647976980504),(1247,572025879736934494),(1248,122060489080974),(1252,69827377856604),(1255,495452589698654246),(1258,508966136420106257),(1260,463926292795432998),(1261,2292179711394285029385142635282476),(1262,1416267479403036632132161567823651467765858348),(1263,534853873785703163543575216273),(1264,8855473062466562695209),(1265,1080943080238358569),(1266,4685981958110806876201),(1267,53332421566486),(1268,69827377872958),(1270,136905304703000),(1271,1787965337627713540),(1272,123314603042287727034376258),(1273,5192893617573409778599405383106694),(1277,7584178224),(1278,2150187981331801415933833607741446),(1281,5838979091),(1282,4160954387),(1284,1076480171736342663),(1288,9076843046387611975813),(1289,56631426072617),(1293,4685981958111746515017),(1294,51132458672198),(1296,47832111587335),(1297,508967238280945737),(1299,140754602655920),(1302,7584178256),(1304,572019282331623504),(1306,16912310332),(1307,572025879736918076),(1310,32947139726638968994381890),(1313,8389484636),(1317,1148550411634647246),(1322,137454054760658),(1323,140203907317936),(1324,33853833920188962826453008),(1325,486444287844851717),(1326,3431418694817707868166),(1334,56631627227183),(1336,463924644064911433),(1340,55531578957860),(1341,22542538678277),(1342,8523702366),(1344,141295700902000),(1346,572024229395554336),(1348,47833453936665),(1351,391857152945356807),(1354,68726255132717),(1355,26391030702085),(1356,14698610836),(1359,38387158331941709458644996),(1363,2576143349063638848935083852873732),(1364,4686022487208381456452),(1365,2474706541639984282934696663859250),(1367,33854018585804027250196524),(1368,119860593524822),(1371,360328106927792153),(1373,1139547610292166844),(1374,98531217821736868141146180),(1378,2150170653798176453410861072367660),(1379,34088417615913),(1382,122408425186410819356295234),(1383,119688342092277903713206338),(1384,60480052338695),(1387,132503634845858),(1392,4685936918815998025753),(1393,68723436593172),(1394,77078245480477026371338320),(1396,112712559526033),(1401,563005485335814217),(1403,52232104517700),(1405,17614360195764927892965315670062546948),(1408,9150566960191495512184),(1409,69822545518633),(1412,563012083211083824),(1415,936845489248239751),(1416,1148550411634221218),(1419,508966138030718993),(1422,508963389319012425),(1426,572025879736918108),(1427,1085497268072390820),(1428,1144046262788145343),(1429,2089213),(1431,51682885648409),(1433,17614177713508382658974751463701684228),(1435,463918595744276488),(1436,490926998093725742),(1437,55528894308372),(1438,508946894630887441),(1445,8187830325),(1447,10847144909993683369990),(1449,17181942010),(1450,1153061708313141438),(1452,1153054010859307153),(1455,69827377741871),(1456,5839020054),(1459,140202699489376),(1461,391853304252145685),(1464,29139474259987),(1470,14497120277),(1471,47832916992025),(1475,69827377405997),(1476,1153061706366836926),(1480,1085480221950484616),(1481,172884213875445636268416117091897860112430),(1487,112710277824657),(1488,3468379712220525805572),(1491,56631627259945),(1493,314468809833471633322033012780),(1497,4612235519709502054470),(1498,34155954870293305093595161),(1499,4094124054),(1505,170161456337575601869779096912309474443270),(1506,972861642084851847),(1507,62129655373895),(1509,103365704106129),(1510,563000534513369133),(1511,131957436235919),(1512,47834259144711),(1515,11953940559863398596612),(1516,563012082607030308),(1518,140202430939286),(1521,1153061699789250623),(1522,1044962122512236653),(1523,572025879535558743),(1524,572024229194080315),(1525,631425591254555267487008948396),(1528,34155954870289455863111705),(1529,16845930644),(1531,572013783632502857),(1532,454892702778163205),(1533,8264636797612181872678),(1535,56628204609558),(1538,463926292795433001),(1540,47833453633555),(1541,463918595274121235),(1542,68723436593188),(1543,4094124070),(1544,6912614447),(1545,495452590436966473),(1546,1153061708849963198),(1548,47830433693704),(1549,572025878663061551),(1551,140203907670238),(1552,5838782483),(1554,1148555359436914863),(1555,68726724976693),(1559,1153054010859307213),(1560,53332421533776),(1561,62127776063527),(1563,2576128491667288936085707345477676),(1564,15235317908),(1567,1121528263174127640),(1568,252559716987521837668862312452),(1570,508967237542551600),(1571,136905774579814),(1574,436896997912944708),(1576,69825901010991),(1578,15906218132),(1579,32040076413534073967444034),(1580,572024230469533775),(1582,140754603065569),(1583,119687567288493311217205314),(1588,572025878663061566),(1589,463918595744276548),(1592,1148550411634647206),(1593,4612194981816908029993),(1594,391853302507315220),(1596,2150187984958800258232302042423335),(1597,56629010014249),(1598,262473513614020486333089488900),(1599,56628070391816),(1601,56628405936150),(1605,309519165997544756919495245870),(1606,279808000370424893023302664236),(1608,463918593932075033),(1609,47830433603591),(1612,262474118076930293647676858374),(1615,9445881521099197178046),(1622,56629009915926),(1623,328789163828871193),(1626,69827377856572),(1630,495452589698654249),(1631,4685981954812607651913),(1633,17614360195764928003663795611616092181),(1634,563017031214809165),(1635,222657547345936),(1636,15369699461),(1638,4575269945379467411500),(1639,2662693),(1640,14610330271413866733609),(1643,17114603728),(1644,941292458858586129),(1645,112712559730836),(1647,153825243944818340661019213899207897399302),(1652,9445881521099398504638),(1657,98530332314965985013850118),(1658,906210194089666827543739220009),(1660,2150173131189928839054456693186604),(1665,141304357847136),(1666,47834259169287),(1672,1153061708514443439),(1677,563012082606833700),(1679,4685981958111276752969),(1680,1139506374109200529),(1683,9298172442926566744188),(1684,55529364168745),(1688,572024230469156911),(1689,418877101442629640),(1691,1153054010859307215),(1692,9445881522749135708280),(1696,139654687866904),(1697,7181320245),(1706,1116976830361927800),(1708,9150598490336890331256),(1709,47830903496724),(1710,1117016417612955768),(1713,1148554259388268664),(1714,9150233644883486449689),(1721,2150175607069896720337864199553028),(1722,8560329651540653170713),(1727,2292164849161604518157858751168516),(1728,1148555360443424943),(1729,9408956494009484279928),(1739,38085074311364760412979222),(1740,2555846079644826292149080385855510),(1741,1153054010859258061),(1743,14698053772),(1745,508967235126427693),(1751,4575269945379467411493),(1752,4575269946479180365861),(1753,436889300727111688),(1755,495452589698260999),(1758,4169401049959085973521),(1768,8892407130847169839230),(1771,9150512905448879980664),(1774,140202699489352),(1778,328789163828887559),(1783,9445849982155896750200),(1785,140752589643992),(1792,16846094405),(1795,1769619),(1796,77380144830941916288123055),(1799,16980517026),(1801,1459221261091119108),(1803,1013423728363749521),(1804,436896995362414609),(1805,62127776047141),(1806,1076430136238858262),(1807,137998642552965),(1810,125358352932996),(1812,51682885386247),(1814,1116971880478351369),(1815,125908712800453),(1819,614085964939923828865220812808),(1826,887271255509114888),(1831,633902376145341804362129260566),(1832,463918595072925721),(1833,463918595274252313),(1836,16577495188),(1843,119989097627485837000327172),(1847,238713322386694149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2632530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9435881830b65 0x150c40b83b90406 0x41c40987c9047e 0x1941348b8702f6) (w 0x2064455881b0bbe 0x1fac25482a10556 0x5c42e2420382a6 0x203c3f580070cc2)) (q (w 0x1a8c0bd87c90406 0x177c032869f0d2a 0x22ac40d8b871026 0x2e8211fc2ab1032) (w 0x5a452d8a79186e 0x41c2ff823f1676 0x2e1c40985df00ca 0x206c101880f0f92))) (q (q (w 0x8fe15588191156 0x14a428e8c371175 0x96e352871b0bbe 0x96c11f8a210541) (w 0x2e1c101880f1026 0x1f242ef806504d2 0x2064455881b02f6 0x5c425a417b8556)) (q (w 0x16b421781e517f2 0x5ec33784670cce 0x80c40788130d3e 0x177c0328269170e) (w 0x2064455881b0f92 0x3fc5e1417b8556 0xbdc16784671406 0x1f24134817b01e6)))) (q (q (q (w 0x22ac40d85df1026 0x5ee0a982ab1032 0x3bc059843b1c5d 0x131c610890d19be) (w 0xd741ad873302c2 0x379403983d3035a 0xb7425387eb0362 0x162428d851d101e)) (q (w 0x1f2421488170b0e 0x2074455881b1026 0x84c17a815302f6 0xaac40c821f042e) (w 0x8fe5fd88108407 0x80e10f82170406 0x8fe10f8217047d 0x161c407816117c9))) (q (q (w 0x205c15088eb035a 0x87c101823f0852 0x5ec40e8213042e 0x86c47541ad82a6) (w 0x2b1a101c2391612 0x6b61508153035a 0xa601580290439 0x309c10dc69b0fa5)) (q (w 0xe2210fc51d0a8e 0x60c27b423f8d72 0x48c44c84e304b7 0x41c40987c901a6) (w 0x206451088ab1036 0x97607782690556 0x87446282cf0009 0xb3403e872884db))))) (q (q (q (q (w 0x16c0d988ef0e66 0x3ec136825d09c6 0x28840d681071026 0x54c13488ab1036) (w 0x207421488170542 0x976155881902f6 0x204c3e4825b0fd5 0x2064455881b020e)) (q (w 0x59c06842858556 0x9a45108107050a 0x204c28087ea850b 0x2064455881b020e) (w 0x13dc4fe42c78556 0x10b41d782c7181a 0x1f241428387080e 0x25a451081ad1026))) (q (q (w 0xaac40c88ab1036 0x145427c428584d2 0x6941678387080e 0xa1410e88c504da) (w 0xa844b4825d121a 0x6b440987c904d2 0x22ac40d84cb02a6 0x10a440b82ab1032)) (q (w 0x10aa12ec17b103a 0x8fa142c42d075e 0x9a463d8a2112d2 0x6b40bd81071026) (w 0x206c12e881102a6 0x320c15588191156 0x5ee12e881102a6 0xa820d6cbb319f1)))) (q (q (q (w 0x7940a8417b82f6 0x268c1228ac4847f 0x128c4cb861b110a 0x11644d8425d8bbe) (w 0x7a2163c345086e 0xc5c2f8856f04a6 0x20d2129c6250c4e 0xf3c0ac43199ca6)) (q (w 0x25bc237841282b3 0x126c0ac8624864b 0x26420acc5cf08ee 0x32f43a743298b82) (w 0x4401f433d8eae 0xfac008c01b002e 0x6e2198498802f 0x16c420282b51665))) (q (q (w 0x11d4008435d90aa 0xe066cd837d9be6 0x27ca00dc4330036 0xba42b2819b00a2) (w 0x14613089af094e 0xa3618b82f50519 0x1ff21c1c1770985 0x7bc284417b82f6)) (q (w 0xe6621f85808713 0x2ec047809d0825 0xfb4209409d961e 0x4204ec09d07e6) (w 0x65c430439b8142 0xe8e03389a8873b 0x21ac01180210439 0x17f44ed43a58052)))))) (q (q (q (q (q (w 0xa8a1d4c45108a6 0x137c635836506b2 0x442151c34507be 0x421d7c1fd0f5a) (w 0xf0e5ee80b38166 0x161a1fcc4a112ed 0x17f457d8c8d1822 0x303413f80d705a2)) (q (w 0x104e134821d16e2 0x87457182d118f9 0x281457d4417918a 0x9a428e821f184e) (w 0x10de0bd87528853 0x7f41d283df1afd 0x115e25381888877 0x151c2c282150485))) (q (q (w 0x2af419a851d11da 0x1b5c36286cf0d5a 0x1fca10ac3df0db2 0x1c32e4491868e) (w 0x317c46944a18d2a 0x8ec47644b39332 0x2b8c34881f302e6 0x2e84330821d118a)) (q (w 0x87c20b44b5870e 0x1c43c80d902aa 0x1306338869503ca 0xc2404f82490469) (w 0x1ae2124c56f0336 0x31c09c43098712 0x5844a28316818f 0x4e60298225060a)))) (q (q (q (w 0x22e20dec3050379 0x89612089d506a2 0x21da120c0ef0785 0x1a2c0ba435188a6) (w 0x132653d82ed0216 0x9a451080d104d9 0x139e0d288ee89a3 0x57a03cc16700f1)) (q (w 0x139418e85ab0906 0x1d0c610829b00d2 0x6440ef8c7f1ca2 0x86a272c0f913ce) (w 0x13ae14e829b04de 0x13c60348a971831 0xd663889390069 0x17fa27ac26912d1))) (q (q (w 0x1a7a0fbc60303ee 0x6dc1ae434f869e 0x20c38b435d80ea 0x4a400e44f780fe) (w 0x23c03f8083026a 0xfa00ec2631722 0x3e00c800f002a 0x564628ae30751)) (q (w 0x66026804711c1 0x281446d80ff0875 0x234c12b8364809b 0x1a6c1da8bc70d52) (w 0x309c2c284b90162 0x1fe1ef851d11da 0x1aa407a886d0485 0x84c18481811276))))) (q (q (q (q (w 0x149428e854b0b12 0x9a43088ae50c56 0x2c602682f507be 0x95e62b8bcd115d) (w 0x2432131c48d091d 0x78461343a993de 0x55410d43b58392 0x13ee0728ae8891b)) (q (w 0x13fe10e8daf1189 0x2ee5c8839b0175 0x1b4435884ad1579 0x1a5c34c85b30506) (w 0x10ec0cc80c90182 0x9a42f384fd0a9a 0x153402640c99866 0xdd21cdc4fd05ee))) (q (q (w 0x36c414144ad8d12 0xcd455445058502 0x1c2c0b381e10d8e 0xb3c2268c0d1192) (w 0x177c0e4826b184e 0x1b320e4c45108a6 0x130a1a9c3530f9a 0xfcc008450985ba)) (q (w 0x22c009450b87da 0x4e27b80b5013a 0x4c05e808f0021 0x383a009c4f71ab2) (w 0x2f3c313409d801e 0xd0c1a48858816b 0x14560158334817b 0x9e418b89551105)))) (q (q (q (w 0x20c3a64521801e 0x20e007892d0116 0x4a44a781310269 0x2f2a045c00f01c2) (w 0x35c141413185ce 0x38b2292c3350a2a 0x88202bc05b00ae 0x86617c82191866)) (q (w 0x1a7a110c8f90fed 0x29a295c2cf05a2 0x1141b240a7801e 0x5de0bb820c8a67) (w 0x7a2106c00f05fd 0x3c44141e9801e 0x14d600788fc85ff 0x223216cc00f05b1))) (q (q (w 0x3c4cd4541801e 0xc9e00783268a8f 0x2b5a1c2c00f0709 0x3c588455f801e) (w 0x81e00782068acb 0x219216bc00f05ad 0x3c6904567801e 0x15d600788b48ad7)) (q (w 0x1d32127c00f049d 0x3c4ef457d801e 0x161e007876a8b03 0x4f213cc00f04f1) (w 0x3c065413d801e 0x50e00781428197 0x94a028c00f00a1 0x3c4d74253801e))))))) (q (q (q (q (q (q (w 0x3e00781bc8b1b 0x322a0decd29104d 0x152c1ab458f859e 0x63405b81b086af) (w 0x3c46cb8a04816f 0x2b344f884e0831b 0x387411a459188ba 0xc5c16c819b013e)) (q (w 0xbd4162873d04be 0x20cc23080f910ae 0x1fdc4248809048e 0x20cc13b884f0caa) (w 0x2144424847f048e 0x8d63af87f71012 0x202407c82b70fed 0x8cc02a88d6856f))) (q (q (w 0xbbc1168b290af2 0xb644a740558412 0x10040ce819b0fbe 0xb7408183bf0776) (w 0x16d452a8e2e8337 0x129c24d80550336 0x78c314419b85ba 0x4dc09a82ff05b2)) (q (w 0x31541c141338266 0x2941e6857103d2 0x4b438b87c706aa 0x125409981290256) (w 0x357420a84110336 0x40c16e803711ce 0x7a2099c0e9094e 0x4c42f982ff03c6)))) (q (q (q (w 0x1f1c1fe8a55025a 0xc5a096cd5d1bde 0x4c642b82f50372 0x1fdc39e8e2d1351) (w 0x315c2328a9e826b 0x1fdc09a83930662 0x132c3ee883d1012 0x1fdc40483b9056e)) (q (w 0xfcc206812c826b 0x4c422c849b0a16 0x2124074884f0422 0x26c4e0412d84be) (w 0x21244a787290026 0x124c24a813d0626 0x209c09a825f025a 0x8d440c82b70266))) (q (q (w 0x4b63af884910a2 0xff450483bb0801 0x129c359844105b6 0x125c22c82728263) (w 0x381c38b80f90262 0x16d402a41319992 0x11c428b840d14aa 0x674098825f0026)) (q (w 0x381c25382dd0e2e 0x20640748cc9056e 0x156404884910a2 0x1f1c0708129173d) (w 0xdec4ae40138026 0x97c04185d30026 0x209c4248819026a 0x8d43af812d00aa))))) (q (q (q (q (w 0x91c40c401390a2 0x202413b80e91066 0xe4c1c78ab680ab 0x4e0d180128107) (w 0x1184228845312c9 0x8c441340e18bbe 0x154c23389a2825b 0x259c01b87c68263)) (q (w 0x213c02a87f68267 0x231c02ac8511092 0x2d3a09ac01310a2 0x1c5c01c826901f2) (w 0x4f641988090206 0x4f411c818b09b9 0x30dc36c8695129e 0x202441e87dd08ce))) (q (q (w 0x209c3fb884910a2 0xee45af88ae827b 0x202441e87dd027a 0x4f63fb884910a2) (w 0xb442338bab16fd 0xb3c166813c8337 0x4d402a875f05a2 0x177c424801312da)) (q (w 0x4c0af805510a2 0x15442885df1092 0x1d7c07c88dc826b 0x4d6404813510a2) (w 0x66c64583d91461 0xb3c233846518a2 0x1f743fb8d1f118e 0x4d43af8809107a)))) (q (q (q (w 0x2124428801300aa 0x4c595884e8027 0x19b442d8a8e80ab 0x317c6ad837501aa) (w 0x3e41ef84830066 0x189c2b782d8826b 0x4f62e7863f04a6 0x212441e87dd0269)) (q (w 0x4f20afc8090fee 0x16fc09988270fce 0x18fc4b7846f0c4a 0x2dfc17a815f1032) (w 0x202441985cf1092 0xc1409e413388b2 0x114c041881902bf 0x20cc3fb84590266))) (q (q (w 0x19b401983748107 0xce07c88c5089e 0x1d7c3fb883d0fba 0x25c462b41339012) (w 0x202407c883d0fba 0x4ce3af87f70266 0x206431f85830649 0x20c099838b08a6)) (q (w 0x1d7c41980550026 0x9a46cc40839012 0x66e168813381f2 0x4c3088809107a) (w 0x15404181b98ebe 0x78e59788088107 0x1d4089827d195d 0x10f421f81e28413)))))) (q (q (q (q (q (w 0x4b2041c75f0106 0xc14192813d006e 0x4b6404883d0932 0x1f1a01bc037097d) (w 0xb642b6813b0742 0x107c43a8c250c56 0x78e29d83050b9e 0x1224467845901a6)) (q (w 0x212440c843907be 0x20cc02a87f70026 0xdc461422d8106 0x4b46c188cf01a6) (w 0x4c424822d0c7e 0x1d7c041883300aa 0xdc0dc8054806f 0x116c2298134806f))) (q (q (w 0x231408783648107 0xf7c40483450442 0x1f74041819b0fee 0x20e3fb8809107a) (w 0x1d7c07c83451339 0x18fc40480370fee 0xdc04180131032 0x2124009861100aa)) (q (w 0x202407c82230ebe 0x1422009c0370ebe 0x15628d8037894e 0x88a041c7d715f5) (w 0x4b6404883308c2 0x6e61bb83eb1bdd 0x4c1ee84590445 0x367c70f88f68443)))) (q (q (q (w 0xfc46ae87c703f2 0x38b408980d30442 0x4c32981b90ebe 0x88c1fb82208447) (w 0x4b440c80131066 0x35745ac412d90a2 0x3592110ce2d00ae 0x34c40c8115003a)) (q (w 0x15c2b4811316aa 0x14ec52b87c705b2 0x20243af8e5304c2 0x4c3f1863d0fee) (w 0x76419812d060a 0x118463a82e904e5 0x15c06b8aa680af 0x15e265857b08c2))) (q (q (w 0x289c2b381a305d1 0x214431e88950aca 0x1fdc00987dd00ae 0x15e00e88090ebe) (w 0x1d7c32982210225 0x40c290412d8026 0x1f1a110c2e904c2 0x6e46178b5903f2)) (q (w 0x82c09d41b98ca6 0x2a41f882790b4a 0x8840dc8d5d08e2 0x194c404827701a6) (w 0x4b400982e904c2 0x7402b88190346 0x4e404875f01f2 0x763298e090b19))))) (q (q (q (q (w 0x23ba02bc88f0025 0xd1c14c838707a2 0x20f4404846104d2 0x1fdc230842f0fba) (w 0x226c69c412d9012 0x2ffc419812d10a2 0x4b602b884f04d2 0x173c61285bd0455)) (q (w 0x49c2a788f08373 0x62105c58b0b12 0xb2429b40198ae6 0x215c289893d08a6) (w 0x8861ef84610bbe 0x375c04880a50e2d 0x6e416c81e90276 0x78c08d88ff028e))) (q (q (w 0x246072830501ba 0x11646b1833712f1 0x2ffc41980e50122 0x209c404801304d2) (w 0x1fdc11088510fce 0x1f7441e88091092 0x78e18589888373 0x320c419420d841a)) (q (w 0x4b40dc80568447 0x118460f88508373 0x25a4557422b88b2 0xbdc274842f0762) (w 0x8b6134885705f2 0xce41cf8e250b41 0x39429d87c717e6 0xc142b285cf0c46)))) (q (q (q (w 0x18f43f188950ac2 0x8ac2bd822d10a2 0x4c1348bff1066 0x4b402b81b91012) (w 0x1b0470989aa825b 0x25a00fc01f0cae 0x2fca04bc53d0a7e 0x7c04b860d1c8a)) (q (w 0x1cf4039822f104e 0x15c07e80fb0fba 0x4b4072813b0fee 0x213c17580131012) (w 0x8ce465856a8373 0x20243fb81b9197d 0x15ac18088ca8373 0x11fc07281b9014e))) (q (q (w 0x213c009812d01de 0xc9a11ac8511092 0x103c0dc807d0102 0x8d4090811d0832) (w 0x2cac424801310a2 0x26c44194081909e 0x20404e884e823b 0x6e62138dbc8103)) (q (w 0xc4c16c856f193d 0xbc5f986e90276 0xc140488d63066e 0xbe253801301ca) (w 0xffc0dc89b11066 0x1fdc23f85f50156 0x202442487e7104e 0x23c090857c8157)))))))) (q (q (q (q (q (q (q (w 0x3941e18ae9097e 0x209c07780ab0e7a 0x4c18288490fce 0x1f74424822110a2) (w 0x2040968057107a 0x16ca055c8090fee 0x9a41b284250642 0x24f40398d290bbe)) (q (w 0x2f9a0dcc46107c2 0xe9c30e82f90386 0x2024230857b0fba 0x396450842358bbe) (w 0x114c0dc42538676 0x254c40487f710a2 0x214440487f707c2 0x38bc04d844a8373))) (q (q (w 0x8d41298205007e 0x214400980e501de 0x81641984ed094e 0x6f20f1c1e305fd) (w 0x39404581e3040a 0x1cf4077845108a6 0x1fdc42884f30372 0x177c30188090026)) (q (w 0x1c64419408b90a2 0x116411584270c4e 0x6e640483050c7a 0x6e408e88950379) (w 0x2ac40487f70116 0x206040812d00ae 0x15aa045c3891999 0x29402c873d033e)))) (q (q (q (w 0xe8438b87c71356 0x1074090832b0062 0x10bc201833f0832 0x25ac4a7813b0856) (w 0x118404082cd01ca 0x21241238833111e 0x20243fb8013109e 0xfa46aa405990a2)) (q (w 0xb3402c811b0232 0x258a02cc0130102 0x1f7402c82cf05a2 0x20244288081107a) (w 0x1cf202cc7f71092 0x7e3ee8927003e 0x1cf2052c3bd0e79 0x1fdc493801f045e))) (q (q (w 0x7e04082cd0026 0x18346d785dd17d1 0x8bc4138097014a 0x39409d84610e7a) (w 0x3ec07e884f003e 0x20f44248b0300b2 0x4c04082cd111e 0x25e42888090fee)) (q (w 0x29c0f1807d0465 0x253c00f8717012e 0x11fc04082cd01ca 0x3ec077888f1092) (w 0x2024009805901fa 0x154c5f3401f909e 0x7c16782d101c2 0x20f43ee8849197e))))) (q (q (q (q (w 0x202442887f70102 0x35540a1401f813a 0x11f46eb87c70126 0x1f7417a8bab074e) (w 0x215c09d8851107a 0xb44230845108a6 0xb3400980e512d6 0x166404885108fe)) (q (w 0x122a03ec3e112a5 0x1a8c343807d029a 0x1fdc41e885705f2 0xb4402c885108c2) (w 0x41c00f884f059e 0x7e40480810026 0xb34308889b1125 0x16600f884f0102))) (q (q (w 0x1f606e89270789 0x4c02b80910445 0x1cf2049c459003e 0x24c2138dbd00fa) (w 0x20243fb82cd08b2 0x4c02b88490102 0x209a03ec01f060a 0x1cf41ff822f005e)) (q (w 0x11fc0488d6309f6 0x17d400f87f7059a 0x15c424808100b2 0x15c404811d0026) (w 0x81a017c07d0fee 0x116418280cb0f96 0x295c2b2811c80af 0x7c01782a100ae)))) (q (q (q (w 0xb3400988090fee 0x93c52b401f8102 0x15e094803e805f 0x37cc24f80091601) (w 0x253c2c0862880b3 0x18c420c8dd70276 0x39402c830f0626 0x20640098433060e)) (q (w 0xc41fd4059803e 0x39c6ae83070932 0x2064009843301d6 0x1640098d55003e) (w 0x7e07c82288027 0x1d0439982470e5d 0xc6398873b0e6a 0x1d5202cc2ab0ec1))) (q (q (w 0xc1405a407d8556 0x20607788b108ee 0x2462a6892310d1 0xc2049c2a90025) (w 0x21e448382f50aea 0xbac3228b2b003e 0x3440888350452 0xc60098093088e)) (q (w 0x394c3f58ae10ff5 0x2fc43fc40979656 0x24c223809712b2 0x350204bc0310026) (w 0x1d3c02c82471656 0xaac0188097086e 0x27b2018c013088e 0x20c43fa805982b6)))))) (q (q (q (q (q (w 0x4c223800d0062 0xbac55d81848063 0x4c01888810862 0x175c2c788c48063) (w 0xf7c270845d08c6 0x25e4df85df18a2 0x2f451886c5024d 0xf7c270845d159e)) (q (w 0x4a04bc097137e 0x279c18e40a5888e 0x9a407c890b03b6 0x452053c4610cd2) (w 0xb62055c075003e 0x289c09481050032 0x2f3c2a38145028e 0xc143ba86270be2))) (q (q (w 0x11642308837010a 0x1f3c1104019801a 0x1b6205ac00d105a 0x114c06b80d51cce) (w 0x1f3c49e8513118a 0x9a43f783df105a 0x6405a81b70336 0x41c055814b0e6a)) (q (w 0xc43f78075105a 0x2946488013001a 0x394c3f540198126 0x643fe800d1022) (w 0x20c200cc0930026 0x20c44db800d1ca2 0x644038013001a 0x2ae44e80198126)))) (q (q (q (w 0x237a05ac2ab0e9d 0x9a45ff80cb979e 0x1d5c22c83050c4e 0x1d8c4d88639001a) (w 0x1d3c0068757048e 0x2ac00c84370962 0x37600982ab0026 0x28407180570281)) (q (w 0x2cdc23d83b3178a 0x48c25f805b0022 0x301442680ef104a 0x39413484f317fe) (w 0x20c405587f50eba 0x2a6421b84b1001a 0x37461f875d01ca 0x4a00cc0190026))) (q (q (w 0x4a02bc019044e 0x824462404f809e 0x142c25f89e101a6 0x3e402b847106fa) (w 0x20b43f78231103e 0x127c0498031009e 0x4c218800d0ca2 0x24c0278c910032)) (q (w 0x27942f28d408063 0xc425880b50452 0x6600c80130126 0x1fd400680591061) (w 0x6600c88070026 0x1262018c46104a9 0x13e32684310702 0x8b202bc00d0fdd))))) (q (q (q (q (w 0xc64230857b003e 0x340528019013a 0x24c72980930026 0x15ec0098287014a) (w 0x13c408401f8032 0x3400f80598032 0x394c049401f8026 0x4c143801f014a)) (q (w 0x2e200fc0190af6 0x4404f808f07ea 0x1f8c1828c1505b2 0x386439a826514ae) (w 0x3441b8c47010a 0x7c04980190026 0x38bc1e0401f814a 0x394c00f405b8022))) (q (q (w 0x3402c8093014a 0x24c0528e530026 0x292006c01300ae 0x3600680931922) (w 0x118400989b10451 0x4c6a0800d0962 0x1f200fc093001a 0x1dd42de805b13b2)) (q (w 0x8a40c884b108b2 0x172c1828c15001a 0x643f180130c6a 0x12c400982291362) (w 0x7e049801f001a 0x4c00c857b050d 0x13c00c401f803e 0x7c009800d086e)))) (q (q (q (w 0x342e88438801b 0x202c43a8b528027 0x9a4140801301a6 0x16e40ce89308033) (w 0x129c70384190e3a 0x200445f82dd0206 0x34c2e886550872 0x7e00682690502)) (q (w 0x31f2027c0551969 0x13c3aa405585f2 0x24ea027c7570ec6 0x20344358b8700c2) (w 0x107c19581fd100e 0x1ff4134828101a6 0x23bc0b0804f0026 0x1062009c01f0032))) (q (q (w 0x85c6208d050806 0x3e45bf84390536 0x7f42e884a90026 0x35406988ef004e) (w 0x6600682690502 0x4c4158311101d 0x9a414088ef004e 0x14cc14d40198032)) (q (w 0x1a7c4f7885b0cba 0xe6c1ef804d05f2 0x214c00fc1fd04d2 0x203202bc3031096) (w 0x1661818807003e 0x12ac25786db027d 0x32d42ef845308a2 0x23bc0fe8269118e))))))) (q (q (q (q (q (q (w 0x1f603f884c80b7 0xa0406a802700b1 0x166477816f04d2 0x12c188807d00ad) (w 0x354013830300b2 0x640b782690502 0x206a02bc00d11de 0x205c40e8a371156)) (q (w 0x66006801900ae 0x584009804f02f1 0x4e00c800d11de 0x28dc02bc1790ea1) (w 0x643ae87630026 0xe6c02a4013801a 0x201c00cc04d074a 0x9a414181f30606))) (q (q (w 0xf7c1c4801e80ab 0xc0c00fc0d501ae 0xa0a02ac055100e 0xf7c00f83890032) (w 0x146c109858a8033 0xb7425384c30612 0x211401683df009a 0x19e202cc84d106e)) (q (w 0x1145eb407d88f2 0x27bc42d829b010b 0xc0c34f86c50cba 0x1f402a408f83fa) (w 0x208400c405580b2 0x9a402a88251056 0x15633c87fc8033 0x206c02cc6170869)))) (q (q (q (w 0x1ff44558b7f153e 0x2074409805501ae 0x340fe8019102e 0x73c0cc8c0e8033) (w 0x1abc00582d50d26 0x7f43dc82ed01e2 0x32641d4400b83e6 0xb3c032852b00ab)) (q (w 0x2fe40f9800b0bbe 0x7f4134831f0506 0x2c00f88068017 0x7e00c830300fa) (w 0xc2425c82131889 0x7c42683df009a 0x15434f401f8606 0x92c0a7405583fa))) (q (q (w 0x27bc34289330536 0x19429581d700aa 0x206c5c385df059e 0x204c00580d71156) (w 0x6400f8817103a 0x6600681fd04d2 0x154c29581791579 0xcac3658a230aaa)) (q (w 0x1314345868f0a36 0x1d640b081730986 0xb7400683df0712 0x7e3ab8755094e) (w 0x3642d984070ea1 0x194295867102ae 0x7c10e80570bbe 0xe943b1875904d2))))) (q (q (q (q (w 0x7e00687530eba 0x15e13484b90431 0x114c2288c590dad 0xb3c592851d0d46) (w 0x3fc06440938bbe 0xacc5db8c0f0c3e 0x15c0498179199a 0x1d8c1ef8389003e)) (q (w 0x643ae87590ea6 0x4e00681fd0026 0xe6c2a6891b15f5 0x9c2ac81fd07be) (w 0x9a414080d511de 0x4944f7867a8033 0xbdc15f845d10f2 0x9c0fe85e701e6))) (q (q (w 0x9a414080d511de 0xc0c00c8806803f 0xe6c0454019851e 0x15640fe809707be) (w 0x64147880704d2 0x12c40640198606 0x3d41ce4057801a 0x148c4608451017a)) (q (w 0x15c4298c270f62 0x3541d281fd15f6 0x311202bc2690502 0x15a04bc4b91822) (w 0x25c1ef88ef1c36 0xe24099880c80af 0x6442683df00ae 0x7d430a40198606)))) (q (q (q (w 0xa0401380d515f6 0x15e0fe826911de 0x13f4134855909fd 0x149459e409f8a9a) (w 0xf240a78cc50a3a 0x7f41d7809f0bbe 0x1a8c343869f0d8a 0x9a42ac854d09fa)) (q (w 0x15640fe869f0a0e 0x153427e8ad104d2 0x27c0f78da2813f 0x15342ac84fd00ae) (w 0x6440b881d1026 0x201200cc01304d2 0x147c3b08acd05d6 0x7f44778173146e))) (q (q (w 0x26fa02bc51b0eb2 0x333402b40a58b22 0x1a3c3518585074a 0x13f41ef891b0d3e) (w 0x1a8c35280a50eb2 0x153404b891b09fa 0x1d643a9876307be 0x7f400980190eba)) (q (w 0x16cc618840a8027 0x660b9868b094a 0x15e2a984630c31 0xd24055c06106c9) (w 0x341568012816b 0x2e6156800c8027 0x6ba021c04306a5 0x9f43638661010a)))))) (q (q (q (q (q (w 0x7f43d886030d46 0x8e41698d30810b 0x303428e8514817b 0x1b3c35185d7157a) (w 0x2b3422e84610d8a 0xf7c4cc88d3159e 0x59405540c98bbe 0x35414d81550876)) (q (w 0x9a4026867901f2 0xf7c48c8b2b1016 0x380405840ab8026 0x200423685cf15ee) (w 0x266418189190c22 0x23e422888d308b2 0x266448c813481bb 0x37447c845111a6))) (q (q (w 0x174405583030872 0x5da06ec00d0026 0x17fc04687ff0a36 0x2f342ee853500fe) (w 0x184422c84830162 0x9a440085cf1232 0xb640a5873104be 0x26c1d388e080ff)) (q (w 0x253c394821509ee 0x1fc289845308a2 0xe94124825f05b2 0xc0c48c88010e62) (w 0x2f34246407f8296 0xf7c134804d01f2 0xc0c30884830f62 0x4c05580dd00fe)))) (q (q (q (w 0x24640cd8032809b 0x134289845108a6 0x2ac181861100fe 0x1eca019c0dd0026) (w 0x113c3b685c90906 0x35410b8c4102ca 0x3e45bf829b01ae 0x212c026c2690cf2)) (q (w 0x1f6441c88070096 0x3400986110066 0x1fe43888348067 0x279c18484e70635) (w 0x2dfc60c866d0536 0x6dc13484bd01f2 0xf7c0fe880b0a86 0x1844595807510d6))) (q (q (w 0x26e01983030026 0xc0c161818d011d 0x2df4571408f84d2 0x12f41d2808e8157) (w 0x23e05583df134a 0x21ac195809b1326 0x174400984390c22 0x26e006803300ea)) (q (w 0x17c07b80d51ae5 0x7f4737895b1332 0x1ec41cb83b480bf 0x3e413a89e7184e) (w 0x1d40db81fd06f2 0x201c025884b00be 0x3401983030136 0x26e595880a8067))))) (q (q (q (q (w 0xd1426f8a1d04c5 0x26c47c83df1232 0x2ae01983030026 0xd94134810f0a09) (w 0x26c1a28a8909b6 0xc0c00983df0156 0x1f4440340ab8066 0x61a055c00d0156)) (q (w 0x1ec45e6869f0436 0x9f449d40b184d2 0x104c70d80150852 0xe94058845308a2) (w 0xf7c05a8269012e 0x5618188070f8a 0xa8c259810d0b91 0x2ed41b2845b054a))) (q (q (w 0x25e1a2891907be 0x25fc122845f0695 0x2dfc35d808913ce 0x302c04b87d901f2) (w 0x18440558015068a 0x5601983030026 0x26c02583451295 0xcac0474097801a)) (q (w 0x1d4403899310d6 0xf5c242835c811f 0x23c1a2805f120a 0xc0c00a81fd012e) (w 0x4c21c86110066 0x6d200ac00d0ba2 0x9a433c80f91266 0x17e3fe87c90067)))) (q (q (q (w 0xf4c1ec840508d5 0x5941b28659085e 0x354087890d042e 0x23e33c80f916fe) (w 0x204c40b861100be 0x5400987fd0f92 0x12fc18280b280bf 0x45406980ef1532)) (q (w 0x203c399807512b6 0x34455881b1326 0x35404c814e812f 0x9a463a8543056a) (w 0xd041e989048133 0x25c3e480988137 0x10e4455881b09de 0x4c3fe805f0ba2))) (q (q (w 0x17e0068015102e 0x2c7420282c90359 0x22432c88630b92 0x25e1a280f916fe) (w 0x2661a28e4f10c5 0x22ac40d809700bd 0x205c40987c90ffa 0x130200ac00d002a)) (q (w 0x266462f8611074a 0xf7c469875903fa 0x4c3a881790eba 0x17e00a8753001a) (w 0x2f34291823b0b15 0x12d42418c5f0f62 0x1304341814d0922 0xf7c0fe8269074a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c3ae87590c22 0x34009875102f2 0x149a02fc01500be 0x33d42fe85f70fae) (w 0x1a840ab83470e22 0x123c259845b0a62 0x7f44cc88d30ed2 0x5e44c983df0eb2)) (q (w 0x140447740ab801a 0x3ec142842d0596 0xe9425e84d10306 0x2ce1ef89a504d2) (w 0x1a8206ec45106fd 0x1bfc3408cf50a46 0xd0429740e18cfe 0x1a0436180e106d2))) (q (q (w 0x8940a680aa81c3 0x5e406e899301c2 0x7f43ac875107be 0x10e402f800d0c22) (w 0x4c3a9875d0ba2 0xbf2009c00d002a 0x1b145368271152a 0x1b6436b820b0796)) (q (w 0x1da012c365004a 0x169c05684d90352 0x148c1a88bb30b16 0xd146358365004a) (w 0x5e406e801309be 0x1d643a9875107be 0x3400a81fd0eba 0x354030891c8027)))) (q (q (q (w 0x560c98111022a 0xd6c00a8043022d 0x3a4405401587a6 0x152021c013004b) (w 0x24cc160806503f6 0x6ea02fc5df0592 0xe8c0a74077879e 0x1a8c02a86870052)) (q (w 0x1945c38ae3063e 0x1fcc66340ab8bbe 0xa6462082f3008a 0x35c06a8109121a) (w 0x9a42ef80650156 0xc7c16880548157 0x1f1402f40ad918a 0x1f14055405f901a))) (q (q (w 0x4c23f805f101a 0x2b8c1a7405f8086 0x5240c783d081bb 0x354084890d0532) (w 0x37613482b501ba 0x11540d7827b0731 0x19743798bd7008a 0x1a7c35186c502ae)) (q (w 0x21406a807503fa 0x35403a82b10592 0x243c00a8ab681c3 0x58428d84c70656) (w 0x3842538c0d184e 0x45406a80410ffe 0x1d40fe8e6f12b6 0xb2405e80dd1002))))) (q (q (q (q (w 0x20340fe80750bbe 0x10c009847f00be 0x1aac0d18242802b 0x268c1f184690df2) (w 0x14344228a2d13f6 0xdc40e581d106e6 0x11fc2e88043002a 0x27a00ac00d0026)) (q (w 0x10c40685df0592 0x200c00a801308fe 0x10e23b815e802b 0x200400980150172) (w 0x97c157831680bf 0x3bc08980710e62 0xc145aa8bcf1162 0x17440d184cb0c7e))) (q (q (w 0x3402f80150026 0x83c29588c080e3 0x15dc13485850cba 0xf3c5c4854b016a) (w 0x18fc1828cd716aa 0x9426587c51006 0x335a04fc0d701aa 0x1ffc0f887310a16)) (q (w 0x9429d809f18e6 0x54006805f00e2 0x17e33c80158026 0x214a038c01518ea) (w 0x214a04fc04b051e 0x27c03840b58096 0x712038c00d002a 0x19e204fc36d06e6)))) (q (q (q (w 0x2d8404b40e398ea 0x25e1a2830d01f2 0x4c23f807101c6 0x12b40a74071802a) (w 0x5941b2849107b2 0x243417c810f1882 0x3e45bf803311ba 0x24dc12880d501ae)) (q (w 0x14e2071c00d0772 0x2dfc2a188dd05ee 0xee406a80d701f2 0x3449b825101c6) (w 0x4c05a807108fe 0x332071c00d002a 0x36dc4bf866d0216 0x38c1a2854d1436))) (q (q (w 0x3400a8937016a 0xca05ac07101ae 0x26841b140ab8156 0xac4066c3cb0db2) (w 0x9ac0e9839881c7 0x21407180e10c6e 0xb241dc80d501ae 0x177c03a82b1017a)) (q (w 0x54439c85d6810b 0xac4042851d0082 0x35c0558075017a 0x2dac1dc85df01aa) (w 0x1ca401c86568083 0xf8c16686ed0e6e 0x1045168a35013e 0x2dac2fa80d501ae)))))) (q (q (q (q (q (w 0xce04780328073 0x2e401c884516d6 0x11fc00a8071016a 0x11fc04b40398026) (w 0x5400980b50072 0x10631f86088073 0xca038c63f18b9 0x24dc128861108fe)) (q (w 0xe400980b9001a 0xe40098041002a 0x7041404085802a 0x28b41f18736811f) (w 0x2ae308847f0066 0x2dfc01982f5023d 0x11fc31f80ab04be 0x2dac006804b0c22))) (q (q (w 0x5401c801300be 0x21404b800d055a 0x56009847f002a 0xd82019cb0301b9) (w 0xe61ac814f07b6 0xbdc61b805f8d0e 0x76409e884d05e6 0x1724030876d08b2)) (q (w 0x85c0b28c41085e 0x3e45bf890d05ea 0x20e43ec847f04d2 0x34025884b1062) (w 0x4c33c80d501ae 0x1132042c015100e 0x9d433687b10e1a 0x212c04bcc750a86)))) (q (q (q (w 0x1f6441c800d0096 0x21600a8807010a 0x27a2055c015100d 0x20ec4cb88af09b6) (w 0xd141268bf7065e 0x2f3412e40b595c6 0x315c06685b10f62 0xdd406b82a50a32)) (q (w 0x2fdc19780b50db2 0x2d66058345049a 0x212c05a80411099 0x4c23f80ab0096) (w 0x21400a88390fb2 0x3a43b04015801a 0x21600a87508083 0x16cc5a7842506c5))) (q (q (w 0x55c00080290046 0x1a5410e8269082e 0xa62000c8c50a56 0x22cc0f281510c2e) (w 0x2314032852b0002 0x2142ef8269086a 0x1043ac875d03fa 0x1d8a011c0150026)) (q (w 0x1d5c01180438086 0x13a011c0150026 0x2e4a027c8ef02c2 0x16cc01084050562) (w 0x14ac338815701b2 0x1a4c003804f059e 0x1d640fe847f0302 0xb241dc86110046))))) (q (q (q (q (w 0x21403282690eba 0x5400980410bbe 0xa461b823e800f 0x9f429584b714f2) (w 0x28dc28e8b25059e 0x1d640fe8065000e 0x1042ef82c90046 0x543ae80850026)) (q (w 0x543ab80130086 0x5e41a28090800f 0x3400a80070eba 0x20404c4021810a) (w 0x132c009863f060a 0x843b18085000e 0x60c27c4007802a 0x13d40fe821d15c6))) (q (q (w 0x2aaa009cb030772 0x184c20380fb11ba 0x32d4477852302ce 0x96a00ac5df04d2) (w 0x52010c1fd04fa 0xee400980210fce 0x151c391401383fa 0x341568006802b)) (q (w 0x1c04e880a800f 0x8e0df880c8043 0x142020c0a90021 0x1fc5bf865305ea) (w 0x10e03e881b001a 0x984027c279062d 0x206c5bf865305ea 0x3403f82e900fa)))) (q (q (q (w 0x84003804b0086 0x2a046744043801a 0x2dfc0c482f50b7a 0x15842e782e90af6) (w 0x10c429800d00fe 0x3400380210096 0x206595880c8087 0x10a042c193154d)) (q (w 0x11741d640438172 0x266454288bb0ab6 0x121c00c40918bbe 0x23bc46380d701aa) (w 0x2e1c13485df118a 0x11141b788d08033 0x35405640a98db6 0x55c2d980a90006))) (q (q (w 0x64167852b03ae 0x9a40c087110122 0xe2ef8065170e 0x1c4438987cd075d) (w 0x1945c380911266 0x2c02d40198bbe 0x22ea005c0f10212 0xcbc1b28acd0756)) (q (w 0x15438d810f008a 0xbdc17986a5015a 0x2c0c98879121a 0x200c001400b8032) (w 0xc401800a8007 0x7f42ef8065170e 0x1c021857b0ffa 0x7f401980188007))))))) (q (q (q (q (q (q (w 0x15ec401807502c6 0x1ff40018043000e 0x2e0e487b08007 0x1c2bd838d0019) (w 0x72001c0030033 0x7632985a30c82 0x33e434380610071 0x19843b6816508ce)) (q (w 0x2374486808505e6 0x19440980d701aa 0x19e45c380f916fe 0x1c2bd85df00fa) (w 0xce0fe80030086 0x177c179805f19f1 0x9843324039970e 0x1db401c8a350ca6))) (q (q (w 0x31040b2846700c2 0x2374486808505ea 0x2dfc03280d701aa 0x177c2fa867901f2) (w 0x7f4019847f0af6 0xce0018043000e 0xe62868be71025 0x1166138a3d0f61)) (q (w 0x7f42bd8039012d 0x19b437a809e80ab 0x7f42a1809718ea 0x10c019805508fe) (w 0xe003857b0006 0x1c019c57b0045 0x1f9402640558006 0x144027405b908a)))) (q (q (q (w 0x20743298b7f05ea 0x20dc174826100b6 0x134408404f8bea 0x295a026c82d0f9e) (w 0xba413088950ace 0xc021804d000e 0xc142c6404d80aa 0x11dc31d8d1104c2)) (q (w 0x10c003804f009a 0x9e2026c0550006 0x7443e9404f80a2 0x31d45bf87cd03aa) (w 0x15ec0fe8543012e 0x1340018043000e 0xb3c00f400380aa 0x10e1348cc2803f))) (q (q (w 0x2bcc2d9840904b9 0x64c3df84170946 0x2e1c2ef8b4b0086 0x2722026c2690ab2) (w 0xd9c1eb848702ba 0x27bc086802917f2 0x1a7c02183af009a 0x2d2c5c382690ab2)) (q (w 0x1b7a00fc01f0bbe 0xa5408880d50cda 0x27a456884d70906 0x143c5218a7d1a86) (w 0x2d2c00f83730a1a 0x13341cc401f8bbe 0x57439c89c91346 0xd9c1a183db0dae))))) (q (q (q (q (w 0x53c0148bf906c6 0x1a1c1d789ef021a 0x2b8c351869f009a 0x2d2c5c382690ab2) (w 0x155c221404d8bbe 0x1ec427e84d5072e 0x13402182cf184e 0x2e1c5a5801f1026)) (q (w 0x15ec2ef82690ab2 0x6400380210006 0x66003857b0046 0x7e1688823011d) (w 0x136c2028a710695 0x22432c886312fe 0x302c1a280f916fe 0x640fe857b051e))) (q (q (w 0x1dca00cc003000e 0x860fe8191062a 0xca021c4450b65 0x6400180070042) (w 0xe00180191ca6 0xd9c333832d076d 0x661f085df1b66 0x872010c0030ea1)) (q (w 0x33e2019c8c503e6 0x3fc0d5846708c2 0xa2c250803d089e 0x231400081710d3e) (w 0x177c032821d15c6 0x3440148c4c8003 0xe1c0798e29155e 0x194134846117ce)))) (q (q (q (w 0x10841af403d8bbe 0xf3c25584af1346 0x16742d287550a96 0x32d40b0851b006e) (w 0x1d5c17488c711de 0xc1718761000e 0x5a01bc2690042 0xbfc00e896b19b6)) (q (w 0x194c01b82cd062e 0x4069803d0ea6 0xba43ac81fd0af6 0x98417187610eae) (w 0x60018021000e 0xc142ce81ff17d5 0xba42b088950c7a 0xc3ab826105c6))) (q (q (w 0x200bc021000e 0x1d8400b8763170e 0x6001802105c6 0xbdc60685030531) (w 0x133c1d6401784d2 0x2fdc1a2832f049a 0x5e43ac81fd003b 0xc00680010042)) (q (w 0x3ec0ee8526806f 0xc0ef83050132 0x18f413080010042 0xc01b8763000e) (w 0xc0bc8b87006f 0x34201ec021001a 0xcc47780fb02da 0xc1404c82d103be)))))) (q (q (q (q (q (w 0xdc01e87630c7a 0xc0008179000e 0x1812000c021001a 0xf5c229835f072a) (w 0x53403980188007 0x1a8c34087110122 0x30340fe8b030d36 0xab4000400782d2)) (q (w 0xd44b74001801a 0x10a00cc63b1496 0x943fe40218dce 0xce00087e8804b) (w 0x200a01ac00d0096 0x12c012403784a2 0x401a87f8807b 0x10e03e8032806b))) (q (q (w 0x4542418a430161 0x85c6208c931c52 0x3e406b80d5121a 0x9a433c81fd16fe) (w 0x10e01a80430066 0xe423088f5014d 0x1ada026c47f0bbe 0x7543eb82fb0cba)) (q (w 0x21646ad40518a22 0x2c422f848308a6 0x2dfc0fe80510d76 0x9a40ed89e70112) (w 0x3e44868195032e 0xd40218033009a 0x13622989ba8087 0x194c18b40518da6)))) (q (q (q (w 0x16454f405584c2 0x19e406b81fd16fe 0x1a4202cc0350066 0x18040b985230bf6) (w 0x16a4164813311de 0x87c0588bd1087e 0x3e448682171882 0x16413481fd16fe)) (q (w 0xcc33c80d501ae 0x15202cc0350086 0x1fbc1748653009e 0x17d45bf82f50fd6) (w 0xd400080590fea 0x20a027c0330086 0x31445c382f703b6 0x7f45bf80f90112))) (q (q (w 0x231202ac5df04d2 0x11200fc01f0266 0x1bd417d845506d2 0x7c3e6866d0d6a) (w 0x65c0ca80b10732 0x3e404481db121a 0x15413481fd16fe 0x10c01a8033009e)) (q (w 0x3415680010fe2 0x1f9c1018092803f 0xf1a019c5df0592 0xd66068c2702c2) (w 0x15b4021c8750c55 0x7c000874e808b 0x6e329801a8003 0x138c140401f8002))))) (q (q (q (q (w 0x13e000810704fe 0x439880e50ad5 0x9a407e804e80ab 0x4083874880b3) (w 0x9a4140827f004e 0xf840338366804f 0x164153852680b7 0x17e0ef8001020e)) (q (w 0x15fa030c2a10001 0x22c17b8bb701fe 0x40838d291676 0x1e3a032c0611606) (w 0x340258731129e 0x211c10e40678002 0x3cc1c3800511de 0x40838a2108c2))) (q (q (w 0x2c0c134800d006e 0x274403400580c2 0x8ca03ec0051016 0x151c18080a310fa) (w 0x4ac02a873100ce 0xbac45f813703e2 0x423f806501ca 0xe941ef857b0c22)) (q (w 0x14405807d0fd2 0x160068061006e 0x1fc01384590a81 0xbc16382cd05ce) (w 0x184540884b0ff2 0x394405800510a6 0x240202ac001001a 0x1ac40d382b9084a)))) (q (q (q (w 0x344331821d1676 0x31ec46d88791406 0x41c0fe83090116 0x9a451080370002) (w 0x1841ef84bd074a 0x173c1ab4037801a 0x69c03f84a7188a 0x17c4868829034a)) (q (w 0xdc02c8d2911de 0x18402a87f907be 0x14429800d1016 0xdc0258080806f) (w 0x38ba002c00d000a 0x20a405f833b070a 0x1ca41668d290a4e 0x26ac39f8bc50ba6))) (q (q (w 0x39418387f90656 0x28840008433020e 0x6c425806104d2 0x9401e800102f6) (w 0xd9a002c005001a 0x272429686330722 0xde0fe81cd009a 0x2ba405d83ef1561)) (q (w 0x2664240403d92d6 0x1c2401b8073029a 0x1a8c32d86a50d0e 0x408381fd0016) (w 0x534064400b80c2 0x1a8c3528687014a 0xde000810703fa 0x4083801715c5)))))))) (q (q (q (q (q (w 0x2c5d38006802f 0x2c0c27a8001020e 0xb7c01b400780c2 0xcc02b83df0ffe) (w 0x177c00b87e9000e 0x18427a81fd1606 0x902003c803001a 0x9a416682cb15d2)) (q (w 0x21e407f804e8017 0x21f41e1403384d2 0x86c01a833b066e 0xc8c398800b0066) (w 0x39440184f50ba2 0x8c3f4880d0002 0xea01ac00d00c2 0x14ac16580ff0cee))) (q (q (w 0x1ffc6948b3b043e 0x1fa41ef84bd006a 0x1c4068023060a 0x9a400081071006) (w 0x1eaa003c06109ea 0xa544f3842f0cce 0x1a7c136865d14f6 0x118401c8017070e)) (q (w 0x13d40fe8b0318d2 0x1841348a2108fe 0x320c1668058806b 0x22543f780e5005e) (w 0x1fec3f6800100c2 0x8dc52b87fa806f 0x14ac16581e5152e 0x34a459d80df059a)))) (q (q (q (w 0x9a40fe803702d2 0x1c01a806109ea 0x16c52c40378fea 0x7941368029152e) (w 0xb3c29582cb01f6 0x18427a826903fa 0x1ec422983b48077 0x9c4f3821b08be)) (q (w 0x7f401d80590066 0x13601a806109ea 0x5344cc876900a1 0x84c33f81b100e6) (w 0x236c0b386630cae 0x1340c580df1842 0x2884000810703fa 0xea026c06104d2))) (q (q (w 0x1840b48d2901be 0xd401b804d04d2 0xc140054037800e 0x34c54b87fb13c6) (w 0xb2c0f280fb04da 0x13d413481fd0a56 0x18401b80b30af6 0x1c0008035020e)) (q (w 0x1ec42298aaa8017 0x86c203845f0bc6 0x149c0138c8313ce 0x7f400580590066) (w 0x288427a8001020e 0x1c01a806104d2 0xf9461080788017 0x12f40c580df0362))))) (q (q (q (w 0x288400081070472 0x2972013c06104d2 0x346c5ec821f1406 0x9c00581691676) (w 0x408380370166 0xd403082691442 0x2254416400b800e 0x71c3f883031826)) (q (w 0x2c286850f108a 0x1e0308007006a 0x31ec07782f50c61 0x106404a81eb1906) (w 0x264c3ff84bf060e 0x177c00f88070186 0x13d413481071606 0x200c003817b0866))) (w 0x4006806101ca 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,4612122909927340032060),(2,1015861),(3,8389402677),(4,140752589619407),(5,69827377676341),(6,983093),(7,9445881518899704086700),(8,14631420108),(9,172884213875445638082026247973472643129368),(10,837766847670714384),(11,69827377455157),(12,9408924972111030394921),(13,16175079577),(14,314474552821523209207786520620),(15,16175079477),(16,8113936899207547562924393114255378),(17,8456634454),(18,8322285654),(20,4630945797),(22,17047003262),(23,140203907317908),(24,4685936918815997894678),(28,1008876143908839511),(30,72844717400268030577016918),(31,9798992004),(32,1085494519159013582),(33,77078097870495646588846228),(34,631423777496845919825035772052),(37,16979533911),(41,1548340),(43,572024230469443663),(46,20605326109424016879892953072134537224),(48,434216),(49,314474553079705560948094083081),(53,2576175538527417607283763155845145),(55,1062975421308510260),(56,17114710241),(59,123709554417745),(61,8744788131264694026292),(67,684622468900487209),(77,4169356017261548478489),(78,2072817),(91,572013780679335944),(98,426024),(99,1031422182813761588),(101,8855513642150263242775),(103,7674638251220450525319),(109,2435204416456364179460),(116,2072801),(118,1220660),(121,8523595835),(128,10268893316),(151,102815344263220),(152,572025879736803407),(156,633902375702822596479354740761),(169,1253428),(171,218259904036963),(172,5192928277778631145772762609688597),(181,138003206406292),(186,88255274414892394825711620),(189,15033639008),(190,125905692565556),(191,125905155432500),(196,74357719601440902301278233),(208,1117024664621465641),(217,508929300297293832),(225,277332120254960645426268094510),(226,12839496884085584511052),(230,572025877454987272),(239,6912925703),(240,277331515718263861816842534956),(241,12819005585),(243,3489988632),(244,12483674284),(245,14161658060),(251,68727664771117),(252,120406456533124),(254,67),(256,463910896545333273),(262,140200551547025),(264,140752589545617),(295,16174686356),(299,170158797678747556601492693161788345565230),(300,12684795956),(307,12819259414),(310,309517049565537041295142453266),(322,47834259382294),(324,11074183220),(325,2576175538527417607280464620920876),(326,633882126121629121193730842645),(331,56629546958889),(335,10335977524),(344,4612235519709502054408),(349,4685972948712528855103),(350,7969556449176353939497),(355,9445881440274957803561),(363,140199410892852),(368,1153025969822507060),(370,16980090932),(376,131948576776265),(383,1564844),(387,15101100185),(394,7181492262),(396,76170812696489731849265177),(401,9150616447001911697425),(402,77380661375804778315612350),(404,140204243165363),(409,47833453936662),(410,1459221259950268420),(414,8486186881528732393496),(422,1085494519158644788),(428,68727664648261),(437,77078245480485828571938902),(476,572019280922140745),(484,38388006967750141965844546),(490,572013783363690521),(499,16980590828),(508,1044961018638082147),(512,1071984270166769830),(538,38388006967750141831471170),(548,5460808271696019185737),(555,74357719601440902502604825),(569,1148541615004549206),(605,172884213875445634454658452788479907061801),(607,125908578574484),(612,247607957051745748504121892885),(616,2535563670040879442289807245590532),(617,14497120308),(621,56629546967087),(626,20771479608898944900295786090478247961),(628,572017632325853206),(629,4649056913427028819990),(632,391839558611968005),(634,68723033874473),(664,17614299425299583302691257629165535298),(674,97867541938228),(676,19949194669693524028571654),(685,13503521126143398363182),(686,13503584177088541343790),(687,16174760113),(707,122057670140046),(719,1010191111911868859714204352529),(792,1013428677307252886),(814,1787965337157812228),(820,51682885181459),(821,572018181410177049),(847,1783483730447679532),(848,14499618272979467206722),(850,1842030525603495980),(871,3252551),(880,314470623812366244741155962896),(884,138554573168781),(887,3219805),(896,3285359),(916,103363824894065),(929,51682885287961),(957,508929300431577105),(965,16979533896),(974,2039860),(1002,3210012705747663634436),(1003,549493036447866899),(1067,69827377741886),(1070,4686035995257410584622),(1077,508960089106317320),(1082,16846094484),(1098,140203907670245),(1099,17114603736),(1126,9371954905175142088846),(1134,69825095983126),(1146,563017030140936269),(1149,60480052076566),(1157,572010484829044761),(1185,1044961022799282309),(1197,328785314934104084),(1205,14698381460),(1207,9445881510652964102334),(1222,79167588868105),(1225,7969556451925133008937),(1235,9076870067985173766183),(1238,15301247017),(1240,463922444504735785),(1246,139647976980504),(1252,69827377856604),(1255,495452589698654246),(1262,1416267479403036632132161567823651467765858348),(1265,1080943080238358569),(1268,69827377872958),(1289,56631426072617),(1302,7584178256),(1324,33853833920188962826453008),(1342,8523702366),(1355,26391030702085),(1356,14698610836),(1365,2474706541639984282934696663859250),(1371,360328106927792153),(1396,112712559526033),(1409,69822545518633),(1419,508966138030718993),(1427,1085497268072390820),(1436,490926998093725742),(1452,1153054010859307153),(1459,140202699489376),(1481,172884213875445636268416117091897860112430),(1497,4612235519709502054470),(1499,4094124054),(1506,972861642084851847),(1521,1153061699789250623),(1523,572025879535558743),(1540,47833453633555),(1542,68723436593188),(1548,47830433693704),(1549,572025878663061551),(1552,5838782483),(1559,1153054010859307213),(1564,15235317908),(1579,32040076413534073967444034),(1588,572025878663061566),(1589,463918595744276548),(1594,391853302507315220),(1596,2150187984958800258232302042423335),(1599,56628070391816),(1605,309519165997544756919495245870),(1622,56629009915926),(1626,69827377856572),(1631,4685981954812607651913),(1639,2662693),(1640,14610330271413866733609),(1644,941292458858586129),(1657,98530332314965985013850118),(1665,141304357847136),(1683,9298172442926566744188),(1684,55529364168745),(1689,418877101442629640),(1691,1153054010859307215),(1709,47830903496724),(1722,8560329651540653170713),(1728,1148555360443424943),(1768,8892407130847169839230),(1774,140202699489352),(1795,1769619),(1803,1013423728363749521),(1804,436896995362414609),(1815,125908712800453),(1819,614085964939923828865220812808),(1833,463918595274252313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2632530 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ffc25f84730931 0x2034011863f1326 0x10cc03080e50016 0x2e000800702f6) (w 0x9e000801b0fe9 0x7341b3859f14b1 0x1014014806d152e 0x1f5c2d9826d09a2)) (q (w 0x5c34f86a502ae 0x742ef8b0304d2 0x41c0fe806109ea 0x277412b40178002) (w 0xaf4606828b0a52 0x7400b81691a52 0x13d413481fd004e 0x4003817b0866))) (q (q (w 0x5e00580611606 0x5ec00b801b1071 0x18c200bc001000e 0x4040088009061e) (w 0xc1c25f833b1532 0x2621987ed01ca 0x7f4004801d0025 0x1844c984f5020e)) (q (w 0x26000817b0866 0x2453e80771459 0x1c0bd8433002e 0x2132004c00b0002) (w 0x4219801f112e 0x24000800702f6 0x225c3fd400b800a 0x2f1401f40138866)))) (q (q (q (w 0xc1c70387410676 0x174441589bd0646 0x10cc0068061020e 0x4c21988970002) (w 0x2c4c980090002 0x1c0bd843300c2 0x42000c0050002 0x54a002c96b15d2)) (q (w 0x406240078002 0x14c12783168013 0x34c329800b8002 0x35d463a82ff1036) (w 0x13b41a6889510a6 0x202c06287f90632 0x3600080070ec2 0x26c03a805d197d))) (q (q (w 0x385c2c380ce8027 0x78c69384750142 0x14c4b580050e52 0x2374009881b0002) (w 0x31d406988410fc2 0x4e00080f9018a 0x171c6c080c705ad 0x14c20d816b000a)) (q (w 0x11fc43584390656 0x173c03a8c7501a6 0xc8c39f801310a6 0xc64006884b0ba2) (w 0x1c3b080c50ff2 0xc9200bc0011016 0x3a00dcae9041a 0x18fc23b830505c2))))) (q (q (q (q (w 0x173c00b881b001f 0xc8c39f801310a6 0x3442587f90632 0x1d842e8880b018a) (w 0x1d3a006c001000e 0x2740064013800e 0x7619584d2802f 0x1e2c21c807510d6)) (q (w 0x5c403847f0ba2 0x3402587510012 0x12c0128001000e 0x1ec20f400d801a) (w 0x3b4172841907ce 0x407688750002 0x1c42780e90872 0x43ce400d801a))) (q (q (w 0x1d42006c00d002f 0x136200fc00102a6 0xd140c882970576 0x70a012c757067a) (w 0x217407684510892 0x31a460d8be711ea 0x9e00085df08c2 0x432980ed0015)) (q (w 0xcac66c87228017 0x7ac20e8b590936 0x102014cd37185e 0x1272019c47508e2) (w 0x2c9c2628597082a 0xa412c8289062e 0x9c3a986530066 0x129c1a684ed05fe)))) (q (q (q (w 0x15ec3a780250996 0x7c0a981fd001a 0x2c5c00a40258002 0x4dc64582370256) (w 0x3b40298451062e 0x195407982f510ba 0x11846348c1b00ae 0x18440fe85f508fe)) (q (w 0x40a9875d0bbe 0x7f42a68434802b 0x40298004804f 0xa642118aaa800b) (w 0x177c0fe8b9304de 0x2edc031402988ca 0x2ecc1588cb5084e 0x177c42b80290a46))) (q (q (w 0x10d42aa83b9004e 0x55c668402983fa 0xa5414881b10b66 0xac45c9840511ba) (w 0x155401482f700c6 0x9c3a783b9086a 0x7c012875d002a 0x12a400481530eb2)) (q (w 0x400685df03fa 0xc59c85fe802b 0x157438886a108a6 0xa5c50984db0b4e) (w 0xd144e7845f08b6 0x40fe81911362 0xccc4d3829c8007 0x40bf8942803f)))))) (q (q (q (q (q (w 0x9e00081e6804b 0x15ec00188950ead 0xe3b187510eb2 0x284c29885a706b1) (w 0x7f41a289b118d6 0x11ec022402987be 0x173c0768033800a 0xa43ab8001060a)) (q (w 0xc3ae83230e46 0x12a43a980130872 0x1d8c3a8800d0eb2 0xe0138007002a) (w 0x6431d82c70ead 0x152c03840138ea2 0xa63a884cb067a 0x18fc07680530035))) (q (q (w 0x173c007401b8002 0xc8c39180290eae 0xc3a780130eba 0x540038763004e) (w 0xc403540038002 0x30e2003c0f903fa 0x33ca009c00101da 0x101c6108c09050a)) (q (w 0x3e40fe86cf0cba 0x173c2b08456802b 0x82013c4ed103a 0x215c2ad87110e02) (w 0x862ef81cd13d2 0x45426481911001 0x403a81fd12b6 0xc540f686e08053)))) (q (q (q (w 0x6441008c7f016e 0x333c19a403180ea 0x2adc015835902ea 0x80463f8031015e) (w 0x42ef80750322 0x343f480291002 0x8a014c0230952 0x62c14a82930042)) (q (w 0x256c08a80c10992 0x1d400681fd0952 0x401484cb0fd2 0x12446684008043) (w 0x158c0508087008e 0x14c1328005007a 0x52c39882ff01da 0x941a6810708fe))) (q (q (w 0x430884a709da 0xae17f800a804b 0x41a680250ffa 0x201c01480210046) (w 0xf241fc84d68043 0x8042a6831502c2 0x68440081fd0322 0x843f4800d0af6)) (q (w 0x72011c0030012 0x41c23f886b0872 0x7a200ec00100ea 0xd5404683cd0ae2) (w 0x11d41f680a10256 0x1414f87290276 0x9600080ed00a6 0x8c398801d0ffa))))) (q (q (q (q (w 0x2401087e90646 0x4c262401d8006 0x32a009c86b0656 0x13ac182807108ee) (w 0x7b411c80130ffa 0x6441008c7f02c2 0x1d42bd81a11002 0x1fa400e880d1006)) (q (w 0x4e00180090042 0xc14002856d06d5 0x3b40298ae902d6 0x11fc43584390656) (w 0x20342e78075020e 0x3c3fe40238002 0x1cc400985cf0046 0x1fa4191801d101a))) (q (q (w 0x400480030042 0xd3401587ea801f 0x1fd43f887ef00d6 0x41ea800d03fa) (w 0x11fc01c80068027 0xa340be82fe800f 0x14c005824f0ca6 0x406988311022)) (q (w 0x315c1ac8d32803b 0xe441ac8ab68043 0x177c4e481f703c2 0x186c17a800a8047) (w 0x8428688391026 0x1d40e680070046 0x177c0fe84a90026 0x1e00680f911ba)))) (q (q (q (w 0xe433588f518f1 0x11fc274890b08c2 0x19a2005c5df01f2 0x306406d87d50c2e) (w 0x278c4c6818f09e2 0x1fc421a80250cd6 0x15ec0fe87ef0fd6 0x237400381310016)) (q (w 0x400683d501f2 0xf7c17884ba8017 0x4e2bd81fd18d2 0x1a0437781c50d41) (w 0x4541588013029e 0x4c400580750646 0x7f42ef88dd000e 0xc00780f90012))) (q (q (w 0x2f8c3a14007801a 0x1fbc0c88cad11f6 0x1fd43fd88950c7a 0x14c017400b81f2) (w 0x4e0008831106e 0x16ec2e7802d0a89 0x12fc54c8dd10312 0x8600084ed094e)) (q (w 0x1cec18285cf0065 0x10e40098021109a 0x394c083847f1c32 0x1c0058c7501a6) (w 0x4e001800f0012 0x7603a801d0229 0x194c029855f0519 0x9c00c802d025e))))))) (q (q (q (q (w 0x56200cc00101a6 0x205c681813904ce 0x4540698019109a 0x394c63a801d00ea) (w 0x4c00080f90016 0x1c001800f0012 0x139411e84ea8017 0x64447d83150aa2)) (q (w 0x112009c0f903fa 0x12fc00283051bba 0x1fec21c872f0b9e 0x4c3f7810701da) (w 0xc00780091c32 0x1c005847f001a 0x42a440138002 0x53c00a86828033))) (q (q (w 0x646ad811300d2 0x6440ef8c210ef6 0x38ba00ac0f903fa 0x7e418284c712de) (w 0x1ba40d9806f02c2 0x14c09d872f131a 0x1fec31f80ed0036 0x543f784a70fd6)) (q (w 0x42bd800d0bea 0x1c001800f0026 0x38da006c0090016 0x34c03a810708fe) (w 0x2d9c021401398ea 0x442b6801f05ea 0x173c25384bf1532 0x41c40e88110872)))) (q (q (w 0x34c07c8e53000e 0x2c006801318ea 0x460018009001e 0x1cd431f82110009) (w 0x943a04005906e 0x173c19481388027 0x1400980010c7e 0xc8c72980070022)) (w 0x2c0068c7501a6 0x5c0018009001e 0x2400089ac8007 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h110 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4126 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R Z2063 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z178,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2437,Z3470⟩,⟨(R u79 Z539 79),(R u96 (R u79 Z1587 79) 96),(R Z2696 u100 100),Z3767⟩,⟨Z930,(R u101 Z1895 101),Z2869,Z4008⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u151 151),Z2181,Z3258⟩,⟨(R u79 Z335 79),(R u96 (R u92 Z1432 92) 96),Z2488,Z3522⟩,⟨(R u92 Z611 92),(R u37 (R u1 Z1678 1) 37),Z2766,Z3868⟩,⟨(R Z983 u91 91),(R u101 Z1938 101),Z2909,Z4031⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R u37 Z2284 37),Z3301⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R Z2588 u122 122),Z3632⟩,⟨(R (R u79 Z772 79) u80 80),Z1770,Z2798,Z3917⟩,⟨(R u92 Z1035 92),(R u101 Z1988 101),(R u121 Z2941 121),(R Z4079 u100 100)⟩⟩,⟨⟨Z150,(R u96 Z1226 96),Z2388,Z3325⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 Z1537 96),Z2641,Z3689⟩,⟨Z883,(R (R Z1840 u44 44) u164 164),Z2837,Z3938⟩,⟨(R u85 Z1065 85),Z2029,(R u57 Z3111 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1111 85),(R u57 Z2083 57),(R Z3206 u122 122)⟩,⟨Z247,(R u92 Z1326 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨Z566,(R u79 Z1599 79),Z2700,Z3810⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R Z349 u69 69),(R u96 (R u92 Z1438 92) 96),Z2541,Z3546⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1704 65) 101),Z2770,Z3901⟩,⟨Z995,(R u37 Z1959 37),(R u57 Z2924 57),Z4037⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R Z2299 u173 173),(R u96 Z3305 96)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),(R Z2593 u122 122),Z3641⟩,⟨(R u79 Z776 79),Z1775,Z2804,Z3923⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z4085⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1239 27) 57),(R Z2404 u15 15),Z3352⟩,⟨(R u106 Z501 106),(R u96 Z1541 96),Z2645,Z3703⟩,⟨Z898,(R u37 Z1873 37),Z2841,Z3983⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2034,(R u121 Z3132 121),(R (R Z4104 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u106 Z2145 106),Z3211⟩,⟨(R u78 Z290 78),(R u27 Z1353 27),Z2466,Z3495⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 (R u92 Z1643 92) 96),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R u27 Z945 27),(R u37 Z1908 37),Z2896,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u106 Z2261 106),Z3293⟩,⟨(R Z376 u136 136),Z1447,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3601⟩,⟨(R u78 Z705 78),Z1728,Z2778,(R Z3908 u107 107)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u57 Z2928 57),Z4042⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,Z2332,(R u96 Z3309 96)⟩,⟨(R u65 Z443 65),Z1518,Z2610,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2813,(R Z3930 u107 107)⟩,⟨(R u21 Z1052 21),Z2016,Z3052,Z4090⟩⟩,⟨⟨Z159,(R u57 (R u27 Z1251 27) 57),(R u79 Z2412 79),Z3415⟩,⟨(R u27 Z515 27),(R u78 Z1545 78),Z2677,Z3746⟩,⟨Z903,(R u37 Z1880 37),Z2851,(R Z3993 u100 100)⟩,⟨(R u21 Z1080 21),Z2051,(R u121 Z3144 121),(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),(R (R (R u106 Z2166 106) u110 110) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u110 110),Z3506⟩,⟨(R u92 Z594 92),Z1659,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨Z959,(R u101 Z1932 101),Z2904,Z4027⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,Z1189,(R (R Z2274 u100 100) u107 107),(R u96 Z3297 96)⟩,⟨(R Z403 u80 80),(R u21 Z1456 21),Z2579,Z3610⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u106 Z1756 106),Z2793,Z3913⟩,⟨Z1022,(R Z1983 u167 167),(R u121 Z2937 121),Z4046⟩⟩,⟨⟨Z139,(R u96 Z1222 96),Z2382,Z3318⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 (R u78 Z1529 78) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1819,Z2824,Z3934⟩,⟨(R u85 Z1060 85),Z2023,(R u92 Z3098 92),Z4095⟩⟩,⟨⟨Z163,Z1294,(R u79 Z2424 79),Z3443⟩,⟨(R u27 Z522 27),(R u27 Z1571 27),Z2684,Z3754⟩,⟨Z924,(R u101 Z1890 101),Z2856,Z4000⟩,⟨(R u85 Z1103 85),(R Z2058 u100 100),Z3167,(R Z4112 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4127 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),Z2064,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3471⟩,⟨(R u79 Z543 79),(R u96 Z1588 96),(R Z2697 u100 100),Z3769⟩,⟨Z931,(R u101 Z1896 101),Z2875,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2183,Z3259⟩,⟨(R u79 Z343 79),(R u96 (R u92 Z1433 92) 96),(R u57 Z2490 57),Z3524⟩,⟨(R Z613 u80 80),(R u101 (R u65 Z1692 65) 101),Z2767,Z3895⟩,⟨Z989,(R u101 Z1941 101),Z2910,Z4032⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1203 u32 32),(R u37 Z2285 37),Z3302⟩,⟨(R u1 Z411 1),(R u85 Z1478 85),(R Z2589 u122 122),Z3633⟩,⟨(R (R u79 Z773 79) u80 80),Z1771,Z2799,Z3920⟩,⟨Z1038,(R u101 Z1995 101),(R u121 Z2942 121),(R Z4080 u100 100)⟩⟩,⟨⟨Z151,Z1227,Z2390,Z3327⟩,⟨(R u78 Z496 78),(R u96 (R u78 Z1538 78) 96),Z2642,Z3696⟩,⟨Z894,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2838,Z3939⟩,⟨(R u85 Z1066 85),Z2030,(R u57 Z3112 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4131 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R Z2086 u42 42),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u78 Z284 78),(R u92 Z1328 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨Z567,(R u96 (R u92 Z1633 92) 96),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨(R u27 Z941 27),Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨Z353,(R u96 (R u92 Z1439 92) 96),Z2548,Z3548⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z2771,Z3904⟩,⟨Z1001,(R u37 Z1960 37),(R u57 Z2925 57),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u101 Z2317 101),(R u96 Z3306 96)⟩,⟨(R Z429 u137 137),Z1496,Z2594,Z3642⟩,⟨Z795,Z1782,Z2806,Z3926⟩,⟨(R u21 Z1048 21),(R u101 Z2000 101),(R u121 Z3026 121),Z4086⟩⟩,⟨⟨Z156,(R u57 Z1242 57),(R Z2406 u15 15),Z3359⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 (R u78 Z1542 78) 96),Z2646,Z3706⟩,⟨Z899,(R u37 Z1874 37),Z2842,Z3984⟩,⟨Z1076,Z2045,(R u121 Z3137 121),(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u106 Z2152 106),Z3225⟩,⟨(R u78 Z291 78),(R u27 Z1355 27),Z2467,Z3500⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R u92 Z1645 92) 96),(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨Z946,(R u37 Z1910 37),Z2897,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4151,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u106 Z2262 106),(R u96 Z3294 96)⟩,⟨Z382,(R u21 Z1449 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3606⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1734 u42 42),Z2790,Z3909⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1219 96),Z2343,(R u96 Z3310 96)⟩,⟨Z459,(R (R Z1521 u14 14) u32 32),Z2613,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,Z2814,Z3931⟩,⟨(R u21 Z1053 21),Z2017,(R u92 Z3088 92),Z4092⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2416,Z3417⟩,⟨Z516,(R u78 Z1546 78),Z2678,Z3747⟩,⟨Z906,(R u37 Z1885 37),Z2852,(R Z3994 u100 100)⟩,⟨(R u21 Z1081 21),Z2052,(R u121 Z3150 121),(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R (R u106 Z2167 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2485 u80 80) u110 110),Z3517⟩,⟨(R u92 Z601 92),(R u37 (R u1 Z1666 1) 37),Z2753,Z3825⟩,⟨Z969,(R u101 Z1934 101),Z2906,Z4028⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4155,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,Z2276,Z3298⟩,⟨(R Z404 u80 80),(R u21 Z1458 21),Z2580,Z3611⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u106 Z1758 106),Z2794,Z3914⟩,⟨(R u92 Z1026 92),(R u101 Z1985 101),(R u121 Z2938 121),Z4047⟩⟩,⟨⟨Z141,(R u96 Z1223 96),Z2383,Z3319⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 Z1530 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1825,Z2829,Z3935⟩,⟨(R u85 Z1061 85),Z2024,(R Z3099 u122 122),Z4096⟩⟩,⟨⟨Z164,Z1296,(R u79 Z2428 79),Z3445⟩,⟨(R u27 Z528 27),(R (R Z1577 u15 15) u32 32),Z2686,Z3755⟩,⟨Z925,(R u101 Z1891 101),Z2859,Z4002⟩,⟨(R u85 Z1104 85),(R Z2059 u100 100),Z3168,(R Z4113 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4128 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z189 u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2444,Z3472⟩,⟨(R (R Z562 u91 91) u107 107),(R u96 (R u79 Z1589 79) 96),(R Z2698 u100 100),Z3773⟩,⟨Z932,(R u101 Z1898 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2185,Z3260⟩,⟨(R u79 Z344 79),(R u92 Z1435 92),Z2511,Z3525⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2768,Z3899⟩,⟨Z990,(R Z1957 u110 110),Z2911,Z4033⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1206 u32 32),(R u37 Z2287 37),(R u96 Z3303 96)⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R Z2591 u122 122),Z3635⟩,⟨(R (R u79 Z774 79) u80 80),Z1773,Z2802,Z3921⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),(R u121 Z2943 121),(R Z4083 u107 107)⟩⟩,⟨⟨Z153,(R u96 Z1228 96),Z2394,Z3328⟩,⟨(R u106 (R u78 Z498 78) 106),(R u96 Z1539 96),Z2643,Z3697⟩,⟨Z896,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2839,Z3981⟩,⟨(R u85 Z1068 85),Z2031,(R u57 Z3117 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u121 (R u106 Z2096 106) 121),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u78 Z287 78),(R Z1339 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨Z570,(R u96 (R u92 Z1637 92) 96),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨Z943,(R u37 Z1906 37),Z2888,Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨Z370,(R u92 Z1440 92),Z2551,Z3550⟩,⟨(R u79 (R u78 Z648 78) 79),Z1724,Z2776,Z3905⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u57 Z2926 57),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),(R u101 Z2320 101),Z3307⟩,⟨(R u65 Z434 65),Z1500,Z2606,Z3644⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1785,Z2811,Z3927⟩,⟨(R u21 Z1049 21),Z2009,(R u121 Z3027 121),Z4088⟩⟩,⟨⟨Z157,(R u57 Z1245 57),(R Z2408 u15 15),Z3384⟩,⟨(R u106 (R u78 Z504 78) 106),(R u78 Z1543 78),Z2674,Z3742⟩,⟨Z900,(R u37 Z1876 37),Z2849,Z3991⟩,⟨(R u21 Z1077 21),Z2046,(R u121 Z3138 121),(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u106 Z2158 106),Z3227⟩,⟨(R u78 Z293 78),(R u27 Z1358 27),Z2478,Z3501⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 (R u92 Z1650 92) 96),(R u101 (R u85 Z2742 85) 101),Z3822⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),Z2898,Z4025⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u106 Z2265 106),Z3295⟩,⟨(R Z400 u80 80),(R u21 Z1452 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3608⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z1737 u42 42),Z2791,Z3911⟩,⟨(R u92 Z1017 92),(R u37 Z1972 37),(R u121 Z2935 121),Z4044⟩⟩,⟨⟨(R u65 Z129 65),Z1220,(R (R Z2351 u14 14) u42 42),Z3311⟩,⟨Z462,(R (R Z1524 u14 14) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1810,Z2815,Z3932⟩,⟨(R u21 Z1057 21),Z2019,(R u92 Z3096 92),Z4093⟩⟩,⟨⟨Z161,(R Z1282 u91 91),(R u79 Z2417 79),Z3424⟩,⟨(R u27 Z520 27),Z1553,Z2680,Z3749⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),Z2853,(R Z3997 u107 107)⟩,⟨(R u21 Z1083 21),Z2053,Z3158,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z333,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2486 u80 80),Z3519⟩,⟨(R u92 Z605 92),(R u37 (R u1 Z1672 1) 37),Z2764,Z3854⟩,⟨Z972,(R u101 Z1935 101),Z2907,Z4029⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R u37 Z2278 37),(R u96 Z3299 96)⟩,⟨(R Z405 u80 80),(R u21 Z1461 21),Z2583,Z3612⟩,⟨(R u79 Z764 79),(R Z1761 u100 100),Z2796,Z3915⟩,⟨(R u92 Z1030 92),(R u101 Z1986 101),(R u121 Z2939 121),Z4048⟩⟩,⟨⟨Z148,Z1224,Z2385,Z3321⟩,⟨(R u78 Z486 78),Z1533,Z2630,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),Z1831,Z2830,Z3936⟩,⟨(R u85 Z1062 85),Z2025,Z3105,Z4097⟩⟩,⟨⟨Z172,Z1305,(R Z2429 u107 107),Z3449⟩,⟨(R u27 Z532 27),(R u96 (R u79 Z1582 79) 96),Z2688,Z3756⟩,⟨Z927,(R u101 Z1892 101),Z2862,Z4004⟩,⟨(R u85 Z1105 85),(R Z2060 u100 100),Z3178,(R Z4124 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4129 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R u57 Z2080 57),(R (R Z3205 u110 110) u122 122)⟩,⟨(R Z191 u100 100),(R u92 Z1325 92),Z2450,Z3473⟩,⟨Z565,(R u79 Z1595 79),(R Z2699 u100 100),Z3774⟩,⟨Z933,(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),Z2188,Z3261⟩,⟨(R u79 Z346 79),(R u96 (R u92 Z1437 92) 96),(R u121 Z2516 121),Z3545⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2769,Z3900⟩,⟨Z992,Z1958,(R u57 Z2923 57),Z4036⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1213 96),(R u37 Z2291 37),Z3304⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),(R Z2592 u122 122),Z3639⟩,⟨(R (R u79 Z775 79) u80 80),Z1774,Z2803,Z3922⟩,⟨(R u21 Z1045 21),(R u101 Z1997 101),(R u121 Z2944 121),(R Z4084 u107 107)⟩⟩,⟨⟨Z154,Z1235,Z2399,Z3351⟩,⟨(R u106 Z500 106),(R u96 (R u78 Z1540 78) 96),Z2644,Z3701⟩,⟨Z897,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2840,Z3982⟩,⟨(R u85 Z1073 85),Z2033,(R u57 Z3118 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u121 (R u106 Z2100 106) 121),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u78 Z288 78),(R u27 Z1352 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨Z576,(R u96 (R u92 Z1639 92) 96),(R u37 (R u21 Z2719 21) 37),Z3818⟩,⟨(R u27 Z944 27),(R u37 Z1907 37),Z2889,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3292⟩,⟨Z373,(R u92 (R Z1444 u91 91) 92),Z2560,Z3598⟩,⟨(R u79 Z660 79),Z1725,Z2777,(R Z3906 u100 100)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1217 96),(R Z2325 u110 110),(R u96 Z3308 96)⟩,⟨(R u65 Z437 65),Z1507,Z2607,Z3645⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1787,Z2812,(R Z3928 u100 100)⟩,⟨(R u21 Z1050 21),Z2011,(R u121 Z3036 121),Z4089⟩⟩,⟨⟨Z158,(R u57 (R u27 Z1248 27) 57),Z2411,Z3412⟩,⟨Z512,Z1544,Z2675,Z3743⟩,⟨Z901,(R u37 Z1879 37),Z2850,Z3992⟩,⟨(R u21 Z1078 21),Z2047,(R u121 Z3143 121),(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3231⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2483 u80 80) u110 110),Z3505⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 (R Z1656 u80 80) 96),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),Z2901,Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2268,Z3296⟩,⟨(R Z401 u80 80),(R u21 Z1455 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3609⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u106 Z1755 106),Z2792,Z3912⟩,⟨(R u92 Z1020 92),(R u37 Z1974 37),(R u121 Z2936 121),Z4045⟩⟩,⟨⟨(R u65 Z130 65),Z1221,(R (R Z2354 u14 14) u42 42),Z3317⟩,⟨Z473,(R u96 Z1527 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1813 u100 100) u107 107),Z2823,Z3933⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u92 Z3097 92),Z4094⟩⟩,⟨⟨Z162,Z1288,(R u79 Z2418 79),Z3425⟩,⟨Z521,(R u27 Z1566 27),Z2682,Z3752⟩,⟨Z922,(R u101 Z1889 101),Z2855,(R Z3998 u107 107)⟩,⟨(R u21 Z1085 21),Z2057,Z3166,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,(R u21 Z1144 21),(R (R (R u106 Z2169 106) u110 110) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R u96 (R u92 Z1431 92) 96),(R (R Z2487 u80 80) u110 110),Z3521⟩,⟨(R u92 Z607 92),(R u37 (R u1 Z1677 1) 37),Z2765,Z3866⟩,⟨Z981,(R u101 Z1937 101),Z2908,Z4030⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4157,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1198,(R u37 Z2281 37),(R u96 Z3300 96)⟩,⟨Z406,(R Z1470 u157 157),Z2586,Z3613⟩,⟨(R (R u79 Z771 79) u80 80),Z1765,Z2797,Z3916⟩,⟨(R u92 Z1033 92),(R u101 Z1987 101),(R u121 Z2940 121),Z4049⟩⟩,⟨⟨Z149,(R u96 Z1225 96),Z2387,Z3322⟩,⟨(R u106 Z489 106),(R u78 Z1536 78),Z2639,Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2832,Z3937⟩,⟨(R u85 Z1064 85),Z2028,(R u57 Z3106 57),Z4098⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2435,Z3469⟩,⟨(R Z534 u15 15),(R u96 Z1583 96),Z2691,Z3765⟩,⟨Z929,(R u101 Z1894 101),Z2863,Z4007⟩,⟨(R u85 Z1106 85),(R Z2062 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4125 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
