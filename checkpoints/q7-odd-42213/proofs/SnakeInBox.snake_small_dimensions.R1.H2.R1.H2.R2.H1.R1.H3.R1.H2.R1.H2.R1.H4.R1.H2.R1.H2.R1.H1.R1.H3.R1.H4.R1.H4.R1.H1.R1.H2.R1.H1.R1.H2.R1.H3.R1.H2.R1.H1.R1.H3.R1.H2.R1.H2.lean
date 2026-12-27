import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 286739) (lf 4362477615) (lf 14430134419) (lf 141304224653501)) (node (lf 1155085) (lf 4094074925) (lf 121510666338508) (lf 3309933)) (node (lf 14631256219) (lf 1613893) (lf 57731273498697) (lf 13087703092)) (node (lf 468396903785332744) (lf 1794255) (lf 7449976913) (lf 15772467302))) (node (node (lf 2483200005) (lf 1466419) (lf 1761367) (lf 9445881521099734106302)) (node (lf 7674638256168252850312) (lf 4362592315) (lf 122610177982670) (lf 117657408552976)) (node (lf 811043) (lf 125907571875973) (lf 7047028777) (lf 126456722931776)) (node (lf 1044931881915941000) (lf 14832738501) (lf 679987) (lf 1044931881915941000))) (node (node (lf 2617319431) (lf 103366241173668) (lf 9076798001593970114710) (lf 3326211)) (node (lf 3556941829) (lf 105565935583406) (lf 59930162274341) (lf 13423108168)) (node (lf 88255274414894044026257412) (lf 98530627489893313900199942) (lf 1925347) (lf 1925315)) (node (lf 7315365933) (lf 16040730831) (lf 958517) (lf 7315365933))) (node (node (lf 40134925950981) (lf 12685107355) (lf 6241869909) (lf 3178821)) (node (lf 712727) (lf 141300197630113) (lf 61029808365607) (lf 17046986878)) (node (lf 6912548903) (lf 44535120453701) (lf 1135037413930401964) (lf 14227955796)) (node (lf 7449468967) (lf 5436416017) (lf 17114833147) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 4362477613) (lf 46734814781461) (lf 1153060609606779068)) (node (lf 112161729912964) (lf 106115557187765) (lf 8523604059) (lf 3252619)) (node (lf 32987093827596) (lf 46734143692805) (lf 7047274537) (lf 125356405981236)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 60480388137040) (lf 16913358972))) (node (node (lf 10000343173) (lf 483379) (lf 51682885648454) (lf 9408965512754617893054)) (node (lf 10134659219) (lf 8523358271) (lf 6308986960) (lf 139647641436176)) (node (lf 1859747) (lf 125908377182341) (lf 128108474212521) (lf 139650862661696)) (node (lf 1925293) (lf 15906480269) (lf 2023635) (lf 1925293))) (node (node (lf 4765048839) (lf 103366241058964) (lf 8255152219) (lf 3227941)) (node (lf 14295408787) (lf 4362584124) (lf 4280131071041755185188) (lf 14362632278)) (node (lf 125906229469349) (lf 127007486189767) (lf 7315693645) (lf 17047249022)) (node (lf 12684992677) (lf 16040845519) (lf 7852564565) (lf 12684992677))) (node (node (lf 11342520455) (lf 35738222026805) (lf 6241869909) (lf 3211591)) (node (lf 117657878806662) (lf 9445602264933595480224) (lf 495453140528414758) (lf 13087604776)) (node (lf 96218610196615) (lf 468418346611146760) (lf 7449927727) (lf 125358687682646)) (node (lf 11879702695) (lf 114912791199888) (lf 17114816699) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 4362477585) (lf 522464291522641940) (lf 69826438225983)) (node (lf 113261375774854) (lf 139101174472885) (lf 778327) (lf 10939924496)) (node (lf 6375858199) (lf 97926090784102505085681668) (lf 7047258185) (lf 138550545711156)) (node (lf 128104984289445) (lf 7315529805) (lf 1007733) (lf 128104984289445))) (node (node (lf 11074117765) (lf 12550824083) (lf 122609976631495) (lf 17249042624)) (node (lf 12013723795) (lf 516155) (lf 753744) (lf 12080930868)) (node (lf 29139809902597) (lf 1630279) (lf 128108407095464) (lf 14228676692)) (node (lf 1532067) (lf 6376005711) (lf 2056371) (lf 1532067))) (node (node (lf 11208417415) (lf 3355754518) (lf 16846135515) (lf 3309863)) (node (lf 14295670933) (lf 106115691421857) (lf 130307497435301) (lf 15436374118)) (node (lf 125906229436549) (lf 127007083520135) (lf 68726792429645) (lf 126457259802696)) (node (lf 15906349229) (lf 5436465225) (lf 17114783959) (lf 15906349229))) (node (node (lf 110510650499205) (lf 68723570860085) (lf 8389369933) (lf 3195211)) (node (lf 87970997764232) (lf 565315) (lf 9076870068535266394278) (lf 125355600674856)) (node (lf 783718705347707014) (lf 1044949476249747592) (lf 69826438291503) (lf 138552827412566)) (node (lf 16040452263) (lf 5704933395) (lf 68727329366077) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 106114751766697) (lf 120960574963860) (lf 69826371108926)) (node (lf 114910844690577) (lf 1135012671898730668) (lf 69825364451415) (lf 9664225296)) (node (lf 1335331) (lf 125907840344261) (lf 57731139051561) (lf 109964048269376)) (node (lf 1044931881915957412) (lf 14027432133) (lf 1007699) (lf 1044931881915957412))) (node (node (lf 13221798021) (lf 522450545680990244) (lf 999917328870719638) (lf 3227907)) (node (lf 1220629) (lf 8523341871) (lf 15504023779) (lf 1597475)) (node (lf 55528894341157) (lf 47833655336967) (lf 876643) (lf 15302418532)) (node (lf 4094042157) (lf 5302181903) (lf 1126035161941164210) (lf 4094042157))) (node (node (lf 1122313) (lf 4094124083) (lf 14698569883) (lf 3309867)) (node (lf 188435) (lf 141300197744801) (lf 1062975421309026468) (lf 1925283)) (node (lf 1368103) (lf 7896134315035445444742) (lf 139104127590573) (lf 139651399532616)) (node (lf 4228259887) (lf 5436448841) (lf 8389615707) (lf 4228259887))) (node (node (lf 13490069641) (lf 68723839311925) (lf 6241820749) (lf 3342667)) (node (lf 10738647176) (lf 1614019) (lf 9076870067985174806694) (lf 138549740404776)) (node (lf 22542605918217) (lf 1679555) (lf 140203773255855) (lf 15772450916)) (node (lf 1450033) (lf 14430150867) (lf 563017031415988284) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416605737) (lf 14698569875) (lf 141304224522429)) (node (lf 3020005381) (lf 68723570810925) (lf 138553297944780) (lf 3285391)) (node (lf 119859250946194) (lf 46734412161093) (lf 57731273498665) (lf 109963242962996)) (node (lf 468400752277372936) (lf 1925327) (lf 7449976881) (lf 138553901154406))) (node (node (lf 4630683653) (lf 434227) (lf 52232641470535) (lf 9445881521099733975230)) (node (lf 7674638256168252833928) (lf 69823350956091) (lf 139652943790286) (lf 125353990062096)) (node (lf 1351843) (lf 125908377247941) (lf 128108608659657) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 549502932790951986) (lf 10994736881380318609442))) (node (node (lf 4764803079) (lf 103366241173652) (lf 1794139) (lf 3350935)) (node (lf 5704425477) (lf 139650796044462) (lf 4280131071041755430980) (lf 14227767331)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 2056427) (lf 16912449603)) (node (lf 11879686309) (lf 14027448463) (lf 8389566565) (lf 11879686309))) (node (node (lf 40134926016521) (lf 12550824091) (lf 8389369947) (lf 3227973)) (node (lf 5838659591) (lf 869299194305052832) (lf 56631493189671) (lf 98967321215016)) (node (lf 6912598055) (lf 468418346611163204) (lf 1957999) (lf 15772319828)) (node (lf 4228243471) (lf 663569) (lf 16980599003) (lf 4228243471)))) (node (node (node (lf 1597573) (lf 35737416572945) (lf 51132995510293) (lf 1139548160517701820)) (node (lf 96216999387271) (lf 139101174472891) (lf 778331) (lf 3187075)) (node (lf 50579279872012) (lf 55530236715013) (lf 7047274569) (lf 126455917625396)) (node (lf 128104447402149) (lf 1679437) (lf 60480388137008) (lf 17046683755))) (node (node (lf 11074084997) (lf 417811) (lf 51682885648406) (lf 141304359002305)) (node (lf 10403094675) (lf 4362592303) (lf 770140) (lf 11274616867)) (node (lf 1351717) (lf 7822338331541218279556) (lf 128108541542600) (lf 13422362691)) (node (lf 1433763) (lf 8707854109071898083468) (lf 2023603) (lf 1433763))) (node (node (lf 10134560903) (lf 4228177943) (lf 6376087635) (lf 3309861)) (node (lf 117110136283283) (lf 4362584112) (lf 125909316706469) (lf 15301640227)) (node (lf 125905424130181) (lf 113812943986823) (lf 7315693613) (lf 116561655005256)) (node (lf 11611185293) (lf 14966972559) (lf 7852564533) (lf 11611185293))) (node (node (lf 13490004103) (lf 4362575931) (lf 6241820749) (lf 3227975)) (node (lf 10805764245) (lf 1153027620231053472) (lf 468430992672604198) (lf 109962437656616)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 8523735119) (lf 126458199326806)) (node (lf 12819243183) (lf 1728595) (lf 9372081034554964132026) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 91880723694654925561987088) (lf 522468140014665748) (lf 69827176546398)) (node (lf 1187857) (lf 139101174472877) (lf 8523604047) (lf 92368640737296)) (node (lf 51681207468046) (lf 97926681079912863791333380) (lf 7047258153) (lf 139650057355316)) (node (lf 128104447385737) (lf 6241755205) (lf 958547) (lf 128104447385737))) (node (node (lf 13221601413) (lf 837768498751226002) (lf 118211661586583) (lf 3162371)) (node (lf 12013756563) (lf 8523341883) (lf 1859683) (lf 12885426211)) (node (lf 55528894308389) (lf 47834058006599) (lf 1925227) (lf 14362001475)) (node (lf 1925307) (lf 7449747535) (lf 1859795) (lf 1925307))) (node (node (lf 13355901063) (lf 4161060886) (lf 14832853147) (lf 3162411)) (node (lf 117110136283269) (lf 141300197744829) (lf 1062977070778040516) (lf 876579)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 68726792429613) (lf 13422649416)) (node (lf 15906218125) (lf 44535523123217) (lf 16577781975) (lf 15906218125))) (node (node (lf 11342520453) (lf 8389107771) (lf 761933) (lf 3244363)) (node (lf 87970997764232) (lf 581699) (lf 8781695141208057757862) (lf 126455112319016)) (node (lf 1035923583015338118) (lf 1044949476249731208) (lf 110621361574202983892762670) (lf 139652339056726)) (node (lf 12819226767) (lf 6107619411) (lf 68726792364093) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 117112082825364) (lf 572024230268092478)) (node (lf 6493974569610265067656) (lf 1135011022429913260) (lf 8523604055) (lf 13087408144)) (node (lf 303139) (lf 112713432342661) (lf 860233) (lf 116561118134336)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 1007667) (lf 8560081976655523119240))) (node (node (lf 7231862348606289805445) (lf 522450545680990228) (lf 1108007568553951382) (lf 3252619)) (node (lf 3556941843) (lf 1040447) (lf 8634112179769926238370) (lf 1335363)) (node (lf 55528894275589) (lf 56629748359175) (lf 1007723) (lf 15435874371)) (node (lf 7315267629) (lf 7449862223) (lf 1024117) (lf 7315267629))) (node (node (lf 40133315338247) (lf 8254906427) (lf 16846119067) (lf 3326251)) (node (lf 5838659603) (lf 106115557105825) (lf 1062977070777794724) (lf 16912449571)) (node (lf 3154452519) (lf 8486430125394151096454) (lf 130307497500845) (lf 117661971955796)) (node (lf 7449485359) (lf 663629) (lf 8389615675) (lf 7449485359))) (node (node (lf 110512261177481) (lf 4362575917) (lf 8389369941) (lf 3277139)) (node (lf 10738630792) (lf 1630403) (lf 1908841) (lf 139649252048936)) (node (lf 26940786663433) (lf 1794253) (lf 1144045712696983758) (lf 138553766936676)) (node (lf 35737416622121) (lf 14698586323) (lf 563017030879117372) (lf 35737416622121))))) (node (node (node (node (lf 1106053) (lf 26941055115281) (lf 8043744303020015894674) (lf 1153060609606910172)) (node (lf 94567664820356) (lf 8389107765) (lf 1826911) (lf 3309935)) (node (lf 6241345549) (lf 55530505183301) (lf 860263) (lf 116560312827956)) (node (lf 468400752277356552) (lf 1794243) (lf 7449747505) (lf 139653412798566))) (node (node (lf 4630814725) (lf 3959857203) (lf 52232641470487) (lf 9445881521099197104318)) (node (lf 1204243) (lf 4362592303) (lf 6376104017) (lf 15771762704)) (node (lf 1368227) (lf 117111747289221) (lf 128108608659625) (lf 15772155968)) (node (lf 1433773) (lf 15906611405) (lf 2056439) (lf 1433773))) (node (node (lf 2617434119) (lf 99517749035156) (lf 6376104027) (lf 3178761)) (node (lf 5704687637) (lf 1581121) (lf 4280131071041755430948) (lf 14228414548)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 1941613) (lf 16913031292)) (node (lf 12685025453) (lf 14966972615) (lf 8389566549) (lf 12685025453))) (node (node (lf 9740205138888510980100) (lf 9224227824150620029082) (lf 761947) (lf 3293509)) (node (lf 14429642899) (lf 1153027620231151792) (lf 61029808136231) (lf 105564391079976)) (node (lf 6912532487) (lf 468414498119122952) (lf 8523735143) (lf 138552693194836)) (node (lf 7449600047) (lf 114912858284177) (lf 16980598971) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 4362477609) (lf 522468140014780484) (lf 1153060608667254972)) (node (lf 113811198713999) (lf 139100906021045) (lf 6376054863) (lf 3219847)) (node (lf 4228079639) (lf 55531042086981) (lf 7047274537) (lf 12080472116)) (node (lf 128104984289447) (lf 5436448837) (lf 60480119504944) (lf 17047576702))) (node (node (lf 13221568645) (lf 12550840499) (lf 47834259308566) (lf 17249059068)) (node (lf 14161191059) (lf 69823350956079) (lf 6308986960) (lf 11275624488)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 128108541542568) (lf 13423370312)) (node (lf 1532079) (lf 1695823) (lf 2056419) (lf 1532079))) (node (node (lf 11208302727) (lf 4161159206) (lf 14967087323) (lf 3211559)) (node (lf 12147925125) (lf 4362567728) (lf 130307766132933) (lf 15302156388)) (node (lf 99517413499013) (lf 127008023060679) (lf 8389501005) (lf 117661166649416)) (node (lf 15906218149) (lf 16040714383) (lf 7852433461) (lf 15906218149))) (node (node (lf 110512261111943) (lf 68723839311931) (lf 8389369941) (lf 3342663)) (node (lf 10134659209) (lf 1153027620096835744) (lf 495453140528185382) (lf 116559507521576)) (node (lf 127004935774343) (lf 936859236700815496) (lf 8523735087) (lf 14362173526)) (node (lf 16040468655) (lf 5839167571) (lf 2072701) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 121510330785941) (lf 69827176546366)) (node (lf 360297316978098184) (lf 139100905971885) (lf 778319) (lf 98965710602256)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 7047258185) (lf 12885450816)) (node (lf 128104984289417) (lf 7315497029) (lf 958515) (lf 128104984289417))) (node (node (lf 11074183301) (lf 1482805) (lf 122609976533143) (lf 3187075)) (node (lf 14161240211) (lf 8523341883) (lf 6913040483) (lf 12886237248)) (node (lf 55528088969221) (lf 56630151028807) (lf 893035) (lf 14362894422)) (node (lf 1053944579064430754) (lf 6375989319) (lf 1859763) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 1531963) (lf 14967070931) (lf 3195179)) (node (lf 954862087049461892) (lf 106115691323553) (lf 1062977070778040484) (lf 1925155)) (node (lf 8412490009117514285188) (lf 118211393151111) (lf 110016824868412175078228012) (lf 15772221512)) (node (lf 1433647) (lf 663631) (lf 2056315) (lf 1433647))) (node (node (lf 13490004101) (lf 35738221977645) (lf 1024093) (lf 3260747)) (node (lf 10738647188) (lf 680003) (lf 9076843046387410583718) (lf 11275165736)) (node (lf 1384489) (lf 12175328519692063703106) (lf 140203773452495) (lf 126459138850916)) (node (lf 16040583343) (lf 5839151123) (lf 563017031416119388) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 990909030104334484) (lf 141304358887647)) (node (lf 7674638247921714299016) (lf 1564735) (lf 140202699612375) (lf 109960827043856)) (node (lf 319523) (lf 125908377215173) (lf 860201) (lf 117660629778496)) (node (lf 1044928033423917192) (lf 15906513101) (lf 811091) (lf 1044928033423917192))) (node (node (lf 1105927) (lf 522446697188851732) (lf 1108003719927611542) (lf 3260675)) (node (lf 5704425491) (lf 140200686117051) (lf 1876069) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 1941739) (lf 15436636262)) (node (lf 4094009381) (lf 14027448519) (lf 958565) (lf 4094009381))) (node (node (lf 40134925950983) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3326257)) (node (lf 5838659603) (lf 141300197728433) (lf 1892455) (lf 16912769148)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 139104127393965) (lf 125358553464916)) (node (lf 4228243495) (lf 663625) (lf 8523833435) (lf 4228243495))) (node (node (lf 13490266249) (lf 68723839311917) (lf 139103053766869) (lf 3318163)) (node (lf 483355) (lf 1728707) (lf 7047274597) (lf 105565196386356)) (node (lf 26940786647049) (lf 1925325) (lf 1076488969238724782) (lf 139653278580836)) (node (lf 26941189333009) (lf 14295916691) (lf 563013732344234044) (lf 26941189333009))))) (node (node (node (node (lf 1204357) (lf 3288703017) (lf 1744981) (lf 1153060609606910140)) (node (lf 112161729937549) (lf 8389107757) (lf 6376087639) (lf 3342703)) (node (lf 6241624085) (lf 55531042054213) (lf 7047274569) (lf 117659824472116)) (node (lf 97318121824421) (lf 1925339) (lf 7315529777) (lf 16912449643))) (node (node (lf 9463472261) (lf 3557187603) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 1543675923) (lf 532543) (lf 6308986960) (lf 138548129792016)) (node (lf 1466531) (lf 125907840311429) (lf 128108608430249) (lf 138551351017536)) (node (lf 1417379) (lf 14832738445) (lf 2023651) (lf 1417379))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 6241869907) (lf 3178789)) (node (lf 12147925139) (lf 35738289143856) (lf 4280113054993776934948) (lf 14362001443)) (node (lf 99517145063557) (lf 118211393167559) (lf 8389501029) (lf 17046683715)) (node (lf 15906250925) (lf 16040714439) (lf 8389566517) (lf 15906250925))) (node (node (lf 9731907719) (lf 1548349) (lf 68725718605909) (lf 3342661)) (node (lf 14429642887) (lf 1153027620231151776) (lf 495453140528414790) (lf 11274838056)) (node (lf 88859811084653856798556166) (lf 468418346611163144) (lf 7449927759) (lf 139652204838996)) (node (lf 4058562945784431820814) (lf 114912724066449) (lf 17114816731) (lf 4058562945784431820814)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 522468140014780436) (lf 2089087)) (node (lf 113261375783055) (lf 106115557138605) (lf 8523604055) (lf 9663963152)) (node (lf 6375563287) (lf 55531042021381) (lf 860261) (lf 15772057652)) (node (lf 97318121808009) (lf 6241787981) (lf 59380607877168) (lf 139654889193596))) (node (node (lf 10000375941) (lf 12148170899) (lf 51682885550102) (lf 17249059008)) (node (lf 10403111059) (lf 8523358271) (lf 770128) (lf 12080021539)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 128108541313192) (lf 14227767363)) (node (lf 1925295) (lf 5436465223) (lf 2056403) (lf 1925295))) (node (node (lf 13355786375) (lf 4161159190) (lf 14832853203) (lf 3227943)) (node (lf 14295408773) (lf 106115691421873) (lf 128108474179749) (lf 15435874339)) (node (lf 125906229502117) (lf 118210990497927) (lf 8389500973) (lf 125357748158536)) (node (lf 12684992653) (lf 1712209) (lf 17114783975) (lf 12684992653))) (node (node (lf 9731907717) (lf 4094124085) (lf 761941) (lf 3162443)) (node (lf 10805764233) (lf 1597507) (lf 9076870068535266394310) (lf 117659019165736)) (node (lf 127005338427527) (lf 1044945627757707400) (lf 69826438291535) (lf 15772336214)) (node (lf 12819226791) (lf 6107603027) (lf 68727732019261) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 106114751783057) (lf 120960574963908) (lf 69827176415294)) (node (lf 114909770817679) (lf 864795044787683500) (lf 1040479) (lf 105562780467216)) (node (lf 12886220944) (lf 117111747322053) (lf 7047258153) (lf 13087801408)) (node (lf 792726454291169416) (lf 7315628109) (lf 1007715) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 270245118056103956) (lf 1108007568553951430) (lf 3195139)) (node (lf 7748434236364146507923) (lf 516143) (lf 106993846205060452603936802) (lf 548899)) (node (lf 29140078338053) (lf 56630687899719) (lf 909419) (lf 15301640259)) (node (lf 3288703013) (lf 7449731143) (lf 1728691) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 4228358203) (lf 14967070875) (lf 3244331)) (node (lf 1237015) (lf 141300197744817) (lf 1044961022799544484) (lf 1335403)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 139104127590605) (lf 138551887888456)) (node (lf 3288719399) (lf 5436465169) (lf 8523849851) (lf 3288719399))) (node (node (lf 11342585993) (lf 4362575925) (lf 68725718556749) (lf 3293515)) (node (lf 10067542152) (lf 811075) (lf 9076870068535266164902) (lf 15771959336)) (node (lf 26940786663461) (lf 1695949) (lf 140203773452463) (lf 15301697636)) (node (lf 16040452239) (lf 102157552558725185994768402) (lf 563017031416119356) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 797232803100295312) (lf 120960574849172) (lf 9445881521099734106334)) (node (lf 7674638256168252850316) (lf 4362592315) (lf 140202699579599) (lf 116557896908816)) (node (lf 417827) (lf 117111478853765) (lf 7047028777) (lf 125357211287616)) (node (lf 1044931881915957384) (lf 14027432077) (lf 811059) (lf 1044931881915957384))) (node (node (lf 1543577607) (lf 522450545680875540) (lf 1108007568553853078) (lf 3293443)) (node (lf 46732801122323) (lf 140200686117039) (lf 59930162520101) (lf 13422362659)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1958123) (lf 1925187)) (node (lf 7315234853) (lf 14966989007) (lf 958549) (lf 7315234853))) (node (node (lf 40133315338245) (lf 12819341499) (lf 1810525) (lf 3350935)) (node (lf 188423) (lf 141300197728417) (lf 61029808365639) (lf 17046683683)) (node (lf 2751782919) (lf 1646665) (lf 1067481769849749676) (lf 126458065109076)) (node (lf 3154436111) (lf 5436416017) (lf 8523833403) (lf 3154436111))) (node (node (lf 7379454313395251101828) (lf 8389140541) (lf 139103053717709) (lf 3309923)) (node (lf 14631002258) (lf 1859779) (lf 7047274597) (lf 12080144436)) (node (lf 468400752277372964) (lf 1695939) (lf 1144045712696787118) (lf 15435915366)) (node (lf 3288719401) (lf 14698602707) (lf 141304224653533) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a23c8c2a70591 0x185a3c9c33d091a 0x10aa3cac2bb0bae 0x1664206479787da) (w 0xafc0da47998bea 0x166430b479b857a 0x174424f84368f3b 0x13ac2cf82508f3f)) (q (w 0x1e8e19b842e8f43 0x9323d2c4970f29 0x4fc0d182b902b6 0x18d431d86470cae) (w 0x1e9e00186330c72 0x93a3d4c5650c29 0x1eb630b87ab8b36 0x93a3d7c5a10855))) (q (q (w 0x1ece07087b18446 0x10ea3dac5e10c09 0x175c2fc47b78ba2 0x1eee070842c8f73) (w 0x10e621c85a9087d 0x10fe069831f0835 0x18123dec62b0f69 0x12d427347bf8b4a)) (q (w 0x178431586088f83 0x1f1606884188f87 0x16323e3c2910f85 0xd3c02b47c98a0a) (w 0x1f362ce84c68f97 0x13d23e7c52909a5 0xd3421e47d1869a 0x1f562eb86128fa7)))) (q (q (q (w 0x184a3ebc2230479 0x16fc20947d98b32 0x1f6e18b84168827 0x6d23eec5e10c0d) (w 0x48c0a181490ef2 0x1f861a784388fbf 0x6d23f1c2a90c2d 0x16ac12147e582d2)) (q (w 0x1fa610c81b48fcf 0x6c3ebc5c10fad 0x77c12647eb803a 0x151430541df83c6) (w 0x165411b41e388be 0x3443714237847e 0x344381423f8dda 0x56412647ed8e96))) (q (q (w 0x1c4c06887668fdf 0x196433e86768fe3 0x90a3f9c1a306ea 0x1fde06587f5845e) (w 0x196a3fcc34f002d 0x106232dc1a30c86 0xfb420847fb87f2 0x50c3cd82e48ffb)) (q (w 0x167c26347ff8522 0x200e2f281b49003 0x20161b7839906e1 0x6d2403c485095d) (w 0xaa416548098386 0x1fe617d87f89017 0x672406c4b5098d 0x1832407c123024a))))) (q (q (q (q (w 0x16fc3fe48118a8a 0x204e2ee86168ffb 0x68a40ac5e308b9 0x159430c46598cb2) (w 0x12d42b284e6902f 0x8640a181a09033 0x20763ce842a9037 0x6d40288215033d)) (q (w 0x203c058822d01d2 0xa142fc481b9036 0x4cc11b481f88ea 0x208e2a385fc9043) (w 0x3ca412c4510b71 0x16407d482780f2 0x20ae194841a9053 0x8ea416c31d09ad))) (q (q (w 0xc041b1482f8b42 0x20ce2f0861e9063 0x195c41ac6890c71 0x7342b048378006) (w 0x6d241cc4d309ae 0x19ca41dc28d052a 0x20d61ba8003106a 0x19ca41ec2230471)) (q (w 0x165c262483f8d12 0x210e24784289083 0x1352422c55709a5 0x17942dc48478aae) (w 0x99c12142318462 0x212e111824c9093 0x2da320c6430c81 0x16742614643845e)))) (q (q (q (w 0x4cc0bf484d881a 0x175c2fa484f8a26 0x214e154884a90a3 0x103a42ac5e30b71) (w 0x17342378857818a 0x216e095823c90b3 0xb2a42ec3dd0961 0x17a40da485f841a)) (q (w 0x218e0fc82cc90c3 0x12c2432c3e3095d 0x18e40014867879e 0x17142fc46398c76) (w 0x8f42d0840e8c77 0x1c0c183870890d3 0x21b605c841290d7 0xd9a437c16b0369))) (q (q (w 0x68a438c3dd0a3e 0xf7c2584837906e 0x21d61ee836290e7 0x93232bc6570345) (w 0x16642fa48778b3e 0x165c2614879881e 0x19ce339837490f7 0x17e243ec2890369)) (q (w 0x2206206887f8b32 0xc1c441c51106c5 0x156e2ad84d4910b 0x90a118c4010461) (w 0x2cc11948878392 0xf741f1869c9113 0x22362ac84d49117 0x1032447c59b0c2d)))))) (q (q (q (q (q (w 0x18cc001489188d6 0x11bc20746338c6a 0x224e23784aa8c6b 0x12aa430c54310c1) (w 0x17843104895890a 0x22661118250912f 0x226e21685a104a1 0x17d244ec32909ad)) (q (w 0x17e244fc5c30a8e 0x228e11d88a18b36 0x107a452c3dd0eb1 0x2e420e48a78652) (w 0x1bbc24786fa9153 0xa14062823a9157 0xf741b348ad8b8e 0x22c6153884a915f))) (q (q (w 0x3ea459c3f90875 0x166421448b580fa 0x21f6147887c916f 0x184a411c5c31045) (w 0xe8c26a48b98ada 0xc0420f48bb89ae 0x22fe2a2858a917b 0x1312460c3f90835)) (q (w 0x231611e88c38b3e 0x139a463c4370e0d 0x232e21688c98b3a 0x181c17385590f35) (w 0x1e6a466c5e10522 0x233e17382ed0436 0x181c2d881c30481 0x159430948d1838e)))) (q (q (q (w 0x235623d840e91a7 0x10f246bc5770369 0x1e2443e48d98802 0x12d427448db8522) (w 0x175c23d85f891bb 0x2386095824891bf 0x1fca471c3c70afd 0x13aa472c56f0ae2)) (q (w 0x159427448e78b3a 0x3ec015824491d3 0x126c3ca48eb819a 0x23be2cb84e691db) (w 0x17da478c5450c0d 0xcc427c48f38a8e 0x23de2a384c891eb 0xda247cc45f083d))) (q (q (w 0x16ec3dc48fb87c2 0x239e473842c91fb 0x92247fc30106d9 0x103a480c0290056) (w 0x240e23d83ed0b76 0x2416290850d0ea1 0x241e2dd85bf0ec9 0x24260f7805102e1)) (q (w 0x2022485c5650ebd 0x13c27a480983d6 0x23562df88d4921b 0x902487c0d10835) (w 0x16d412249118b6a 0x24562e984f89227 0x188248bc3f9121d 0x1904001491983da))))) (q (q (q (q (w 0x246e03183688c83 0x91248ec3e10b1d 0xcc4214491f82a2 0x248e1a883709243) (w 0x3a2443c8870489 0x162a492c007000a 0x99c47049278aca 0xa742b1862891c3)) (q (w 0x24ae25a84ea9253 0x91420d831d02a9 0x24be107869e925b 0x1a8a498c20f0d39) (w 0xa2c0da4933841e 0xb420d49358526 0x24e613f8782926f 0x198a49dc27f0ead))) (q (q (w 0x20fe1898375107e 0x189a49ec5470a9a 0x1dea312c6250b4a 0x3a2313c757060e) (w 0x494484493f845e 0x8ce09382329213 0x15ea2f5c5430bd5 0xbec1ae457b8a7e)) (q (w 0x15f629f857c86bb 0x12ea1adc2fb06b5 0xbec1ac44bb85fe 0x101617e840486b3) (w 0xcaa197c2f9065d 0xbe4196432b85f2 0x5c60928170865b 0x15fa0b9c12502e5)))) (q (q (q (w 0x14f42af457f8a7e 0x158629e85608abf 0x54a0aac12302a9 0x48c0ab41538246) (w 0x98e131888882af 0x238a404c1231011 0x14d42aa48898a7e 0x59e08e81668aab)) (q (w 0xc521fbc2f507ed 0xbc4189431585e2 0xd0617983408627 0xd0a1a2c2f30689) (w 0x46c09e434385e6 0xc461788310827b 0x12da2b9c5370ae5 0x46c09f44b78a72))) (q (q (w 0x50608d8140827f 0x12aa14ac29511a1 0x14d449e48d188ea 0x239629b88e491c7) (w 0x1e9a3ffc1230ffd 0x18fc00147a78236 0x18de31b80028c7f 0x68a001c63d0005)) (q (w 0x19540d1463d8ca6 0x194e33783748347 0xdd232ac67106e9 0x19dc1ba466f8cea) (w 0xdd633c83748ce3 0x12da1fbc67b07ed 0x1a2c31e44b78cfe 0x194e34586528c7b))))))) (q (q (q (q (q (q (w 0x68a31bc68d0c6d 0x1a3432a41a38d1a 0x192634486488cab 0x198a327c6890c9d) (w 0x1a2433546638d12 0xe34180028cd7 0x1992337c6830cdd 0x19f431f46658cfa)) (q (w 0x19c633e86708c7f 0x5a32ec65f0cb9 0xdfc00b465f8e82 0xbf617e801686ff) (w 0x5a17cc2f9002d 0xbbc00b46758d72 0xbee17d801685df 0x5a17fc2ff002d))) (q (q (w 0xe1400b437986f2 0x19de3748016870b 0x5a33cc739002d 0x1cc400b467b8e5a) (w 0x19fe38b80168cfb 0x5a341c745002d 0x1cd400b46898e92 0x1a3639e80168d17)) (q (w 0x5a35cc701002d 0x541c440178d36 0x1a6e35e8388802b 0xe22005c00b0711) (w 0x1b6434d40118022 0x197e36c865e8713 0x98a25dc1290975 0x46433a4263824e)))) (q (q (q (w 0xbbe35d82ee8ceb 0x12da17fc12905fd 0x1ab433b44b78242 0x19e636686788cef) (w 0x19f233dc6c10cf5 0x1ad433f467d8d8a 0x1a0e36e86828cff 0x1a2a344c6e10d11)) (q (w 0x1b44346468b8d92 0x1a6e35886b88d1b 0x238a00bc691002d 0x18ac466469185e2) (w 0x1af609988c48d73 0x8e2374c1330991 0x20da380c1331002 0x8ec0988227044a))) (q (q (w 0xac0aa4717846e 0x1c02396c245110e 0xc841b947018b96 0x1cd613b82cc8e63) (w 0x93a39cc5c711e5 0x23ca39ec2a701c2 0x74430447418b86 0x1eca3a4c55f0e8b)) (q (w 0x88c11d48018576 0x5241178244918b 0x238e15782c8919b 0x23ce06480cf0ced) (w 0x1d72471c27711c5 0xb0249ec5bf0b7a 0x1784419862303ea 0x250e2b2870a9283))))) (q (q (q (q (w 0x25163be83070eb1 0x9124a3c2110595 0x143c3844949828e 0x2536287877c9297) (w 0x253e287851b0e9d 0x18124a8c50f0eb9 0xff417c47498e92 0x1c224a9c41f0f8a)) (q (w 0x1d224aac5bd0b82 0x1e424abc4170746 0x146c48e495984fe 0x256e13b8790923b) (w 0x257609985cb0471 0x25724afc3010839 0x10f239cc7390b36 0x7cc04d496181ae))) (q (q (w 0xd4120496383d6 0x259e330831092cb 0x170c26285970be9 0xfc41f7883492d3) (w 0x25ae1ee8368906b 0x131a4b6c3db0961 0x2e42ce82490256 0x25be2e48413081a)) (q (w 0x25c61d281cd0abd 0x200a4b9c4850881 0x200e3068609038e 0x6d24bac5e10c45) (w 0x12aa10dc21b042e 0xaec1274977892e 0x25ee244881292f3 0x25f61ea83db06e9)))) (q (q (q (w 0x163a4bfc5490b11 0x12aa0f1c4b103c6 0x260e23289818916 0x162a4c2c20d0599) (w 0x5fa4c3c5350a6e 0x13e24c4c11d0236 0x1a042aa498b869a 0x2e420845558ce2)) (q (w 0x260623089808d03 0x1184206498d92fa 0x264624484aa931f 0x157a4c9c5d112e9) (w 0x11ac4b64995874a 0x2646232899092db 0xb324cbc3010991 0x584275499984f6))) (q (q (w 0xaec24b86189337 0x267e1a5836c933b 0x10f424280d70f59 0xe9430449a1886e) (w 0x26961a3879e9347 0x12c23edc47f0fb5 0x5433f49a787aa 0x9324d4c00b0022)) (q (w 0x35c21d49ab8b36 0x26be0af8250935b 0x1e3400580110d11 0x26ce31589749363) (w 0x185a4dac5450b11 0x177c24b82b5856a 0x14d429b8588936f 0x48426286ca9373)))))) (q (q (q (q (q (w 0x10242d149bb8236 0x26f624b86128813 0x1cdc3a185470985 0x1e1a4dfc2f105ee) (w 0x270629a853b0bee 0x12ba4c6c98d0961 0x27164be89c3892a 0x12c24e3c53b0be9)) (q (w 0x8a42d149c98b0e 0x27362ed85f89397 0x1744314427384e6 0x15a40ae84e8939f) (w 0x7640ed861493a3 0xbd4178840c93a7 0x275e31587dc93ab 0x274a4ecc9450819))) (q (q (w 0x26ae0ec81d71356 0x10da4edc0230991 0x199a4eec5d3069a 0xbc401183110c82) (w 0x277e29c84c48ccf 0x271a4f0c1d90499 0x46c0c049c78a6a 0x6e42fe49e3823a)) (q (w 0x273613689cc93cb 0x15441c6887b0be9 0x27a602384ea93cf 0x16f44f5c4b50989) (w 0x104c186883493db 0x139a4f7c9d5081e 0x27a21dac3b50776 0x167c12749e9808a)))) (q (q (q (w 0x27ce1c6831093e3 0x130a4fac29d0499 0x4d44ed49f7896a 0x27e614887dc93b7) (w 0x27ee12385b10c11 0x27f629d85370c25 0xa8c4ffc5df0c2d 0xe5e1cb84c29403)) (q (w 0x27a2501c34d09dd 0x99c1644a05896a 0x184a504c29d140f 0x282e24984af0766) (w 0x17da4efc53513bd 0x17da506c5530372 0xf441b34a0f90f6 0x284e01c82f89423))) (q (q (w 0x9b613682a10591 0x154e2a988411419 0x19e2506c0210301 0x285600580150022) (w 0x188a4f2c1bb13c9 0xfe43e94a178c62 0xa4436e88da9433 0x284e0918a1291b7)) (q (w 0x26a250dc4850871 0x4ac26449a98e4a 0x35c1988a1a943b 0x14d429c84c29437) (w 0x28862ef8614943f 0x288e20d83a10905 0x1e62512c01505f5 0x19ca3ccc38d0722))))) (q (q (q (q (w 0x12aa513c3450cd6 0x80c32c4a2988da 0xab41654a2b83f6 0x2c008868a945b) (w 0x18a2517c76f002a 0x221c4964a318b5a 0x24b621f822f0196 0x1f8a519c3ef0819)) (q (w 0x277251ac24f0b36 0xe8419649dd87f2 0x32c51bc4190836 0x125c3c74a39800e) (w 0x124c24486709477 0x124c2448672947b 0x263e1f7898e947f 0x26c63c680151361))) (q (q (w 0x163a520c5630c31 0x117c2554a438a8e 0x291e1ef84ae948b 0x29262a1861f0f19) (w 0x292e09381230481 0x912524c53f1491 0xcc42204a4d8b62 0x16cc27a4a4f81ae)) (q (w 0x99c4404a518882 0x151c426496f92de 0x2892529c5c908da 0xbea512c347069e) (w 0xfe421f4a558196 0x296613e82cc94af 0x296e402832f06dd 0xbec09388550711)))) (q (q (q (w 0xaa451a485585fe 0x13bc0f88170946b 0x20141f44a5d89ea 0xefc1b84a5f86e2) (w 0x12ee2a084ba94c3 0x298e1b8802d06d5 0x106a532c32f06d5 0x25941214a678196)) (q (w 0x29a60b0817e92cb 0x20cc535c1f50af9 0xf9c1b64a6d9326 0xbf2038c0710636) (w 0xf042bf4a6f8802 0x47408f825094e3 0xc142a884c294e7 0x27543974a758b86))) (q (q (w 0x29e6153824e94ef 0x270a53dc3a30659 0xed42574a7d87a2 0xd060248340876b) (w 0x29fe15281630499 0x139a540c16504a1 0xed61da83b3075e 0x10da4b7c5c312dd)) (q (w 0x9e42fb4a83893a 0x2a1e1e3835a950b 0x14c1e2843506b1 0x2a2e24884aa9513) (w 0x222546c31d02a9 0x9e04f80a1004e 0x1d4547c0cd01f5 0x25be183896e9523)))))))) (q (q (q (q (q (q (q (w 0xd92507c5c3141d 0x1344864a93860e 0x2a5622f84a8921b 0x1bc254bc04d01ed) (w 0x18ac44b4a998a1e 0x2a761ee84ae9537 0x163a54fc06f01f5 0x1ac17e4aa187c6)) (q (w 0x2a961f184b09547 0x139a553c06f0ced 0x224a554c567066a 0x12443cb4aab890a) (w 0x2abe0708796955b 0x2ac6375850b0de5 0x552559c4971125 0x3ea55ac039099e))) (q (q (w 0x92255bc0f50096 0xb401c80fb05be 0x2a3618f8a8c9573 0x2aee31986610625) (w 0x249a0aac88702a9 0x125c54e48878a0a 0x2af624884a6924f 0x12c255fc475094d)) (q (w 0xf742534ac188de 0x2b1624884ae9587 0x10f24b7c51512dd 0x32c33b4ac787f2) (w 0xf742c74ac981a6 0x2b361fc84169597 0x1312567c31d082d 0xb32568c4b509fa)))) (q (q (q (w 0x18524f2c27d13ca 0x47c1264ad38bae 0x143c4df4ad5823a 0x12e42dc49bf8e6e) (w 0x105c01b841895af 0x11b42e289d495b3 0x90c1178a1293ab 0x2b7620e8adb8492)) (q (w 0x168a56fc0ab05dd 0xbdc17a8ae18446 0x2b7e0678ade95c7 0x17b44df4ae58832) (w 0x11d45454ae78b76 0xbcc28d836295d3 0x146c43a4aeb85e2 0x29da576c2f105e6))) (q (q (w 0x1cbc2df8a7788de 0x2b96229845915ca 0x130a577c2670f21 0xbdc17885bd0a1e) (w 0xbd417987ba95e3 0x2bce2a38af08f77 0x1cca57ac2a70f61 0x1e434c4af78f76)) (q (w 0x15d41a484ee95f3 0x145c26343498b9e 0x2bf60a4824895f7 0x2bfe17a82f31085) (w 0x251a580c5d31405 0x14843734947854e 0x61c2784b0386ca 0x5400582ee960b))))) (q (q (q (q (w 0x2c2613b823a960f 0x2c2e2df8223018a 0x3c402c80771605 0x2bac1ef8699022a) (w 0x40a575c2f105e6 0x16f457d410384c2 0x5440a387370dce 0xbbc08182490256)) (q (w 0x40e56f82f705e2 0x2cc12182610201 0x1d1a059cadf0206 0x12ac24284970f6e) (w 0x40c54587328207 0x3fc05780b508be 0x14841b240af95ca 0x10f205ac2f105e6))) (q (q (w 0x12e452e41038ba6 0x54a57dc5d3069a 0x1fec3994b03839a 0x3da56fcadf0f76) (w 0x29dc3974b0d80fa 0x1f4e2e987d294ef 0x2c3e17b82f31335 0x2be0578adf14ed)) (q (w 0x170439780b30dfd 0x2be57280af0b7e 0x2992059c31d0835 0xa4c3034a6594c6) (w 0x8ea56fc5590bc2 0x17542d14ae5850a 0x10f2588c2f705ea 0x10b21e2c43b078a)))) (q (q (q (w 0x3c2589c2f505e6 0xe8420d4b1580ee 0x288c20c4b178832 0x2c661a9879e9447) (w 0x1f8a105c20b0595 0x14c21d4b1b8bae 0xe8c2af4b1d886e 0xd561aa8438963f)) (q (w 0x130a590c2a70595 0xe8c30245ef8bde 0x29ac3114b23865a 0xc742694a6b8c3e) (w 0x2c6e2478b1a964b 0x1f6a593c069033d 0x1a040794b2987f2 0x1a062df82f105ea))) (q (q (w 0xd3c21c845701fd 0x39c0068aed0e56 0x2cb6576872a9657 0x2bc3dd8b2b0e65) (w 0x11642298418815f 0x2cae1a8836e88b3 0x2cbe2d285af1639 0x34437f827f1189)) (q (w 0x2c4c3994b318e5e 0x2cc2589c0d701ce 0x16ec07986810172 0x1a405a86e68d03) (w 0x2d6589868100b2 0x107a340c22315c9 0x2cc60688b13863a 0x2c3e39d8b0f0dcd)))))) (q (q (q (q (q (w 0xc7c07b805312a5 0x100405b4b3381a2 0x2cd607280c7045e 0x2c1a59bc9590e29) (w 0xd52583c73f0022 0x14a4587435581ce 0x2ca587c4fb0a46 0x12e426b4b3987fa)) (q (w 0x2bce57987429677 0x2cf61df83c10c49 0x181259fc0d7049d 0xe641ce84170b5e) (w 0x1a0605c86809683 0x93a5a1c07506d9 0x15825a2c2230552 0xffc58e4b4783a2))) (q (q (w 0x2d2e106858c9693 0xdb25a6c4010fa5 0xaec4d04b4f90ce 0x143c40c873b0ba6) (w 0x26943a3834705e6 0xdba4d0caed0e56 0x3241bf806b161e 0x1cdc18e80b3019e)) (q (w 0x2bb439583471342 0x136a4d0c3f90d76 0x26845834b518256 0x268657b847f08fa) (w 0x10e403583bf06d9 0x3941774b5381ce 0x26845794b5581ce 0x2d54067882a95e7)))) (q (q (q (w 0x2bdc1fc85d10876 0x2b8c2eb8747090a 0x2be41b9482b8b76 0x20ac25383cf07c6) (w 0x2bb43958b0f063a 0x1d0c22f8af30e6e 0x2d438a482b9342 0x1cac5aa82ef15d6)) (q (w 0xfe406880b30652 0x2d648b80af166a 0xb4196806b05dd 0x2bc59a80b501f6) (w 0x3441fc8b17122e 0x1c5608a8b36865b 0x10fc5aa87e105dd 0x1c5434c83df0e56))) (q (q (w 0xfe459a832d0962 0x2bdc2558485015e 0x1d0c22f882b0dfe 0x1cc17740af9342) (w 0xd6c21b432d80d2 0x2c5c2418381089a 0x1cbc2df840c8fc3 0xbc417a845f015e)) (q (w 0x684466832c815f 0xf04583482b8292 0x16cc1fd84ef06e2 0x1f1459983170b52) (w 0x1cac39d807d083e 0x2bc35d851509fe 0xbba39dc0d109f6 0x2274116819d0fca))))) (q (q (q (q (w 0x244c12281c5065a 0x52457e882b119a 0x1cbc068873b0e6e 0x1d0c39f86bb13aa) (w 0x2cc439742ef89f6 0x145c4ea872b0e6e 0x2bc17786e70a42 0x2d457b42ef8e86)) (q (w 0xd8c1ef86990e2a 0x2cc439582f305e2 0x16ec4df40b5815e 0xbbc4ea872f016a) (w 0x16ec34040b58e86 0x1d0c05a86ff05df 0x107c18e8ae6816b 0x275439780b5015e))) (q (q (w 0x2bc205acb2d0e86 0x35c128432d8a8a 0x21643fd872e8d03 0xbd413388c50172) (w 0x182c05787bb0e66 0x2d41118b11015e 0x1a6606b8a78816b 0x2d62de832d0169)) (q (w 0x29dc196c0d10ff5 0x1cdc2de80b50dfe 0x2d63dd8733015e 0x1bfa38ac31d1599) (w 0x16fc2e0872f065a 0x1cee3dd8733015e 0x2bb4395871514ed 0x1eec39980b50e76)))) (q (q (q (w 0xffc21d40af815e 0x135c58184d2816b 0x2e442d472b8b66 0x1f9613b82c88e77) (w 0x3e2415c0c91671 0x344122485b80d6 0x26fe1bd84a29343 0x29de0a480c70489)) (q (w 0x54a566c07d01f1 0x1ebc12841cb8396 0x31c066867c95c7 0x10ec1ab8a6e95cf) (w 0x902537c5d30872 0x1fa2575c149045a 0x173c27747e9842a 0x13cc2e9835895db))) (q (q (w 0x174c50c4af189e2 0xacc15c87f29433 0x2bde01c815295e7 0x2202283c5071551) (w 0x1ebc1274aa988da 0x74412f81b495f3 0x2a0a581c6090c0a 0x207a541c5d107fe)) (q (w 0x26bc09f481f8bae 0x195c31f864901c6 0x6fc2fe4b078cb2 0x7dc1e6857c961f) (w 0xa0c587823883ef 0x944024842c879b 0x233433a442d81c6 0x2a72466c06900e6))))))) (q (q (q (q (q (q (w 0xcc42174b0f8922 0x2cb62a389ba9623 0x26224a4c0d31291 0x33433a4b33841a) (w 0x151c4b44b37818e 0x1f125aac6cb1673 0x10aa5abc8fd08be 0x24ac36747d98fb2)) (q (w 0x2d6608e8331069a 0x1b2a599c51d1665 0x145c35f86cf15f6 0x13ec35585210a1a) (w 0x2d6e2db824495f7 0x4745aec0e104a1 0x2d863638b5f823e 0x5b441d8b3715b5))) (q (q (w 0x12e40ce84d702d6 0x4400a867496c7 0xaec3d64b658016 0x2d9e1fc80b28f5b) (w 0x1acc5b4c2a715a9 0x1f40a48b6296d7 0x1afc35586cf0d96 0x146c28e85050a1e)) (q (w 0x2d8e36a811909f6 0x7e4359829105c9 0x2b5414e89891666 0x2724166498996c6) (w 0x99c148845f0d66 0x13142a287dd0c0a 0x2d8c090811b0b7a 0x2b5415d86df0bc2)))) (q (q (q (w 0xb9457587e89667 0x1b2c5b486b30522 0xa744c486ab1666 0x262636a811915aa) (w 0x117c2a282670c15 0xf8c258858f059a 0x100433a4b338422 0x26243158b6a96c7)) (q (w 0x280e25c8a029313 0x1b7c56ac2bb15a9 0x47447449899312 0x19bc1fb48e98242) (w 0x2dae15487a88cdf 0x2db62b184850c49 0x12c25b7c3a30655 0x29143e24b7188ea))) (q (q (w 0xb6c0b5819696e7 0x51c07d824910fa 0x464072867500e6 0x2cdc5b486b30daa) (w 0x291c3474b7586ae 0x10ec07a8485022a 0x2dd45b486b3166e 0xd5c1a686bf0ba6)) (q (w 0x3c408a868e948f 0x278c06b805900c6 0x1acc08f811d04a2 0x1aac57d868f96d2) (w 0xd5c35f8b37148e 0x25841284a47869a 0x2b0a4b0c11f023a 0x291c4b04afb88da))))) (q (q (q (q (w 0x2cdc46649618ba6 0x291e1e48010919b 0x39c0358439100a 0x7c443e8243166e) (w 0x1b5408c84ef09ea 0x16dc5b486b30ba6 0xd344b083ff0b66 0x13ec2918b5496eb)) (q (w 0x1b0c23d811b16ea 0x262436d896107f2 0x1a3c0a486aa96ab 0x1b2c46a80b9048a) (w 0x262436d847b12de 0x1b0c5aa86bf0a36 0x25842db83eb07f2 0xff4496468f96c2))) (q (q (w 0x25861448aea925b 0x524294807d0341 0x2da435989610fd2 0x2afa5aac6d50232) (w 0x18a42428b6187ba 0x262436d88e90dbe 0x16c434786cf0a0a 0x7c459b82450b56)) (q (w 0x2d5435f814902d2 0x233603488cc966f 0x23340cb81ef166d 0x1acc4b087e90292) (w 0x2cde36a811916d2 0x13ac2428361094d 0x11ec36384410826 0x16ac2db86c31206)))) (q (q (q (w 0x14402a80b901a2 0x21f40b98afd0482 0x4744668197166e 0x25843f481490242) (w 0x1b5408c8b690d66 0x1b3c28289890db6 0x4665aa86bf0d1e 0x14344f1805901ed)) (q (w 0x10e21b0c68f0d9e 0x1b0c23d88cd912a 0x384363836101a2 0x29cc06b84eb0662) (w 0x262436d8121023a 0x1b3c08c86ab0a1a 0x111c33741198d1e 0x1b6c2dd8b2c86c3))) (q (q (w 0x46436584ff1312 0x1aba08cc68f0d9e 0x47c11c8119050a 0x46435785c70236) (w 0x1a3e03980fa8cdf 0x2a2a361c31d0839 0x35c07a498988be 0x2cde1ce84d2965b)) (q (w 0x22f2408c2671021 0x16644214b558172 0x12ba505ca0b075e 0x71c2af4b69879e) (w 0x29ce06b8a7296eb 0x24aa5b2c6d516c9 0x1d41b7492b89fe 0x3945a64b778642)))))) (q (q (q (q (q (w 0x20141ff8a46969b 0x39c48687d30872 0x13bc5bb8b4d0cea 0x1b542e984b9069a) (w 0x1b7a33acb5f0d8e 0xefc0088a8311d2 0x1ac21c8371100a 0x1b1c36a80e7069e)) (q (w 0x19d4367850516be 0x23a628288e88dab 0xcc45bb8b630879 0x1414090811d09d6) (w 0x23a436f85d10daa 0x2d7c36386750d9e 0x19d608f811d0d02 0x16403e89e30d55))) (q (q (w 0x127c5b288050d03 0x2d642b18a831066 0x1b2c287811d11ba 0x23a436f85d10cea) (w 0x2d92355cb5f0d8e 0x1f4c21c83ff077e 0x1a041b8880514e6 0x1b3c5af86c7069a)) (q (w 0x19d4365850f0d56 0xe4c20583608ceb 0x129c1b185a30ad6 0x1b7c24283310c26) (w 0x17542f0843b087a 0x408f85a50b5e 0x1b1c36986b70242 0x46435785c116be)))) (q (q (q (w 0x12c2000c3dd0a36 0x4304836188be 0x8f411c826707ba 0x170408d811f14e6) (w 0x1afc000c1190d5e 0xe419546758cea 0x1abc2e089ba8d03 0x16bc47846ab8232)) (q (w 0x1afc29187d30d56 0x47c11c82670002 0x17045af86c70236 0x19d427d81190d5e) (w 0x127c5b2400194e6 0x1f7430f83a5093a 0x13a413385630c12 0x46c08f811d0472))) (q (q (w 0x46435785c10242 0x1b1c2e8867509f6 0x23a436f85e116be 0x19bc36d80010d9e) (w 0x46e05c87d68003 0x47431588b10d65 0x1abc56a86df0002 0x19bc36d40018232)) (q (w 0xbdc25b40018002 0x4763158ade8233 0x237208fc0d115cd 0x13fc502412189fe) (w 0x19be1cd8b40896f 0x1ba233ac4fd1031 0x13fc4f646ab8b96 0x1ace009892c8d5f))))) (q (q (q (q (w 0x1ffa35bc5c7103d 0x3444a946bf8c56 0x1b2e2e288808d8f 0x21322aac5350aa9) (w 0x164c43f46cf8b92 0x1b4e2e88a6c8b27 0x1af236ac0371571 0x170c4f346bd8b96)) (q (w 0x1b7e2e287988db7 0x29622a9c1b70aa5 0x173c50b46e98412 0x13cc2d384f68f33) (w 0x13de1178a7689e7 0x23123ffc3fd1471 0xe3c36d48198b82 0x11de23b86de8db7))) (q (q (w 0x296a2a9c5c30aa5 0x1dd236fc36f006e 0x236240fc50d0a2e 0x4cc3eb484d8152) (w 0x22064828ab090ff 0x95c05389e9106d 0x5fc11e823903b2 0x584111884b04a2)) (q (w 0x6e411c40a78002 0x58411180a702fe 0x29c00d823c814f 0x29e0c080af0446) (w 0x2aea41bc13b0479 0x58412848c58002 0x18fc2b6865891b3 0x166c11382250c26)))) (q (q (q (w 0x42a584c1047a 0x95c12c824c844f 0x76443b84e884b3 0x1a417e48e983b6) (w 0x48c2db802b0e5a 0x12d419b84e691e3 0x24b63bc8a14920b 0x254e07380e50d11)) (q (w 0x29524ddc5490985 0x279e20c89e381a6 0x27b62e883ff0881 0x23141ba84670819) (w 0x15ca50ac0010c82 0x6dc0a04a1783c2 0x291e0668a9e9473 0x295607280c701e9))) (q (q (w 0x55606881551341 0x65c43e816b0fc1 0x288c16d8387124a 0x2407d8ad901ee) (w 0xa442d58073000a 0x10fc06881470492 0x21ca3f0c9490b6e 0x7c40cb494988ea)) (q (w 0xbe4241841c94db 0x1dca539c379070a 0x29ca53bc4970922 0x23c609180d111e2) (w 0x12aa54fc45f10b9 0xaec40e4ab194ee 0x126e070849b103b 0x1d0255cc169032d))))))))) (q (q (q (q (q (q (q (q (w 0x13dc3ff47419082 0x67c59388f09083 0x23c60a482910fc2 0x2aee16d818f01f5) (w 0x67c478807d0ffd 0x23c60688abb0292 0x6d255dc35d14bd 0xe1c03487e91572)) (q (w 0x16dc1178a2314e6 0xa3c1488289024e 0x1f840688249048a 0x29ce17e8a729573) (w 0xe040da816b1575 0x1ffc0728a23070e 0xa441448a7307fa 0x50c0a481230fc2))) (q (q (w 0x14407d81150316 0x34455c818901ee 0x2b6c48b893e9577 0x3dc0288abb0486) (w 0x62655c80d10312 0x1da249fca8b0ee1 0x24fe49f8b391516 0x288c1c3881b09f6)) (q (w 0x5243e2845f0256 0xbe403480f701ce 0x90c11785b70836 0x34455c81230fc2) (w 0x206c4eb8ab09037 0x1a407b855f01ce 0x106c3e282f908be 0x90c2db822f162e)))) (q (q (q (w 0x52409187e101a2 0x29da40dcab90286 0x16bc2d484850c46 0x10ac23a87709563) (w 0x117c3e283eb1562 0xa4409580e7127e 0xb7c16884fb0292 0x64c07b80d701f6)) (q (w 0x2ae40c4881b11e2 0x39449f4ab181a2 0x2ac43638a7308be 0x23c427d819301ee) (w 0x5240c4881b0522 0x1f8455c81230256 0x14fc46b418981a2 0x1a720c9c5cf09f2))) (q (q (w 0xf741f187550436 0x2c00a80168fc3 0x20d240dc6a50022 0x153420784130612) (w 0x129a46bc0010be6 0x1632223c4470896 0x1552478c1d703c2 0x24fe2c4858d0376)) (q (w 0x10e21fbc44b07ed 0x10e2539c05100aa 0x1fca558c04b009e 0x131c26283950a96) (w 0x12643094ab98002 0x1eac30a4abb8bba 0x12bc1c784aa95ab 0x239600088e495bf))))) (q (q (q (q (w 0x18ca38bc0010e2d 0x400146338002 0x18de00086368007 0x190241ac0011069) (w 0x431c46418002 0x18fe000863e8c73 0x196a32cc0010cb1 0x432b465b8002)) (q (w 0x18f6000863c8caf 0x27ba0d1c0010345 0x43f949ef8002 0x28ae0008a2a8fe7) (w 0x2bca333c0010ccd 0x45834ae78002 0x2bce22684a08003 0x59a583c3d10fe5))) (q (q (w 0x128a593c63f0ca2 0x148c5014b39889a 0x2d0631f86589407 0x2d663b481330ddd) (w 0x65a5afc077032d 0xf7c3534b6382b2 0x18cc3224b658eae 0x4fc31f864a8c8b)) (q (w 0x2de61ee858c96ef 0xdd25bdc06901f1 0x167c2744b7d8c82 0x8f25bfc16104a2) (w 0xe6c1b64b818266 0x2c5c56c80291707 0x4944374b85862e 0x29cc55887ca90df)))) (q (q (q (w 0x845bb4b8781ce 0xa5a5bbc2390476 0x8e25c4c1a5035a 0x13d25c5c5c10272) (w 0x2e362e9816d06ae 0x12c420783d11069 0x19ca5c7c3030612 0x228a5c8c48d090e)) (q (w 0x21a451c47b018a 0x174452441d383a6 0x26c600589b11727 0x107a5cac30316f9) (w 0x9925cbc31f019e 0x181a132c5ad0b6a 0x13525ccc53d0a86 0x14f41be84d30d02))) (q (q (w 0x35c07c46818a82 0x11b430687889737 0x2c925cec53d08be 0x2e7e2a0853d0a46) (w 0xd625d0c29d0f65 0xa1440c4ba3809e 0x35c17780f4974b 0xb5414e8223049e)) (q (w 0xb5c1678b990f12 0x2ea628d8754974f 0x2eae2878779173e 0x27cc0f0863d0cc1) (w 0x163c2c5801f0816 0x213c0c286bd0992 0x1ce4141827112d2 0x102e09985c10a8e)))))) (q (q (q (q (q (w 0x35c0bc811b01e1 0x164111824f1096 0x13262db890e8237 0x34455b824315b6) (w 0x14fc0c88b04909f 0x15427741918a82 0x64455a8b0589e2 0x16dc117841b1426)) (q (w 0x6a412482430b56 0x2c120c8c5410a7e 0x213a55ac5410a7e 0x2e9c38782cf05aa) (w 0x5fc0958240960b 0x7e40ac818d0dee 0x16e25d6c4fb0e1e 0x2eb427c8357080a))) (q (q (w 0x14fc2a1800d156a 0x197a202c541070e 0x259412185b9015a 0x240a056c5410a86) (w 0x101405649658172 0x2e9c38782cf160a 0x19cc3358342815b 0x1dbc4b28788880b)) (q (w 0x2b42e986070486 0xb3c16b853d0a86 0x2c143b18ba70e1e 0x6bc30782c2815b) (w 0x1fbc27c42c38366 0x1fbe2a0853f06ae 0x12143f78aaf0edd 0x1d8c14e82c31492)))) (q (q (q (w 0x16ac16b8221160a 0x240454742c3815a 0xb0c32f82cf0fdf 0x2e9c38780ad045e) (w 0x25943b140ad85aa 0x58412642c381a2 0x90c058865e92cb 0x1fbc1618ab701ea)) (q (w 0xb3c16b8b990f12 0x5840c142d785aa 0x1a437b88811493 0x39c07c805900d6) (w 0xb5c5178a550cbe 0xe0c1be81f90fde 0x1e0416782d5070e 0x88c4b240ad815a))) (q (q (w 0xb5e5cc8788859f 0x1c3a3f7c0b915c9 0x3ea056c0ad174e 0x2c92054c0f90152) (w 0x1d8a440c5410a7a 0x125c25349659582 0x3e4073865e951f 0x1ff45178aaf8152)) (q (w 0x1641c3838306fa 0x314124870e8ffb 0xc843b187fd0172 0xc0426e852f063a) (w 0x60c09584d509b2 0x14242a0853d02fe 0x1de40fc81610dee 0x1ff617082dd0dee))))) (q (q (q (q (w 0x26f62b285d71379 0x188431285d10941 0x14fc2a189bd0f1a 0x18124dec3870706) (w 0x150c4de87890902 0x26f629e838706fa 0x26f255ac0c51031 0x14ba3fec7fd015a)) (q (w 0x14f426a84d9063a 0x142453449bd8a82 0x7e43fe89bd0256 0x1ff637b877909ba) (w 0x236a534c54f0fe5 0x1c3c12082450586 0x7e40bf812b0266 0xcc44954ae5835e))) (q (q (w 0x2c16064865e9257 0x17443b7816115c9 0x1bdc28186210b56 0x1ff42a1853f015a) (w 0x164198837095cb 0x1f840b0818309d6 0x6cc36c858f079e 0x13742968503096a)) (q (w 0x18ac3c48547097a 0x7e437b87fd15ca 0x3ec0678aae95cb 0x58415d8252964b) (w 0x29225d6c0d7174f 0xb5a5d7c6f700b2 0xb6c24b84ab08ea 0x7e45d780f905c2)))) (q (q (q (w 0x1e343fe8503175a 0x55216bc6f715ca 0x2a743aa4155887e 0x206405c88b5087f) (w 0x1214303826705b6 0xb5c29e862b0c4a 0x1ff62a1853f015a 0x1e24572c5471541)) (q (w 0x87440d81f90ffa 0xb5c1be83870706 0xf8c4b24bad8a0a 0xe0c10e881b0312) (w 0x1c3c16b837d070e 0x18ac5cc4965975a 0x2e660d7878911b6 0x1d54440c5291101))) (q (q (w 0x1e5e3cb87a30ec6 0x1744242876f01c2 0x14fc3bc86210c4a 0x2ddc3874bad8a86) (w 0x1d8c3f981890452 0x38c23684630be6 0x14cc3cb84a701ba 0x16ec3bc81750e7e)) (q (w 0x153c2b485670922 0xf8c2c787c90a9a 0xdf41c383831036 0x1f43988aae8f2f) (w 0x121454e87550a52 0x14fc2a185d10c52 0x1cc43cb876e8e63 0x2eb417083e90ef2))))))) (q (q (q (q (q (q (w 0xdf41c1821d03f2 0x2594056850505ae 0x2e643fe870e8e63 0x1f22398c7310f12) (w 0x2e440c479787c6 0x1e5a4b2c8b50ffb 0xe0c10e881b03f2 0x1e342b2837d070e)) (q (w 0x188216bc2d70e62 0x1b643f047318b9e 0xdc19547978366 0x14f41be824909b2) (w 0x14f4269432b8a82 0xb6c5ce47e18a82 0x103405c80fb05c2 0x1f43f083010822))) (q (q (w 0x1e045cf87630b7e 0x13543bc4b9985ae 0x14f40c2812b0266 0x2bdc2694b9d8a82) (w 0x150429e81a909aa 0x2eb624d878c95ef 0x2c043b784f10b9e 0x2e641f6876e975f)) (q (w 0x1de437b87631602 0x143c28e8bab0eaa 0x150416b87810a36 0xfb43b14bab8a7e) (w 0x2c045cf8b990ede 0xb5c3c085410a7e 0x13cc0c384d49733 0x1d541f083630662)))) (q (q (q (w 0x14fc3f083011732 0xb5c3c085410a7a 0xe1c1c1821d1036 0x3843b7418786fa) (w 0x1f8611182510ba6 0x89c3b180b91181 0x184402d805f0602 0x1e341b38363110a)) (q (w 0x13bc54d833106b2 0x5b4111824d0fc2 0x2b439f853302b2 0x150416b87810b82) (w 0x151c3c4858d0a7e 0x206c3aa83e10b1e 0x61c49681f9043a 0xe0c1be83871756))) (q (q (w 0x140ab819c80bf 0x17c2798af1009e 0x15041c1853f0352 0x2eac0c382d70f02) (w 0x15045d7405f846a 0x88c5ae41878a7e 0x1dbc0c38159044f 0xb5c3c0805f1602)) (q (w 0x20a202fc53f0a82 0x2bdc496887f0172 0x1bdc10f8115173a 0x6a40fc8bab00be) (w 0xe1c1c1837d035e 0x1645cd405f846a 0x88c27d818304a2 0x45415d811a830f))))) (q (q (q (q (w 0x6bc0d486f7043e 0x20a606b89788237 0x3e24bcc33110e1 0xd9257bc2231052) (w 0xfdc1a286730606 0x15ac2d184250896 0x28842ef824f0c2e 0x1e9c08c866d0566)) (q (w 0x18e431f86410006 0x19c037865e8007 0x1d5400180a515ee 0x4b409887790a46) (w 0x57c08d81850266 0x14cc0fc85c1030e 0x13ec16b87810e7e 0x1bdc10f81150446))) (q (q (w 0xe0d781a900be 0x12f4205835f0a61 0x1ff4078411b89f6 0x163c25380590be6) (w 0x1d54544879710e2 0x1e2408d87790a46 0x64c54d84850662 0xc3c685cf0c52)) (q (w 0x6a40fc821f022a 0x6bc36c853f0a86 0x2b42a085330366 0x17c27d82d70f02) (w 0xa143c440038dee 0x87c08a81868237 0x7e437b800302b2 0xe02f81af0352)))) (q (q (q (w 0xd8c05c84c10479 0x13e406b833101e2 0x150429f87e104a2 0x41c25341878446) (w 0x3c406b824f0c22 0x17043eb82390172 0x37421543658446 0x1dbc1fa849907ef)) (q (w 0x19342e986370caa 0x16c198816709f2 0x4ec26083691106 0x15b42b5818706ca) (w 0x1cfc2a085330a7e 0x15241f085c10f02 0x61e2e78a9a80b7 0xb8416d83610c19))) (q (q (w 0x6340ba853d00b6 0x61c3c6858d032a 0xf842c785470f12 0x87440d85270eaa) (w 0x149449681f909f6 0xdf41c3805f0006 0x2b416b87810706 0x128431440038a7e)) (q (w 0x150c24d878d0b9e 0x10841c383830a7e 0x31c066865e80b7 0x2b402d876e80bf) (w 0x65616b878100b7 0x45407280c701e1 0x14940a8821f05f6 0xc1c3bc868109b2)))))) (q (q (q (q (q (w 0xd9c1b180590602 0x1b640d484070f2e 0xcc42a0853d035e 0x1d5428d80030e1e) (w 0xb5c3c08195069a 0xd96398878c843f 0x99c46d82dd11fa 0x47c196819108be)) (q (w 0xc387821f0ec6 0x2b40d7853f0a86 0x64616b8781032a 0x1e040c8835700b5) (w 0x1440b8405b85ae 0x5c40288a968323 0x14fc27c84ef031a 0xb5c3c08541035e))) (q (q (w 0xc38780d100b6 0x99c5ab88da832b 0x16ac2e782430f1a 0x1c3c06881950b52) (w 0xb5c3c081af0006 0x99c46f88da832b 0x102e3058788843f 0x2e4207890308be)) (q (w 0x16fc1f6821f0486 0x173c2e9878d0ede 0x14f40d785430b56 0x1e24240860a884b) (w 0x14f41c3837d0a86 0xcac18387788897 0x104c1f587d30eaa 0xb0c23d88d50ede)))) (q (q (q (w 0x6bc0b880510896 0x7e427d817f0256 0x564277818d0dee 0x6543b1842509f2) (w 0x150429f82d70f02 0xc38780b900b6 0xb7410f83648587 0x2b40d785430586)) (q (w 0x14fc001870f0b7e 0x6543b182d70f02 0x3c416d8248815b 0x1bdc0bf812b015a) (w 0x5c4028804d09f6 0x13e42778159031a 0x14fc001870f084a 0x1e040fc8541035e))) (q (q (w 0x6543b1805b05ae 0x39406480f68007 0x16e070842e809b 0x2ae01b80ab05f5) (w 0x6bc3bc87df09a9 0x2b62a0853d0366 0x2a720b8c88f0499 0x7e4590418d890a)) (q (w 0x2c12001c0030e4a 0x9d45c54195819e 0xb5e110873c8587 0xb760de81c10989) (w 0xd9613482750cb5 0x192212c07906e1 0x38c47340658c8a 0x192432b4499867e))))) (q (q (q (q (w 0x17d209ec13d0c6f 0x1a1a233c5d908ce 0x15a43f946458cb6 0x1a1e2478a9c8cdb) (w 0x291c32f8067155d 0x1fca398c11514aa 0x3e23cbc54b0a92 0xc0447c47df80ce)) (q (w 0x206e09584d88fc3 0x8e2447c46d12dd 0x18fc5154225844a 0x4d418784c691bf) (w 0xc141cb84b0861f 0x57c31c48e787b2 0x11142fa48f98cae 0x9c42fb49038bb2))) (q (q (w 0x2c043c045f78bb6 0x150429f84fb0a0a 0x16340dd8588925b 0x28ae23584b092df) (w 0x1932523c4970f19 0xe3c2c441a38346 0x59a326c54d0bea 0xa8c32c4a898346)) (q (w 0x23bc3d442a3855a 0xcdc3c042ad8aca 0x19c07947a986ce 0x2a5e016841e91df) (w 0x2abe2dd87ab0bf1 0x1a92405c20d1015 0x165c2744af787be 0x2d5e2b288d3160b)))) (q (q (q (w 0x5641258b110325 0x15040d986d90352 0x3843d7873c8497 0x2d763928b118922) (w 0x93c0b0824b0f01 0x12440708ae30f5e 0x2ab25c5cbad0497 0x6243b18aad81c2)) (q (w 0x1c3c5ae8b8b0dee 0x2e2e071863896bb 0x92e5d6824b0ded 0x1ea25ccc0e115c5) (w 0x1a943aa819307c6 0x16403b807d1746 0x6a45cc8159032e 0x15041c181b30db2))) (q (q (w 0x92c5d684210006 0x170411182390256 0x1284312424b96ba 0x1b661c383830a7e) (w 0x18ac3c482850495 0x2c443928ba10db2 0x92e5ae8bad0842 0x92a24cc1650931)) (q (w 0x33c07b424b8922 0x1ea63c887248db3 0x1dbc43287310d49 0x45441347318496) (w 0xf741f187550d4a 0x13e25aec0b9095e 0x17443148781086a 0x20a4128878d02c2)))))))) (q (q (q (q (q (q (q (w 0x14fc2a180d70322 0x64637b8541035e 0x1c3c111881916ba 0x1dbc3d4829d0e62) (w 0x1cc43d448298496 0x1a9408a8b148e63 0x12bc586875507be 0x1cc0cb4b158172)) (q (w 0x394128865f02b2 0x2c5400180d701ce 0x88c40c82390256 0x1ea4414824b0ede) (w 0x1ea6398870f0b82 0x1e042e9897909f1 0x150429f815902c2 0x1d52414c24b0ede))) (q (q (w 0x13e4198834d115e 0x5643c081790ba6 0x88c42582cf0472 0x92c3b785410a7e) (w 0x1c3c37b87a90b82 0x2c3421f48af8e62 0x1cc438788190172 0x35c3d8443f915e)) (q (w 0x1cc438787a9087e 0x1e042e9898a887f 0x150429f815902c2 0x1d8c522832c8a83) (w 0x1cc6125876f1126 0x117c56147a98e1e 0x9dc21f48af8c16 0x102a3d4c7250f52)))) (q (q (q (w 0x150c240840b850a 0x99c29e838706fa 0x1cc4387840712f3 0x11bc253498b887e) (w 0x1de25aec3dd162b 0x33c43f8153137a 0x1bdc38781a90172 0x4cc25a80a68353)) (q (w 0x6a40598779014f 0x14cc3e987810a82 0x262c3b183f90b82 0x1c3c37b824b0ede) (w 0x150c45741a98e62 0x46e3aa811b0a7a 0x1c3c21f82670352 0xa740c841a98e62))) (q (q (w 0x88c0c8c0d7049e 0x1c3c125876f0352 0x174425141a98e62 0x23c1a78b87087a) (w 0x2c345668195022a 0xfe41c38383035e 0x1dbc44987630236 0x1c3c21f82670496)) (q (w 0x46e3d481a90e62 0x106c54e831f0ea9 0x262c3b183f9032a 0x46c07380e50cbe) (w 0x1e0208dc24b0ede 0xcc41a6859f09d6 0x1dbc2a08439049a 0x6a608d84850496))))) (q (q (q (q (w 0x60221fc3070f99 0x5ec16545419052 0xa9c0d487551052 0x17403088de8e63) (w 0x6040bf82290456 0x9240958731049a 0x6a43aa873f0a66 0x2e3c2094731854e)) (q (w 0x17c01e846f0f03 0x1d5457787310172 0x14cc38782a70352 0x1c942df86f70e7e) (w 0x12c2392c7251616 0x273a398c11515ee 0x92c3b7853f0a86 0x291c29fc11b090a))) (q (q (w 0x197a3e6c11b0f53 0x1e023fac05f0fea 0x11bc2df873f0a66 0x3c402c85408f03) (w 0x1fd401e87810172 0x1de4195812b02a2 0x1cc4203844b111e 0x1f3414e81a90eaa)) (q (w 0x2e4c3c641a988de 0x1f340d4821f05a6 0x1214125876f035e 0x1c942df86f70236) (w 0x3144bc823a8353 0x16fc0d4870f0446 0x1edc52341a9880e 0x6a410fc76307f2)))) (q (q (q (w 0x46c242824b0ede 0x6bc16087a88353 0xdb20d9c11b0366 0xc045c78755069e) (w 0x17c209803d00d2 0x1dbc39f85330172 0x1d5202fc5bf0496 0xf3c02f8b0d07ba)) (q (w 0x17e23781a90962 0x102a0d4c1591095 0x150c111823b04ce 0xdf424085bf0a7a) (w 0x1c3c0628387080e 0x92c3b7821f00be 0x19ca02fc11b090a 0x17d411586390a9a))) (q (q (w 0x94c3d5819102be 0x35c39f85330dee 0xa7400c84950916 0x1e242dd846d0a7e) (w 0x26c40d9878d0c56 0x197c08d8485092e 0x1dbc02f80e701ca 0xe1c1be83830496)) (q (w 0xf8c05086a48323 0x64403984b1079e 0x6bc048800308da 0x18ac3c4853f05b2) (w 0x39432f84851362 0xe1c1be838301ce 0x6cc08d84970f1a 0xe125876f00be)))))) (q (q (q (q (q (w 0x2c940168483083d 0xb640018763032a 0x1e344d8853f0c56 0x3940d9865f092e) (w 0x46c242805f01ce 0xe0c1be824b0ede 0x143c0564003870e 0x24628e800280bf)) (q (w 0x1bdc00184fb00bd 0x2164387405f8122 0x17e3b7805f07da 0x1de2056c92d0005) (w 0x2b43aa85150d02 0x101c00184fb00be 0x2204287877880bf 0x1bdc001805f0ec6))) (q (q (w 0xe0018ba90122 0x17e338812f0cb1 0xd0c02180490305 0xeec1d8858c8123) (w 0x46e13d82a2815b 0x19020c8c0250309 0xe5c206419581c6 0x7e417441af861a)) (q (w 0x292451c81808367 0x1ac341418182c2 0x92e26f85a2843f 0x261a195ca4109e5) (w 0x7c0c84343841a 0x27ec2a28a1c8323 0x6c506437d8c1a 0x6c01081848707)))) (q (q (q (w 0x14ec29c85a28037 0xebc1db8588870f 0xad62ef82b4872f 0x4cc111812d0f4d) (w 0x102e0dc817e87db 0xccc19b86710231 0x81c0ff86568233 0x89613882248897)) (q (w 0x9c615082ab0cad 0x79a26fc2031331 0x96c2d1453383be 0x166c2fa425b849a) (w 0x136401881ca8a7b 0x14fe02c81828397 0x15060968281046d 0x150e09980c50fad))) (q (q (w 0x168e18986630895 0xb2a276c16109d9 0x16b4269411b8236 0x15662ac81528cbf) (w 0x206a340c20d0b1d 0xc3cd46a58a8a 0x6d600181b48def 0x20e235fc0030d7d)) (q (w 0xc43e470f8006 0x1ae600186b88e4b 0x24d2398c0031011 0xc41d473f8006) (w 0x2e001800a8eab 0x200a3b1c003119d 0xc10d476f8006 0x4600180108437))))) (q (q (q (q (w 0x289200ac0030029 0xc58147798006 0x1e2600187e88f03 0x96a001c00310dd) (w 0x271c3c3425b8452 0x5060df81408f1b 0x272a3cdc2211091 0x2c34d47a78bb6)) (q (w 0x1eae15286588f53 0x1a140b08a17127d 0x17f23e6c7870ce2 0x1fa62a3896911c2) (w 0x1a0a3fac2b10fe5 0x149c1b54803802a 0x206e2df87e89013 0xbac176828f0ded))) (q (q (w 0x1c9437b82e69053 0x20a641482150432 0x1ea600a80110f51 0xb9c17682190ded) (w 0x49c09182449073 0x1afc11687889077 0xa4452582490486 0x2c00a86768d7f)) (q (w 0x1bdc3c482ea9093 0x18ac41c82930516 0x21be13c85fc9073 0x2cea43ec59b0471) (w 0x4440148818a4a 0x9d432c48038016 0x21f42fc48af84d2 0x233e2b1862490fb)))) (q (q (q (w 0x1fca46fcaa50d29 0x191c09f48e18542 0x225c1e484a0925b 0x13dc00b493592ea) (w 0x1a403b80730d46 0x262e1f4836c92f3 0x21221cac3950625 0x15a42c648498022)) (q (w 0xa9410082ca9333 0x26f62df86349363 0x258429487890341 0x1a40cb49cb8292) (w 0x205c38549fb82d2 0x285e1848b94941b 0xe1a1c7c38f06c5 0xc6c1b643878446))) (q (q (w 0x289625984f4943b 0x6d251cc1451119 0x1d545758911111a 0x22360ce81a103d2) (w 0x24460a4807d0a52 0x290603980690d05 0x92414682911281 0x2232146c2450b56)) (q (w 0x59a446c149101e 0x6dc2c5494191e2 0x135401b8b6e948f 0x58c2744a4989ae) (w 0x153453445698ad2 0x2bde2e2840c94d3 0x2c9a581c5971571 0x11342404b2591e2))))))) (q (q (q (q (q (q (w 0x2dbe1a580109677 0x1fca0b9c1e902e5 0x4e43f94b8784e6 0xcfc19e8b7c971f) (w 0x2df60b28b40867f 0x18123d5c29f0f55 0x197e2ab83190cbe 0xfb25c9c5810f81)) (q (w 0xf7c48d43ed8262 0x2e6e08e86f6972b 0xf244ba4b9d8c46 0xcfa4bac5e10c42) (w 0x10aa421c8431576 0x4e40d14b9f81c2 0xbc450b41a382ce 0x8dc40886bc942f))) (q (q (w 0x2e860f8857c9023 0x54a570c5cd15c1 0x15ac58141538392 0xad430c86170ada) (w 0x2c0e1ea84a68393 0x1566269855909ad 0x2a625d1c05109e9 0x14743754a998a3a)) (q (w 0x203c3c4819e9753 0x2eb628e86f29757 0x61a5d7c51d0df5 0x1f44074bb18aee) (w 0x1474371480f8d82 0xc840a588809767 0x1f40018baa9103 0xa4c37b8bb0976b)))) (q (q (q (w 0x4433d4bb18e7e 0x1dd25dbc0150016 0xc644224bb98a0a 0x1b9435a8910908b) (w 0x27ae28189ea9223 0x8e25ddc57d112d 0xe743a44bbd87da 0x2eee4ba8bba977f)) (q (w 0x181214bc25f052d 0x8044574bbf977e 0x19b62b3866c915f 0x74a5e0c12d0471) (w 0x12744f641d38752 0x280e2e98a0293db 0xd0a428c5bb10a1 0xbd441a43438a3a))) (q (q (w 0x20de2e58836906b 0x2942462c2f11189 0x2bc0324a518ba6 0xc3e2e4830e80cb) (w 0x2a1247bc5c311ed 0x171c4374a858b8e 0x2ed62938bb490df 0x2aa25e1c49710c9)) (q (w 0x171c1e64aa98b8a 0x21a62e68868879b 0x20fa451c5c71145 0xbcc20242f185e2) (w 0x46617b8118880b 0x1e5a17bc53514d1 0xbcc19f47978a6a 0x19b629b866c867f))))) (q (q (q (q (w 0x23a241fc5bb0bf1 0x17240d748e982c6 0x27be2e489ee835f 0x2ae23f4c5bd0fd1) (w 0x17c446b4a6993be 0x235e41a8a148be3 0x24123e6c7430f99 0xa1445145018a02)) (q (w 0x46629c81189147 0x1fa21c3c5c1070d 0x14d42f845398a1e 0x1fa62e288d68be3) (w 0x235e3038b7505d9 0x1f72482c3a10c09 0x19142b949a39346 0x28560fc8b628c8b))) (q (q (w 0x2ae610482010cb5 0x207c37884ff0de5 0x2d8e28d8ba8903f 0xbea157c2af0c31) (w 0x13fc3c24b7586a2 0x13fc3684ba98efa 0x143c5dc4bc58d9a 0x2f1e282870a9773)) (q (w 0x1d42519c3131465 0x4cc4084bc98a0a 0x11f423f88489023 0x2f365d887c29797) (w 0x1dba5e7c035083d 0x1ed2174c2e9042e 0x28b23a2c5e10e8a 0x22bc165476f83f6)))) (q (q (q (w 0x145c35e48af8592 0x20b25e8c545145b 0x13625e9c4b90a46 0x163a5eac5570646) (w 0x6d25ebc1bf036e 0x82415141eb83d6 0x12e40a5889c97b3 0x9ac13d86588297)) (q (w 0xb245ec82cc97b7 0x9bc140865897b3 0x172e2e58b8097bb 0x38c1288049085d) (w 0x2f7e28d85889703 0xe24008801505f1 0x25f0c3290646 0x46a000c133025a))) (q (q (w 0x208dcbd9041a 0x22fa000c0af0446 0xdec25048bf83ca 0x11fc3d44be386ee) (w 0xfd41fb4be588fa 0xfde23987f287eb 0x2f9e10682110d25 0x425f4c0bb0c7d)) (q (w 0x26ba1ccc3990782 0x230c4ae49af81c6 0x257a5f5c1331187 0x20443808bed8172) (w 0x1c045aa823697df 0x30431f4b558266 0x5525f8cbdd0176 0x20da0aac5a90b56)))))) (q (q (q (q (q (w 0xcfe19f88378182 0x105a5f9c47d0e91 0x2a225fac47d07f6 0x23625fbcb81056e) (w 0x2fb43554bf98446 0x2fee1f186a297db 0x1ed43a483a3083d 0xc043554bfd8bc2)) (q (w 0x30062d7841697ff 0x90a40ec0e11039 0x257c1be4c0381a2 0x49c148824086fb) (w 0x584113495f8246 0x2ff60688bfc844f 0x2a6a602c2f9082d 0x199c2d485010ac6))) (q (q (w 0x126405c80bb083a 0x12d42618aad1032 0x199e28d8bc88a03 0x14fa5e4c5a90839) (w 0xe2417e453f83f2 0x29e0b080a6980f 0x1bea604c13313be 0x11cc2584c0b9002)) (q (w 0x230a607c3d9181b 0x18243da82670a8a 0x482461c5e10266 0x4862de89eb02ee) (w 0x12d435783b5171d 0xfd41598bbc8d5f 0xfb24f5c223135e 0x27ac11c89af13fe)))) (q (q (q (w 0x27ae4fe822307ea 0x27e04f81cf004d 0x1bdc5e685010de5 0x1ab437286fb0dc6) (w 0x255454c82670de2 0x157c1d1838b0a8a 0x2e45e4450183a2 0x1bdc40c8a9b13ff)) (q (w 0x272461c8c30e3e 0xf74499874f00f2 0x7dc0f685890b16 0x230c39f8bcd0ac6) (w 0x2fac366871f0efa 0xe742a28a9904ce 0x7442af83a30752 0xea62d48416813b))) (q (q (w 0x1ac437e86f71536 0x4842c548c38e26 0x2f3438588c30ac6 0x1c2437e86b10e26) (w 0x255454c8501013a 0x7442af83a30a8a 0x74613389ea813b 0x272280caff091e)) (q (w 0x2fbc389409d8936 0xd62461c77d0df6 0x14c427884ef02de 0x1cfc379816f8fb6) (w 0x1ab4372884911a6 0x5bc39f43598842 0x1bf43d486b11286 0x184c2b1835903a2))))) (q (q (q (q (w 0x178c461848f15fe 0x16942d685af0baa 0x255404e87b50c0a 0x27654c82670842) (w 0xa4424d8bfd0e51 0x454013409d813a 0xf3c013c21b011a 0xddc43284af0d26)) (q (w 0x1b94149873f0d5a 0x1a52046c48f0d5a 0xf8c149873f004e 0x12bc37e86b1079e) (w 0x123c04689550a02 0x178413385af1186 0x2a641bb87490bca 0xa4424d8728804f))) (q (q (w 0xddc3a485e1004e 0x22543124027813a 0x12aa046c2bf0af2 0x2f2c39f808d1156) (w 0x117c21086ad0dca 0x9e4c48026811b 0xba204ec9890f85 0x2194349416f822a)) (q (w 0x185c14e86ad02de 0x22ac37d86090baa 0x22ac5228421013a 0x74621086e5013a) (w 0x1c4a174cbed1021 0x16bc2d882e91806 0x1834304877d0a8a 0x2a640e889890f86)))) (q (q (q (w 0x17844c4860886b3 0xd661ac87290a03 0x1b34432816f0d45 0x5bc34a45a5891e) (w 0x169417486b110ca 0xa742d7860d0a8a 0x17542478a990c2e 0x18242d88c030c12)) (q (w 0x5be013835903a2 0x5bc22f848f0955 0xdf20b7c02706b2 0x16bc17486fd01a2) (w 0x16f430686090a8a 0x123c0b78a450e3e 0x2a6401381d106b2 0xfac490836c804f))) (q (q (w 0xe8c0b7c7db00f2 0x17843da86eb0e92 0xb3437d8a9d17ce 0x1eaa0e8c4af079e) (w 0x1d241c582e98ce2 0x8242f0848d090e 0x1b9c37a86fb03a2 0x74616482cd041a)) (q (w 0xd661ea846511c1 0x2624013826703a1 0x161455d867083a3 0x2b7c50582cd17b2) (w 0x123c4fe8aff095e 0x746013826703a2 0x117c30485d50fc5 0x140437d88ab0956)))))))))) (q (q (q (q (q (w 0x19c45ed437d8842 0x162c3a381e508ca 0x183430485450bc2 0x12bc56f845f07aa) (w 0xb2c16683430956 0x7942c545a5841a 0x2a6424885a48bcb 0x264433845a586fa)) (q (w 0x12bc5058adf0236 0x123c4fe8aff06fa 0x9e01381d10b4a 0x225c2d488a91031) (w 0x107405c82368237 0x212410983fb036e 0x46c2b185790b16 0x1bac4be831d0cba))) (q (q (w 0x12bc54e846507c6 0x2e6c37a86e70956 0x15140ea86e50d5a 0x2dda08dc7b50aae) (w 0x158c11c80bb148e 0x189411188190932 0x1ed42a2811b090a 0x1bcc2e08505011a)) (q (w 0xa445cd8bb10dc6 0x1ab437286fb0e7e 0x23613384bd0dce 0x20644d780c10c81) (w 0x225a08dc3f50446 0xfac36141d18752 0x2e44be83870ea6 0x46e3dd88190236)))) (q (q (q (w 0x84e17982f50851 0x12bc54e82670235 0x27a179c4ab08ca 0x86c0e881f7022a) (w 0xa2c18e8b9b1762 0x1bf438186b10d2a 0xf8c1e78a9d05e6 0x27e3da8557095e)) (q (w 0x27c1488b310e31 0x119408d409f953a 0x27c39482910e26 0x99c25584af153a) (w 0x2624013808d0922 0x27e03c836c811b 0x182208dc08d0a01 0x117c18e81d19802))) (q (q (w 0x124454e84ab0eb2 0x9c046811b03ef 0x1960208064811b 0x6140bf80c10176) (w 0x1fcc09682070a82 0x2b7c4fe8aff1322 0x147415a84af1416 0x46e2478865153a)) (q (w 0x26a2046c49b0119 0x2fd41b6867f0696 0x1e4415816f172e 0xbce34b8719063a) (w 0xc74255845f03a1 0x7462478a9d0dd6 0x163a17ac4c91805 0x5845ab437d841e))))) (q (w 0xea652586b0870f 0x19dc1b6834b1091 0x2e5c03c816f17ea 0x117c1e7831d1056) (w 0x2a7425584af0dd6 0xb345f384910933 0x2614133808d004e 0x264c267011a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150150837085292667578302660231172),(1,1040433780048076967),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,468400752277233669),(19,9445872501803636293719),(38,118211795378312),(45,6308945990),(47,17614319690372888063741565640026431525),(50,2656506796896321347588),(56,923348437818286213),(70,9445872493554278522944),(72,807168341448865030987638505513),(78,1148557006153941079),(79,936859236700815505),(83,35062759946998865365213225),(84,10738622600),(85,7342691439533838475398),(86,57180980633648),(87,67),(89,1031441426750709908),(90,1108007568822427798),(129,1040449725517054102),(140,30226798351064124178899015),(141,572004984989007913),(142,1148557008569901229),(143,99515802632276),(144,4058770141607484596265),(158,262460819671553603842240454660),(159,10773348923201055662084),(160,10773389486384832880644),(165,8560329707623531487365),(169,851279296895164548),(170,9113718510239037694120),(171,1026919682631049348),(179,10847144907794660253702),(183,5131977055052314879617986575712343),(184,69825297104934),(185,126455716831366),(192,722988418814451728636589441028),(195,9408979019154983493822),(196,117110941851817),(198,1826889),(200,468412297619251205),(201,631419243840446821342454792354),(202,15089828501747421822980),(209,17614340000011127101951973209923690502),(212,11207688245),(215,3837377684775725842509),(217,9445602264933595349041),(218,102266259734690),(228,21103847455074287202593404337011540004),(229,71335072983970160288530573),(232,5192923325413568363631613252919336),(233,15905980557),(239,3355828239),(241,9335178504564948729904),(245,860289795288826018),(251,633902076238744172423252262999),(261,35738288988177),(265,6308945987),(269,869296994543485073),(271,9298064316948259307644),(274,563013729055580196),(275,56630687735849),(280,9335160511064610136211),(281,102266662445202),(283,32988905898004),(287,756686656652083240),(293,36876517642827479434977330),(300,4094124070),(301,522471438348148774),(305,12081062043),(306,1022421581635739802),(310,8389140539),(312,1783483730917580844),(313,68727262117947),(326,77380661434346622715986068),(330,1153060604975915181),(331,864796144500637868),(337,14905541226988472623148),(342,572014334193483838),(343,69826371108929),(346,8523595835),(353,454899300049502253),(359,56629010014249),(363,12013199425),(366,4280113054993776877613),(372,262470492037476332793661743148),(375,10000244789),(376,262473514794756239832910438404),(377,344403808938026606373126632534772378238992),(378,117111143235765),(379,37782953658532082238308398),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(391,3837377684775725506565),(392,11953868503918762827780),(393,11953940561512800755716),(394,11953940565911115702276),(405,70126220825214540153864254),(406,120960709206197),(407,1026937276964839556),(415,17614360282430403414693036235013111826),(416,12027664488512367419431),(417,7181180969),(418,12027736550504854511622),(420,9408884439714182586569),(426,122060220784775),(428,2150165699317936195238298275659820),(429,1035941177416278150),(430,1035945575865442438),(432,1810512),(434,15089914069593136472110),(442,15053020595190753755202),(444,923326993851793540),(446,486445939729702929),(447,932334193106534532),(449,468396903785209861),(450,986377388634980484),(451,572014334193680425),(452,119860593524899),(455,3837341644433029382212),(458,11953981107103586623492),(459,59380607868999),(460,1076480171736342663),(468,12617801780),(474,57181517660239),(482,1108003719927685270),(486,563000534513369133),(502,2576128482901506729126833940480006),(506,6308945939),(507,262471399174571908733356851244),(514,262474119257666047147497807878),(516,36876517584270787801923605),(517,3837197511650619736100),(521,50583239688212),(530,1044949476249747601),(534,47834259144711),(540,122060220711062),(543,35062686146501874832449572),(547,6107586640),(549,1783483730447704105),(556,120410818699412),(563,563013732344225877),(571,68725181653069),(588,626466878740645016477777977384),(589,1040471),(603,56631627014151),(605,15436906723),(612,9445872493555688472663),(623,4362444841),(630,495453140528185385),(633,1071984270166769830),(635,125906229469331),(640,1153061709319471191),(643,56631426146377),(665,4058562946884010631206),(668,815232904803950684),(670,563013732344234035),(671,797212457570738214),(672,29140078370836),(673,55531041890345),(681,563007134804353069),(682,307042076661112988414421516332),(684,626467786025566774630070681732),(685,8560320698774472466596),(687,130307430383788),(688,138554371571884),(692,57181517660207),(697,13503584176538181550126),(701,139654017630414),(702,131407076245678),(703,139654017433774),(713,68725651431484),(721,2150183028967181355598220370452484),(741,454892702778335252),(754,486445938588909615),(757,1144052860663316666),(759,309522188570411273565680205885),(760,2535571097077574703578763847958534),(763,563013732343963701),(786,1153061708313116862),(787,9298185943824139460677),(793,1751936540138848260),(794,63777379336212),(795,1319612968828518444),(796,1787965337157812228),(797,563017029805318204),(798,1751958533056086060),(799,1823994134176776196),(800,1842008532686258180),(801,7748447747163028619411),(802,311994441502579288907440308268),(804,3252517),(806,4612235521360984342605),(807,3252519),(809,14352044320389790793794),(810,14499618272979467206722),(811,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(815,77380587552798586611278025),(817,3252549),(818,3318085),(819,15436677225),(821,3252551),(822,33551491928950896100589612),(823,1153060607123661005),(824,14942340130748496445506),(825,14610298737421724516418),(826,69825901404230),(827,756685010740740136),(828,1026900988382969956),(829,900800198816596040),(830,954843394345042004),(831,864771401797632064),(832,486445939729899561),(833,1134987379439861884),(835,8523538505),(836,1143994578694602878),(837,963850593599782998),(838,1035908187637710950),(839,92919471177861),(840,37782953658532082641051652),(844,10133970994),(845,810728206269186100),(850,1031448572636012581),(853,3984965149812410720297),(855,147019596890415211308058019793729772494894),(857,959377233696587923),(859,8523849781),(860,77078356084364336608592032),(862,3984965149811403989012),(863,9408978994412616229012),(867,8117526758669507674244),(869,563000536661000252),(871,3984965149814021595204),(873,77380661434351023514378446),(874,1157533419083047045),(876,117108055801989),(877,563007134804615245),(879,70126110207819738898407560),(884,8389140525),(891,1148524020670759074),(896,3837377668281373466665),(903,9298203974172413624516),(906,1031445275377049801),(907,19275956037725488262696618095085256710),(914,869298644079460514),(917,70126147096801536703266948),(918,8412530547011919970441),(920,105015844151461),(922,4362510384),(924,563005482785480745),(925,743175859917463602),(926,5839003698),(927,1139516821281816738),(928,37783211994028203464687652),(930,1153061709319733421),(932,9445872513899271258316),(938,1139514621721690274),(945,77380661164111952100982929),(951,69823350825001),(956,65894390187793823386845316),(960,77380587633858430155210914),(964,869296994543542434),(966,138546250604636),(968,532540),(969,56630687973455),(970,8523849822),(971,32946955232168386186657838),(972,77078319285472674836906174),(973,99515734925363),(974,69825297276990),(975,1148536116574019782),(976,468430990793293846),(977,463922444504735766),(978,1040509),(979,563013731673063483),(980,981897982156111924),(981,1819512527936544812),(982,8523595798),(983,51682885394454),(984,4161183766),(985,5838979125),(986,1153061709319864540),(987,1148539965200285846),(988,572025879938170940),(990,1148557009039884481),(991,1153060609405583580),(992,495453140528439366),(993,1148557007965921468),(994,120960574963893),(995,1148557007965921461),(996,60480052396080),(997,64987179143083960426365063),(998,343025563712515896203524595548913280557095),(999,8707894651363880632489),(1000,74357498236005668642955430),(1001,1040449725517078678),(1002,69827377872990),(1003,3557064724),(1004,572017632124526614),(1005,1139527817807634633),(1006,1153061709319864508),(1007,87970997739655),(1008,117107921231941),(1009,69827176415297),(1010,4362584117),(1011,135802303979668),(1012,170158797759864815615706548080821821030404),(1013,3556843525),(1014,900801844728102964),(1015,671105071740002354),(1016,1143996227424780340),(1017,262470492037476332793191841836),(1018,262470492037476332793527386156),(1019,117110606307475),(1020,7933005284632488460420),(1021,120960709206164),(1022,9999712309),(1023,1026937826452086931),(1024,8523538485),(1025,1135026966690889852),(1026,1044947826982305928),(1027,1826896),(1028,8523332621290513662121),(1029,8523358249),(1030,4280113056093489889316),(1031,127554691555400),(1033,69825297342526),(1034,9335052421375286984858),(1035,69825901346878),(1036,4026966036),(1037,54709354136814922987438165),(1038,8523595863),(1039,126459139391593),(1040,454896551270359060),(1041,68726255484988),(1042,9076816019291618558130),(1043,905311496099233937),(1044,77380661164108104280064160),(1045,125908377215123),(1046,8560320698775009566884),(1047,522463190534496276),(1048,887266306565939270),(1049,9445881522749001547998),(1050,32039670540121858879045636),(1051,55528894382085),(1052,9408978994411810865312),(1053,12148039828),(1054,63775701377060),(1055,68727664771132),(1056,959376683940782227),(1057,21103725760616362544553072040232501252),(1058,9335097462319832735945),(1059,9335097462319832735908),(1060,981897982156013608),(1061,4161183782),(1062,1108003719121903763),(1063,117110606307488),(1064,69827377856604),(1065,69823350874150),(1066,5132058759699407531524040141357188),(1067,522468140014780469),(1068,5704925237),(1069,110511657238663),(1070,753737),(1071,4362584105),(1072,1148555905367113890),(1073,11878801468),(1074,770065),(1075,1712220),(1076,414377898519330836),(1077,8412616116498780954676),(1078,81919790981188),(1079,563009333223759925),(1080,40136872370184),(1081,6174613521),(1082,57179504164932),(1083,6644285478),(1084,4612208495363965493268),(1085,4538421519069932724292),(1086,4612208486565724725284),(1087,55528894308372),(1088,1040457421494231173),(1089,454907547729051716),(1090,454910296977907782),(1091,69826236964912),(1092,139654017376430),(1093,13422952529),(1094,9335097462316812542088),(1095,815220258809487433),(1096,522464291522715716),(1097,770133),(1098,1826908),(1099,9445881522749001547966),(1100,3557081110),(1101,47833453740054),(1102,8560320698775009263749),(1103,68727664844892),(1104,563013731270230067),(1105,8389304373),(1106,139651399532625),(1107,1031445275242299525),(1109,1144031964371345448),(1110,68725181423666),(1111,1819512527936536629),(1112,4362510374),(1113,1108007568553975958),(1114,110512261300372),(1115,67626274054214),(1116,69827176415279),(1117,1044961022799618212),(1118,120960574455877),(1119,1067410290519703599),(1120,118211795779732),(1122,30225949719762040749342724),(1123,74357129206533206764601396),(1124,495453140528291910),(1125,4058752127208035762198),(1126,118210788769884),(1127,1153061707239112815),(1128,1024094),(1129,69827176489054),(1130,68725181661204),(1131,633901773896604295776607633568),(1132,56628204609558),(1133,869298644079460476),(1134,495453140528439334),(1135,98965710929972),(1137,8523358261),(1138,314470321470415540720478142508),(1139,4280113054993777008713),(1140,57181517258799),(1141,99517749002373),(1142,8523849815),(1143,720658413684662407),(1144,57179973738535),(1145,959359089606967336),(1146,9076870067985174544455),(1147,563007134804508708),(1148,2150098843603384418182525842767876),(1149,468414497984487432),(1150,69827377725500),(1151,936859236700323909),(1152,103366240837765),(1153,563013732344258651),(1154,9445872513899808006341),(1155,16913170549),(1156,105014636109975),(1157,1035944471051493460),(1158,9076843046387410083975),(1159,117112082825397),(1160,76473007604740144639770664),(1161,124806717800596),(1162,8781690634858913120422),(1163,118211795779765),(1164,77380661420849018577494191),(1165,3837283095438514528273),(1166,59378527240209),(1167,1031423832416747653),(1169,8560329696077853819015),(1170,14362534021),(1171,1040457),(1172,9408965512753543241791),(1173,109408320004134),(1174,14315123785353289572356),(1175,954842291477291049),(1176,900799095143538729),(1178,77380661434359819338956990),(1179,959382179284066437),(1180,1135033556780195901),(1181,1135017062092513341),(1182,15302557813),(1183,2515291169097210980392989583048770),(1184,88859885123853721069215750),(1185,1035926878865449012),(1186,9371972920119111884869),(1187,532497),(1188,8389206033),(1189,125356406022196),(1190,139653278580841),(1191,15302459497),(1192,125358553505876),(1193,1144032512986611838),(1194,15302295669),(1195,633901773896644841369205645522),(1196,1024065),(1197,532533),(1198,454896551270432809),(1199,139101174407331),(1200,1031430430090764457),(1201,7047444454062500708488),(1202,905316444571926581),(1203,14315051745353585434628),(1204,4612172464368527310884),(1205,57179504148488),(1206,696397),(1207,60480119504941),(1208,130307430523045),(1209,9076766473646993752159),(1210,9445881522749001294014),(1211,1040476),(1212,815244450481340432),(1213,8523571262),(1214,1837526928123895874),(1215,495453140394049613),(1216,745557),(1217,91),(1218,4362567721),(1219,7181500464),(1221,62267206887067865901564040),(1222,1837526928258146370),(1223,63777782014020),(1224,1040475),(1225,9445881522747390746814),(1226,130307430523052),(1227,7268539641978946363428),(1228,468430991464464431),(1229,468430992672604201),(1230,1040494),(1231,7674777890300112208007),(1232,117110136520868),(1233,9445881522749269713084),(1234,1148536116574019785),(1235,753743),(1237,8523227183),(1238,1108007568553951255),(1239,47832111587335),(1240,532527),(1241,9408979023552426025150),(1242,130299510718544),(1243,1040443),(1244,7181500496),(1245,4280113054993777008708),(1246,5704925204),(1247,139652943691981),(1248,138546250604604),(1249,655439),(1250,1837526928123879490),(1251,68727262240860),(1252,7315619889),(1253,69218419633349396719222920),(1254,563013731270271035),(1255,9408965508355497582782),(1256,468430992672415785),(1257,69827176046639),(1258,8389304387),(1259,1148557009039663292),(1260,628942456107956360326431809618),(1261,35062833733974056664997893),(1262,1040453574143418569),(1263,522476387627212836),(1264,27491079413798),(1265,7859209291242790887558),(1266,563013731270271021),(1267,66498779337645340180627590),(1268,468430992672219143),(1270,1148538315932745878),(1271,262473817100029646078455365636),(1272,6644285462),(1273,11953868506667541897220),(1274,12818202662),(1275,4280131071041889673284),(1276,9445881522748330090677),(1277,792729753027379335),(1278,8523702366),(1279,1112510068535361557),(1280,69825297129531),(1281,1071983720276877513),(1282,468430992873545735),(1283,12684107838),(1284,12819341377),(1286,8486312991664617537588),(1287,4612172464368527114300),(1288,468417796855349256),(1289,108312969494662),(1290,761198506106298407),(1291,262470492295739760873408970758),(1292,1040449725718405270),(1293,118203875909655),(1294,7674768883100991684741),(1295,522476387627212868),(1296,69826370846779),(1297,1135026967160701076),(1298,9076843046385531273315),(1299,2150187984959095415146879673450502),(1300,8389378133),(1301,5704908877),(1302,486444288650321940),(1303,981902380337037398),(1304,9408947493957323702462),(1305,6571787943898795526732278374400004),(1306,69825297129494),(1307,8412674679794329354372),(1308,9335097462319832473769),(1309,139654889177183),(1310,14942434715137905098818),(1311,14610393321811133169730),(1312,1135000024628928636),(1313,563007134804607024),(1314,1810526),(1316,70126147164364328548991125),(1318,138000857333908),(1319,9076798001593969074199),(1320,70126220933327874010955926),(1321,563007134804648004),(1322,118209648001171),(1323,968391031363379333),(1324,68723839205421),(1325,70126110207819738898301060),(1326,74357498236005667501834374),(1327,8560217102238677598344),(1328,8560293666731079549064),(1329,1044949476249747589),(1330,70126110207823587592184006),(1331,959382182505652371),(1332,19275915559573569869821917159032733732),(1333,77380661420849021262217422),(1334,8818336396986193051784),(1335,8523395679379461947524),(1336,139654017458350),(1337,122060220457095),(1338,4612154448320548937801),(1339,17047404639),(1340,4362485782),(1341,1067478469435760772),(1342,647241),(1343,56629211316271),(1344,56628204453895),(1345,140202431144134),(1346,563017030878896181),(1347,1076486768202145926),(1348,262474118076930293647676858374),(1349,753751),(1350,7859218307238809895077),(1351,8523579472),(1352,110513066606725),(1353,3837377677628094857224),(1354,14831829072),(1355,990909025943101573),(1356,15302197353),(1358,770121),(1359,1810505),(1360,59380607614993),(1361,7785431311700773118084),(1362,753681),(1363,6198763614035793461288),(1364,68725181546556),(1365,1826901),(1366,712789),(1367,563000535117430806),(1368,122060220211335),(1369,1040469),(1370,5704745013),(1371,10738630791),(1372,1842030526073356337),(1374,6174728272),(1375,8389378128),(1376,696400),(1377,6308986953),(1378,712784),(1379,1108003720128938134),(1380,7859128219301800099880),(1381,59380607819824),(1382,110512261300374),(1383,1031445275242807497),(1384,522476937315917860),(1385,69827377872958),(1386,69826370846742),(1387,9224480049372071608498),(1388,120960574963845),(1389,887312492832915590),(1390,66498779337639292866560134),(1391,770125),(1392,549493036313886773),(1393,51682885287958),(1394,563007134804344849),(1395,314468809833471633322033012780),(1396,1024087),(1397,1031427681311695017),(1398,9408911461862038323398),(1399,1548353),(1400,589329584920792348176835461254),(1401,122610379309262),(1402,4362510358),(1403,563000536661114948),(1404,51682885484566),(1405,68725785665609),(1406,1031427680908943508),(1408,8781695141208057897161),(1409,6308986959),(1410,554003234286264358),(1411,2150158271677700514482395692777516),(1412,522453294460059668),(1413,5704785973),(1414,110512261218452),(1415,712777),(1416,712769),(1417,1031445275242733716),(1418,6308929616),(1419,117112082899092),(1420,1148544913002610895),(1421,69827377684545),(1422,1108007568553951367),(1423,130307430326444),(1424,532528),(1425,633901773896604304573170491524),(1426,2109623162728739484342333489594372),(1427,252559716987521837668862312452),(1428,1139528917520589001),(1429,8560329692229227577479),(1430,10738630679),(1431,138003609215111),(1432,1031445275242733749),(1433,1139548151658061841),(1434,118209647952019),(1435,8560320698774741164228),(1436,139652943814862),(1437,122610379292876),(1438,1153061706366836926),(1439,10133946418),(1440,262463237744553761983627837444),(1441,936859236700815493),(1442,69823350874134),(1443,138554371571901),(1444,1108007568822427783),(1445,495453138984640553),(1446,127008023060627),(1447,905332389907071068),(1448,1062977070777794597),(1449,7933032307332180639879),(1450,66498778860209895488528425),(1451,572014334193680422),(1452,8412679160296561352741),(1453,116010624778388),(1454,6308929609),(1455,792726454291169425),(1456,8389378121),(1457,13423149161),(1458,1135017066924834897),(1459,1031442526463664276),(1460,1712222),(1461,69827176489025),(1462,1153061705090981983),(1463,981896882443313287),(1464,1024080),(1465,117112082702430),(1466,8523301094991194112132),(1467,19275834343267866352692088810019897350),(1468,60480119447600),(1469,92919471194247),(1470,2150190453584585906418744278794244),(1471,495453140527947798),(1472,51682885386247),(1473,8154384229017440518280),(1474,7859258844035449143429),(1475,20771540456124431051008173772187746348),(1476,105565801316527),(1477,14647106643978392584196),(1478,8560329705974398263431),(1479,17614319690372888063741565640496234533),(1480,14610298740171107565634),(1481,4021858639061556273222),(1482,468414497984684049),(1483,120960574890117),(1484,6308945958),(1485,9408979014204631015586),(1486,5192928284428645743144262272819362),(1487,6308946002),(1488,131407076245671),(1489,74357498236005667501695111),(1490,8389042196),(1491,69825900912662),(1492,1144040764491153513),(1493,8560158547195238596744),(1494,126455112343654),(1495,139649252049001),(1496,9408979015304142626978),(1497,98967321649204),(1498,8523301091694270054569),(1499,981897982156275784),(1500,15436906601),(1501,77380661434359820144066734),(1503,9445872513899271258321),(1504,4279914870218672152617),(1505,1040401),(1506,126459139350633),(1507,126455917649972),(1509,9335047913926496157736),(1510,9408979015305954599074),(1511,990909029164556421),(1512,1067408640581115924),(1513,1040457422299799716),(1514,9335083949870810767524),(1515,57179973722149),(1517,1819512527936528430),(1518,1819512527668027438),(1519,60480387940425),(1520,1031444175731146949),(1521,14967029965),(1522,9335047913926496256052),(1523,92368640942129),(1524,14942159966418610733060),(1528,32038969464754120205443078),(1529,77380587633862830081089740),(1530,139102919499972),(1531,17614339982688731633137785590465757223),(1532,56628405936150),(1533,125353990062161),(1535,7268503610982702424105),(1537,117110606307506),(1538,66498779337624996866474116),(1539,65894242622850078675615876),(1540,4280113056093489766441),(1541,1144006670167744552),(1542,655437),(1543,630857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12aa280c5010df5 0x151422f858b16da 0x7dc2f087dd0c12 0x140410682cb053a) (w 0x7de264808d004e 0x182425c83491795 0x14145b185e1175a 0x7dc27d851d175e)) (q (w 0x7420fbc4c9004e 0x23426481f71016 0x18ac6054027804e 0x265a046c0270dca) (w 0x4ac305841d0a8a 0x300c12485b10b6e 0x1b943718291047e 0x16f4556808d148a))) (q (q (w 0x108431588ab0de2 0x23601386e51532 0x2b7c2558359095d 0xb2410487aa83a3) (w 0x2c4404641f7859a 0xd661ed8c0c811b 0x1c0411b80c113e5 0x2adc36342378266)) (q (w 0x107637087130fe2 0x107411b810710fd 0x19cc5cb81150cc6 0x2bc3c587590d52) (w 0x2a64556881d08be 0x20743be441d8c56 0x2a741ea83e3083a 0x2b7c04680270c56)))) (q (q (q (w 0x107625784ab08ca 0x99c0838bd10c15 0x2e7a11bc45f046e 0x8dc37e87c507d6) (w 0xf542f086730cc6 0x1c7c391862f153a 0x12bc22f8465083a 0x9c5568adf0956)) (q (w 0x12440578a99011a 0x184185896a846f 0x84c1fa81948617 0x6543d78b80832b) (w 0x6561fa82130c82 0x178430588bf0fe5 0x99c13d826b0596 0x8341a183d50c5e))) (q (q (w 0x12bc22f8465130a 0xb140138adf0956 0x2bc0468517046e 0xd0e4fe878a8427) (w 0xba2109c4910425 0x2a2c39b877708ca 0x99c13d81e307aa 0x18bc2f089850596)) (q (w 0x84c1068027058a 0x23654c808d046e 0x2340f1c3db1589 0x219424c8692811b) (w 0x108431588ab011a 0x1562109c0270dca 0x8de18e8b31172e 0x2fd43448b6f06d9))))) (q (q (q (q (w 0x2e5c415807902de 0x5be3ac86a9063a 0x221c00d81c10211 0x210c32c82070106) (w 0x16642ef80db021a 0x205c46987d902ba 0xf54338856516ae 0x6e2558465095e)) (q (w 0x20e2cc88b90235 0x10a421580470809 0x2a740418702808f 0x3444778adc8107) (w 0x1a7404181150522 0x24421780d7159e 0x16641f586130b0a 0x1954334801b008e))) (q (q (w 0xbcc315834302de 0xf3c54e83e307aa 0x12ac257845f08ca 0x1e2a00dc491015e) (w 0x5ba041c7230c56 0x84a048c2f30c56 0x78c013808d0036 0x134c2ff82368037)) (q (w 0x2d8c5d6831d0972 0x6c28680db89f6 0x6e04680270426 0x136426d84b90a5d) (w 0x61418085450256 0x83c031891b0b1e 0x18cc330410986be 0xf9c1f28848821b)))) (q (q (q (w 0x9c28280da8237 0x121c23284aa804f 0x196c2aa85e481b7 0xf54165827b04d6) (w 0x12bc106898512fa 0x1d4c06d85ed15be 0x12f458786eb0922 0x6e00d80af011a)) (q (w 0x1e403583e3002d 0xfac214833106da 0x117c1e78b97159e 0x20ac18e84ab095e) (w 0x6e046801b0922 0x6e00d80270119 0xe8c40c89ff1269 0x1f0c3a4826706f6))) (q (q (w 0x17843a286f70f6a 0xcfc02d40278842 0x1df41a1878508ca 0x117c56f83f5004e) (w 0x65a046c2230956 0xf8c03e8017043a 0x3c09181250d82 0x10120aec0130012)) (q (w 0x16c1a183af08ca 0x2e04046802709ba 0x12ac22f8adf0446 0x6c2578a9d02ba) (w 0xf8c08a8694804f 0x57401387131072 0x6c0c484af153a 0x12ac232897c804f)))))) (q (q (q (q (q (w 0x88c41b8195095e 0x18ac041877d0e26 0x62416280af004e 0x1cfa013c81d0036) (w 0x28417682eb03e6 0x20e10e8077022a 0x1bf2046c0c90d11 0x10143cb87c50d5e)) (q (w 0xadc15883eb07e6 0x2be4215842f0092 0x2b7c05780e115c6 0xf5439184ab08be) (w 0x2a74013871f095e 0x7dc4d88bda804f 0x2c4401340498ce2 0x244041869c804f))) (q (q (w 0x2b3c38c86c107c6 0x2074070842b07d6 0x14a41b94083879e 0x12ac22f80828123) (w 0x6c54e8027095e 0xc7403e8090804f 0x9e58880268107 0x48c0928b5f002d)) (q (w 0x2460098009001e 0xc5206ec0dd1715 0x7e1b38363003e 0x13e20b7c0bb1031) (w 0x124401341958b5a 0x78e2d98844804f 0x1220f9c7970b1d 0x14a444641f786b2)))) (q (q (q (w 0x8de28280268427 0xfa2174ca451799 0x20c5cd866f167a 0x4543158bb90cce) (w 0x9c00d82e91072 0xba428d880e85d3 0x124401384fb0036 0x1d645b4808285d3)) (q (w 0x2dd41b742f3929a 0x52c03e882b063a 0x146c40e82f28297 0x29dc17480270036) (w 0x1c62174c42105d2 0x143c28d871f0296 0xba439086b509f6 0x2c44013801b046e))) (q (q (w 0x2f4c091814a8037 0x440f187da804f 0x2fd41b783bd06ba 0x52e18e807d0106) (w 0x78e3c2850b0eb1 0x1c7a11bc5050e41 0x33c39542e98a1e 0xc564af86b085e7)) (q (w 0x1394312848500b5 0x16d452e44058ac6 0x834590441d8b56 0x1cf43cd87908933) (w 0x204c0e444c981a2 0x14441838a528393 0xd3429384f48a03 0x15661ee89b88a5f))))) (q (q (q (q (w 0x247a2d2c0750db1 0x11b441f45e581a6 0x19061fc84368c67 0x287a32ec48511a1) (w 0x103a337c5bd060e 0x56c47c46a3905e 0x3f607e825c8d5f 0x97620f82f3082d)) (q (w 0x162a179c51f16f1 0x1c72361c5470a26 0x16e2363c71b0036 0x1ca2380c1270252) (w 0x2ab438347378f22 0x2ab433e473d8e0a 0xc1c4fb479b8036 0x1eee2d984f88f5f))) (q (q (w 0x1f223ecc5d3086e 0x1ec23eec565041e 0x1704382480f8576 0x165429e48118b7e) (w 0x17ec2c885fc8a7b 0x10f422a84a28b2b 0x15ac30c44558872 0x14a426d44a38926)) (q (w 0xd4c57645fb863a 0x151c5bb48138aea 0x2a7438c481d8a9e 0x23e1e5808e905f) (w 0x183430585e10c5d 0x106c22784828797 0x1e4381444f883e 0xa0c5e048438d2a)))) (q (q (q (w 0x221e2db8b168507 0x22360a889131139 0x10da44ec5450b29 0x19fa454c5ab0b6e) (w 0x2ab438e48ab8f22 0x22fe1ed897e9173 0x17e4461c5d905ed 0x230a470c47504e6)) (q (w 0x4a427a48c38bb6 0x1b242e9834d024a 0x127c24e87a891df 0x1c1c00d873c91f3) (w 0x2ed42b2868c9243 0x3c0048013034e 0x49448a49338362 0xfe438049158252))) (q (q (w 0xe3e1c9838e926b 0x2b5249ac5e11269 0xd3448a494d8552 0x107c22f8594922b) (w 0x48c09389a092bf 0x25fe55686c492fb 0x130618084c112bd 0x1b024afc5d11269)) (q (w 0x48c27d850b105a 0x256c33f482d8252 0x4c00788aa8cff 0x22ae1d482670012) (w 0xe224c4c55709b1 0x12dc128499787fe 0x192431c813f02ca 0x12de36b86bb0cae))))))) (q (q (q (q (q (q (w 0x3c004867f1155 0xfc4207467f8026 0x26a628583669157 0x20b626e882d1789) (w 0xf3413980bb096d 0xa1423a8819107a 0x5a25bc223106e 0x4c02c807711f6)) (q (w 0x1b0247dc00f0012 0x1ab44658337161a 0x1b740b084050fde 0x6c3448251053a) (w 0x3a424d80e10f66 0x19f441682230d92 0x170400780130012 0x30242b484b681d3))) (q (q (w 0x1b045b38679096a 0x170400780090026 0xf745b84405905a 0x174449a86dd096f) (w 0x24d436e84051197 0x24d436e87ef0ba2 0x3a42e082230ba2 0x3c00980090cfa)) (q (w 0x24ce499899c81d3 0xb3c35689270d82 0x19fc07486e10576 0x2b34170819681d3) (w 0x93c35680d700fa 0x19fc0928123059e 0x1fbc20249eb8446 0x174449a86dd080b)))) (q (q (q (w 0x1b044f582bb0d12 0x2433e85c10446 0x232c3f7c00f0026 0x4c004867d01d2) (w 0x249c37048cb801e 0x3a607487ef1196 0xfcc0ae82f70b11 0x16c21587a309ca)) (q (w 0x1b740b086ad0922 0x6c12882b1056e 0x3a436480e10f66 0x19fc35d867d105a) (w 0x3c00980090446 0x57632d898c81d3 0x18ac36e846d079a 0xac415d82b70d12))) (q (q (w 0x19fc36b86bb13d6 0x4c00480e90446 0x22b436e43f3801e 0xaec34485d11776) (w 0x88c26e81ab053a 0x240748aad0d16 0xfce1f9800f0026 0x1ab406b80d51619)) (q (w 0x8d41f982cf049e 0x2407484070446 0x112442b43f38026 0x285c271883515c2) (w 0x23ec4d483090606 0x2440cb83e100b2 0x3a436b81250246 0x93c06f80d91096))))) (q (q (q (q (w 0x142c16786ad0446 0x242e083f30cf6 0x20ca048c00f0026 0x12142b185d10c56) (w 0x2f0c54e8b790d12 0x19fc00780090026 0xd8c20485f08893 0x1384272881d1186)) (q (w 0x112436e858d123a 0x7e410e801707c2 0x36406f81630122 0xb3c127884b0d5a) (w 0x1a2c111867f0d76 0x19ec28580e9155a 0x4c00485c107e6 0x228c0744091801e))) (q (q (w 0x1b743158bba87e7 0xaec34485d107e6 0x2ab43458091053a 0x3c004801301d2) (w 0x24626e867f0356 0x5c40b089330d59 0x3a633f82bb092e 0x2400984050cf9)) (q (w 0xfce2e08223001e 0x164a202c0b901f5 0x2e41d4840f04ce 0x11b42df86b11076) (w 0xea64d086c50dba 0x49c09180910d62 0x24633f8091062a 0xea2074c0e90d81)))) (q (q (q (w 0x48c09386b1062a 0x11b458143a98cfe 0x16a1f9c09107e6 0x2441f986c9067a) (w 0xfce1d48091092a 0x1f456682d5032d 0x93c16780d70d5a 0x19fc0928123053a)) (q (w 0x1a2c2e88bbb0446 0xfcc36e879b0c56 0x1b0426e81ab0752 0x3c00980e90d12) (w 0x1f22074c67f0012 0x48c0cb81f90ace 0x159c27643a9824a 0x26a402c83a90cee))) (q (q (w 0x3c00480130a16 0x244074833507a2 0x4a409188ba8123 0x19fa074c4d50ac2) (w 0x265c42a4335858a 0x2400984f906a6 0xea60948125001e 0x4a409181a701d1)) (q (w 0xcc441884d881d3 0x17dc48b86b087e7 0xd8c18083050fe6 0xfe42e884370662) (w 0x125c3708b0f0d16 0x16242a983bb03b6 0x170c2a389030b1e 0x2400986790a22)))))) (q (q (q (q (q (w 0xf7436b86bb001e 0xeee36e8a9d090a 0x10da204c4750be9 0x136418083630662) (w 0x121409481230a8a 0x4c004868b07f2 0x2a741ee8409001e 0x1c042ea80e909f6)) (q (w 0x4c004868b07f2 0x1b742dd83bb001e 0x4c004868b0ba2 0xd8e54e8491001e) (w 0xacc15c82f717bd 0x4c346856515a6 0x1b7435d800f0012 0xfcc27c44098dc2))) (q (q (w 0xe041bd857f0ac2 0x10242e987010bd6 0x123c249868b07f2 0x13ec1b186e10912) (w 0x4c0d383bb01d2 0x494091800f0012 0xf740d881ab0252 0x222421b40e9953a)) (q (w 0x12140d585d30752 0x3a4094812317aa 0x1b84247868b07f2 0x3c0098009153a) (w 0xeee048868c86c7 0x3c004801306c6 0x257c00d86c886c7 0x10261598a2087e7)))) (q (q (q (w 0x15942b48bdf0f2e 0xf7435d868d096a 0x144437084930912 0x3a41f983630cf2) (w 0x3c0048013153a 0xacc15c87968893 0x59a159c61517be 0xc54328884b0082)) (q (w 0x14c451e836702ea 0x13e4278838b0662 0x158c2b686110752 0x1aec09481250566) (w 0x124c24483dd0dae 0x13741b186790a22 0x11242e987010baa 0x1b84247868b07f2))) (q (q (w 0xd7c19a86b507e6 0x3c0098009153a 0x11bc36240e981d2 0x2772074c85d01d2) (w 0x1b041dd89150792 0x243cd868b01d2 0x1a6a092c00f0026 0x182c13388db1032)) (q (w 0x1d2405c855f0c5e 0x11f42f187fb0e2a 0x2ca44af81250712 0x3a436081ab034e) (w 0x243cd868b0bda 0x2672092c00f0026 0xd0427341298aca 0x150c18a416789d2))))) (q (q (q (q (w 0x148c33b86790cfe 0x24436888ef0a4e 0x1b043cd81250d8a 0x3c009800901d2) (w 0x2f4c4bf88ee824b 0x1a6a0d5c1230a46 0x48c1338249050a 0x4c05c81250dba)) (q (w 0x14e2159c00f0012 0x1ac44d086c508da 0x6ac33c82b30e72 0x2443688bb50cee) (w 0x48c09381a70cfe 0x2407486c10362 0x49436e800f0026 0x16ec43c42b38172))) (q (q (w 0x2440d586d0866b 0x6ae07486c10d9a 0x2684362846d0669 0x2ed433b8a2d0d62) (w 0x69c33f80910da2 0x3c00481270026 0x6ac2a381b10246 0x1b0409286dd0566)) (q (w 0x241dd409181d2 0x2352004c00f0026 0x3a623d80138b26 0x17d2092c0d7101d) (w 0x7c42bf41278a9a 0x59a0d3c4f509de 0xe1a0d5c6730cd6 0x5640b841b18a12)))) (q (q (q (w 0x1a342b185d309f2 0xbfc24b88170c32 0xace04882bb05f6 0xf8c5db809f002d) (w 0xbe41c283cf07ba 0x2441bc837f05f6 0xbec21b8017900e 0x1a242e8809105fa)) (q (w 0xbf4602409f8566 0x1e6c24142b38122 0xdfc1c2809f145e 0xace159809106f2) (w 0x27c33e8aad145d 0x2441bf8379070a 0x121c253409f8566 0xafc14c42b387ba))) (q (q (w 0x1c3a17fc25f034a 0x106a1a0c36b166e 0x10c5134363819e 0xf74442896b072e) (w 0xde6183846b08c2 0xe1606380cd0d15 0xe2603780670d15 0x10321c5c8a112b9)) (q (w 0x12c21cbc5c9087e 0x2f3a1d4c3d908e2 0xc7439543bb8072 0x28c1e1809a87e7) (w 0xf0e1f980b28137 0x4ac1f9c7d70fe1 0x1d9c5b3843f8172 0xfce05c83f28893)))))))) (q (q (q (q (q (q (q (w 0x4543ac88730d51 0x254c20c845f01ea 0x11861fc841b0072 0x122c16588e90fe5) (w 0x78c153826b04f6 0x121453787370f0a 0x12c425583b107b2 0x117c3a3878b0dc2)) (q (w 0x106c01c89530832 0x1184394875907f2 0x78e3b38449087e 0x10fe1e383c90871) (w 0x1e12224cba314b9 0x2ea44064461901a 0xfe409587d30f0a 0x28dc180877d0b7a))) (q (q (w 0xe44a9803907f2 0x11862de846088d7 0x174c21e83570119 0x236235803907f2) (w 0x4ac0468ba908c1 0x1d9c0f183010efa 0x106a046c03912a6 0x2341fc812b07e6)) (q (w 0x6ec166408d8ece 0xa743d841bb8382 0xfce1fe8a6683c7 0xa1e143854f0b29) (w 0x6c3c78a7711a1 0x23604687730ece 0x17ba1b1c31f06c5 0x32c20c44618b2e)))) (q (q (q (w 0x11dc25840cb87fa 0x28f432c446b88da 0x324035869a88ef 0x39421e40298052) (w 0xddc1c0848289c3 0x13961df83e889c7 0x13be3bc83470015 0x14bc34d82310005)) (q (w 0x22045c685d31472 0x252c5d98bc70972 0xe6c3d4400389f6 0x1a6a118c44d077e) (w 0xdca278c0e701ca 0x177446944f98736 0x19a43358655147e 0x25b41da81aa8a13))) (q (q (w 0x25ac02e83448357 0x14461ee851f110a 0x1c2a297c3310f81 0x154e198834d0cea) (w 0x123e242848f118d 0x163a284c50902cd 0x1c0a2afc51f040e 0x8c41b545618a36)) (q (w 0x1c545e389dd069a 0x8c627d8561063a 0x252a2b0cb9709e1 0x13c421e42318462) (w 0x164e2e9869b06ae 0xd6a2f5c8f90f6d 0x219a2f7ca831692 0x174c32045f788be))))) (q (q (q (q (w 0x194618184128c23 0xab232ac2a90c29 0xaec50642ad8552 0xe4c1c684a68cb7) (w 0x19d61ee83108cd3 0x19d443585531011 0x6dc371858f079e 0x194c3f98661025e)) (q (w 0x130c18080250cd2 0x15b42b589430f2e 0xad438686ff0392 0x185c2ee85970c32) (w 0x1e5438889210576 0x27a45404669897a 0x19e627887d28ceb 0xbc2001c0031241))) (q (q (w 0xf3c56042f18046 0x24842fb87150e0a 0x158c50189428cf7 0x19fe56087048cfb) (w 0x1a362e88b9b12e9 0x1efc2d7848f1629 0x210a247c9b50c0a 0xd7c1b8848f07c6)) (q (w 0x1c5400187050cf6 0x1a3438989210cfa 0x123e37e89210d62 0x1c4c5e184250d29) (w 0x1ea4277848f0c56 0x1bf4490867b0d62 0x56403d8baa891f 0xa2c2b284e9010a)))) (q (q (q (w 0x1c2c0a981450e26 0x136c31580310c16 0xeac2d684b30972 0x155c42283190cbe) (w 0x25dc38940318006 0x1b4a145c62b010b 0x121424b8713179a 0x1ac4237828b1126)) (q (w 0x1bf449087150e0a 0x1bf4018848f0702 0x17445ce40318cf6 0x1134042828b8c56) (w 0x1bf449086b10bc6 0x1c2a247c03108be 0x211425984b90a12 0x1c3437f84070902))) (q (q (w 0x19f4001835f0842 0x14261ea83db1242 0x2ca418e84ef06d5 0x117c28484b086d7) (w 0x1ac4490836b0e0a 0x1034178840e8a13 0x1784555828a8b5b 0xdac38285090e26)) (q (w 0x1bf449086b1091e 0xdb2018c0310cf6 0x18ac34640298052 0x2ca4449870486d7) (w 0x1784145848511f2 0x123e37e89210d62 0x16b21c3c003070d 0x6ac49f859d094a)))))) (q (q (q (q (q (w 0x125c1c341ab92da 0x148c38585290dc6 0xc624787130062 0x2c420e8881013d) (w 0xffc4f685b900a2 0x13d42ba88450f52 0xd3450184b90a46 0xe1e2f089210ba2)) (q (w 0xb2c38a85850cfd 0x18a4419829d0bfe 0x17842e8855711f2 0x24842b1867d0e26) (w 0x2824305441d8062 0x12c4242845f0c52 0x2252247c5e1095e 0xa741e5862908be))) (q (q (w 0x161416682cb04ce 0x1744162841d091e 0x158c33e87130bc2 0x2f921e5c0311242) (w 0x24841fc8715134a 0xf544c081aa883b 0x1bfc22f88930962 0x12f41af84210e1a)) (q (w 0x107440887050796 0x248400183870e16 0xa5c31441ab8bda 0xeac44981cf090a) (w 0x155c18c83e70c16 0x178449085d1058a 0x73e018841d0e0a 0xa7419889f109cd)))) (q (q (q (w 0x17ac314843701ae 0xf2c0d581cf11f2 0x2ccc34a89210ba2 0xe1c38580310bc2) (w 0x217c37142978006 0xf94212829d0a52 0x23e43d484ef0c52 0x2ccc34a85d10d62)) (q (w 0xffc00180310bc2 0x192284c921052e 0x6140bf8023017a 0x4ac4de840d041a) (w 0x1f3c26c845f0dc6 0x14242ab8319039e 0xd7c14b83eb0b66 0x178459986950e0a))) (q (q (w 0xc018841d1022 0x2ccc1af884280cb 0x73e00180310bc2 0xf6c1ea81bb0aa9) (w 0x1b8c1068b4b0b16 0xdcc27785290886 0x12f435886ff06da 0x73c00180310796)) (q (w 0xc0443385ed1242 0x10744088705081a 0x73e19884e68377 0xa5e1f5859d086e) (w 0x23e414b846f0375 0x1c1449085d10796 0xc1c3870b083a 0x15f45c4860a8377))))) (q (q (q (q (w 0x6ac0dd83770aae 0xc42f082c500ca 0x7c427a4065870e 0x174c1a684b90a46) (w 0xdb20d5c57b0afe 0xab438541bb80d6 0x2532156c331069a 0xab41c3c43901ae)) (q (w 0x19438982af090a 0xc49080310796 0x12141c389208063 0xc438489210aa6) (w 0xc3402f4065855e 0x149c38284c30dc6 0x13cc50c8a690f2e 0x56406b85970bba))) (q (q (w 0x5c451a8a010fc6 0x158c384870d0dfe 0x250c1a6856b0ada 0xc154892100ca) (w 0x10e202fc03112aa 0x24840328943069a 0x1f62156c05f090a 0xab406b825302b2)) (q (w 0x158c154805f090a 0x24840328943069a 0x196509836e80bf 0x83437185270336) (w 0x94c0ac82cb03f2 0x13c40738075054e 0x35c490834d169a 0x8a41158b408337)))) (q (q (q (w 0x804129824f02ca 0x6415382cb0412 0x248438686ff09e2 0x66e0cd870b01ae) (w 0x24841fc8b290bd5 0xab63e0870a8453 0x10c41b683a31209 0x10f4297870a855f)) (q (w 0xc438480030fa6 0x1c4c0cd89210ba2 0x17dc5df438780be 0x107603a8aa28797) (w 0x248430e83cb055d 0xab21e5c5e10062 0xf2c21c8331069a 0x10041ff87a9083a))) (q (q (w 0x1ac42b1843f070e 0x248401887090006 0xab602f87130336 0x11bc25885850595) (w 0xcc41a6870b0f82 0xc3148439053a 0x17842e880310e12 0x66c11487051242)) (q (w 0x2aac156805f0e26 0x1c4c0cd82290e0a 0x13c407c405f80be 0x3cc05c89bc8337) (w 0xdb401b80fa81e7 0x3cc21984b1079e 0x100420e83eb0336 0xfe4382846f0d62))))))) (q (q (q (q (q (q (w 0x45446f40379242 0x17c37e846f006e 0xde49083f90e0a 0x19a2079c4970e25) (w 0xc44aa87090006 0x26940cdc713092e 0x8a649080370f52 0xab62f18bf30e09)) (q (w 0x1c4a079ca8301e5 0xd342a983878da6 0x1c24490848501e6 0xab444983810062) (w 0x1832079c0310452 0x1214149855d148a 0x174444b86d30dee 0x154c3e087130ac6))) (q (q (w 0x1ac4198834d0e16 0x1bf401887090006 0xe490837700be 0x24842428497070d) (w 0x2ca438283771126 0x10da018c92101e6 0xdc01885d31556 0xc4908b290e0a)) (q (w 0x18ac0cd400381e6 0xe02f86fd0006 0x2242018c377137d 0x252438140378606) (w 0x2484574871080bf 0x39c07c40f38e0e 0x2a92079c06901e6 0x66e490871108ea)))) (q (q (q (w 0x2f8459142298842 0x127c24e8be5082e 0x18ac3db85e107f2 0x10f41a7805f0e22) (w 0x174407b80d507f2 0x1a4002800d01ce 0x66c07981150d2a 0x17e07981150d2a)) (q (w 0x3541fc85930cb5 0x39c07b800d000a 0x1c4c24b82290e0e 0x3cc08a869500be) (w 0xd5c081405f80d2 0x121432d871281ab 0x39c21e84390ba2 0xfe4002834f0cf2))) (q (q (w 0x33c49b40f38e06 0x13c40768a968207 0x1a54439870281db 0x3b4037807508be) (w 0x22543db40ed89e2 0x117c1fc87a50e26 0x11fc2f580848337 0x117c1fc819b0e22)) (q (w 0x1a6c06487fb01da 0x1c0c0798075010b 0x3b40c68ab081db 0x3b4081808481db) (w 0x122c3f9408587f2 0xfe454f8ad881db 0xb7409e419b89e2 0x227c2ca85690bb6))))) (q (q (q (q (w 0x12d44cd854712d2 0xdb4198834d0e16 0x117c2fb870912aa 0x15845b3831f0e22) (w 0x8c40cd87030006 0x1c342788019019e 0x2a740794085810a 0x121406780c9002e)) (q (w 0x2c5c04283f90f6e 0x5e04283f90bd6 0x10ea079c1cf0871 0x12144a1813d8ba6) (w 0xfe415d879515a6 0x21600b8713010a 0x1c0c00b89270e25 0x5e04287110006))) (q (q (w 0x21620b80ab08b9 0x29aa055c1b90595 0x7d4419419b8bce 0x6e62f086230f02) (w 0x1f41a6852714b5 0x2d341a68064839f 0x165c33a881c80cb 0x206405d85f90bfa)) (q (w 0xa1411185bb0a0a 0x97c0e281ea83eb 0x72e0e583aa83d7 0x1c6a114c4031049) (w 0xc9c4c4423184fe 0x136212fc1510016 0x182a149c151064e 0x2ab437742ad88fe)))) (q (q (q (w 0xa1439342dd8dda 0x2f84269430384ee 0x1c1c4568770864f 0x22b43ab43878eb6) (w 0xc1c36743ab8e96 0xb1c2c186148797 0xb1e13c85d7150a 0x100e06480cf06fd)) (q (w 0x17f40ec83910fe5 0x27944e682cd0592 0x10c020889a83b3 0x90c117809e8083) (w 0x1bda021c24902a2 0x118c58343918122 0x117656f84ab095e 0x2eb2261c4b311e9))) (q (q (w 0x14a401344e78a0a 0x34e069888c804f 0x119a270c40109c1 0x145454944678b8a) (w 0x13ce2e487ae89e3 0x1182141c5c70505 0x9c0a544618b22 0xc2e28c830a8297)) (q (w 0xe5a27ac5c710f9 0x170c1c54397860e 0x29e28180a68717 0x722157c5af055d) (w 0x271c0ec41c993be 0x42628f810883b3 0xbc2281c51d0df1 0xbc6206840f138e)))))) (q (q (q (q (q (w 0x27a284c51b0ead 0x2ab43ae45158016 0x14be1ec8a2a8a3f 0x129a2a9c9e102fd) (w 0x1f422aac7d50b02 0x15762e984b90a46 0x1d7a2b0c0cd0491 0x15ee3b58aad0036)) (q (w 0x3ea093c393024d 0x2b121c9c07901a2 0x6c376457f87c6 0x189c1b445838df2) (w 0x162e19488c08b0b 0x143628681610f41 0x1e3a2c8c5c11079 0x31c34145938936))) (q (q (w 0x2e431a45ad819a 0x87e03a821e8b8f 0x1c9c55684c90ec9 0x132655687650312) (w 0x1ac2eeca9d0ead 0x20ac03f45eb8922 0x1cb42f285eb0d06 0x45407b8aad0eca)) (q (w 0x2d9425445eb81ea 0x1a0c22f806b0bfb 0x16dc11781030f8a 0x3dc08a84910bd6) (w 0x1324556876501ea 0x300c2db8b728bd7 0x17fe55687650922 0x11440aa86230b25)))) (q (q (q (w 0x1f1451180b3089a 0x55655687650992 0x9145468a45083d 0xa3c16881550b6e) (w 0x132424885ff05be 0x1f120aacaad0eca 0x2d9421583eb152a 0x1d9408a849102aa)) (q (w 0x5562f580d7155a 0x23aa215cb0f0ead 0x1a0a2c9c1030b6e 0x10ac3598a91156e) (w 0x1324556876502aa 0x1d94577884e82ab 0xfc020442b955a 0x20f45f887d6807f))) (q (q (w 0x19c34140418b82 0x39434144c980de 0x10ac39345ff81ce 0x164c2ff877102aa) (w 0x10ae06880f501f6 0x3dc58686b3043d 0x82c353421f81a2 0x1e4413387f70992)) (q (w 0x34407b82a70df2 0x1fc2268ab08b27 0x245c1fc802d1446 0x4542f58771065a) (w 0x1fe06880f70856 0x87c03f85930e4d 0x210452080f680ff 0x2d94257459381a2))))) (q (q (q (q (w 0x87c2c9807e8bd7 0x39c1338ada80ff 0x2c443b882c9122e 0x1fc39382a701a2) (w 0xc7c5b284b0843f 0xcb448b85ff08be 0x87c08a81550ee2 0x1fe215807f01a2)) (q (w 0x344081802b16b5 0x55623787648207 0x2604449849503ed 0x1d943a18787043f) (w 0x164e393842b80fe 0x1a0c1a78aab0871 0x2ab43b885ff018e 0x1836066807f0eca))) (q (q (w 0x1c9c1f181150d4d 0x3ec237842b0962 0x10ae03e807f0eca 0x10aa30ec099022d) (w 0x634314442b8c1a 0x1dc42e8842b0eae 0x183603f8765155a 0x20a231ac2d30b25)) (q (w 0x183431a859305a2 0xb6c536460d8dba 0x290407d859311b6 0x18361248a4d0c1a) (w 0x1edc13084570201 0x1dc430680e50c86 0x92403f8765155a 0x28ec449426196b6)))) (q (q (q (w 0x986130807f0eca 0x29045b284f70b09 0x1d5c284805900ee 0x115e03f87650856) (w 0x164c08a8b651581 0x10ae03f87650856 0x17fc215845701e1 0x1fc3b28aad0ee2)) (q (w 0x3e2130c261028e 0x290406685ff0856 0x2ab43b88261018e 0x285a130c07f0eca) (w 0x104c20783ef07e2 0x186c1db83668857 0x10ac15d859907a6 0x2e424286a7081e))) (q (q (w 0x3d402c8ab10992 0x16fc3c3875701f2 0x343c782610a06 0x2ab43b880e7007a) (w 0x216a1e9c07f0eca 0x6041a2445781ce 0x246c1b383070612 0x60633986490cd6)) (q (w 0xee404a81050225 0x11a41f083670302 0x2ac424282bb08f2 0x3e402c84c90d4e) (w 0x1e1c22b875707a6 0x140c37c82350e86 0xf4006878f04c2 0x1d94556877101ce))))))))) (q (q (q (q (q (q (q (q (w 0xac341409580fe 0x3d406b87ac820b 0x2542d6878f1476 0x10c1448100812b) (w 0x13242d684010c86 0x27b408486a700ce 0x21c44b583310c4e 0x1dc413086f900b2)) (q (w 0xd7c03f8765155a 0x2542c980f907ba 0x1d92084c2610a06 0x19ca089c07f16ba) (w 0xdc089848b092a 0x57c2d0822b0c72 0x17fc129824f0032 0x1d0c3c3810901ae))) (q (q (w 0x98437c8aad0ee2 0xde03f87650b7e 0x6fc2a587cd02fd 0x1fcc1ee82070abe) (w 0xac424584950a5e 0x183c3a18787056e 0x98428180950df2 0x2d7401b807f0eca)) (q (w 0x1a0a01bc07f0eca 0x1dc4548845714aa 0x1d5c03f8765155a 0x4145ad4037806e) (w 0x25621d8ab10802 0x252082c2a70415 0x1dc42e880f71556 0x25603f8765155a)))) (q (q (q (w 0x10f4242834f0bf9 0x16b42e383eb0f6e 0x1dc42e8846f022a 0xdc2c985bf155a) (w 0x25604a807f0eca 0x200c1e78a1d16c9 0x10d424e849f0952 0x22a448f4109890a)) (q (w 0x2e541b386270662 0x1dc43ab8b6500c6 0x98428186f9155a 0xdc2c981150d4e) (w 0x188a089c07f0eca 0x90c168818185be 0x174421b88a90b5e 0xd342868782837f))) (q (q (w 0x42408981bf0662 0x35c2ff80eb01de 0x1be45568771012a 0x1d94237811504c2) (w 0xde01b859300fe 0x11bc01b8a3b0955 0x27da01bc07f0eca 0x20d203fc5bd09fe)) (q (w 0x14642ce8a75061e 0x4261018a58812b 0x6e2089c4750e21 0x1c0c31586b1031a) (w 0xc3818a9f0006 0x176402341bf8ba2 0xf5408985f50b32 0x1c342c783dd07b6))))) (q (q (q (q (w 0x2b3a023c7110b76 0x17dc1f387a907f6 0xc7403c836d07ca 0x81e00b87048407) (w 0x2892105c0171241 0x5e438584c70ba6 0xe5a0bcc15902c2 0x19b4288422b88de)) (q (w 0x19cc41a866b04b6 0x5f425f82f3076e 0x1c342a4854b0456 0xc2c4c784210dfe) (w 0x220c198817900ba 0x1c0c183896b07ba 0xc29885bd1242 0x144c0ba84bd0e22))) (q (q (w 0x1b3c279837880bb 0x108437f870d00ba 0x1c0c28983071242 0x248410387110006) (w 0x194c4b3405d8e22 0x165409a85d908c2 0x151c2898969113e 0x1bfc38683dd094a)) (q (w 0x11c289805d0db6 0x2ab4361858f0766 0x1742a385ed0a26 0x5c23d8704808f) (w 0x5e602e80470e0e 0xf8c367884311fd 0x5e41e58703069a 0x17438585470a26)))) (q (q (q (w 0x11c38380170e0a 0xd341b64047879e 0x294c38188430602 0x5c382850107c6) (w 0x11c2c74179879e 0x11e02e85470a26 0x1cf423681790961 0x1743858513080e)) (q (w 0x112c06e825082f3 0x14f409a81770bb6 0x1bfc3868969113e 0x1c1c02385470a26) (w 0x1740bc8705002e 0x37623a805c808f 0x4843614047808e 0x24ac1b741218a8e))) (q (q (w 0x163c381884302ee 0x176c33686db060a 0x24c06e889f0bb2 0x5d429685130dfe) (w 0x1fc18084bd09ba 0x170c2a38ad1025e 0x11e02e80470242 0x11c34a820f1541)) (q (w 0x11e02e85470a26 0x136a02ec3331421 0xf44257407f873a 0x15f443086288127) (w 0x134c1d2870e81bb 0x248439e831d04ba 0x4be1ee8ac08243 0x11d413f81d90961)))))) (q (q (q (q (q (w 0x94452784ea826b 0x5de2d083eb0b3a 0x123a0bcc2a50c79 0x2de434085630a8a) (w 0x834001870307ba 0x2564388417d8ba2 0x1bf4389817d03b3 0x128c4bd81f682fb)) (q (w 0x1bf40be82078552 0x2ecc39e86ff0e1a 0xf74547417d8dc6 0xae432684768457) (w 0x175c428854f0faa 0x1c44569840908da 0x249c38180030cfa 0x204438286ff0e1a))) (q (q (w 0x2ecc02387090e7a 0x95c0ae425b8dc6 0x17e42fa81c1056e 0x1c4423686ff0e1a) (w 0x2b20e0c7030006 0x103417880230b46 0x16642ec85db081e 0x1c4423689c884af)) (q (w 0x260434842618006 0x17d424a82610322 0x11b4386804704ae 0x2ecc38180030e22) (w 0x157438542618dc6 0x1032152c15902c2 0x70412685a104c2 0x11b45d9870d04ae)))) (q (q (q (w 0x1c0c15280030e22 0x70637180470e12 0x119c2fa859905e1 0x194c3328a3284af) (w 0x740a086470c96 0x95c2c3818302fe 0x11ac0e084a707aa 0xc388846d054a)) (q (w 0x1c2437f870d0e06 0x763718bb3008e 0x7061ee846d0961 0x1c4212bc54f0abd) (w 0x1c4c00e81bf0382 0x204439e817d04b6 0xcdc2b9401d8e0a 0x19c43318685003e))) (q (q (w 0x2afc24684871722 0x1c342c7858903b6 0x5f61ee84070dfe 0xfc03083f50219) (w 0xccc02e848d003e 0x2de40f28252807f 0x1e9c17b81ff02b6 0x7c2118119084e)) (q (w 0x2d842438b910cc6 0x1bfc386817d007e 0xf7437185bb080e 0xfc2388abc807f) (w 0xfe00b870707ba 0x48202ec0e10a19 0xa2030c5230972 0x2cc4cd85f70662))))) (q (q (q (q (w 0x1b8c2d984b3159e 0x1a940bf4029863a 0x4361f1820f0b1e 0x1a54101833100b9) (w 0x1c2c0b08029021a 0xfc381831d00c2 0x5c38386e30e12 0x1e94371801d008e)) (q (w 0x7410587111766 0xf5424684a6803b 0x108449081128053 0xbc34d403f9516) (w 0x87405480fb0146 0xf8c34a8843022a 0x7402f83cf07ba 0x1bf400181d8803b))) (q (q (w 0x12c41ee801d0e06 0x1c1c00b870508de 0xe040cd4003807e 0x7653b8892802f) (w 0x184c14083b315cd 0xfbc1c688190f3a 0x31442c84130b32 0x222017c46f094e)) (q (w 0x85c4b180a1073e 0xef4517403f834a 0x14a43e7836f073a 0x154a023c31d0106) (w 0x1c94001405d82b6 0x1864b0800280bf 0x2bca044c2910005 0x179c31140a189c6)))) (q (q (q (w 0x147a086c5cf0153 0x32404f41138036 0x4862a386aa8233 0x1d9206ac0e701a9) (w 0x5a0bec771155a 0x26ac0f34017893a 0x77c2b881630337 0x117c1c541638572)) (q (w 0x17cc5ff841e837f 0x65431441c188be 0xd340dd809e832b 0x7745be41bb969a) (w 0x76611187b104a2 0x76e2e8849d0169 0x2a4452a8457013d 0x80e1d884b083cf))) (q (q (w 0x2c32105cadb1181 0x21da12dc0c701ca 0x584286899b0222 0x1f1c4b882488223) (w 0x272a130c29113ae 0x2acc3ac429180fa 0x214424b8554854b 0x5342b042f188da)) (q (w 0x44e0898768829b 0x12e41a683210681 0x1af405c81c0860b 0x2d520e0c13312d2) (w 0x49c18841bf837e 0x170c3a0430991ee 0x1b54001430b8a8e 0x38c19c842e861f))))))) (q (q (q (q (q (q (w 0x35c0ac8a5081c7 0x10ea188cb4510a6 0x39c04f433981ca 0xd1608a87628683) (w 0xa1b3c34114dd 0x394537420b8416 0x1304185436786ce 0x248a185c547141e)) (q (w 0x11b440d4379921a 0x1bac18386ec8717 0xd44486836e860f 0xe5e0058c0686a3) (w 0xe7e372827f0df1 0xece00a80110a29 0xee61a98449087d 0xe5a1e5c8b90e35))) (q (q (w 0x75c54443978022 0x9a61348a8887a3 0xf4e23e847f0765 0x10620bcc29f02f1) (w 0x2162f1847d010a 0x7e2a3854d003d 0xa1edc1f916f1 0xf1c41943e1909e)) (q (w 0x108e2e8849f0f3e 0x105c24e8be1163d 0x2f2c3da81b90e8a 0x1bbc2e883f90846) (w 0x108e356862b0036 0x1be2213c39b172d 0x23cc460443f8cba 0x115e1fc85d1163a)))) (q (q (q (w 0x11865648b17089d 0x1144311829d155d 0xa144798a230832 0xfe421d80d7163a) (w 0x119e37c84750ba2 0x188c37b828f15b5 0x2b24511841908a2 0x1ab422b84670006)) (q (w 0xfe42e88b1d0846 0x119e1698ada88af 0x1c942bb81e706b5 0x119c3148adb05be) (w 0x1184511841908a2 0x2c7421186ad1592 0x115c1fc85d1086e 0xca441186f088a3))) (q (q (w 0x1bcc47983671182 0x1144001828503ea 0x1be423a86ad0dce 0x17441fc8b1d0846) (w 0x10fe37d8423087e 0x127c58e88f31445 0x17441fc843f0702 0x19ca21fc6fb0846)) (q (w 0x10b431c8b770aa2 0x16642ec80bb0182 0xf3441f88190b2a 0x10b62dd8223050a) (w 0xbd42d4818101f5 0xc7405986b3083a 0x16bc2f38a2285eb 0x20fc1d788b688a3))))) (q (q (q (q (w 0x1bba22bc285085a 0x108c37c843f15d2 0x79c37544238df6 0x12c434983dd022a) (w 0x11bc4518003154a 0x1b3a21fcaad0dde 0x1bc454c834d060e 0x12041458a83002e)) (q (w 0x1f1c2a283a51676 0x174437686ad13f2 0x1ec2183c5e10c56 0x216414e83eb135a) (w 0x174444984851366 0x119e33a883488c3 0x1be418384610005 0x11bc55686ef087e))) (q (q (w 0xc1e37d84230dda 0x19da211c5af0835 0x10fe50c8b4d01ce 0x118623a8977060d) (w 0x160c37788f30ff5 0x8fa234c461080e 0x72440b856d0346 0xf415d899d02e2)) (q (w 0x1b9c24b82b508d2 0x1bc42de87fb0dea 0x11842c186ef0e2a 0x298211fc307080e) (w 0x10fc03583550a5a 0x11842c186ef068e 0x205c3794469880e 0xc7c24b82bb087e)))) (q (q (q (w 0xfe418388f30836 0x118420385830dde 0x10fe1a38b528837 0x106c0028469063a) (w 0x1bbc37c823f1796 0x8fe20384610b06 0xd342e984b90891 0x13ec54c84e71432)) (q (w 0x11842c186ef047e 0x125c183423f880e 0x106e11f86eb153a 0x972224caad0b05) (w 0x213433b425d863a 0x11861fc8b17170a 0x118420b804b1705 0x17444248ac7062e))) (q (q (w 0x12e54183f9134a 0x1186372839f0f21 0x3ec55b80e5154d 0x17ba234c11501ea) (w 0xa23bc381093a 0x274c2c6422f845e 0x6c3b044798ada 0x39c50c44878f0e)) (q (w 0x50e0a18002891f 0xa119c2350465 0x91400142418482 0x90e1218002848b) (w 0xa144c2890005 0x344001428f851e 0x91e123800281a3 0xa124c2490005)))))) (q (q (q (q (q (w 0x33400140c7818e 0x51e0a38002819b 0xa14dc2350535 0x524001422d845a) (w 0x53e0a780028293 0x55a0a8c1510005 0x8d41314157846a 0x129635c800284c7)) (q (w 0xa254c9010005 0x245c00144b3921e 0xa5614a8002897f 0xa260c7550005) (w 0x244c00144c7923e 0x134e3ff80028993 0xa275c7c70005 0x2cc400144f39522))) (q (q (w 0x140e57e800289ef 0xa284cadb0005 0x47c001450d966a 0x14464d08002823f) (w 0xa289c2350e55 0xcb4001451594ae 0x14665758002865b 0xa28fc9e70005)) (q (w 0x295400141898312 0x14f64f180028a5f 0xa2a5c88f0005 0x272c00145398a72) (w 0x154e41480028aa3 0xa2aac9790005 0x1afc001455f8fce 0xa3614680028ae3)))) (q (q (q (w 0xa2b9c9110005 0x84c001457d9806 0x34e06980028427 0xa2c1c97d0005) (w 0x8d40a940cb8196 0xfce1f9800282a7 0xa2c2c7f70005 0x97c00142938526)) (q (w 0x72e11a81ca84bf 0xa1c3c235070d 0x179400140438086 0xe4e1c980028b0f) (w 0xa01bc0370005 0x2d6c0014589949a 0x15862b080028b27 0xa081c1030005))) (q (q (w 0xe1400141e783ce 0x5360a68002870b 0xa1e1c2350785 0xa44001425b84b6) (w 0x98613080028523 0xa1c5c38b0005 0x8d412e400385ea 0x7240d78b8e846b)) (q (w 0x165c3ce85bf0a1e 0x18642b6856b0c2e 0x9761118386835f 0xbae175853f01e1) (w 0x18fc15882b70cb1 0x14fe47e877285eb 0x143c37781490ed1 0x11d421645a38a3a))))) (q (q (q (q (w 0x123422b84a6885b 0x11d441f853b085a 0x402216c285015e 0x2d0c0dd445388a6) (w 0x242431441bb869a 0xd242ba85270fb2 0x10dc2d985af0872 0x5021a4c34d0ba6)) (q (w 0x5062a3854f0c6e 0x269222bc27f0c75 0x54c26c45ad87f2 0x105c20f85b3019e) (w 0x170e06788a682a7 0x19c416484df0545 0xd3c07384388547 0x9342cf899a89bf))) (q (q (w 0x1d7449e880c8b8f 0x73c0a385608bc7 0xad44bd81f2839f 0x24bc30c856b0ada) (w 0x1d744a881cf0dda 0x73e34f83e30e5e 0x12e450183b9034d 0x174c0e782910a46)) (q (w 0x22430786c5069a 0x79c24b82bb022a 0x1d7a0d3c49b0eb6 0xaec24b81a7102e) (w 0x187c16c8628834f 0x74c1498086839f 0xec2648115051e 0x13cc03a83210492)))) (q (q (q (w 0x16ac122408782a2 0x7ce0b085c683a7 0x7cc14e88cf09d9 0xa4e2e686a283e7) (w 0x57e0af80df04a1 0x1a8437785211729 0x602128c06700d2 0x106455b81d3089a)) (q (w 0xfec19482f9099e 0x114417f8a2f089e 0x344364805f0112 0xb7c25086228303) (w 0x161c2d482fd156e 0x6041bd8887162e 0x17c044845105fe 0x164a0c0c0d10d92))) (q (q (w 0xe042278a23099e 0x224068818106ee 0x35c2cd88d88303 0x173c05b883f0ed6) (w 0x2f84265822908b2 0xfcc1fe84e30a22 0x1bbc06880cb045e 0x1dc423a82670312)) (q (w 0x28400140b78112 0xe068845109ee 0x1a8400189490e99 0x34c3458ab7022a) (w 0x62406880b70302 0x17c044877105fe 0x45417140038d92 0x2dc43b840a1842e)))))))) (q (q (q (q (q (q (w 0xf8205bc2e50c56 0x2dc0f6862105c2 0x6d405086a107c6 0x53c2d8822d0dee) (w 0xc12482430abe 0x612001c0d10d92 0x83c3a680630a3a 0x18e06882490256)) (q (w 0xe24045803f0141 0x2cc03186a1022a 0x16dc116868b036a 0x90c2c28151029e) (w 0x1bbc06886c90492 0x14fa01fc71d0312 0x1dc4133800308ea 0xfe38e803f0112))) (q (q (w 0xf0c2918bf90ed5 0x3dc02380d70dde 0x2cc2d983fb083a 0x1dc2023c6c91056) (w 0xa7423a84851366 0x1dcc12784b1153a 0x88c3a683df124e 0x22e3f084b080c7)) (q (w 0x18c06b80f704a2 0x45435083df0b52 0x1062031c74d156e 0x1a841ef806306c2) (w 0xfc38e8ab7022a 0x110c33840638e9a 0x2865118c0f14fa 0x12ac1ec848b0ce1)))) (q (q (q (w 0x28432c40b78962 0x1ccc3b685ed079a 0x2861fe841908be 0x206433980c10c71) (w 0x1dac2458bdd02ca 0x173c60784ab016e 0x18ac00a8975075a 0xac4050877108fa)) (q (w 0x93c44c829d056e 0x2943a687330eda 0xff420c845f162e 0xf7c35040158446) (w 0x29608a80a18962 0x93c00a82bb0ee5 0x117c05280f501ae 0x88c3a683fd0832))) (q (q (w 0x1c7402380630d16 0x2943a64015807e 0x3ec1c480a0808f 0x170c22f8007008e) (w 0x24942d240078e9a 0x1e00a871d000e 0x25a200ac1791259 0x1dc4023c54708ea)) (q (w 0x168c17687690c56 0x9240958731029e 0x1ec2031c2bd0722 0x18c14e80a1965a) (w 0x2de08e8b5880c7 0x3141c387d71072 0x32e11186c90eb6 0x20e4069cba50ee1))))) (q (q (q (q (w 0x2dc11e411d8d92 0x47440c82850ee2 0xe4406885c10446 0xe4205bc0630172) (w 0x42a065c0b70196 0x1684040824f021e 0x26f41c4821b0146 0x224c1e783e30d42)) (q (w 0x32c063846f0962 0x18c05c80b70eb6 0x18e15e829d0d92 0x99c02f87fd0141) (w 0x1b2414e82bf00c6 0x20625b874c80c7 0x17c40c80b9116a 0x212a050c6c904ce))) (q (q (w 0x92a051c1e103ca 0x19c432288c3088e 0x153c32c854d076e 0x32e2368aa4816f) (w 0x196433280b7003e 0x163403082230146 0x24742a3854f0ed2 0x9542dd87330eda)) (q (w 0x32c3b8401f87c6 0x22d439d85fa80c3 0x2dc030875a816f 0x2a842a285470ed2) (w 0x1d343b885bb0446 0x1464521876880c3 0x1a841f1801f00c2 0xb8c0fc821d0f12)))) (q (q (q (w 0x20e43b880630142 0x4a00fc7730d92 0x1d6c3b485390172 0x1b240c4829108ea) (w 0x186133896504ce 0x152c00985550809 0x62423a875b1292 0x99c030874d0536)) (q (w 0x6940d6821505c6 0x1b2441c8771003e 0x97200fc77300c6 0x1dac3b48291004e) (w 0x146c282850f0e9a 0x1dcc3648839003e 0x1d6c1778006803f 0x1e16287691146))) (q (q (w 0x19940fc8acb0611 0x19642cb82e308da 0x131413389db12d2 0x172c2a3805d044a) (w 0xa0c00381330e72 0x1dcc031876d0a3a 0x88c2e0801f0dde 0x226406b82ea800f)) (q (w 0x1dac40c81610172 0x18ac17382671762 0x1b2428e80070ee2 0x7c377877300c6) (w 0x1d6c24a8892800f 0x151c4708769007e 0x7543b884750b2a 0x1ccc133805f0112)))))) (q (q (q (q (q (w 0x9e3648007058a 0x14c121822d0325 0x1da2030c0430972 0x3c43b58061008e) (w 0x5fc02c815902c2 0x4ac0e18771030a 0xb8c124862b03f2 0x2e4013804785ce)) (q (w 0x1b24003851d00c6 0x9e00f86ef0ee6 0x1b2428e8063008d 0xfc3ad40478dde) (w 0x151c2cc8769137a 0x1dc423a85950bf2 0xb1402382670112 0x2243198770808f))) (q (q (w 0x17c43f4406184ce 0xcd40098127113e 0x7e43b880ad0322 0x18417382e30c56) (w 0x26f4209859907e2 0xf43ad889308de 0x9c023838501a2 0x147403187330eda)) (q (w 0x7c3778773000e 0x1d6c0018768803f 0x1c00f85bf0b7a 0x2bbc28140038ee6) (w 0x1bba003c03f01a2 0xfc003801f8932 0x35c03380f6800f 0xa9c082824f0d42)))) (q (q (q (w 0x544110822f0d16 0x140c12482430dde 0x93450a82ca804f 0x1a41208221054e) (w 0x7c01383850292 0x8bc121401f84ce 0x7e00f8790804f 0x1d6c23789770005)) (q (w 0x7c38e8115000e 0xfe2378aa4803f 0x7c35080070eb6 0xe0c09682f4803f) (w 0x88c2e088190472 0x18606c82f4808f 0x1c72031c92501ed 0x18c17d40a184ee))) (q (q (w 0xc741b6834b0806 0x2441fc882b083a 0x14c06880f680c7 0x148c1fc806306ba) (w 0x107418e836d06e6 0x3da056c82b0122 0xfe41ae8053082a 0xc741b683730a46)) (q (w 0x20ac0318091083a 0x1be41138782816f 0x155c1fc82ef0ee2 0x2b405b8b130396) (w 0xdcc2918063072e 0xfec2d9831d0106 0x18e4158091083a 0x2a056c39b0905))))) (q (q (w 0x15fc353400b877a 0x2b403140b78ee2 0x167c4e840cb87f6 0x4162a0823b0e2e) (w 0xfda085c1ff1331 0x42c13784b108ca 0x1e0c2a08793020a 0x2e943c387710df2)) (q (w 0x2e427d8523007a 0x2e5c589823505fa 0xfe41f580af0196 0x20ac0488063079e) (w 0xcb8b82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150150837085292667578302660231172),(1,963876433867817046),(3,1031441976706908212),(4,1884323),(5,981899631423709317),(8,119860593524871),(9,563000536660934676),(10,262473513872351464558688509956),(11,9445881518899636953303),(13,16980287575),(14,17047404629),(15,125908443381812),(19,103364026327092),(20,6174728271),(23,4685950427965478682677),(24,17047478477),(27,16912449588),(31,696337),(32,3911007010341976834054),(33,1031427678694064180),(35,17614380478176043070876662926969815046),(36,3911115110478942584897),(37,77076954059761539832152104),(38,118211795378312),(45,6308945990),(46,468401852191678500),(47,869298643609600052),(48,32038969473756370114232324),(49,1031441426817876169),(50,70126220901794977823129734),(56,923348437818286213),(63,8560320689428623818916),(64,117661166968918),(65,1031441426616492201),(66,626464763342024317485643481222),(67,8449514115396881391668),(68,139101174472756),(69,117107921125445),(70,139649050722388),(71,122607224619151),(72,163),(73,6308880457),(74,2535563674273300569215257234710534),(77,7637744768020833730696),(78,1148557006153941079),(79,9798992004),(80,963875879145414709),(81,7449518127),(82,7896075746792631353417),(83,4280122063292744507433),(84,9445881518899100082366),(85,35738289152045),(86,138553297944785),(87,67),(89,1031441426750709908),(90,1108007568822427798),(91,138552827576444),(99,10000425012),(101,76170776203890129578033205),(102,10000310324),(104,14295408692),(105,1135024759613333524),(106,127008023134343),(109,745559),(110,5172623584951930275257692554887330),(113,51682885574663),(116,68725181480980),(118,262472003194750851079660224556),(121,67103315764164038528655458),(126,549473243426676786),(129,117107183362100),(130,19275956131821927680624777510080643078),(132,68723839180841),(134,9445881510652762874046),(136,468430992471277609),(137,139103523487844),(140,117107988676740),(141,8043721778971679006760),(143,81922609545268),(144,4612154448318535475241),(146,10134478901),(148,1040487),(151,696393),(154,4612208485467421163585),(158,1040453574143393942),(159,10773348923201055662084),(160,309517956960900548364993863684),(161,95119098552372),(163,92919806599220),(164,125905424130100),(165,76473118411317473239965865),(166,103365703934004),(167,125905692565556),(168,125905155432500),(169,584376917663399194190295662645),(170,138552693194845),(171,1026915284114505781),(174,32039928803539491790110764),(175,3355779079),(177,69825900986415),(179,807170154911494033511581073480),(183,4026966035),(184,69825297104934),(185,126455716831366),(187,74357129228999522687541286),(190,138552828133500),(195,9408979019154983493822),(196,117110941753396),(198,1826889),(202,631423777755140872551546732710),(205,4685968424769251753998),(209,17614340000011127101951973209923690502),(211,76472380415442184647114804),(212,11207688245),(213,9372022475663905243337),(215,21103644618595827572617410329906200629),(216,69825901346857),(217,9445602264933595349041),(218,102266259734690),(220,77380661434359819607441570),(221,1040449725382860996),(223,64379912048927321551708201),(224,527400239652400104080677445673),(228,314471832664633096645871386660),(229,4787215711312213236697871265628213),(231,77078245480485829779923105),(232,32040002504946844288008236),(233,135800693096500),(236,2150190453584585937943940529537028),(237,140202431144086),(239,3355828239),(241,12818227222),(243,118210990178356),(245,105016045478050),(249,77380661294670157846200361),(250,4612149939770971562024),(251,477431043759554625),(257,6376095823),(259,69826102444097),(261,7933059321779763331124),(265,9335083936123962064948),(271,58279821066305),(276,9076816019291618295955),(277,8523579465),(278,12550823988),(279,12013690932),(280,954868682508107837),(281,102266595065909),(283,126456722956352),(287,959377234501894184),(288,103366039732276),(289,103366039601204),(290,97867541938228),(291,846774597487591476),(292,103365100077108),(299,562993938785738793),(300,4094124070),(301,968384432145850420),(303,76473007717344430653481012),(304,9408979013654874849332),(305,12013756469),(306,1022421581635739802),(308,17614339910880350967769306588158156806),(310,8389140539),(312,1783483730917580844),(313,68727262117947),(321,562979093835259945),(323,8389361709),(324,106115557187636),(325,631425893818038048723517841570),(326,77380661434346621575004212),(327,106115557072948),(329,414377898989232148),(330,1153060604707446836),(331,74357129229002821289697363),(337,2576128490155799620174094575042601),(338,139651399196744),(342,9335178530960543686844),(343,5192923323600253524790751226568840),(345,50583642497097),(346,8523595835),(353,454899300049502253),(355,572025876515373109),(359,56629010014249),(363,12013199425),(366,117661972627496),(372,125357211328576),(376,8523849813),(377,60478038868009),(378,32038969473756369778688004),(379,37782953658532082238308398),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(385,138551350501429),(386,76170886965429261672456325),(387,106114147401768),(389,7858979576871576707132),(391,1157533419082653748),(392,574474001885821943895133003829),(393,11953940561512800755716),(394,139101174259764),(403,71335183677961896652873934),(405,70126220825214540153864254),(406,120960709206068),(407,1026937276964839556),(410,563009333223923732),(412,1108007568553951379),(415,17614360282430403414693036235013111826),(416,118207634620548),(417,17046528094),(418,9445881489759759777937),(420,9408879931166014693577),(424,74357498236005667703390343),(426,122060220784775),(428,77),(429,1035941177416278150),(433,117112082866309),(434,15089914069593136472110),(435,1040453574143000708),(437,77078356084376432981581986),(442,15053020595190753755202),(444,74357498236005668173193351),(446,486445939729702929),(447,932334193106534532),(449,468396903785209861),(453,5460799252952831926324),(455,468425493705203782),(456,140200686117036),(457,959377232287113268),(458,11953981107103586623492),(459,981900731069595794),(460,1076480171736342663),(463,1135012670488420392),(468,8389238857),(469,9298113886226611609650),(473,14631420108),(474,57181517660239),(477,120960574595205),(482,1108003719927685270),(485,117661972824128),(486,563000534513369133),(488,262474118076943804446558969862),(489,139103053717710),(493,97314161885257),(502,2576128482901506729126833940480006),(505,117111142899764),(506,6308945939),(507,262471399174571908733356851244),(513,959380530956247174),(516,8523726907),(517,3837197511650619736100),(521,50583239688212),(525,117110941745192),(526,950370033166598281),(529,138003005079700),(530,1044949476249747601),(531,959381633353982085),(533,287234129043011769866463117318),(534,68725315641384),(540,122060220711062),(543,968387732828618887),(548,92367298945064),(549,1783483730447704105),(553,14832582811),(554,9372053993164111397014),(555,563017029805318209),(558,309517049823881541315880927276),(560,138551351377960),(563,17614380569794185001388763292597895172),(564,7932969238792099733544),(565,8389304397),(571,9408947489558740263112),(572,572024229865324591),(579,68176902283348),(583,1040449725718405255),(588,532521),(589,1040471),(593,8523472958),(594,77078356084364335333507124),(596,103363288014900),(601,117112082825268),(605,15436906723),(607,118211795779636),(608,1139514621251829812),(609,9076870067981147463751),(611,1031422181135917108),(612,124805576818740),(617,1026937826451808308),(623,122060220735623),(624,135254360244371),(625,16913244367),(626,122609573920912),(627,15436415081),(629,1148557007965921332),(630,495453140528185385),(631,8043748802220925706402),(632,454910296508121096),(633,110511657099316),(634,563000534983155748),(635,1031445275242733620),(636,8560284658432313163912),(640,68726255427657),(643,56631426146377),(644,887312490618208308),(646,118207835955252),(648,117109935079476),(649,70126147096801535897665589),(650,968391031362986036),(655,66498779337645338905329716),(663,118208238608436),(665,4058562946884010631206),(668,666601471106318388),(670,7859209280796557885492),(672,29140078370836),(673,55531041890345),(677,563005484463366196),(680,69218419633342799179481140),(681,77380661164101506740518964),(684,7181500489),(685,8560320698774472466596),(686,1040457422434017446),(687,135802303709236),(692,57181517660207),(696,9408978994411810750516),(697,76473007604740136787935272),(701,139103657705574),(702,117110606282804),(703,712721),(705,14295523380),(706,117110606028852),(708,137999716352052),(709,1031442526463230085),(712,4026966052),(713,116009483796532),(714,68726725247036),(722,117111478468741),(726,1148536116775346377),(741,454892702778335252),(750,138551887888478),(753,68916593605952107541200932),(757,1135017066924834910),(776,1040453574143418566),(782,114911851454625),(786,1153061708313116862),(796,1787965337157812228),(799,1823994134176776196),(800,1108007568553976006),(804,3252517),(807,3252519),(808,414377900130246676),(809,14352044320389790793794),(810,69827176546369),(811,1783483730447679532),(812,1819512527466643500),(814,1826941),(815,77380587552798586611278025),(817,3252549),(819,15436677225),(821,3252551),(822,33551491928950896100589612),(823,481942341511979081),(824,14942340130748496445506),(825,14610298737421724516418),(826,468430992672440327),(827,756685010740740136),(835,8523538505),(836,1143994578694602878),(839,92919471177861),(844,10133970994),(855,262463237744544753136515039236),(859,8523849781),(867,1139528366354497600),(869,563000536661000252),(871,3984965149814021595204),(876,117108055801989),(879,70126110207819738898407560),(884,8389140525),(891,1148524020670759074),(922,4362510384),(927,1139516821281816738),(932,9445872513899271258316),(951,69823350825001),(966,138546250604636),(968,532540),(970,8523849822),(972,77078319285472674836906174),(976,468430990793293846),(978,1040509),(981,1819512527936544812),(982,8523595798),(984,4161183766),(985,5838979125),(986,1153061709319864540),(987,1148539965200285846),(988,572025879938170940),(989,9076870067984168173734),(990,1148557009039884481),(993,1148557007965921468),(996,60480052396080),(997,64987179143083960426365063),(999,8707894651363880632489),(1001,1040449725517078678),(1003,3557064724),(1005,1139527817807634633),(1006,572013782893928465),(1007,87970997739655),(1010,4362584117),(1013,3556843525),(1014,900801844728102964),(1016,1143996227424780340),(1017,262470492037476332793191841836),(1018,262470492037476332793527386156),(1020,7933005284632488460420),(1024,8523538485),(1026,1044947826982305928),(1027,1826896),(1029,8523358249),(1033,9408884439714182652111),(1034,9335052421375286984858),(1035,69825901346878),(1036,4026966036),(1039,126459139391593),(1040,454896551270359060),(1043,905311496099233937),(1045,125908377215123),(1047,109964048449600),(1049,9445881522749001547998),(1051,55528894382085),(1052,9408978994411810865312),(1054,63775701377060),(1058,9335097462319832735945),(1059,9335097462319832735908),(1060,981897982156013608),(1061,4161183782),(1064,69827377856604),(1065,69823350874150),(1068,5704925237),(1070,753737),(1073,11878801468),(1074,770065),(1076,414377898519330836),(1078,81919790981188),(1079,563009333223759925),(1080,40136872370184),(1081,6174613521),(1082,57179504164932),(1085,4538421519069932724292),(1087,55528894308372),(1093,13422952529),(1097,770133),(1098,1826908),(1100,3557081110),(1102,130300517253180),(1105,8389304373),(1106,139651399532625),(1109,522468140014272531),(1111,1819512527936536629),(1112,4362510374),(1113,1108007568553975958),(1116,117660629770304),(1118,120960574455877),(1119,60480119677005),(1120,118211795779732),(1122,30225949719762040749342724),(1124,495453140528291910),(1126,118210788769884),(1128,1024094),(1130,68725181661204),(1131,633901773896604295776607633568),(1134,495453140528439334),(1136,37783211998517507092086830),(1137,8523358261),(1138,314470321470415540720478142508),(1139,4280113054993777008713),(1140,57181517258799),(1142,8523849815),(1144,57179973738535),(1150,69827377725500),(1151,936859236700323909),(1155,16913170549),(1157,1035944471051493460),(1164,77380661420849018577494191),(1171,1040457),(1172,9408965512753543241791),(1175,954842291477291049),(1176,900799095143538729),(1180,1135033556780195901),(1181,1135017062092513341),(1182,15302557813),(1184,88859885123853721069215750),(1186,9371972920119111884869),(1187,532497),(1188,8389206033),(1191,15302459497),(1192,125358553505876),(1193,1144032512986611838),(1195,633901773896644841369205645522),(1196,1024065),(1197,532533),(1205,57179504148488),(1206,696397),(1207,60480119504941),(1209,9076766473646993752159),(1211,1040476),(1213,8523571262),(1216,745557),(1217,91),(1218,4362567721),(1219,7181500464),(1221,62267206887067865901564040),(1223,63777782014020),(1224,1040475),(1225,9445881522747390746814),(1226,130307430523052),(1229,468430992672604201),(1230,1040494),(1231,7674777890300112208007),(1233,9445881522749269713084),(1235,753743),(1239,47832111587335),(1240,532527),(1241,9408979023552426025150),(1243,1040443),(1244,7181500496),(1245,4280113054993777008708),(1246,5704925204),(1248,138546250604604),(1249,655439),(1250,1837526928123879490),(1251,68727262240860),(1254,563013731270271035),(1255,9408965508355497582782),(1258,8389304387),(1259,1148557009039663292),(1260,628942456107956360326431809618),(1262,1040453574143418569),(1271,262473817100029646078455365636),(1274,12818202662),(1277,792729753027379335),(1281,1071983720276877513),(1282,468430992873545735),(1283,12684107838),(1289,108312969494662),(1291,262470492295739760873408970758),(1293,118203875909655),(1297,1135026967160701076),(1300,8389378133),(1304,9408947493957323702462),(1309,139654889177183),(1310,14942434715137905098818),(1314,1810526),(1316,70126147164364328548991125),(1325,70126110207819738898301060),(1326,74357498236005667501834374),(1327,8560217102238677598344),(1329,1044949476249747589),(1330,70126110207823587592184006),(1333,77380661420849021262217422),(1334,8818336396986193051784),(1335,8523395679379461947524),(1336,139654017458350),(1337,122060220457095),(1339,17047404639),(1340,4362485782),(1341,1067478469435760772),(1342,647241),(1343,56629211316271),(1345,140202431144134),(1347,1076486768202145926),(1349,753751),(1356,15302197353),(1358,770121),(1359,1810505),(1362,753681),(1364,68725181546556),(1365,1826901),(1366,712789),(1368,122060220211335),(1369,1040469),(1370,5704745013),(1372,1842030526073356337),(1376,696400),(1377,6308986953),(1379,1108003720128938134),(1383,1031445275242807497),(1384,522476937315917860),(1387,9224480049372071608498),(1388,120960574963845),(1391,770125),(1393,51682885287958),(1394,563007134804344849),(1396,1024087),(1399,1548353),(1400,589329584920792348176835461254),(1402,4362510358),(1403,563000536661114948),(1404,51682885484566),(1405,68725785665609),(1408,8781695141208057897161),(1410,554003234286264358),(1412,522453294460059668),(1413,5704785973),(1414,110512261218452),(1415,712777),(1416,712769),(1419,117112082899092),(1420,1148544913002610895),(1421,69827377684545),(1422,1108007568553951367),(1424,532528),(1426,2109623162728739484342333489594372),(1427,252559716987521837668862312452),(1428,1139528917520589001),(1429,8560329692229227577479),(1431,138003609215111),(1436,139652943814862),(1437,122610379292876),(1439,10133946418),(1440,262463237744553761983627837444),(1441,936859236700815493),(1443,138554371571901),(1446,127008023060627),(1447,905332389907071068),(1448,1062977070777794597),(1452,8412679160296561352741),(1459,1031442526463664276),(1461,69827176489025),(1468,60480119447600),(1469,92919471194247),(1471,495453140527947798),(1475,20771540456124431051008173772187746348),(1481,4021858639061556273222),(1483,120960574890117),(1484,6308945958),(1485,9408979014204631015586),(1488,131407076245671),(1490,8389042196),(1491,69825900912662),(1496,9408979015304142626978),(1500,15436906601),(1501,77380661434359820144066734),(1505,1040401),(1510,9408979015305954599074),(1515,57179973722149),(1517,1819512527936528430),(1521,14967029965),(1523,92368640942129),(1524,14942159966418610733060),(1528,32038969464754120205443078),(1531,17614339982688731633137785590465757223),(1532,56628405936150),(1533,125353990062161),(1543,630857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc1ce83bd072d 0x16cc18e85290f9e 0x20ac048841d07f6 0x2114005410b80c6) (w 0x2e2d9836f0a26 0xf4c1ce81530559 0x43e1fd85af072e 0x163431585650119)) (q (w 0x1a8410787350e3a 0x101c00d857b0dde 0x4762d984d907f2 0x15ec37787dd0d41) (w 0x474419808d0036 0x16cc2d4840709b2 0xdf4350411d87f2 0x1514093c01b0dde))) (q (q (w 0xf041f283bf023a 0x2c27d8523021e 0x10741fc831d0196 0xfec0488063079e) (w 0x2b2005c10b1056 0x2c27b80070036 0x1e1fd83f900c6 0x16344eb85650ee5)) (q (w 0x41410782670142 0x49c37786a10a8a 0xfa4271801b0af6 0x17041e7839b1372) (w 0x2e9455286a68017 0x2c1b6834b07a6 0x267a005c03d08be 0x2a2c069406387ca)))) (q (q (q (w 0x2bc005806307a6 0x2e035845f0172 0x2b2031c5231655 0x10e41b683d3089a) (w 0x1ac073834f087e 0x284273800a8143 0x3e404c819e8017 0xe6c029805507d2)) (q (w 0x52c041836f09c6 0x2cc259800b0a52 0x27c050806b00c6 0x1c56783631056) (w 0x8bc2dc4007863a 0x14e2d38a308017 0x17d2031c89d09b5 0x232421440838b76))) (q (q (w 0x2862468567067a 0x1124476830708c1 0x151c09f40b38036 0x1bd416482710c92) (w 0x2e9427a83cd0182 0x17e42cd847504f2 0x9e42dd847510de 0x30635b83070dca)) (q (w 0x166c37d86990f6d 0x288c2fc87b9089a 0x16ec2f686e5073e 0x30423a80d1065a) (w 0x32e05986ef07f2 0x1bac23488730d25 0x34423a80cb047e 0x30606080b30dde))))) (q (q (q (q (w 0x12c409a83b111a1 0x81a065c5f90bb2 0x2c22069c6e70dea 0x122c02441058b82) (w 0x1bd46078a9d092a 0x1b92085c6eb0dce 0x25da085c10b0836 0x1274042410f88be)) (q (w 0x1ab4025834f09de 0x42c06086f90fb6 0x12e05986ef07f2 0x42c11f80d30dc9) (w 0x1bb2025c04b0df6 0x115a059c04b1126 0x6cc2c740c188f6 0x47602582dc8217))) (q (q (w 0x362e9800d14b9 0xf04015807f07d1 0xc84531836f0236 0xd441cc837880ff) (w 0x12e4006807f0cee 0xd3450185d30a46 0x12141ff8436801b 0x2cc006834d0ba6)) (q (w 0x1fe42e86ea801b 0x1bb2093c4970165 0x1bac1ee804b1582 0x23c4582400d801a) (w 0xb2209ac56508f2 0x24a416540ab8156 0xf3c08d8be70f92 0x155c0e5825e8237)))) (q (q (q (w 0xd1c2778a6b0c62 0x1ab408d83210b66 0xc1c37285af07fe 0x1bcc09386fb0ba2) (w 0x2d0c0598485001a 0x2cc24283210236 0xc1c37286fb0ba2 0x1bcc09383ff0b5e)) (q (w 0x137c17e400d801a 0x12143568401001a 0x884123400d8166 0x334164824f04ce) (w 0x19dc15387e502a2 0x2c7418386e501ca 0x343db80d70ba2 0x2cc24281270df6))) (q (q (w 0x12c376846f00fe 0x1fe24880b2801b 0x1ec2006c00d0239 0x7da022c84b008a) (w 0x224c25883b10916 0x3422f86e70dea 0x91a059c04b0dda 0x43c006411b90da)) (q (w 0x3605986e5060e 0xd9c1a480711091 0x12ac55284850d26 0x2ce1a68a830d5a) (w 0x13c208ec00d1531 0x1b3a09fc369075e 0x109418083311726 0x1bb4379852d06e6)))))) (q (q (q (q (q (w 0xf3c00686f10096 0x1bea006c079023a 0x1a4c00680b301a6 0x12c41ee83e30dd6) (w 0x1bbc02586ed08de 0x49c183400d80fe 0x1dda006c00d0dca 0x922025c7530cde)) (q (w 0x155c1d9407f828e 0x34e15887b28167 0x47630389950c11 0x3b622e8a7d01d9) (w 0x12c2093c2a9058d 0x11d40aa414b9116 0x1d9c556877282a3 0x2bdc2cc808282a7))) (q (q (w 0x5562bb82c08107 0x5e634f8aad0d41 0x5fe1bb83810901 0xb3c05d815f008d) (w 0x1db4111881902c2 0x15ec133851d0e66 0x42a023c6c91762 0x1c3a683dd014a)) (q (w 0x151431586c91736 0x42e3e1845f13ae 0x2d6402e815f0081 0x5d4399876d0216) (w 0x42e28e80470446 0x158c2bd86af09d1 0x2cec2408625021a 0x2e6c4eb87c3074a)))) (q (q (q (w 0xfc40988b5904de 0x150443482930b3a 0x1ccc3b6846f137a 0x11c31581750d92) (w 0x31428e810b0eb6 0x2b92023c10b0eb6 0x9840068771041e 0x1da428780d10312)) (q (w 0x2b043ad410b803e 0x45435083e30216 0xa085c71d0ee6 0x1dcc085871d0c1e) (w 0x29dc43286a08217 0x1d6a0c0c60f022a 0x249c00e874d0726 0x2f0c35081810c1e))) (q (q (w 0x143200ec2c50216 0x142417c828908a6 0x34425f832d0b06 0x157c04484828303) (w 0x13c5588ac7089a 0xe8406880e701ee 0x320c8c32d097e 0x131c4ec41938342)) (q (w 0x2520d0c2210b42 0x25143be840d027e 0x13643c585210b8a 0x16542a281a102be) (w 0x11ec2e284c911fa 0x4fe0448242812b 0x262a054c5d10151 0x14109832f087e))))) (q (q (q (q (w 0x275a0d0c06b069e 0x6b604484eb074a 0x18fc13982870cb1 0x8b412040bd817a) (w 0x5260a4800c8367 0x1a22081c1030301 0x2543ac41c38f4a 0x99c23a88fd0ece)) (q (w 0x33401584a9005a 0x121455881030386 0xae02c852f11a2 0xb63ac89490d51) (w 0x3204ac5b70485 0x1e94016402b8056 0xe52015c02b022a 0x4c55485950046))) (q (q (w 0x14e43a7804304ce 0x60406386630e96 0x19c037809f0896 0x1d4c23a82731262) (w 0x10044b940138b76 0x27c253833101ca 0x19c03783dd10e2 0x4c0a585d100b2)) (q (w 0x117c19681508027 0x3401585ed0026 0x100444a843a8027 0x11d40f380ef013e) (w 0x4c03580750ba2 0x10e3d286a88057 0x260425883d7170d 0x1e2c3b3846d08d6)))) (q (q (q (w 0x7f42dd80af0f4a 0x40c0158043040a 0x74009806b00f2 0x8bc1224013801a) (w 0x10e095802b818e 0x17e42ca85db0281 0x12a413389c108ea 0x662dd85ed0032)) (q (w 0x56c00c8043013d 0x3402c81850306 0x12ac2428ab08033 0x74009801908ea) (w 0x532009c00d0a3a 0x2b943ae4019851e 0x12c2021c69f125e 0x34021838b17f6))) (q (q (w 0x19e47e877c80b3 0x207c279811500b1 0x33428a808708ea 0x11d45a7406b803a) (w 0x2403582fb05f2 0x7407380e50026 0x297403284c880d7 0x162032c34d0ba6)) (q (w 0x11d408a806509f6 0x33428a808709e6 0x394073806b013e 0x233202cc01d0026) (w 0x1fe44664065869a 0x11d4004c0650012 0x16407b80cd018e 0x1d4202cc013003a))))))) (q (q (q (q (q (q (w 0x110419883571336 0x10aa032c7590ba2 0x39c0328afb092a 0x16741f58535007a) (w 0x74178809f081e 0x2e428e83350b76 0x19623a80c7019a 0x1ae23a885d0e95)) (q (w 0x3432e806501a2 0x1ee4016406580b2 0x288c08a844d0152 0xc3c07d826705a2) (w 0x644105818108ea 0x17b419684bf07f2 0x54442e406f8b76 0x1bc054c74b010f))) (q (q (w 0x4540a5406f8bda 0x1bc23680fb01df 0x40e178875880df 0x4c02c806500dd) (w 0x25dc4524013803a 0x8bc09f40598962 0x11bc02c4065818e 0x4fe493874a80df)) (q (w 0x1bc0c887670322 0x4fc0464141803a 0x47c2848249097e 0xdc044801d0282) (w 0x82a08fc06f0026 0x1d9a09fc0d10322 0x47c044813f034e 0x47e0098037003a)))) (q (q (q (w 0x454559803f0d51 0x7408f806f03ce 0xe4400c836680df 0xecc59d80171326) (w 0x18ac27581ad02fe 0xc5409f806f0ba2 0x7400980370112 0xecc59d80b48027)) (q (w 0x13ac0d680eb02fe 0x17440c485711072 0x1a3c04f406f8122 0xd6a05ac0e501ce) (w 0x18a422085770af2 0x116c080411f8ba2 0x17c1698895023e 0x143420080910512))) (q (q (w 0xb8a080c1e7013e 0x9240a1818f0dee 0x3c403480730202 0x1bc01b8475016a) (w 0x2dea05ac0910aa6 0x334063809f01ce 0x3ac00440b5816a 0x50c00c82490013)) (q (w 0x52c12d839105a2 0xdc23a80b5022a 0x334004401980de 0x29b4310400984b6) (w 0x162402f82df05b6 0x39c04f814700fe 0x1f400c8009161a 0x2d408a814b04b6))))) (q (q (q (q (w 0x244037803708ea 0x66009801d0ba2 0x1d9a037c1030e95 0x1d2a05ac46f124e) (w 0x2d605a80f188de 0x2d2080c18903ce 0xd0458640b58312 0xc421c407f80fe)) (q (w 0x3ac04f87f90342 0x2d403f8103819a 0x2240328101022a 0x2d6048818902a2) (w 0x79c03f81150205 0x19404480910312 0x1d9c4858b7880cb 0x2d403280588203))) (q (q (w 0x222c05a84b080b3 0x3bc1764065843a 0x153c076806e81df 0x17e42ca85db0a9a) (w 0x17c0ea85bb0f1a 0x2bc03280ef04ce 0x18b405a80910312 0x19a032c059006e)) (q (w 0x2403f82670a72 0x96c0f3807d0aa2 0x2d402c803700ca 0x7400980190122) (w 0x4e06380268013 0x18a200cc7f90879 0x4543ef401d950e 0x13c04a843c804f)))) (q (q (q (w 0x27ea027c0e701ee 0x171405e4059842a 0x19e2d8824280cb 0x1bdc0da891905c9) (w 0x1fe574800880df 0x157c037862b006e 0x8b4124812300ce 0x2ba401b40678486)) (q (w 0x24033814f04c2 0x1a1c3a540678492 0x234004801b034e 0x9240048037155a) (w 0x19e0048ae900ce 0x2382037c5830d89 0x2bc23a85950052 0x22401b82670b76))) (q (q (w 0x24402f81d50012 0x2ab43b3402980ce 0x19e556800880bf 0x235a034c0690019) (w 0x18ac2f081ad094a 0xdc04481a70ece 0x344033806f00fe 0x15fc34f406f8052)) (q (w 0x19c004806f022a 0x1fb2037c02901a2 0x19c004806f161e 0x255c30240098052) (w 0xa1423a85948053 0x6940ab805880cf 0x1e5401640598012 0x2e942ee406f8bd6)))))) (q (q (q (q (q (w 0xb7c305407f8012 0x67400640898c0a 0x2d644584ae812b 0x13440ce81110019) (w 0x2260448a7b099a 0xb651d84970059 0x22633380b50112 0x2243a889270f09)) (q (w 0x2cbc53984390662 0x3e401380d50f6e 0x1d42044c41701ce 0x222c25640b5953a) (w 0x25ec4728473017b 0xad405782bb133a 0x31c54e8758818f 0x2440c87d7037a))) (q (q (w 0x2d624280d5016a 0x441d187bd00fd 0x9c05a81db093e 0x105c07380f70172) (w 0x12145228089090a 0xb6016806e80ff 0xb423f847d0021 0x1fc3db83550112)) (q (w 0x23a008c0e7004e 0xfb402b800d00b2 0x1eb40b880d902b2 0xf400480af0576) (w 0x9bc3eb8343090a 0x1c05c80271032 0x174421c84850012 0x3c02687f9158e)))) (q (q (q (w 0x182016c0e701ee 0xa044258899106e 0x23c3e5881902b2 0xf411180af00b2) (w 0x1c07b80b9004e 0x3c02687f90872 0x32013c00901ce 0x1e2c3be80270b96)) (q (w 0x1c05c8223005a 0x1fe456385d10012 0x39c07b800f009a 0x13404f800f8022) (w 0x9e5a6809e8023 0xfe4594808509dd 0x17844d1402d869e 0x127424f83b280af))) (q (q (w 0xd944e287f280b3 0x2ab4243406184ea 0x5e2e8801680df 0xd2203fc5d108ed) (w 0x17841454085893e 0x23e04883668113 0x205ac5230609 0x2bc17a40018262)) (q (w 0x3be0e081be818f 0x32081c2190019 0x8740064111842a 0x48e292800c823f) (w 0x3209fc5290019 0x1dc00641418a4e 0x1ee03d800c80ef 0x3203ec07d0019))))) (q (q (q (q (w 0x1b4006407380e6 0x50e0a3800c80db 0x320a3c1690019 0x5b4006414b82d6) (w 0x5160a2800c829b 0x320a7c18b0019 0x65c00641578332 0x360cf800c82d3)) (q (w 0xdba0b5c1750a61 0x16fc455416d80fa 0x5fe0ac8b9882eb 0x3ca077c54701dd) (w 0x185406b84850b2e 0x159415d87b1102e 0x3e034800e81e7 0xf041bc8a63013d))) (q (q (w 0x280c29184b90356 0x3ba0c0c34d0ba6 0x35c44c40ef8a2e 0x61613b89848307) (w 0x158c2cf89f5139d 0x6260b084ed1336 0x3dc07a8077022d 0x62e03986d881eb)) (q (w 0x33407585b70031 0x6600982490482 0x3ae40c80b90615 0x73c1708ba102d1) (w 0x3dc07c8a6b006a 0x10cc1a387f90862 0xd620085af0ba2 0x106207cc0ad06d9)))) (q (q (q (w 0xfe4007418f9672 0x2d340c0400f800a 0x64619484be8303 0x3340a18a070491) (w 0x3340a18248832f 0x8bc0a48244819b 0x5cc04a419989a6 0x8c3eb41738326)) (q (w 0xe0c3eb4023804a 0xa0c012c0c70262 0x37c1118161059e 0xd8c00840c781b2) (w 0x62a0cec3f900fa 0x5a404f81590306 0x2cc3da4183809a 0xdac04483d3093a))) (q (q (w 0x6d40a2855a8167 0x18942f483b30aee 0x12e40488623021a 0x62e0978718828b) (w 0x7340c9419f8e36 0x15643a941a1838e 0x69e55c8374834b 0x14aa0d5c95b033d)) (q (w 0x6b60b4800d0292 0x168450b846f0819 0x564129824d01b2 0x27c01e8069035a) (w 0x7e413380cd0026 0x1e44153898114fa 0x16fc33381a51642 0x6fe2c4861e837b)))))))) (q (q (q (q (q (q (q (w 0x9642cf83b50fe5 0xb240d68159049a 0x26044d881f90412 0x2bc59082a712da) (w 0x1a7403b8667034a 0x6f60de8751128e 0x6b40ac825907ed 0x844222869f00ee)) (q (w 0x12c40fc82090402 0x2c843c88a7d153a 0xf7433381a5015e 0x67c0d581bd0e96) (w 0x2cbc5438436833f 0x174431186250b5e 0x11d411880ca8357 0x19d403240cb8e5e))) (q (q (w 0x30c2cd859714fe 0x40c0ac815680cb 0xa741c8852b1096 0x2442e889b30112) (w 0x1f5c0958aab0012 0x55e0cf8009018a 0x55e0ab812f0ead 0x1e820d6c8a30011)) (q (w 0x6f619d80df02ca 0x55e0cf81ad02ad 0x12c4242845f0371 0x1b142e8862b153a) (w 0x67c0ab874b07ba 0x6e62b189ce835b 0x70601187eb12d5 0x1d94397815103e9)))) (q (q (q (w 0x55c3af81ad0387 0x1d320abc19f0012 0x67e0ab8aad025e 0x67c3a58b0f0eb5) (w 0x138404f415782ae 0x15a433a8b40833f 0x1674140826f0046 0x216455a81750826)) (q (w 0x1c8c39080c508de 0x6b60578b0b0446 0x6b60d68b0b046d 0xb320e3c3d51385) (w 0xaac1508061034e 0x25b40e38671115e 0x5a2030c981015e 0x256c38d41cb82b2))) (q (q (w 0x1db403041ad835a 0x1d8424881d0839b 0x2fa43d541cf8e5e 0x9dc1648105106e) (w 0x32e065871a820b 0x6404a81e90981 0x1f409f81490326 0x75624e83b283a3)) (q (w 0x2bc4c081c70091 0x4ac0e541db92da 0x1ddc56888dd03f2 0x76c29a8537130e) (w 0x1f404881e703a2 0x87a0e5c5d10b7e 0x55c01b81cb0efe 0x5720e5c0af035a))))) (q (q (q (q (w 0x1e3405789b10dd2 0x16fc23689cd0bda 0x7440f3415d8396 0x64c13388628397) (w 0x74603e81e70032 0x13040f581ef02d1 0x273c568812b0032 0x19ac0b385630b02)) (q (w 0x224c33984b1090a 0x25b41da898108de 0x1f40f3871f096a 0x1744556835f0ae6) (w 0x1c8435a87230b7e 0x26ea0f0c7270bc2 0x2bc0f041e5861a 0x1034061831283c3))) (q (q (w 0x59c14b84b511aa 0x19ac14382730cda 0x194c33984850cc2 0x25b42558981038e) (w 0x1c8439185d106be 0x2bc55681e108da 0x6b40ab815d0b7e 0x5764c080488187)) (q (w 0xed455687330eda 0x7c3b484b503ca 0x6b455683cb0b7e 0x30e0618aad0ed6) (w 0x30413f806501d1 0x16d408d406588f6 0x151426d84d50602 0x13ec0e881568183)))) (q (q (q (w 0x52411b80910ba2 0x3a60d680c31772 0x18a08dc5050af5 0x9fc031c6cb0602) (w 0x52408d817d08f6 0x30c27d81ad1772 0x30e061823701d2 0xdb2074c6c50395)) (q (w 0x53c18087cb012e 0x4ac0738a5b0bc6 0x4c00c809f0ff2 0xa9c3c8819704ce) (w 0x3a403e81e7022e 0x6b436281570ba2 0x30c3af85050e36 0x241c06587648033))) (q (q (w 0x12200cc0c30032 0x1c6c050835901b6 0x643ad872f0ec2 0x66061875f0a0a) (w 0x5ca04bcb110eb5 0x3202ac09500aa 0x2eec310811103e2 0x24431585e11736)) (q (w 0xd419c87f88143 0x12141b983710642 0x54425884ab079e 0x4fc2e880a10122) (w 0xd600c815700fa 0xc08a803f0d41 0x183c5568035007f 0x19b414b40358032)))))) (q (q (q (q (q (w 0x9bc14083ef090a 0x25b455a88591126 0xd45dc80af0ba2 0x27bc14e80448143) (w 0x125409d87831366 0x1f5c451846f090a 0x1dfc3ba80c51126 0xd400c85d10142)) (q (w 0x643078aad007e 0x5c02b83b2806b 0x286048862b06d6 0x1ee08f807b0325) (w 0x22060c2670181 0x20f201ac019006a 0x99c18c855716a2 0xdac05080170766))) (q (q (w 0x4fc0e180910c56 0x55c00c80350ebe 0x4ac0c940c38b82 0x99c39f883d0222) (w 0x1d6c0e1807d013a 0x643af80910186 0xd40ab813f0b82 0x9bc0b78638813b)) (q (w 0x260c061c7f30ce6 0x10409c81c706b2 0x88c2b48675106e 0x12d4282872f0ec2) (w 0xd43af809d0eba 0x2762a38066806b 0x6600c80350011 0x1f4006849102fd)))) (q (q (q (w 0x62c0d28060801b 0x1140558268806b 0xa9c590879103ae 0x18438c40cb9162) (w 0xd601a851b0ea6 0x9a030caad0399 0xd340a0816d0642 0xeca074c55d029a)) (q (w 0x1f45418085100a 0xd408bc34d0282 0x22e403080358032 0x158c1ed4035806a) (w 0x2ec4030c18705ca 0xf74592411b8c56 0x1ec406c80af0382 0x4ee14e884b008a))) (q (q (w 0x3c455283450d39 0x3c63ab862b1762 0x146c26e813b0235 0x24400c8035010e) (w 0x15c24e8480810f 0x2445d88089179a 0x146c03040578c56 0x21c07840618c56)) (q (w 0x3c601a80190122 0x3c42f680870755 0x21e00c81170446 0xd4556860f007d) (w 0x18041244035810e 0x12e40a484d51492 0xe8c5a38248807f 0x52426a84d71492))))) (q (q (q (q (w 0x20a043c4b90246 0x135426b85450602 0xa32041c4b90292 0x204c524884703aa) (w 0x12e40918149007e 0x3c6097874e807f 0xfc4a7804b03b5 0x6408b8035006e)) (q (w 0x12e00c81170316 0x11bc44982030091 0x20a08dc96d015e 0x24ec2ca40838246) (w 0x17b4078854b0a8e 0x64041811708da 0x1c7a078c46d006a 0x20e23685010106))) (q (q (w 0x3c404181170e31 0x12e02580350032 0x2ab438e876d03b5 0xd601a80090096) (w 0xe3c47385630985 0x1374065404b917e 0xd438d87610032 0x11432789408107)) (q (w 0xd6423286731096 0x18425881c7053a 0x15c3a5895107ba 0x1cbc3b084dd022e) (w 0x24400c80831762 0x201c4d94057806a 0x40c34f839107c6 0x1d2c0a0800d023e)))) (q (q (q (w 0x173c02b875b161e 0x3604180350032 0x6400681170151 0xfd45934057806a) (w 0x12445cc82b701c6 0x18628d81c10f66 0x1d9402b842d0eb5 0x122006c035001a)) (q (w 0x33404f814d0096 0x29f413384450026 0xf743c88a9d0962 0xfc49e875d0a36) (w 0x3439787610b9e 0xd400c81170e96 0xea413e80ec807f 0xdc3c889b104da))) (q (q (w 0x6408b874b007e 0xd4006872f0ec2 0x12e004871a807f 0x25c01a800d007e) (w 0x3401a804b006a 0xd6023871c801b 0x10e42d783310311 0x5d201fc5d10876)) (q (w 0x35c01f4047817e 0x2312025cbf9007f 0x12c44b6813107ba 0x150c3eb8413008e) (w 0x88c0af80c508de 0x14ca02bc00d008f 0x56c05181ff056e 0x126400640838446))))))) (q (q (q (q (q (q (w 0x2dfc14e81b8812f 0x178401f816104a6 0x2aac00487210a3a 0x15c04b800d006e) (w 0x2a0c03883b2807f 0x1c641a6808f010a 0x2a94258869707ba 0x25c01f846f0153)) (q (w 0xfe55580570012 0x17d44c082ab05ed 0x12141d886230baa 0xb2c25584b1053a) (w 0x27344ea820d0ba2 0x18c405fc46d0b7e 0xfc2f6800d058a 0xcc447f8af681c7))) (q (q (w 0x1e40b081f302ee 0xf741f187190d2e 0x2423685d1079e 0x18c4258800d0a3a) (w 0x17b402b80090e42 0x2254071803f08da 0x2a2071c03f08da 0x15c0048631017e)) (q (w 0xfc23685ed001a 0x121451440a981c6 0x187a01fc03f0152 0x16c4116879902aa) (w 0x2a0c18d83b28153 0xd3404281bb011e 0x183c04b810a817f 0xfe556803f00ae)))) (q (q (q (w 0x10202bc3a901d9 0x1d74425813302b6 0x2444d98089053a 0x57c2e8872f0ec2) (w 0x1c6c0048223001a 0x1d72044c03f012e 0x21fc3e982670142 0xfc41380b91032)) (q (w 0x28608a8009001a 0x39c21a8071013d 0xf9c15780a101ca 0x1a7c54e874b00f2) (w 0x25c38d862b10ca 0x22402c8485007e 0x88c02e804080e3 0xecc1f3804280bb))) (q (q (w 0x2140478a83016a 0x12c3af80bf069a 0x31c5fc40438eca 0xc64090875c8097) (w 0x12c3af81bb0602 0x164432869f07ce 0x1d840358043090a 0x3428e80710eca)) (q (w 0xfc04b871b0012 0x58406c80248087 0x88c0af82cf17f2 0xfd40008040804b) (w 0x1d84248808301a6 0x3411189af0e5e 0x12e021803f0eb6 0xb2c13d82ab039d))))) (q (q (q (q (w 0x1c6c106875b130a 0xfc021804b0012 0x88c141400d801a 0x4240fd8056807f) (w 0x82a025cb2104da 0xcb40688603009e 0x190458e801c809f 0xab200ec3f90ba2)) (q (w 0x2e41d1881904ce 0x1ae23f8b17082e 0x74038c0d703c5 0x174403580590876) (w 0x762f0800d07f2 0x342e88631009e 0x6ac038843a809f 0x1ae00683f90ba2))) (q (q (w 0x1ac242895b105d 0x284c0df406b809e 0xecc3208b1d078e 0x3441d0819900b2) (w 0x13c03584bf065a 0x341fc85d100fe 0x1640168640809f 0x16604885d11652)) (q (w 0xec1b6804d0ff1 0x4ac20f83a7015a 0x1f440c85910172 0x12fc1818317097e) (w 0x18c400b83b3062e 0x3402785ad00b2 0x1b41b640178122 0xfcc05687f9013e)))) (q (q (q (w 0x2441fc8515082e 0xd6a01dc3b3062e 0x1744026c641001e 0x21d427188bc809f) (w 0x190400783310806 0x1744027801d0eae 0x2443338017001a 0x1744026800c809f)) (q (w 0x100c511404d802e 0xe0400683f9001e 0x13c2f6804d0122 0xe4406e404d802e) (w 0x13e04881030222 0x13600b804d0011 0x16e422080b10465 0x20cc25d82bd078e))) (q (q (w 0x17841b5862b1366 0x1ae04883f90ba2 0x1f40c1812b0081 0x7740578787001a) (w 0x35c3d8889902ca 0xfe458e80590f06 0x22cc00b85ad009e 0x1c600685d1009a)) (q (w 0x60c09582850b21 0x13c038800d00fa 0x5c1fc8b1d0b5a 0x13e026800d0ba2) (w 0x1fe42f384bb0015 0x13c28a803b000e 0x1342d68059086e 0x24400683f90ba2)))))) (q (q (q (q (q (w 0x2c641e98ad88017 0x2c01dc3f9011e 0x108c3cc404d801a 0x1ec443a829d0602) (w 0x2bd438c404f801a 0xcc406780d7009e 0x1744320808f0876 0x3400589dd07f2)) (q (w 0x155c193404d809a 0x2b5c13188150766 0x13e25c85e107a6 0xfe43d880d70f6d) (w 0x18c40a2829d001a 0x253c25c8813009e 0xfe42e8804d09f6 0x136006800b13ba))) (q (q (w 0xa74170810d0765 0x107c3d88183064a 0x222c258845f0776 0x35c58c80d513ba) (w 0x4542e883f90876 0x23c067807301f6 0x136026800d0016 0x226414e81590329)) (q (w 0xd4c22080d70f62 0x341fc85d10aea 0x2a40a18510809f 0xec31885d1011e) (w 0x24006804d0016 0x2bd4393400b809a 0x5640298af0809b 0x35c1278899053a)))) (q (q (q (w 0xfe42e880d50876 0x13c111800d13ba 0x8bc1148a22809f 0x12ec3fc853d0a3e) (w 0x1c28a8b1d086e 0x35c00e804c80a7 0x174400683f90876 0x1ac5fc8782803b)) (q (w 0x2c21d80d7003a 0x174458e864106b6 0x288a00ec00d07f2 0x10ec072809f019e) (w 0x17441fc8b1d00fe 0xd8c00e85ed001a 0x10ec58e80e5013e 0x7600683f90ba2))) (q (q (w 0x1d5c1ee808b10e9 0x5ec438404d8a3a 0x158c077874f05e6 0xec0268899009e) (w 0x10ec06b86410662 0x162c0b585d107f2 0x2774005808f019e 0x21d200ec00d003a)) (q (w 0x190425f83310602 0x2c29085d1001a 0x126438c403b803a 0x74004800b0076) (w 0x10dc01680368017 0x341fc85d10016 0x14a016c091003a 0x2441fc85d113ba))))) (q (q (q (q (w 0x3401685ed0016 0x2cc014400b803a 0xfe42f0847f0c56 0x33c04f401d8122) (w 0xee0c6800a805b 0x1361fc80d1162d 0x35458b8ad90231 0x5c255845f07f2)) (q (w 0x12741d98485001a 0x3e200bc00b093e 0x442d28b97086a 0x743ab831700fa) (w 0x12741d9800d07f2 0x4601d800b093e 0x44027c65d0015 0xc8c3a74011802e))) (q (q (w 0x2c5c20b80b91042 0x1c643ab847f04ee 0x2ca40c28726802f 0x12741d983f9002e) (w 0x3401d800b093e 0x109c04f4017809e 0xfe406a8b4d0376 0x5c0084053862e)) (q (w 0x14c0538782802f 0x1dec3c380110b82 0x7401d8757000e 0x127c24e83b3002e) (w 0x134027800d0016 0x127c24e83b3001a 0x11bc3b3400b8016 0x249c00584b10023)))) (q (q (q (w 0xa943a5401787ba 0x81a00bc00b002e 0x14dc32a401d8ec2 0x13e103804d8a76) (w 0x1cbc00e4053815e 0x1660578206803b 0x66a035c12309a9 0x1c615c81df11e2)) (q (w 0x130203cc0910369 0x2441bf407f8122 0x2160488a6e8107 0x2f32044c0911761) (w 0x19443f9408b8122 0x124c1378281018a 0x13e432f408f8912 0x18e2048c13f0632))) (q (q (w 0xf1204bc0df01b2 0x1aa041c08301ce 0x68408e406b8972 0x17840a0808913ae) (w 0x16a45f189b28113 0x1f0c014874905a2 0x32401640298bc2 0x8e45f8823c805b)) (q (w 0x29e003877a8143 0x2a63ac80070ef9 0x1c611180a300e1 0x142c05188e916f1) (w 0x2b62bd87828147 0x1d6a058c4630565 0x2c3b540b3802e 0x2c3b840b58f0a))))))))) (q (q (q (q (q (q (q (w 0x2c38e40b98f1e 0x2c3c540bf8e52 0x1b1c39340c78eda 0x28f404986708193) (w 0x1d7a049cc0f1322 0x1d44056877516ce 0x1df40058768815b 0x564242832a819f)) (q (w 0x37615488530622 0x37e3a68aad0e95 0x54a071c06f0ed9 0x2c3ac40ed801a) (w 0x343b340ef8e9a 0x25e04b865681e3 0x12445cc8bf70f65 0x286c27640f98446))) (q (q (w 0x5b418f80268213 0x42e0a0834d091e 0x137458880c70195 0x4461fc813c821b) (w 0x3aa086c8e30219 0x117c05240eb8a1e 0x22e3b980030116 0x45408f80330135)) (q (w 0xf14354895300ee 0x106422f83d310e6 0xec2e9802d1182 0x2fc04583f9001e) (w 0x151c0674033821a 0x13d42a2812b00d6 0x2e423a828500ce 0x222019c0ef0066)))) (q (q (q (w 0xa14075403b8c56 0x1dcc01d80b900cf 0x1c085807d019e 0xce08680bf0066) (w 0x137401dc0af00c1 0x186019801b0eae 0x186030842d0065 0x1bc140826f01f1)) (q (w 0x4ac03d80b680d7 0x10b4393806b0472 0x108400d80610282 0x13742e082230066) (w 0x18624d8033821a 0x1ae016810f0831 0x43438e83f901aa 0xca037c0610066))) (q (q (w 0x226030874d124e 0x2241fc800f00d5 0x68a035c06f0066 0x72402281710ada) (w 0x29dc15d899d136e 0x42c3b4876d0a1e 0x2bc2e0806b000e 0x184019860f09ba)) (q (w 0x2c6c556871a8067 0x1c72030c00d00be 0x340308773024e 0x81c0a940618066) (w 0x2bc1e5806101c6 0x1ca2030c033001a 0xcc006878b0196 0x26dc0d7406b89ba))))) (q (q (q (q (w 0x1c7c4c782bb092e 0x170406e871b0e46 0xc04035834d015e 0x3a40a0834d02da) (w 0x1860198061002e 0x1e94035c03301d9 0x2ad4237808e80df 0xf7403880af005e)) (q (w 0x38c58780b30a36 0xcc035806f01be 0x1ae24d806a805f 0x2a94095807b02f1) (w 0x1704062846f047a 0xbc03081410446 0xbe019806b0eb6 0x2c041c080ff04c9))) (q (q (w 0xb6c5388a5f00f2 0x64c0a582d50206 0x3ec01c8115012a 0x1b7c532816d14b6) (w 0x5045a6834d100a 0xbc00b80e900fa 0xbe019800d00c2 0xce017803b0ea1)) (q (w 0xcdc01cc49100b5 0x6c019842d0eae 0x30c5eb80408067 0x28c1ac8495037a) (w 0x2a741ee81c10916 0x1db405a80ef0a16 0xce01780af0066 0x6c017842d0f05)))) (q (q (q (w 0x36c56f833e8077 0x29c248803907ea 0x6c01d842d01c6 0x41201cc0330446) (w 0x1c7411182c3015e 0x13fc25a86750eda 0x88c0198007019e 0xee0178039016a)) (q (w 0x7e414e81a902d1 0x15242b1858f0c4a 0x121424580c3117e 0xa422f84ad134e) (w 0xf8c04e87710c56 0x104350812b0272 0xc2b48115106e 0x13fc25a86750076))) (q (q (w 0x1dcc3b680b5019e 0xcc003807d0072 0xe01780af0446 0x1db402c40299002) (w 0x25bc04986588067 0x15941ee80398812 0x142c1118163015e 0x1dac3b680030e9a)) (q (w 0x25a01dc029005e 0x20dc4db87ad0272 0x58c33a8a770082 0x1c3b484ff096a) (w 0x183c05782230076 0xbc3b5876d0006 0x6402f40038052 0xa624d802f0006)))))) (q (q (q (q (q (w 0x1dac00c81290ee5 0xe0018029005e 0x76400a8a050c7d 0xb3414f81b70cb2) (w 0x1e2c05782c90176 0x843c2822314fe 0x2fc13b883d1032 0x10842e0802f0016)) (q (w 0x4dc31c40158006 0x239406c80410ce6 0x264456f80450ade 0x125c4ce89b70f5a) (w 0x1c8c11181630576 0x5401780af0e42 0x5600a80af009e 0x540178053046d))) (q (q (w 0x6428287848033 0xc005802f002a 0x660798002802b 0x1d7a010c19d0005) (w 0x8424b80299126 0x2f200cc02f0032 0x3dc03b841908be 0xaec24b824f01ae)) (q (w 0x3c01683f90446 0x5400c8003002e 0x141401080288033 0x64333802f092e) (w 0x119a00cc015005e 0x104c2ce8023071a 0x31442c84b1092a 0x88c3b380111126)))) (q (q (q (w 0xbc005878b0f0a 0x6400a80210006 0xfe454f84188043 0x3bc001800f005a) (w 0xc2108021002e 0x1e142828019002a 0xc005802f0032 0xdb41df8b388007)) (q (w 0xd344ee831f172e 0x177c13780fc801f 0x93c02e80d907da 0x2bc11182bb02be) (w 0x1d401340158006 0x4b4205883c8033 0x3cc3c5802502c2 0x8600185c10016))) (q (q (w 0x843c2877f0029 0x280c19740218016 0x115401883c9087e 0x14073848f010a) (w 0x1f4a002c34d0ba6 0x158c06b81590f76 0xaec4ce87ad1096 0x841a685d3092e)) (q (w 0x8c02387668047 0x1400c809f001e 0xc0058021169a 0x5c002c0030a3a) (w 0xf140c78110801f 0xfe406a802d0ba6 0x12141a18014802f 0x494010800b0222))))) (q (q (q (q (w 0xd4c44a86108033 0x2e420c845f07a6 0x35401684210032 0x15a00cc02107f2) (w 0x35c3d882b70562 0x1e943c58759002e 0xfc0108005015e 0x3c001800b0032)) (q (w 0x324002c0030a3a 0x52007c40712b6 0x28200bc00501c6 0x124415b83f50002) (w 0x2bc2e087b301a6 0x88c00280e30006 0x1dc401a87728003 0x140af80170002))) (q (q (w 0x3c16282230006 0x1da400380808003 0x4574800500ce 0x1dcc3b680148003) (w 0x160028001001a 0x1455688010ecd 0xc28e8001001a 0x58424b81708003)) (q (w 0x34420380ad0552 0x2f6c15140038002 0x1dbc02689910126 0x2bc00184b107b2) (w 0xcb41e983ad08be 0x20a001c001006e 0x3440a4819903a6 0x40c883f9000e)))) (q (q (q (w 0x3541a9819e800b 0x2174054400f8ba6 0x2c196845f0006 0x217438c40038002) (w 0x24196845f0006 0x1400384bd0002 0xdc19683d3001e 0xe00083f90322)) (q (w 0xc01b801b003d 0x401b40038002 0x159409a8038800b 0x400f400f87ba) (w 0x5a402880f6802b 0xca40e2809f00d2 0xac259822d0532 0x3441248593048a))) (q (q (w 0x40a480030bda 0x663d28002802f 0x1c6200fc0010011 0x2400b40219622) (w 0x2bc02540178002 0x3bc00480bf018e 0x8e0008003000e 0x8c00380090041)) (q (w 0x860008019002e 0x56c23883330fe9 0x2b8c561842f15f2 0x2c405780e10922) (w 0x14840d283dd04ae 0x8c00180070042 0x2142001c019002e 0x18a003c0630182))))))) (q (q (q (q (q (q (w 0x5e001874b1276 0x6604f807302e5 0x10e4010c09909c9 0x1540c980e706e2) (w 0x1f40f380910032 0x52401580e9027e 0x6cc03c40238002 0x25414a814700fe)) (q (w 0x9600080690326 0x33404a814b00fd 0x9404f801900e6 0x69a012c0010056) (w 0xb24244847304d6 0x186425184b116f2 0x1d2c48583dd0552 0x46a013c0af0ec2))) (q (q (w 0x9c02682a912f6 0x4442e40298006 0x48c001802901de 0xdc011802509f6) (w 0xb1431780150292 0x201401040118002 0x25402a8a7306e2 0x1f40f380190326)) (q (w 0x52401580e9027e 0x400340218002 0x8e03280b4800f 0x199c4e38101000e) (w 0xc23a80af0b76 0x64c0fc8475002e 0x524015801900d2 0x400185ed010e)))) (q (q (q (w 0x23f45b58938800f 0x1d9a00bc5ed0bae 0x69423a80170046 0x1c27d80af0006) (w 0xc00885ed010e 0x10c00080150042 0x1e24c80150006 0x460008009017d)) (q (w 0x5600080090e39 0x21c007c00f0e41 0x1c64001851b0e46 0x48c00740178002) (w 0x1c6428d8017004a 0x1c8c05781490042 0x2e9a007c0010012 0x1c842b281b10212))) (q (q (w 0x1474001800d0302 0x1c6a00bc0010012 0x4001800908de 0x3c00b87190456) (w 0x3400880090c5e 0x400380150006 0x48c09f8026800f 0x5f4556802509f6)) (q (w 0x40a484210006 0xc006805f1636 0x3c405805e801f 0x3416280070c5e) (w 0x241e5400f8006 0x1c00080030842 0x41244003801e 0x2600084be800f))))) (q (q (q (q (w 0x1442007c00109e5 0x419640118002 0x660008538802f 0x15f2010c0010fe1) (w 0x42c240238002 0x9e00080d0804b 0x50a009c0010025 0x406640298002)) (q (w 0x441108a788003 0x35c07380e51426 0x202c004802701ea 0x21ea00ec033003a) (w 0xaec30b84ad0b02 0xc38f8497133a 0x24180801708be 0xc38f85bd05d2))) (q (q (w 0x2600e871b0e3a 0x2200bc61d0325 0xa400340099566 0x760128027013e) (w 0x1c9a004c01f0011 0x44c3bd40258036 0x126c004402b8006 0x103408384108013)) (q (w 0x2c4ac802a805b 0xae00480030efa 0x8c1108b3f01ed 0xbe00e806d004e) (w 0x141c25884450091 0x3bc1ee8a9d11ce 0x31c25a80af005e 0x2401584fd0b7a)))) (q (q (q (w 0x6c153879104ce 0xed40ae402f800a 0x2bc0f28009018e 0x3c455685c9096a) (w 0x24017802b09fe 0x2bbc003402b92b2 0x1e004808d0042 0x296c0148017001d)) (q (w 0x1f40a0834d06e2 0xf41e8400f8006 0x168404f8017849a 0x99c135802d0026) (w 0xa9c3c88b210156 0x4c13380008027 0x101c00789450f22 0x1e143c582c5000e))) (q (q (w 0x1dcc3be85bd0056 0x42000c0030012 0x24078808d05ae 0x5a000c001155a) (w 0x9ac011801d0442 0x1e4459080ab04ce 0x3401580c7054e 0x12003c0090002)) (q (w 0x34003801b12b2 0x7c39440018002 0x3e0048001000f 0x1c7c01384750031) (w 0x438e80250006 0x24007800b01e2 0x101c0064001803e 0x1a000c00f0002)))))) (q (w 0x126400040038012 0x6c57480048003 0x3c4001800b002a 0xe20380090002) (w 0x3400480010e51 0x1f0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h14 h15 h27 h28 h44 h48 h56 h60 h64 h76 h78 h91 h92 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u48 (R u15 (R u14 Z781 14) 15) 48)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z1191 56),(R u121 Z2106 121),Z3199⟩,⟨Z247,(R u14 Z1517 14),(R (R Z2377 u78 78) u112 112),Z3816⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1712,Z2650,Z4037⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R u56 Z2862 56),Z4149⟩⟩,⟨⟨(R u1 Z43 1),Z1235,Z2170,Z3259⟩,⟨Z404,(R u15 Z1556 15),(R (R Z2430 u79 79) u112 112),Z3908⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,(R u60 Z2667 60),Z4072⟩,⟨(R Z1041 u92 92),(R u101 Z1936 101),(R u57 Z2928 57),(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1336 u92 92) u122 122),Z2222,Z3327⟩,⟨(R u14 Z476 14),(R (R Z1600 u79 79) u91 91),Z2560,Z3994⟩,⟨Z908,Z1787,(R u101 (R u85 Z2745 85) 101),Z4094⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R u60 (R u57 Z2950 57) 60),(R u21 Z1085 21)⟩⟩,⟨⟨Z157,(R u85 Z1481 85),(R u48 Z2330 48),Z3632⟩,⟨(R u27 (R u15 Z531 15) 27),Z1652,Z2607,Z4016⟩,⟨(R u27 Z945 27),Z1819,(R Z2803 u120 120),Z4118⟩,⟨(R u21 Z1142 21),(R u56 Z2030 56),(R u121 Z3132 121),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 Z1197 56),Z2126,(R Z3207 u122 122)⟩,⟨(R (R Z298 u69 69) u78 78),Z1527,(R u48 Z2385 48),Z3854⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1727,(R u56 Z2654 56),Z4042⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4159⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u65 Z434 65),(R u27 Z1560 27),(R (R u48 (R (R Z2457 u16 16) u44 44) 48) u176 176),Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,Z2689,Z4078⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R u121 Z2937 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1340 u92 92) u122 122),(R u37 Z2284 37),Z3491⟩,⟨(R u76 Z489 76),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2567 u178 178),Z3998⟩,⟨Z924,Z1797,(R u56 Z2765 56),Z4102⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2954 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1501,(R u14 Z2336 14),Z3644⟩,⟨(R (R Z564 u79 79) u91 91),Z1656,(R (R Z2616 u59 59) u179 179),Z4021⟩,⟨Z968,(R (R Z1844 u44 44) u164 164),(R u56 Z2813 56),Z4125⟩,⟨(R u85 Z1156 85),(R (R Z2061 u112 112) u120 120),(R u121 Z3144 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z1202 56),(R (R Z2141 u44 44) u170 170),Z3231⟩,⟨(R (R Z352 u69 69) u79 79),Z1539,(R u48 (R u15 Z2389 15) 48),Z3899⟩,⟨(R u15 Z743 15),Z1734,(R u56 Z2659 56),Z4048⟩,⟨Z1028,(R u37 Z1908 37),(R u57 Z2915 57),Z1028⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),Z2207,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z446 65),(R u27 (R u15 Z1565 15) 27),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3984⟩,⟨Z897,Z1765,(R (R Z2699 u120 120) u124 124),Z4082⟩,⟨(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2941 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3505⟩,⟨(R u76 Z501 76),Z1635,Z2586,Z4004⟩,⟨Z929,Z1801,Z2770,Z4107⟩,⟨(R u85 Z1111 85),(R u48 Z2016 48),(R u121 Z3037 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z180,Z1507,(R u48 Z2343 48),Z3663⟩,⟨(R (R u76 Z612 76) u92 92),(R u37 (R u1 Z1666 1) 37),Z2642,Z4026⟩,⟨(R Z983 u91 91),(R Z1869 u108 108),Z2824,Z4131⟩,⟨(R u85 Z1168 85),(R u57 Z2074 57),Z3176,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,Z1219,(R (R Z2166 u108 108) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z399,(R Z1550 u78 78),Z2394,Z3904⟩,⟨Z830,Z1750,Z2663,Z4067⟩,⟨(R Z1037 u92 92),(R u101 Z1932 101),(R u57 Z2924 57),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1310 u28 28) u154 154),(R Z2218 u108 108),Z3321⟩,⟨Z459,(R u27 Z1571 27),(R u121 Z2516 121),Z3990⟩,⟨Z901,Z1774,(R u37 (R u21 Z2719 21) 37),Z4088⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),(R u101 Z2320 101),Z3524⟩,⟨(R u27 (R u15 Z524 15) 27),Z1642,(R Z2592 u122 122),Z4008⟩,⟨Z936,Z1813,Z2797,Z4113⟩,⟨(R u21 Z1131 21),(R u48 Z2022 48),(R u57 Z3111 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z185 76),Z1513,(R u14 Z2347 14),Z3670⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 (R u65 Z1692 65) 101),Z2646,Z4032⟩,⟨Z992,(R u101 Z1890 101),Z2852,Z4143⟩,⟨Z1182,(R u121 Z2093 121),(R (R Z3181 u64 64) u190 190),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1193,(R u121 Z2109 121),Z3200⟩,⟨(R u14 Z264 14),Z1518,(R (R Z2379 u78 78) u112 112),Z3823⟩,⟨(R (R Z669 u69 69) u78 78),Z1723,Z2651,Z4038⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1896 101),(R u56 Z2863 56),Z4152⟩⟩,⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1239 27) 57),Z2181,Z3260⟩,⟨Z405,Z1557,(R (R Z2432 u79 79) u112 112),Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2676,Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1337 u92 92) u122 122),Z2276,Z3328⟩,⟨(R u14 Z477 14),(R (R Z1605 u79 79) u91 91),(R Z2562 u178 178),Z3995⟩,⟨Z920,Z1788,(R u101 (R u85 Z2746 85) 101),Z4099⟩,⟨(R u85 Z1103 85),(R u101 Z1988 101),(R u57 Z2951 57),(R u85 Z1103 85)⟩⟩,⟨⟨Z160,(R u85 Z1490 85),(R u48 Z2332 48),Z3635⟩,⟨(R u27 Z532 27),(R Z1653 u92 92),Z2610,Z4017⟩,⟨(R u27 Z954 27),(R (R Z1839 u44 44) u164 164),Z2806,Z4119⟩,⟨(R u21 Z1143 21),(R u56 (R u48 Z2031 48) 56),(R u121 Z3137 121),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1199,Z2135,(R Z3209 u122 122)⟩,⟨Z332,Z1530,(R u48 (R u15 Z2386 15) 48),Z3866⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1728,(R u60 Z2655 60),Z4043⟩,⟨Z1019,Z1905,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4160⟩⟩,⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u65 Z437 65),(R u15 Z1561 15),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3981⟩,⟨Z883,Z1760,(R (R Z2694 u120 120) u124 124),Z4079⟩,⟨(R u85 Z1065 85),Z1957,(R u121 Z2938 121),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1358 27),(R u37 Z2287 37),Z3495⟩,⟨Z495,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2577,Z4001⟩,⟨Z925,Z1798,(R u56 Z2766 56),Z4103⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2955 57),(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u14 Z1503 14),(R u48 Z2340 48),Z3645⟩,⟨(R u76 Z592 76),(R Z1657 u92 92),(R (R Z2618 u59 59) u179 179),Z4022⟩,⟨Z969,(R Z1865 u108 108),(R u56 Z2814 56),Z4126⟩,⟨(R u85 Z1157 85),Z2064,Z3155,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1203,(R (R Z2143 u44 44) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z353,Z1541,(R u48 Z2390 48),Z3900⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1735,(R u56 Z2660 56),Z4049⟩,⟨Z1031,(R u37 Z1910 37),(R u57 Z2917 57),Z1031⟩⟩,⟨⟨(R u65 Z68 65),(R Z1282 u91 91),Z2211,Z3317⟩,⟨(R u65 Z449 65),(R u27 Z1566 27),Z2488,Z3987⟩,⟨Z898,Z1770,Z2700,Z4083⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),(R u121 Z2942 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3517⟩,⟨Z505,Z1636,(R Z2588 u122 122),Z4005⟩,⟨Z930,Z1808,Z2771,Z4108⟩,⟨(R u85 Z1112 85),Z2018,(R u121 Z3039 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u14 Z1510 14),(R u48 (R u14 Z2344 14) 48),Z3665⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1672 1) 37),Z2643,Z4027⟩,⟨(R Z988 u91 91),(R Z1870 u108 108),Z2832,Z4132⟩,⟨(R u85 Z1169 85),(R u57 Z2076 57),Z3178,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,(R (R Z2167 u108 108) u122 122),(R (R Z3237 u59 59) u191 191)⟩,⟨Z400,(R Z1551 u78 78),(R u15 Z2401 15),Z3905⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,(R u60 (R u56 Z2664 56) 60),Z4068⟩,⟨Z1038,(R u101 Z1933 101),(R u57 Z2925 57),Z1038⟩⟩,⟨⟨Z87,(R (R Z1311 u28 28) u154 154),(R Z2219 u108 108),Z3322⟩,⟨(R u14 Z465 14),(R u27 (R u15 Z1572 15) 27),Z2537,Z3991⟩,⟨Z903,Z1775,(R u37 (R u21 Z2720 21) 37),Z4089⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),(R u60 (R u57 Z2947 57) 60),(R u21 Z1080 21)⟩⟩,⟨⟨Z148,(R u21 Z1462 21),(R u101 Z2322 101),Z3525⟩,⟨(R u15 Z525 15),Z1646,(R Z2593 u122 122),Z4013⟩,⟨(R u27 Z941 27),Z1814,Z2798,Z4114⟩,⟨(R u21 Z1133 21),(R u56 (R u48 Z2025 48) 56),(R u57 Z3112 57),(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u14 Z1514 14),(R u14 Z2348 14),Z3703⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),Z2647,Z4033⟩,⟨Z995,(R u101 Z1891 101),(R Z2853 u120 120),Z4146⟩,⟨Z1187,(R u121 Z2096 121),(R (R Z3182 u64 64) u190 190),Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1194,Z2112,(R Z3205 u122 122)⟩,⟨(R (R Z294 u69 69) u78 78),(R u14 Z1519 14),Z2382,Z3824⟩,⟨(R u14 Z680 14),Z1724,(R u60 (R u56 Z2652 56) 60),Z4039⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1898 101),(R u56 Z2869 56),Z4153⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1242 57),Z2183,Z3261⟩,⟨Z406,(R u27 Z1558 27),(R u48 Z2437 48),Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,Z2677,Z4074⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),(R u121 Z2935 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),Z3351⟩,⟨(R u14 Z478 14),Z1606,(R Z2563 u178 178),Z3996⟩,⟨Z922,Z1791,Z2753,Z4100⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),(R u57 Z2952 57),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1496,(R u48 (R u14 Z2333 14) 48),Z3639⟩,⟨(R u76 Z542 76),(R Z1654 u92 92),Z2613,Z4019⟩,⟨(R u27 Z956 27),(R (R Z1842 u44 44) u164 164),(R u56 Z2811 56),Z4122⟩,⟨(R u21 Z1144 21),Z2044,(R u121 Z3138 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1200 56),(R (R Z2138 u44 44) u170 170),(R Z3210 u122 122)⟩,⟨Z336,Z1533,(R u48 Z2387 48),Z3868⟩,⟨(R u15 Z736 15),Z1729,(R u60 Z2656 60),Z4044⟩,⟨Z1022,(R u37 Z1906 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4161⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z441 65),Z1562,(R (R (R u48 (R Z2459 u16 16) 48) u64 64) u176 176),Z3982⟩,⟨Z894,Z1761,(R (R Z2695 u120 120) u124 124),Z4080⟩,⟨(R u85 Z1066 85),Z1958,(R u121 Z2939 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3500⟩,⟨(R u76 Z499 76),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2579,Z4002⟩,⟨Z926,Z1799,(R u56 Z2767 56),Z4104⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2956 57),(R u85 Z1109 85)⟩⟩,⟨⟨Z177,Z1504,(R u48 Z2341 48),Z3651⟩,⟨(R u76 Z593 76),(R Z1658 u92 92),(R (R Z2619 u59 59) u179 179),Z4023⟩,⟨Z972,(R Z1866 u108 108),(R u56 Z2815 56),Z4127⟩,⟨(R u85 Z1159 85),(R u57 Z2067 57),Z3158,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,Z2150,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z375 u16 16) u136 136),Z1544,(R u48 (R u15 Z2391 15) 48),Z3901⟩,⟨(R u76 Z820 76),Z1737,(R u60 Z2661 60),Z4065⟩,⟨Z1034,(R u37 Z1911 37),(R u57 Z2918 57),Z1034⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2214,Z3318⟩,⟨(R u65 Z450 65),(R u15 Z1569 15),(R u57 Z2490 57),Z3988⟩,⟨Z899,Z1771,(R u37 (R u21 Z2710 21) 37),Z4084⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u121 Z2943 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R u101 Z2313 101),Z3519⟩,⟨(R Z510 u78 78),Z1640,(R Z2589 u122 122),Z4006⟩,⟨Z932,Z1809,Z2778,Z4109⟩,⟨Z1129,(R u56 (R u48 Z2019 48) 56),Z3105,Z1129⟩⟩,⟨⟨(R u76 Z182 76),Z1511,(R u48 (R u14 Z2345 14) 48),Z3666⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),Z2644,Z4028⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),Z2849,Z4141⟩,⟨(R u85 Z1170 85),(R u57 Z2080 57),(R (R Z3179 u64 64) u190 190),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,(R Z2168 u122 122),Z3245⟩,⟨Z402,Z1553,Z2420,Z3906⟩,⟨(R u21 (R u1 Z842 1) 21),Z1752,(R u60 (R u56 Z2665 56) 60),Z4069⟩,⟨(R Z1039 u92 92),(R u101 Z1934 101),(R u57 Z2926 57),(R Z1039 u92 92)⟩⟩,⟨⟨Z88,(R (R Z1312 u28 28) u154 154),(R Z2220 u108 108),Z3323⟩,⟨(R u14 Z466 14),Z1583,Z2541,Z3992⟩,⟨Z904,Z1782,(R u101 (R u85 Z2736 85) 101),Z4090⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R u60 (R u57 Z2948 57) 60),(R u21 Z1081 21)⟩⟩,⟨⟨Z151,(R Z1470 u157 157),Z2325,Z3551⟩,⟨(R u27 Z528 27),Z1647,Z2594,Z4014⟩,⟨Z943,Z1817,Z2799,Z4116⟩,⟨(R u21 Z1140 21),(R u56 (R u48 Z2028 48) 56),(R u57 Z3117 57),(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z187 76),Z1515,Z2361,Z3756⟩,⟨(R u15 (R u14 Z621 14) 15),(R u101 (R u65 Z1703 65) 101),(R u56 Z2648 56),Z4035⟩,⟨Z1001,(R u101 Z1892 101),(R Z2855 u120 120),Z4147⟩,⟨Z1188,(R u121 Z2100 121),(R (R Z3184 u64 64) u190 190),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),Z2117,(R Z3206 u122 122)⟩,⟨(R (R Z297 u69 69) u78 78),(R u14 Z1520 14),(R u48 Z2383 48),Z3825⟩,⟨(R u14 Z690 14),Z1726,(R u56 Z2653 56),Z4040⟩,⟨Z1016,(R u101 Z1901 101),(R u56 Z2875 56),Z4158⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1245 57),Z2188,Z3262⟩,⟨(R u1 Z408 1),(R u27 (R u15 Z1559 15) 27),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,Z2683,Z4077⟩,⟨(R u85 Z1061 85),(R u101 Z1940 101),(R u121 Z2936 121),(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1339 u122 122),(R u37 Z2281 37),Z3488⟩,⟨(R u76 Z488 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2565 u178 178),Z3997⟩,⟨Z923,Z1796,(R u56 Z2764 56),Z4101⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2953 57),(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1500,Z2335,Z3641⟩,⟨(R u76 Z547 76),(R Z1655 u92 92),(R (R Z2615 u59 59) u179 179),Z4020⟩,⟨Z959,(R (R Z1843 u44 44) u164 164),(R u56 Z2812 56),Z4123⟩,⟨(R Z1154 u151 151),Z2050,(R u121 Z3143 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1201 56),(R (R Z2140 u44 44) u170 170),Z3211⟩,⟨(R (R Z350 u69 69) u79 79),Z1537,(R u48 Z2388 48),Z3898⟩,⟨(R u15 Z737 15),Z1732,(R u60 (R u56 Z2658 56) 60),Z4045⟩,⟨Z1027,(R u37 Z1907 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4167⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z443 65),(R u15 Z1563 15),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3983⟩,⟨Z896,Z1763,(R (R Z2698 u120 120) u124 124),Z4081⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R u121 Z2940 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3501⟩,⟨(R u76 Z500 76),Z1634,Z2583,Z4003⟩,⟨Z927,Z1800,(R u56 Z2768 56),Z4106⟩,⟨(R u85 Z1110 85),Z2011,(R u121 Z3036 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u14 Z1506 14),(R u48 (R u14 Z2342 14) 48),Z3661⟩,⟨(R u76 Z596 76),Z1659,Z2641,Z4024⟩,⟨Z981,(R Z1868 u108 108),Z2823,Z4128⟩,⟨(R u85 Z1166 85),(R u57 Z2070 57),Z3167,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1216,(R (R Z2164 u108 108) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z388,(R Z1547 u78 78),(R u48 (R u15 Z2392 15) 48),Z3903⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),Z1749,(R u60 Z2662 60),Z4066⟩,⟨(R Z1036 u92 92),(R u37 Z1913 37),(R u57 Z2923 57),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1309 u28 28) u154 154),(R Z2217 u108 108),Z3319⟩,⟨Z455,(R u27 (R u15 Z1570 15) 27),Z2511,Z3989⟩,⟨Z900,Z1773,(R u37 (R u21 Z2716 21) 37),Z4087⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z2944 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R u21 Z1449 21),(R u101 Z2317 101),Z3521⟩,⟨Z512,Z1641,(R Z2591 u122 122),Z4007⟩,⟨Z934,Z1811,Z2796,Z4112⟩,⟨(R u21 Z1130 21),(R u48 Z2020 48),(R u57 Z3106 57),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u14 Z1512 14),Z2346,Z3668⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u37 (R u1 Z1678 1) 37),Z2645,Z4029⟩,⟨Z990,(R u101 Z1889 101),Z2850,Z4142⟩,⟨(R u85 Z1171 85),Z2086,(R (R Z3180 u64 64) u190 190),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1231 u120 120),(R (R Z2169 u108 108) u122 122),Z3258⟩,⟨Z403,(R u27 Z1554 27),Z2425,Z3907⟩,⟨(R u21 (R u1 Z847 1) 21),Z1753,(R u56 Z2666 56),Z4071⟩,⟨(R Z1040 u92 92),(R u101 Z1935 101),(R u57 Z2927 57),(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1314 u28 28) u154 154),(R Z2221 u108 108),Z3325⟩,⟨Z469,Z1588,Z2548,Z3993⟩,⟨Z906,Z1785,(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),(R u60 (R u57 Z2949 57) 60),(R u21 Z1083 21)⟩⟩,⟨⟨Z154,(R u85 Z1475 85),Z2329,Z3613⟩,⟨(R u27 (R u15 Z529 15) 27),Z1648,Z2606,Z4015⟩,⟨(R u27 Z944 27),Z1818,(R Z2802 u120 120),Z4117⟩,⟨(R u21 Z1141 21),(R u48 Z2029 48),(R u57 Z3118 57),(R u21 Z1141 21)⟩⟩,⟨⟨Z190,(R u14 Z1516 14),Z2372,Z3773⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z4036⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1894 101),(R Z2856 u120 120),Z4148⟩,⟨(R u56 Z1189 56),(R u121 Z2102 121),Z3198,(R u56 Z1189 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
