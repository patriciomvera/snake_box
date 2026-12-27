import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2753783 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009381) (lf 4058707078566841466894) (lf 958517)) (node (lf 112709673787525) (lf 1482805) (lf 6376104027) (lf 17249042624)) (node (lf 2214764553) (lf 1564735) (lf 15504023779) (lf 3293523)) (node (lf 99517413499013) (lf 1468220762757849094) (lf 68726792429613) (lf 11275075624))) (node (node (lf 872488965) (lf 7449485359) (lf 14027448465) (lf 2056315)) (node (lf 7674638256168252850312) (lf 9002857885867424645268) (lf 6510321755) (lf 3293455)) (node (lf 6241296397) (lf 1581121) (lf 8707908163813707907236) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 14027366537) (lf 69826438291503) (lf 13087801408))) (node (node (lf 13221798021) (lf 35737416622121) (lf 51132995510293) (lf 563017031416119356)) (node (lf 1220629) (lf 8254890043) (lf 121510666338508) (lf 3326251)) (node (lf 6510092321) (lf 141300197695665) (lf 9076870068535266394278) (lf 15771762704)) (node (lf 97318121824421) (lf 1925325) (lf 60480119504944) (lf 17047249022))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 52232641470535) (lf 69827243532351)) (node (lf 98966046916740) (lf 68723839311925) (lf 17114587355) (lf 3211591)) (node (lf 29140078370853) (lf 55531042021381) (lf 15638257893) (lf 1335392)) (node (lf 483363) (lf 14832771277) (lf 2007219) (lf 1925216)))) (node (node (node (lf 286739) (lf 11879686309) (lf 16040714439) (lf 7852564565)) (node (lf 9731956871) (lf 522450545680990228) (lf 8255168603) (lf 3227907)) (node (lf 2147647496) (lf 8523358271) (lf 55531981545509) (lf 3318163)) (node (lf 8412490009117514285188) (lf 13893165191) (lf 130307497500845) (lf 138549740404776))) (node (node (lf 1409392645) (lf 4228243471) (lf 6107603027) (lf 8523833435)) (node (lf 3422724115) (lf 4228177943) (lf 53332555767885) (lf 3309861)) (node (lf 414364153214615572) (lf 35738289045536) (lf 1892455) (lf 3277179)) (node (lf 127005338427527) (lf 15638143113) (lf 131407143362735) (lf 125357211287616))) (node (node (lf 2617319431) (lf 35737416605737) (lf 522468140014665748) (lf 141304224768221)) (node (lf 3556941843) (lf 12819341499) (lf 69825498701915) (lf 3326257)) (node (lf 53330676293649) (lf 9445602264933595545776) (lf 9076870067985174806694) (lf 11275624488)) (node (lf 101716705222793) (lf 1794243) (lf 958515) (lf 126458065109076))) (node (node (lf 2751537157) (lf 864788446912544936) (lf 47834259308566) (lf 69827176415294)) (node (lf 5838659603) (lf 4094074925) (lf 17114587343) (lf 3162443)) (node (lf 55528088969221) (lf 15369609413) (lf 128108541542568) (lf 15436374118)) (node (lf 1532077) (lf 13758931085) (lf 2023603) (lf 15772450916)))) (node (node (node (lf 1597573) (lf 11611185293) (lf 1712209) (lf 16980549845)) (node (lf 927837190414786694) (lf 103915996995749) (lf 14832853203) (lf 3350935)) (node (lf 14698111123) (lf 11732696719620923932718) (lf 4280131071041755430948) (lf 3309923)) (node (lf 3154452519) (lf 127008023109831) (lf 1957999) (lf 116560312827956))) (node (node (lf 9463472261) (lf 12819243183) (lf 12470404365078758055954) (lf 16980599003)) (node (lf 10403094675) (lf 4161060886) (lf 6510321741) (lf 3227943)) (node (lf 855771900466610318) (lf 106115691389105) (lf 495453140528414758) (lf 98965710602256)) (node (lf 26940786663461) (lf 1044953874094915720) (lf 1076488969238724782) (lf 139650862661696))) (node (node (lf 4764917767) (lf 3288702993) (lf 121510330671253) (lf 9445872513900345131196)) (node (lf 696341) (lf 35738222026805) (lf 69825364451415) (lf 3309887)) (node (lf 319523) (lf 9445602263833815416992) (lf 57731273498665) (lf 12886237248)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 811091) (lf 14362083414))) (node (node (lf 9731907719) (lf 3959857203) (lf 9076798002144061571270) (lf 9445881521099734106302)) (node (lf 5838659603) (lf 106115557187765) (lf 53332555735073) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 2056427) (lf 16912769148)) (node (lf 1925295) (lf 1695823) (lf 1859795) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 53331750395921) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 9002857885867424759972) (lf 9224371956933029675162) (lf 3293449)) (node (lf 6241394715) (lf 140200686117039) (lf 128108474179749) (lf 3162479)) (node (lf 56627600613383) (lf 14564253893) (lf 8523735119) (lf 126455917625396))) (node (node (lf 10000375941) (lf 16040583343) (lf 14698602707) (lf 16846119099)) (node (lf 12013723795) (lf 12886417576) (lf 8389369941) (lf 3195179)) (node (lf 270353) (lf 106115557171377) (lf 131407143526599) (lf 117657408552976)) (node (lf 468400752277372964) (lf 745551) (lf 7449747505) (lf 15302418532))) (node (node (lf 11208351879) (lf 91880723694654925561987088) (lf 9002984002601856041108) (lf 9445872510601273245884)) (node (lf 3556941829) (lf 68723570860085) (lf 12913288357932669026382) (lf 3195205)) (node (lf 1368227) (lf 1859779) (lf 860261) (lf 14228414548)) (node (lf 385069) (lf 7315497029) (lf 2023669) (lf 138552827412566))) (node (node (lf 11342520453) (lf 12550840499) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (lf 117657878806662) (lf 139101174472885) (lf 53332488618016) (lf 3293521)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 7315693613) (lf 105564391079976)) (node (lf 1417261) (lf 6375989319) (lf 2007157) (lf 139654889193596))))) (node (node (node (node (lf 155653) (lf 7315234853) (lf 14966989007) (lf 8389566565)) (node (lf 94567664820356) (lf 33538661720085) (lf 6241869907) (lf 3162371)) (node (lf 2147663892) (lf 4362592315) (lf 8634112179769926238370) (lf 3342675)) (node (lf 125906229502117) (lf 1468229558850871302) (lf 13429788191944442740780) (lf 125355600674856))) (node (node (lf 1409359877) (lf 4228243495) (lf 14027432081) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 4228276263) (lf 68725718605909) (lf 3244315)) (node (lf 6241624085) (lf 35738356260897) (lf 9003056068993060733092) (lf 3187075)) (node (lf 96218610196615) (lf 15638143173) (lf 13503584176538181550126) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 3288719401) (lf 522468140014780484) (lf 563017031415988284)) (node (lf 172051) (lf 4228341811) (lf 138553297944780) (lf 3178801)) (node (lf 4362346513) (lf 141300197695649) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 128104984289447) (lf 1695939) (lf 59380607877168) (lf 117661971955796))) (node (node (lf 1122313) (lf 97318390276241) (lf 52232641372183) (lf 69826438225983)) (node (lf 116558232961156) (lf 4362575917) (lf 140202699579599) (lf 3227975)) (node (lf 55528357437477) (lf 1459212463857246212) (lf 128108608659625) (lf 15301640227)) (node (lf 1342104577880981538) (lf 15906513101) (lf 2056439) (lf 16912449632)))) (node (node (node (lf 1161947396767268868) (lf 11879686285) (lf 16040845519) (lf 7852564533)) (node (lf 11745239183) (lf 522446697188851732) (lf 6376087579) (lf 3252619)) (node (lf 6107127827) (lf 69823350956079) (lf 59930430971973) (lf 3342687)) (node (lf 8412526037914533249156) (lf 15503909063) (lf 139104127393965) (lf 139649252048936))) (node (node (lf 2483200005) (lf 7449600047) (lf 5704933395) (lf 8523833403)) (node (lf 3422740499) (lf 4161159206) (lf 68725987057749) (lf 3326245)) (node (lf 414364153214615564) (lf 35738154827808) (lf 56631493189671) (lf 9663963152)) (node (lf 783718705347707014) (lf 1044953874766020804) (lf 140203773255855) (lf 126456722931776))) (node (node (lf 4764803079) (lf 3288703017) (lf 121510599237843) (lf 141304224653533)) (node (lf 46732801122323) (lf 12550824091) (lf 53332690001999) (lf 3211583)) (node (lf 12953329809) (lf 9445602264933595545760) (lf 1908841) (lf 12080021539)) (node (lf 128105521225897) (lf 1925339) (lf 1007715) (lf 15772319828))) (node (node (lf 2751602697) (lf 797232803100295312) (lf 51682885550102) (lf 69826371108926)) (node (lf 188423) (lf 68723570810925) (lf 53332690051153) (lf 3195211)) (node (lf 55528894341157) (lf 13758931077) (lf 1941739) (lf 1925155)) (node (lf 1925293) (lf 15906611405) (lf 2056419) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 6510223439) (lf 16980549813)) (node (lf 1187857) (lf 99517816152213) (lf 16846135515) (lf 3178761)) (node (lf 14698373275) (lf 12953575611) (lf 4280113054993776934948) (lf 3342691)) (node (lf 56628003282983) (lf 127007486173319) (lf 8523735143) (lf 117659824472116))) (node (node (lf 10000343173) (lf 16040468655) (lf 14430150867) (lf 16980598971)) (node (lf 12013707411) (lf 106115288703145) (lf 8389402717) (lf 3260711)) (node (lf 999903581619568782) (lf 106115691389089) (lf 468430992672604198) (lf 105562780467216)) (node (lf 22542605918217) (lf 1044953874766004360) (lf 1144045712696787118) (lf 14228676692))) (node (node (lf 4765048839) (lf 4362477609) (lf 9003002018649834406084) (lf 9445872513900345000124)) (node (lf 3556941829) (lf 4362575931) (lf 69825364418639) (lf 3326271)) (node (lf 417827) (lf 1614019) (lf 860263) (lf 1597475)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 811059) (lf 125358687682646))) (node (node (lf 11342520455) (lf 3557187603) (lf 8191327264458147414166) (lf 9445881521099733975230)) (node (lf 5838659591) (lf 139101174472891) (lf 53332622934096) (lf 3342667)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 1941613) (lf 17046683683)) (node (lf 1532067) (lf 5436465223) (lf 1859763) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 1433647) (lf 5436448785) (lf 17114783975)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 1810525) (lf 3178765)) (node (lf 4093911061) (lf 17114341567) (lf 130307497435301) (lf 3211631)) (node (lf 3154436103) (lf 13356277897) (lf 8523735087) (lf 15772057652))) (node (node (lf 11074117765) (lf 16040452239) (lf 14430134419) (lf 2072701)) (node (lf 12013756563) (lf 1531963) (lf 8389369933) (lf 3244331)) (node (lf 532513) (lf 141300197728441) (lf 131407143297191) (lf 9664462864)) (node (lf 468396903785332744) (lf 181425459019852) (lf 7315529777) (lf 15436636262))) (node (node (lf 11208417415) (lf 106114751783081) (lf 9003002017000365523092) (lf 2089087)) (node (lf 5704687637) (lf 8389107771) (lf 12913288357382577635406) (lf 3227973)) (node (lf 1466531) (lf 1613893) (lf 7047258153) (lf 14362001443)) (node (lf 483373) (lf 7315628109) (lf 2056437) (lf 139652339056726))) (node (node (lf 11342585993) (lf 12148170899) (lf 9076798001593970114710) (lf 141304359002305)) (node (lf 2214780949) (lf 139101174472877) (lf 1859683) (lf 3342673)) (node (lf 99517145063557) (lf 1630279) (lf 8389501005) (lf 13087604776)) (node (lf 3288703013) (lf 7449731143) (lf 1024117) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 16040730831) (lf 8389566549)) (node (lf 112161729912964) (lf 270245118056103956) (lf 8255152219) (lf 3187075)) (node (lf 1476558856) (lf 69823350956091) (lf 1876069) (lf 3211615)) (node (lf 125906229436549) (lf 14430101703) (lf 139104127590605) (lf 126455112319016))) (node (node (lf 2483101701) (lf 3154436111) (lf 1728595) (lf 8389615707)) (node (lf 1204243) (lf 4228276247) (lf 6241869909) (lf 3178789)) (node (lf 270233571573268492) (lf 35738289143856) (lf 9003074083391570215076) (lf 3195259)) (node (lf 127005338443943) (lf 14564237449) (lf 140203773452495) (lf 117660629778496))) (node (node (lf 1105927) (lf 4362477615) (lf 522468140014780436) (lf 563017030879117372)) (node (lf 3556941843) (lf 4228341787) (lf 1826911) (lf 3211569)) (node (lf 6509830161) (lf 141300197630113) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 101716705222821) (lf 1794255) (lf 1007733) (lf 14227865684))) (node (node (lf 2751537159) (lf 106114751766673) (lf 51682885648454) (lf 69827176546398)) (node (lf 1237015) (lf 68723839311917) (lf 14967038159) (lf 3293511)) (node (lf 29139809902597) (lf 1459221259950268420) (lf 15638257833) (lf 15302156388)) (node (lf 1433773) (lf 14832738501) (lf 2023651) (lf 17046683744)))) (node (node (node (lf 1106053) (lf 15906250925) (lf 16040714383) (lf 7852433461)) (node (lf 13892722831) (lf 522450545680875540) (lf 4501428942933745877018) (lf 3293443)) (node (lf 1270064576834265106) (lf 8523341883) (lf 59930162274341) (lf 3162467)) (node (lf 8412526040113556504708) (lf 14430036103) (lf 1067481769849749676) (lf 105565196386356))) (node (node (lf 4630683653) (lf 4058562945784431820814) (lf 6107619411) (lf 13946306041455445753914)) (node (lf 3025491222364862709779) (lf 4161159190) (lf 6510321749) (lf 3162407)) (node (lf 414364153214566412) (lf 106115691421873) (lf 61029808136231) (lf 10939924496)) (node (lf 1035923583015338118) (lf 972891882010476680) (lf 1144045712696983758) (lf 15772155968))) (node (node (lf 2617368583) (lf 35737416605713) (lf 134705007239381) (lf 141304224653501)) (node (lf 172037) (lf 9224227824150620029082) (lf 69825498701911) (lf 3244351)) (node (lf 1335331) (lf 9445602264933595480224) (lf 7047274597) (lf 12080930868)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 1007699) (lf 138552693194836))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 119311441748167) (lf 141304358887647)) (node (lf 5838659591) (lf 8389107765) (lf 53332690051105) (lf 3244363)) (node (lf 55528894275589) (lf 15369674949) (lf 1958123) (lf 1925283)) (node (lf 1433763) (lf 15906480269) (lf 2056403) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 53331750412305) (lf 16443547861)) (node (lf 2951695242168969052168) (lf 101716973625493) (lf 14832853147) (lf 3211529)) (node (lf 119859250946194) (lf 140200686117051) (lf 4280131069392286416932) (lf 3309933)) (node (lf 2751782919) (lf 127008023044231) (lf 7449927759) (lf 12080382004))) (node (node (lf 11074084997) (lf 12819226791) (lf 14698586323) (lf 17114816731)) (node (lf 14161191059) (lf 12886417588) (lf 68725718556749) (lf 3309863)) (node (lf 999903581619536014) (lf 141300197744825) (lf 495453140528185382) (lf 13087408144)) (node (lf 26940786663433) (lf 647245) (lf 7449976913) (lf 14362894422))) (node (node (lf 11208302727) (lf 3288670225) (lf 8117540287063797563540) (lf 9445872513899808129212)) (node (lf 5704425477) (lf 68723839311931) (lf 12913153249393756520526) (lf 3350935)) (node (lf 811043) (lf 1630403) (lf 7047274537) (lf 1597603)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 679987) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 483379) (lf 9076798002144061571222) (lf 9445881521099197104318)) (node (lf 14429642899) (lf 139100906021045) (lf 53332622934048) (lf 3178833)) (node (lf 99517413531813) (lf 117111747289221) (lf 8389501029) (lf 17046986878)) (node (lf 1925307) (lf 6376005711) (lf 1728691) (lf 16913358972)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 6510223377) (lf 17114783959)) (node (lf 7674638247921714299016) (lf 9002839869819446395028) (lf 53332555817045) (lf 3293453)) (node (lf 6241394709) (lf 17114325179) (lf 9003074085041039229124) (lf 3285391)) (node (lf 6912598055) (lf 15638143175) (lf 7449731119) (lf 138550545711156))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 14698569875) (lf 68727732019261)) (node (lf 14161240211) (lf 4228358203) (lf 139103053766869) (lf 3260715)) (node (lf 794657) (lf 141300197728433) (lf 135805189808295) (lf 125353990062096)) (node (lf 468400752277372936) (lf 1695949) (lf 60480388137040) (lf 1925315))) (node (node (lf 13355901063) (lf 97318524493969) (lf 9003002018649834291348) (lf 69827243663455)) (node (lf 117110136283283) (lf 35738221977645) (lf 140202699612375) (lf 3293509)) (node (lf 1859747) (lf 55531042086981) (lf 7047258153) (lf 14362632278)) (node (lf 385059) (lf 6241755149) (lf 2007267) (lf 15301640288))) (node (node (lf 1155085) (lf 12550824083) (lf 14564384981) (lf 17249059068)) (node (lf 1543675913) (lf 139100905971885) (lf 6913040483) (lf 3162451)) (node (lf 125906229469349) (lf 56630687948871) (lf 8389500973) (lf 116559507521576)) (node (lf 4094042157) (lf 7449862223) (lf 958565) (lf 4094042157))))) (node (node (node (node (lf 286727) (lf 7315234829) (lf 14966972615) (lf 8389566517)) (node (lf 1215997189231337478) (lf 522450545680990244) (lf 6376087635) (lf 3195139)) (node (lf 2147663880) (lf 4362592303) (lf 59930162520133) (lf 3293535)) (node (lf 6641602578041397330052) (lf 15503843527) (lf 139104127590573) (lf 15771959336))) (node (node (lf 4630585349) (lf 7449468967) (lf 5839167571) (lf 8389615675)) (node (lf 1543675923) (lf 3422871575) (lf 8389369947) (lf 3227941)) (node (lf 414348759649124364) (lf 35738289143840) (lf 9003074085041038983332) (lf 3219847)) (node (lf 127004935774343) (lf 15638143185) (lf 140203773452463) (lf 12885688384))) (node (node (lf 1543577607) (lf 3288719377) (lf 522464291522641940) (lf 563013732344234044)) (node (lf 5704425491) (lf 8254906427) (lf 53332690034775) (lf 3244337)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 9076870068535266164902) (lf 11274616867)) (node (lf 128104984289445) (lf 1925327) (lf 958547) (lf 125358553464916))) (node (node (lf 1140924421) (lf 106114751733905) (lf 51682885648406) (lf 69827176546366)) (node (lf 188435) (lf 8389140541) (lf 17114587351) (lf 3342663)) (node (lf 55528894308389) (lf 14295867589) (lf 15638241449) (lf 15435874339)) (node (lf 1417379) (lf 15906480325) (lf 2023635) (lf 126459138850916)))) (node (node (node (lf 1335429) (lf 12684992677) (lf 8781650092566125265038) (lf 16980549861)) (node (lf 113811198713999) (lf 101716973740181) (lf 14967087323) (lf 3326211)) (node (lf 12550627475) (lf 8523341871) (lf 4280131071041755430980) (lf 3195235)) (node (lf 1368103) (lf 15503777927) (lf 1135037413930401964) (lf 13087703092))) (node (node (lf 4630814725) (lf 11879702695) (lf 5839151123) (lf 17114833147)) (node (lf 10134659219) (lf 3355754518) (lf 68725987057741) (lf 3211559)) (node (lf 10805797007) (lf 141300197744829) (lf 495453140528414790) (lf 92368640737296)) (node (lf 1384489) (lf 1044949476048404616) (lf 1144045712696983726) (lf 138551351017536))) (node (node (lf 2617434119) (lf 4362477613) (lf 121510599237781) (lf 9445872513900345131228)) (node (lf 434197) (lf 1548349) (lf 69825498701903) (lf 3277119)) (node (lf 303139) (lf 9445602264933327044768) (lf 7047274597) (lf 12885426211)) (node (lf 8560118009301034123428) (lf 1679437) (lf 1007667) (lf 139652204838996))) (node (node (lf 92918464454791) (lf 434227) (lf 122610110881943) (lf 9445881521099734106334)) (node (lf 712727) (lf 8389107757) (lf 53332689952801) (lf 3260747)) (node (lf 88253503491431971867082756) (lf 14295801989) (lf 1925347) (lf 16912449571)) (node (lf 1532079) (lf 8707854109071898083468) (lf 2056371) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 6510223437) (lf 16443547829)) (node (lf 2951695242168969035784) (lf 6936804533563976614036) (lf 14698569883) (lf 3227913)) (node (lf 4093911067) (lf 12953575599) (lf 4280131071041755185188) (lf 3342701)) (node (lf 6912548903) (lf 8486466157489704943750) (lf 7449927727) (lf 125356405981236))) (node (node (lf 13221568645) (lf 16040452263) (lf 14295916691) (lf 17114816699)) (node (lf 10403111059) (lf 12416614568) (lf 6241820749) (lf 3162411)) (node (lf 1318945) (lf 141300197744817) (lf 131407277777095) (lf 116557896908816)) (node (lf 26940786647049) (lf 745549) (lf 7449976881) (lf 1597536))) (node (node (lf 13355786375) (lf 4362477585) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (lf 5704687637) (lf 4094124085) (lf 12913288357932669026390) (lf 3178821)) (node (lf 1351843) (lf 1728707) (lf 7047274537) (lf 14227767331)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 549502932790951986) (lf 15772336214))) (node (node (lf 9731907717) (lf 417811) (lf 9076770979996205891734) (lf 9445881518900173848766)) (node (lf 14429642887) (lf 106115557138605) (lf 53332622835744) (lf 3211601)) (node (lf 95119098552453) (lf 125908377182341) (lf 7315693645) (lf 98967321215016)) (node (lf 1053944579064430754) (lf 7449747535) (lf 9224480056518695862450) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 4228259887) (lf 12396644407632502292496) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 9002857884217955877012) (lf 68725987057755) (lf 3326221)) (node (lf 6241624097) (lf 17114325167) (lf 9003074085041039229092) (lf 3342703)) (node (lf 6912532487) (lf 15637995657) (lf 69826438291535) (lf 139650057355316))) (node (node (lf 13221666949) (lf 1450033) (lf 1744981) (lf 563017031416119388)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 139103053717709) (lf 3309867)) (node (lf 6509830161) (lf 141300197728417) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 468400752277356552) (lf 1679555) (lf 60480388137008) (lf 16913031292))) (node (node (lf 13356032135) (lf 106114751783057) (lf 1761367) (lf 69827243663423)) (node (lf 117110136283269) (lf 4362575925) (lf 14967070935) (lf 3342661)) (node (lf 1351717) (lf 46734412128261) (lf 860201) (lf 786467)) (node (lf 483375) (lf 14027432133) (lf 2007251) (lf 15435874400))) (node (node (lf 9887797121270329483268) (lf 837768498751226002) (lf 1794139) (lf 17249059008)) (node (lf 2214780937) (lf 864795044787683500) (lf 1594330349893869602) (lf 3277139)) (node (lf 125905424130181) (lf 56630687883271) (lf 68726792429645) (lf 117659019165736)) (node (lf 7315267629) (lf 6375989263) (lf 958549) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fee1be84cb08c9 0xa823fec0d70205 0x19a214bc2970bc2 0x109c23347ff8c46) (w 0x18fc2e684429003 0xc5418c81f69007 0x20162e68668862b 0x1952403c565075d)) (q (w 0xa2232ac6590bb6 0x9bc306865981ae 0x187427184709013 0x194034800a9017) (w 0x14842ee8526901b 0xc3c0c882aa8a43 0x1a9435d817103c6 0x1a0c34486850d16))) (q (q (w 0x3bc08145278016 0x20462c98666901f 0x119a409c5cf0559 0x177c22a48158baa) (w 0x9bc156445588ba 0x1844317864e88bb 0x20662138444902f 0x190a40dc61d08e9)) (q (w 0x179c23c481d8c46 0xdbc22c447388e6 0x17b42ed881f81be 0x208e06782889043) (w 0x1c74359482585be 0xc4c18b81f68d67 0x20a627e852e904f 0x20ae317867b0ca5)))) (q (q (q (w 0x20aa416c7270dd5 0x206a417c2f90c26 0x1e443cf843309ce 0x154c2e048318f26) (w 0x20d618d86729067 0x151241bc5670a39 0xe2c23b48398716 0x20f631186649077)) (q (w 0x199241fc26f0515 0x17fc22448418b9a 0x114a421c4ad0893 0x188c333484586ce) (w 0x21263178650908f 0x1874273838d08f1 0x5f43f481f688f3 0x11ca425c15702ea))) (q (q (w 0xc24334484d871a 0x1860d38060909f 0x7da428c5e90535 0x180441f485384c2) (w 0x8a411282aa90ab 0x8a61b38454844b 0x215e24d85730cad 0xa1614685c90509)) (q (w 0x1e42146c18f0555 0x49242cc6130c22 0x1c2437841258042 0x216e0f183bb0d7e) (w 0x217606e827b0535 0x194a42fc38d0039 0x1b02430c61305f2 0x11da360c1e30d22))))) (q (q (q (q (w 0x201423248638bbe 0x219e213844690cb 0xbe40ba83150691 0x21ae2e9851290d3) (w 0x984436c63303ed 0x8240fb486f84b6 0x21ce1c6847690e3 0x217a43ac3090651)) (q (w 0x13f4289485f86aa 0x55c0ac81d290ef 0x21ee2b9865490f3 0x19a2433c5ff10cd) (w 0x18c424c487d8c52 0x1afe35f81e290ff 0x752440c5930cd5 0x14ba441c565034e))) (q (q (w 0x190a442c4fd0b26 0x191a443c4b305da 0x124c2fb48898aea 0x223618482aa9117) (w 0x148a447c2570655 0xbb4143489186da 0x22562ea82889127 0x1a2244bc62f0cdd)) (q (w 0x2c35d88998e42 0x148c109858e9137 0xbf40fb489d8a3a 0x2264376489f85ea) (w 0xa1a44cc3bb0016 0x1c8437648a184de 0x22962e585109147 0x7da453c4cd08c9)))) (q (q (q (w 0x161428e48a984f2 0x9f431985f69157 0x22be13782aa915b 0x1472347c6910d1d) (w 0x22c6221869186b6 0x6e207cc0b701f1 0x18fa459c55b02ce 0x174422348b58c46)) (q (w 0x22e631885f6916f 0x11aa45dc0ef0561 0x15f432048bd81de 0x230620e84f6917f) (w 0x2a461c41109f1 0x190a462c68b0d12 0x175422248c78c0a 0xb3c32148c98516))) (q (q (w 0x233603581069197 0xca2467c0e50205 0x30422448d1847e 0x23560d281f691a7) (w 0x78a41fc0d7107d 0x1814144489b9136 0x1aee35d81e291af 0x236622285cd0c7d)) (q (w 0xeea46dc5cb0a1d 0xbc40fb46ed8dda 0x237e2e6864291bb 0x131433c48e18886) (w 0x239621d88ac91c7 0xa2a473c20f0535 0x9fa474c60d01ae 0x1a24406427f8176)))))) (q (q (q (q (q (w 0x161c28f46898d16 0x20362e786688d17 0x1a0c00548eb911a 0x12b422246838d0a) (w 0x23b625684f48d0b 0x19e2477c13d09e9 0x131427a48f189c2 0x23d6075810691e7)) (q (w 0x40a47bc14b068d 0x23ee07288f98182 0x1ce247ec62f0ce1 0x9bc15748ff8296) (w 0x240e03181069203 0x2416060849b08ad 0xaba483c5b909ed 0x148a484c4690baa))) (q (q (w 0x15d431f490b86ee 0x34c084490d8c06 0xa242e78642921f 0x244e06281029223) (w 0x1e2a48ac0c108b5 0x4d248bc77f099a 0x190207cc13301f2 0x1c1248cc57d05d6)) (q (w 0x136c416c3bb105a 0x237617b88dc9237 0x1992444c6031111 0x1ac39d491d8b36) (w 0x148c1f3851e923f 0x248e2b985be9243 0xcaa492c5730a3d 0x24a617389278276)))) (q (q (q (w 0xa2c495c5d30a21 0x11a42e8852e925b 0xd2c12f88dc925f 0x99418a4931869e) (w 0xa62499c34b06a2 0x83432885ef0412 0x24de04580a0926b 0x111249cc5930cc9)) (q (w 0x169c0fb493b8972 0x24fe21d8476927b 0x250617c87f511b9 0x1b624a1c4fd0a61) (w 0x190a36cc6f70e4e 0x251630286230972 0x7a413c81890531 0x25260af8296928f))) (q (q (w 0x14c24a5c5d10a65 0x172c297494d8b26 0x25462ba8640929f 0xd3a4a9c5750a2d) (w 0xbdc46e8827045e 0xd44132882692ab 0x22c11e49578696 0x23744aa882704be)) (q (w 0x15124aac95705ee 0x14ba4acc18f06f6 0x17ec40e495b8b22 0x252e4a58468903b) (w 0xa5a4aec35b0a25 0x11124afc033006a 0x258625c84270bf6 0x258e2fd85ff0f99))))) (q (q (q (q (w 0x8d611a805b0355 0x1512438c23110e1 0x9e4438496580ae 0xa861a8829b0542) (w 0x1ffa438c5ff1275 0x164c41e493b898a 0x24de19e893692cf 0x25a62ee85f30531)) (q (w 0x2a4b5c61f0a91 0x9543a2468f8d1e 0x185c0c2829c92db 0x239e473829c92df) (w 0x25224b8c5930b7d 0x13f42994949859e 0x15cc310865092e7 0x25de046840e92eb))) (q (q (w 0x1cda4bcc2550e7d 0x34071497b84aa 0xbcc0fb497d8026 0x228c36d497f85f6) (w 0x26061b288a38776 0x14924c1c5750af6 0x19424c2c64f0bd6 0xa6c15085ef0ad6)) (q (w 0x19da150c2f90696 0x62233ac6750bc6 0x8d233bc03b0422 0x55c33b423582b2) (w 0x16b62b685ac8cef 0x16c21cbc355072d 0x15b42d745b18ada 0x140e1ac85028b5f)))) (q (q (q (w 0x6aa1bcc35306f1 0x5640d641ab82b2 0x16ce2b685b2835b 0x163a2c6c56b0b19) (w 0x55c0c4458f8ad6 0x61e0ab81868313 0x6320c5c1570315 0xb2c13f418d82ae)) (q (w 0x6860a881a084ff 0x5c20b7c14f02dd 0x53c0b94171829e 0xb2e07b847882e7) (w 0x20fa23cc0731105 0x1854448483f8c1a 0x1a2e307868a9107 0x2612448c6151215))) (q (q (w 0xbf449a490b8c1e 0x7ce0f98946926b 0x25524a3c14b12ad 0x55c43449558296) (w 0x149e0a7852690d3 0x2a346c68d0015 0x1adc0f1400b8d0e 0x1ade35c81e28d0f)) (q (w 0xeea0f1c6bd03c5 0x1bac1dd46b98dd2 0x1ba637783ba8d7b 0xeea375c6f10775) (w 0x1c0421843bb8de6 0x1bc637f84308ddf 0x10c2379c7030861 0x1c4c27f44318dfa))))))) (q (q (q (q (q (q (w 0x1bfe38784fe8dfb 0x13fa380c71109fd 0x1ca431644ff8e1a 0x18b6392862c8e07) (w 0x1c62356c7230d59 0x1c8c343470d8e46 0x1ae639186b88d0f 0x13fa218c7230861)) (q (w 0x1c9c00544ff8e46 0x1ade39386b68017 0x1bfa35ec7270d79 0x1c9c31646ff8e4e) (w 0x1a5e39086968c5b 0x1ac2353c7210d4d 0x1c8436d46b18e42 0x1b8e39086e28db7))) (q (q (w 0x1ba20f1c71d03c5 0x1c2434c46e98e3a 0x1a76384869c8d33 0x1b72350c7090d41) (w 0x1c2437246dd8e12 0x1be638486f88dcb 0x1a32383c7090e0d 0x1c24375468d8e12)) (q (w 0x1bbe38486ee8dd7 0x1aaa369c6d50da5 0x1b5434f46ab8daa 0x1b2636a86c88d3f) (w 0x7236ac7bd0039 0xd5c00e43c38786 0xd4e1a9801c86af 0x72384c7530039)))) (q (q (q (w 0xd6400e435586aa 0xefe1df801c86b3 0x721e4c3c90039 0x1ee400e470f8ef6) (w 0x1c4e3d9801c8e23 0x7238cc7a10039 0x1f0400e471d8f7e 0x1c8e3da801c8e43)) (q (w 0x72392c7bb0039 0x1e3c00e47278f6e 0x7639a801c8e53 0xf3200dc01b0799) (w 0x441e647358eaa 0x5e00b83cc8023 0x1b521e6c76d0e69 0x57428146d58eda))) (q (q (w 0x9fe0ad827e8a07 0xd62384c14d0e11 0x55437e435982ba 0x1c060aa87008dfb) (w 0x1bfa27fc15509fd 0x1d2438746ff82aa 0x1c463b287108e1f 0x1c62389c7590e25)) (q (w 0x1dc438e47198ea2 0x1c863ba87208e3b 0x1c92391c75d0e45 0x1d8439347258ed2) (w 0x1ca63a687288e4f 0x24d200ec72d0039 0xacc434472d8c26 0x1d4e0b3892c8e6b))))) (q (q (q (q (w 0x191c3aac5730a49 0x1e3e0b385168ef7 0x1e860b3886b050d 0x59413982711135) (w 0x6223d9c2850512 0x1ed614e88e7006a 0xcaa3d0c60b0f41 0x180c4a847b785be)) (q (w 0x1eee10b86528f73 0x8240c647bd8b1a 0x69c2b2847903a6 0x11e61378288831b) (w 0x1efe0be827b0539 0x1f062ff85fd0f8d 0x144c0ff83d910b5 0x164c3cc48698a22))) (q (q (w 0x24b612b832890d7 0x1e5a49ac17b0539 0x15643f649518ab2 0x26162ac87ea92af) (w 0x193a4c3c5590f8d 0x17f43f547bd8f7a 0x18043cb49898bf6 0x1ac0df498b8bfa)) (q (w 0x182c143498d84aa 0xd6c22d498f82ce 0x264e13682ac9323 0x28a4cac0e508ed) (w 0xf414c49978822 0x7ce0f982791333 0xd2c396823103ee 0xd8a118c2a106a2)))) (q (q (q (w 0x172c31f42a18dae 0x2262396c6030a22 0x11224cdc42b0852 0x39c44d499d81a2) (w 0x105c27c499f860e 0x268e109858c9343 0x268a4d2c0651335 0x194c14c89a387d6)) (q (w 0x269e2f185e90ca2 0x1954329820d10d9 0x231c2e788d690db 0x64c0cc889a918f) (w 0x26a6317867291af 0x23f42b985910b7d 0xc243e789ab9092 0xcac18082cf134e))) (q (q (w 0x184c0a382530652 0x184c11849a7930e 0x52c39b423185f2 0x4dc27c841d135b) (w 0xf41098188935f 0x194c2f782990536 0x8c44d7849b0caa 0x6bc4d387a305f2)) (q (w 0x8c63e587590c26 0x40c0348065133d 0x6e24cfc7570212 0x23124d3c15f031e) (w 0x30c06681bf00ca 0x1aec060829702be 0x16442df8579133e 0xb3c18384e70cf2)))))) (q (q (q (q (q (w 0xc0415e861d0c5e 0x94c194867f0656 0x267e3ab8321028e 0x7ce13c81f30535) (w 0x26be132825f03ed 0x19dc0df80630145 0x23124d8c1af02be 0x1a403289b381ce)) (q (w 0xa5c06081090206 0x1cdc37689af1362 0x104420e84130992 0x1d6427c84f51342) (w 0xd1a4dac7570f96 0x1cdc15689af0602 0x9b40df806b01fa 0x30414b829b02be))) (q (q (w 0x38a4dbc7cb0eb2 0xa5c14c803904f6 0x11ea01cc0a31362 0x26ee2f689b98716) (w 0x13142c986570f92 0x170c27b85c10ae6 0x1cdc4d780390822 0x40c031806b01ca)) (q (w 0x26d424d89b70212 0xbe40f987cb0eb2 0x27a01cc1af0c26 0x126c04484f90822) (w 0x84c0c086570e26 0x19dc2f7827b104e 0x1d6430982970536 0x60617c83470f96)))) (q (q (q (w 0x16e42dd88a50ccd 0x174c13a8868936b 0x13dc24084cf0556 0x6dc0da89b509f2) (w 0xc040c080c10212 0x8fc121897b068e 0x1d5c3e381af0072 0x19ec3e7813d05f2)) (q (w 0x1f04118899f0f46 0x26b201cc9870f8e 0x57c0df818180d6 0x422434c0c1052e) (w 0x60609b88690302 0xe40c0814b12f5 0x1f1c4cf87a305f2 0x14c201cc231130e))) (q (q (w 0x13f42c98181832e 0x26b630f87c910d3 0x1e8c33d87cf0072 0x261c3e38231133e) (w 0xe2c2d985488073 0x65c3e4808b011a 0x9b42f982af031e 0x8c64d880a1053e)) (q (w 0xeec15682750d81 0x15e42bb86630b36 0x170c2e08481099e 0x8c420884f909ee) (w 0x1d5c3e3806301fa 0x1522118c0c10f9e 0x199c2c8899f8716 0x1f2435d85f30c56))))) (q (q (q (q (w 0xaa40c888c5053e 0x58c0b4818f032e 0x6f407580a702be 0x3041188107037e) (w 0x1f3c4c387570f8e 0x6e40b186be8463 0x26d618782a9061a 0xeea43ec4c910f9)) (q (w 0xeea4dbc413082e 0x13dc2e184cf0aee 0x1a344da887d136e 0x1a403280e70d1e) (w 0x13e24dac1090206 0x1ac20e80970242 0x26d411881218e6e 0x1f3c4c387570f8e))) (q (q (w 0x26f6314848c8463 0x26fe43e868f136d 0x8c2056c2770159 0x1992118c613027a) (w 0x15dc2de49c18c52 0x26dc26489c09387 0x270c1dd49c18b72 0x13dc26784c90cc6)) (q (w 0x271618686c11382 0x26dc333862b0d81 0x4224e3c87d0b72 0x6d446289c9819a) (w 0xab415580eb01ce 0x1bac37686bf04ea 0x13dc26789cb8962 0x271443e89c709f2)))) (q (q (q (w 0x90c125813d139b 0x261c3ab87c70462 0x65c4a149cf8f9e 0x1f3c4d689ce93a3) (w 0x1f1c3d1867b0682 0x170a4e7c039130e 0xae242bc4f910ae 0xe40d789cf0642)) (q (w 0xd0c15c49cf8f86 0x1f0c01c81af139e 0x1f3c4d68230939f 0x1302118c9870f8e) (w 0xb34089865107d6 0x26bc436863304f2 0x1f2c3ac861304be 0x41c15481bc935b))) (q (q (w 0x26b439b806b13a7 0xffc073889893ab 0x13dc1ee8029009a 0x25408381bd09f2) (w 0x1cdc035841d012e 0xcc44ea887d135a 0x1f1c3e78231136a 0x4f401c89870eae)) (q (w 0x1644262866e8053 0x15cc24d85bf09ea 0x187431788490ca6 0x184c09e8029009b) (w 0x52c0904029930e 0x4dc3ab89b5026e 0x1f3c30e89aa812b 0x184c0148333012a)))))))) (q (q (q (q (q (q (q (w 0xa601c89870f8e 0x6c428884fb133d 0x9d444d4095831e 0x25e0dd82ab02d2) (w 0x2562c885b70129 0x4862de89750ccd 0x65c3e4861f0129 0x2563e087c7130e)) (q (w 0x174c04b81b70a21 0xac415580eb01ce 0x1f1c4c385b7012a 0x92c12187c10eae) (w 0x25e4e38120812b 0x25404b831b0f9d 0x261c3ab834d0602 0x52c1258243047e))) (q (q (w 0xa6309802912f6 0x2562e0866309ed 0x6bc4e780290571 0xcaa014c7c30072) (w 0x25e09e803984a6 0xa416782f90f46 0x5440a781b88053 0x10ec07a80be8243)) (q (w 0xcce06884448463 0x26921eec14b0e79 0x344084844500d2 0x104c09083ff895a) (w 0x4f43e08095082e 0x105c1ff49758052 0x26963b9897b8826 0x26944d5c4ad09f1)))) (q (q (q (w 0x26b60688102934b 0x1f0433d813d1349 0xab24bac02912ea 0x20142e7844501f6) (w 0x269627884ef0cd2 0x30407d8993053d 0x5a42bb88989327 0x1bac38a85829133)) (q (w 0x12a41ec8448939f 0x4140738899139e 0x57c10181951326 0x184c31d81bf037a) (w 0x13b422248998242 0xab42e785d50cd2 0x166444c80ff0202 0x21f44d285c30b82))) (q (q (w 0x3ac34748998f82 0x42408380d5018e 0x39c06381029327 0x1a4032868e934b) (w 0x264e4d2899313ab 0x13dc25484cf0775 0x21f44c989b709f2 0x39c15649a58242)) (q (w 0x644360868f04ea 0x6f40b48163032a 0x9dc15649d7837e 0x275a4edc0e713b3) (w 0x26924eac9db13aa 0x141c2eb48999132 0x25d444c80288a0f 0x26961fe83ba9133))))) (q (q (q (q (w 0x13dc2e084a9093a 0x275409e897b09f2 0x22643e0867b0fda 0x2266014812112ea) (w 0x13d24bac49d0885 0x277624e89d78992 0x277e30e84e71351 0x21ea4f0c61d1351)) (q (w 0x278e27c85c30936 0x175a4f2c13d12f6 0x6fc0de82a70a12 0x4844f242a7820e) (w 0x157c44c80290f82 0x19441f5858c8a13 0x279e2ea82ac9133 0x164413685070b7d))) (q (q (w 0x3041b286790536 0x111422184c50912 0x1b7c4db849d09ea 0x105c20989931336) (w 0x9b415683010bd2 0xa9c14d806501fa 0x122406080d506ca 0x10a427a84450886)) (q (w 0x264c36f89b7093a 0x105c2af81af0572 0x141e2738678854f 0xa9c42b49938b22) (w 0x1424309862f027a 0x157c01487c10242 0xa9c33f89e4854f 0xa42af87c10242)))) (q (q (q (w 0x18cc32942a78a12 0x2796046809e8a13 0x27824f4c4a91341 0x278633d84e70636) (w 0x26dc4ebc4a113ad 0x1a44da80c30d1e 0x3dc1a949b580ca 0x27ae2f4827b08ea)) (q (w 0xa7c4d882090311 0xdbc27a84c513d6 0x6bc22b84590936 0x2124d8c47d0866) (w 0x2841d683e904ca 0x1c84044838d0136 0x1dd44d880dd01be 0x1ac031874508fa))) (q (q (w 0xfa404249eb8822 0x149c04d83ad03f2 0xa94044838d0372 0x40c38880e70552) (w 0x11f406080dd01be 0x26d43b2873d1362 0x18c20889eb061a 0x274c035806500d2)) (q (w 0xe3406e8352854b 0x11c422b84531042 0x178c32484c508fa 0x215c4f184f70eea) (w 0x10cc30982a5012a 0x1dd44d88744854b 0x1d944d8873c87d3 0xfa443e89b713aa)))))) (q (q (q (q (q (w 0x27aa1f4c41d0822 0x4240758069137e 0x276c1f480c10206 0x1926034868e87d3) (w 0x80c0dc81bf032a 0xff41dd89d5139e 0x13e427b84a10962 0x276c1f485c30b82)) (q (w 0xa96309863b054a 0x52c1ee89b50e89 0xf721f4c9d3083a 0x107443e89b713aa) (w 0x20840a587449043 0x19221f4c41d07d2 0x40c08480eb01ce 0xff414d83bb0182))) (q (q (w 0x17bc1a184a10962 0x215c4f184f909ee 0x184c15283e90b82 0x14440b48362854b) (w 0x11c21f4c5fd0a1e 0x484152464988fa 0xa962af82a7027a 0x184c152867b0099)) (q (w 0x1ea2026c55f027a 0x48418489d3136a 0xca44ea87a8854b 0x4844eb89b7054a) (w 0x42c0618126854b 0x1a7434684a100fe 0x1afc0348065136e 0xc1c4e982e30d82)))) (q (q (q (w 0x1ec4194832b0606 0x105c20e8121054a 0x2086171832a8217 0x4f433f810b13c5) (w 0x40a085c04d0abe 0x278e07389bf8186 0xc1c4e986890d75 0xcac17183290606)) (q (w 0x14ca344c9e30242 0x1eac4f5c4fd032e 0x11f4238837b0716 0x27b621986890f52) (w 0x134085861d09ce 0x136153855f027a 0x21ca085c9950205 0x274c4ea42a781ca))) (q (q (w 0x105c4eb89b50776 0x26563e981210826 0xff424089d50775 0x170c2e0809507b6) (w 0x25609084f909ee 0x1f4c09e87db132a 0x26d618d8674932b 0x16fc27a8591098a)) (q (w 0x212432985730936 0x184c4ca867b0c5e 0x1a243d24995827a 0xeb2344c13d132a) (w 0x13434449958712 0xfac329404d8abe 0x27561c2880a8d13 0x1a32422c4bf1089))))) (q (q (q (q (w 0x104c27c49ef8186 0x27a425683ff13e3 0x256152809487ff 0x4400b801b0e31) (w 0x21144f9c4dd054b 0x1eb423e89ed13aa 0x1ec24f6c61d0866 0xa43d489ed012a)) (q (w 0x1ea43d285fd07fe 0x184c2af832b0242 0x13417c813d059e 0x25630483fe809b) (w 0x11d24f6c5cf0555 0x65415749f581ca 0x4400b872093ef 0x19ec4d449f98fee))) (q (q (w 0x1fcc3d5861d13f7 0xe2c4f587f309ce 0xc6c1a649eb86f6 0x27fe3ed867b13fb) (w 0x1d8a500c5110fd9 0x280e0a781550a22 0x25ea502c3fd0b79 0x1344d585bb1406)) (q (w 0x4f43e080290abe 0x26ce07589b28053 0x4a409580cd00fd 0x10cc23e84748253) (w 0x199416386c0940f 0x13dc2dc89c1138e 0x90c4e289ca9413 0x133c27c84810496)))) (q (q (q (w 0xe341a949c589ee 0x11c422980dd01be 0x27143b2847d08ae 0x131427c849b0866) (w 0x6dc28b49c589ee 0x114c060835b0212 0x164c3f3847d08ae 0x187c32b85730b7a)) (q (w 0x27d24e5c4330bc6 0x5440a982af08fa 0x272c4e289f58866 0x13e427b849b098a) (w 0xc3436049c58c26 0x280c4e0c9c1138e 0x92c12189c50b76 0xd4c072884c938b))) (q (q (w 0x30406e80df0206 0x1dd423e845708a6 0x13dc24d84c51056 0x271e219861309f2) (w 0x27ac1c5831b0fe5 0x2744219847d08e2 0x27541c585b09397 0x26a423e831908e2)) (q (w 0x272c3f6867b112e 0x30408549cb8866 0x11f43f984570716 0x126c41587ed13a2) (w 0x184c4e584c509ea 0x27443f9410b8866 0x42c30e861f0fda 0x2714085c9c70b72))))))) (q (q (q (q (q (q (w 0x11d24e3c55f04a6 0x126c262845711f6 0x272e21984f909ee 0x1eac1c589f308e1) (w 0x27544e585b913a2 0x27144f5c7b10c3a 0x1eb43d4847d108a 0x184c2198253138e)) (q (w 0x164c2de49c78abe 0x12c430f89cf0fce 0x133c4e084f91396 0x42c3b18a0913ae) (w 0x271c2fe87a908fa 0x90c12986130c76 0x27324e3c55f0496 0x27fc3ad824b0486))) (q (q (w 0x8fc4e387d30f4a 0xa42af804d04a6 0x17f44e249c7827a 0xf7612a83dd138b) (w 0x94c1ee89c50f51 0x94c08543dd8abe 0x11c41c587aa8217 0x272c2dc84e713a2)) (q (w 0x1ea43d8847d0c3a 0x184c21983dd0216 0x1e92085c55f04a6 0x4f44e3810b11fe) (w 0xa4026825304aa 0x272c30f87aa8217 0x92c12189c110d2 0x21144f582530e9e)))) (q (q (q (w 0x1e9409e843308fa 0x42c17c87ad0f52 0x94c309855f0052 0x3dc4264029809a) (w 0x42e2ba850e809b 0x1ee21eec4ab09f1 0x1b044db484d8c46 0x18fc27c86250582)) (q (w 0x12ac39649c18c8e 0x1d8c3b789c58aea 0x25ec27c49c7829e 0x271c4c483fe92f7) (w 0x12cc4e043ff827a 0x1d5c2ba89c7827a 0x26241ff87cd0f8e 0xa412582430abe))) (q (q (w 0xc440f186ce87ff 0xff427b49cd857a 0x27ae4db83bb0b82 0x25609080950fd5) (w 0x4f404a84ab12f5 0xffc09080291312 0x228c1f440958abe 0x18fa1f4c5cb0c4a)) (q (w 0x105c1f488a38966 0xfa62ba85c30826 0x262404a87cd0f8e 0x2562af83ff0052) (w 0xdec1c588290fe1 0x1fe443487f087ff 0x40a4bdc61d0c3e 0x131407284f5120a))))) (q (q (q (q (w 0x16e41ff847108ee 0x4f423e897b1396 0x10cc30c855f0fd6 0x27ce180834c920b) (w 0x271a4ffc47d08ad 0x157c4c485751406 0x271e482824b0486 0x207432186251235)) (q (w 0x1afc15e86669413 0x13e2505c6eb1236 0x4f425989c10b76 0x24144e38763141b) (w 0xa44c482430496 0x3dc4394905812a 0x14cc0d9851090e7 0x1fc42da810709fa))) (q (q (w 0xdec1c583ff01ca 0xffe4bd847108ea 0x37c08182a70e39 0x126c22b80c101ba) (w 0x272c1ff84c509ea 0x1fac4bd847d027a 0xa9e21986191312 0x1fb21ffc2750bad)) (q (w 0x37c26487110596 0x18f44d88a0b01ba 0x18640a58a09059e 0x13d423e87650242) (w 0x190a165c4f90822 0x26c616d897b8c4e 0x190c17382cb0f51 0x48436089eb0c4a)))) (q (q (q (w 0x107439e84170826 0x26c427c85b50afa 0x5cc34686a88597 0x6e40de806900ca) (w 0x1cf609089e30322 0x48409e82cb1381 0x19e2165c43f07d2 0x1fb418a89c18c3a)) (q (w 0xb9431086230f52 0x16fc323863f0b22 0x1fa43b281f90afa 0x271c39e82ca938f) (w 0xfa409e84f5098a 0x25421f8905054e 0xa042af80291312 0xa404a82a70966))) (q (q (w 0x92c50640958abe 0xcca153c75b0486 0xfa4255863f0b9a 0x1f4c3ec8575054e) (w 0xa42af8989012a 0x25630c881e8053 0xa9e2cb81930a61 0xb2e10f82210ccd)) (q (w 0xa5a199c67b1091 0x209c1a642b98572 0x8744f682ca87d3 0xb428b473d843e) (w 0x1bd635c86f4903f 0x241630f838b08e1 0xb41b1868f0dbd 0x272e0da82ae938f)))))) (q (q (q (q (q (w 0x278e10f821d0561 0x191a4f5c21f0555 0xb544bd49ed83fa 0x282646d863e92f7) (w 0x14ca505c57f07a2 0x8744a1405180a2 0x3540844a0d8442 0x13f42884a0f80d2)) (q (w 0x266a509c5fd1423 0x2856222844906ba 0x285e1fc83fd0a5d 0xd8a028c04f00a1) (w 0x139c3fc4a1987a2 0x1d140a583e89437 0x143a1f4c7750fee 0x5a440f4a1d89fa))) (q (q (w 0x184c17c8848903f 0xf5c1ed8516943f 0x1bb406188c49443 0x27fe21989fe9447) (w 0x289614f85ef0ca5 0x2232513c61305f2 0x19a2514c15102a6 0x28b61828a2b8c56)) (q (w 0x2892517c441138d 0x18643e64a258c26 0x28ce1c5853e9463 0x116a51ac4fd00a1) (w 0xb3c1934a378866 0x1a44e44a398602 0x13dc1fb86649393 0x7f43204a3b899e)))) (q (q (q (w 0x236c3204a3d8b02 0x28fe020835291b7 0x28f62c088a51479 0x6ea520c06511e9) (w 0x5c3884a438056 0x27b2522c0110036 0x1a40df49ed83fe 0x11f441d4a4782d2)) (q (w 0x6cc1574a498866 0x28c63098a309497 0x2502526c0df0e39 0x28fa4a0c2f90ee2) (w 0x13142394a3f82ae 0xa92528c0e5149f 0x57c28b42a58f5a 0x29564e9832894a7))) (q (q (w 0x130a52bc62b0ccd 0xd5252cc45907ca 0xf544014a5b8036 0x1b8c3764a5d87a2) (w 0x298625584f494bf 0x298e12082490d7d 0x6c00880170e45 0x299e2748a658fae)) (q (w 0x110a534c3670759 0x173c4274a6b8852 0x52c1a64a6d855a 0x11f4219890494df) (w 0x29c63738380920b 0x13d2539c3c50985 0x13243754a758966 0x13243764a77899e))))) (q (q (q (q (w 0x120426d4a79899e 0x25d6214897489b7 0x27e63fb801b13f1 0x16fa53dc4e70f9d) (w 0x8e446e4a7d8b46 0x52c4a389551262 0x255620c84f89263 0x29fe0ad81570531)) (q (w 0x2a06072837b08f5 0x2a0e23d85f10a89 0x1d643e589310e6d 0xe141c68a5a950b) (w 0x2a1e06e835494b7 0x18fa544c4330129 0xb941954a8b8c4a 0xe142728470951b))) (q (q (w 0x56c45c83cc951f 0x29b245cc35906aa 0x8dc0d54a6d8612 0x140a548c5450a7e) (w 0x266414d45038ade 0x2a4e0cb81b89333 0xeb254ac2390b61 0x2a5e03b836b0846)) (q (w 0xa7a54cc08b013d 0x10142d94a9b88a2 0x2a7e0688870953b 0xaba550c9e30651) (w 0xca2551c15102a6 0x5ba506c307141a 0x13da552c02b0d4e 0x14c1c04a17942e)))) (q (q (q (w 0xd9436e8714954f 0x15fc1ae88028e2b 0x67415548038c06 0x67c1574aa9860e) (w 0x1aec34689b31557 0xfcc2974aad8d7e 0x285e50b8aaf87ee 0x2ac60508031013d)) (q (w 0x11c2126c24d0655 0x3542244ab389ba 0x16442984ab586c2 0x2ae61b68188956f) (w 0x27c05080310109 0x2aee0a088ec8063 0x236a55ec0850145 0x2afe2ba88db8c06))) (q (q (w 0x1e0a4b2c05512c9 0x19ec47e4ac18ab2 0x2b1620e85c29587 0x132563c41d09f1) (w 0x14640c44ac9898a 0xdbc55c45198082 0x2b2e20883ae9573 0x2b3634186d706c9)) (q (w 0x2b3e14e88e70311 0x116a568c55312e1 0x232c1a34ad3886a 0x12cc167881c9197) (w 0x2b5e212846695ab 0x2b6606f80dd0e1d 0x16fa56dc13d11d9 0x16643324add847e))))))))) (q (q (q (q (q (q (q (q (w 0x42e301810a95bf 0xd1a570c43308a5 0x1442571c14b135e 0x13d2572c4fd0a9a) (w 0xcaa573c49f098e 0x11124f6c2e513da 0xaaa574c481090e 0x11a2575c15102a6)) (q (w 0xfc22b4aed81de 0x4f40814aef88a6 0x2bce09e84f895e3 0xa5c14d827b147d) (w 0x2bde067810295eb 0x51c0814af9827a 0x210e068884295f7 0x14fa57ec2df0511))) (q (q (w 0x186c2d28aff870e 0x2c0e0a083269603 0x28ca1ffc2c107fd 0x2c1e2808b058c3e) (w 0x2bf2584c1c10a81 0x2bf62ff826f01b6 0x2c2e30a836d08b1 0x116a41dc61f1075)) (q (w 0x13a433a451b8a36 0x18bc17d8650961b 0xa22587c5870c1e 0x220a588c0cf05da) (w 0xdb42904b138a02 0x18041378824962b 0x11d42038476904b 0x115c1f28458880f)))) (q (q (q (w 0x296652c8456962f 0x11d258cc623109d 0x163202ec47100ba 0x18f42874b1b87ce) (w 0x6a420585b28c7b 0x11ea58ec5450a7e 0x2a543394b1f81ee 0xdb428e4a958cde)) (q (w 0x2c8e07781069643 0x211258cc4cd1631 0x10cc23e88458c22 0x2c9e0a288c0964b) (w 0x115a594c18f0561 0x132595c497092a 0x126c4774b2d89ca 0x2cc623e8472965f))) (q (q (w 0xc9a599c26d0bed 0x211a59ac2e70276 0x3044334b378b26 0x2cee03581089673) (w 0x148a59ec2190b1d 0xc241924b3f8a02 0x2d0e07282ac9683 0x163a5a2c2e5117d)) (q (w 0x94c2e04b47842e 0x2d2e17082869693 0x9bc5a6c6011045 0x2d460af8520969f) (w 0x21d25a9c1410f6d 0xdb45704b558282 0x2d5e0a4892c95c3 0x2d6621c84df08e9))))) (q (q (q (q (w 0xb325adc211030d 0x52c051410f821e 0xb86170832696bb 0xaba5afc0770759) (w 0x6c3894b61902a 0x2d8e3e580170022 0x1861ca808900c1 0xabc18180a71135)) (q (w 0xa625b2c2ab1552 0x2da60be8b6784f2 0xe5a429c25b10a5 0xeac1d9840900ae) (w 0xfc228837880af 0xe5e30d853e86f3 0x2dae1ed84810775 0x216a524c61f1491))) (q (q (w 0x61a5b6c30d061e 0x10844bb4b6f8082 0x2dc62e482ac92ef 0x3bc5b9c8150559) (w 0x85c16481f696eb 0x2daa5bbc6530c9e 0xa24320802b0d1e 0x2b825bcc2870c86)) (q (w 0x10e45594ae18c2a 0x188c4434ab38c3a 0x2dee1758642910f 0x1d40bb826303a1) (w 0x5de2c4852480eb 0x16c2131c2030c8d 0xa1a2c4c23b081a 0x11a2131c2eb04c6)))) (q (q (q (w 0x2df607982af00a6 0x14425bfc27b0e11 0x15d45014b818aea 0x2e0e4a687669407) (w 0x152c0aa81510ac2 0x186406f8934970b 0x2a2623e8a88926b 0xa25c3c14114e9)) (q (w 0x94c0904b8988be 0x2e3612a81209717 0xce0bd803303a5 0x1cb25c7c13b0205) (w 0x17fc40c4b918aea 0x210642084669727 0x2e2a5cac2e70c81 0x3bc1574b8b8abe))) (q (q (w 0x2e660c1868a972f 0x1d1a5cdc0ef1545 0x2e76014874f0566 0x1ac11f8a6f0e55) (w 0x53c0a881bb0242 0xbe415987470abe 0x2bac18083090e9e 0x10cc23e8b0a94df)) (q (w 0x2bac18089de973f 0x1d6c537877313bf 0x29be0a98151172e 0xd245cbc30115d5) (w 0x1dac0a68b6910a6 0x2e8617c8a6f0c26 0x15cc1a4886f0ca1 0x156457585110602)))))) (q (q (q (q (q (w 0x5345d087630bfa 0x184c0aa814f0ed6 0xd22437c2f914de 0x2bac0908301047e) (w 0xbe443787470abe 0x277c3ad486f94de 0x2234157877301de 0x21bc3a7815302a2)) (q (w 0x15cc167865690df 0x13e42e1832b0936 0x52612b841d0292 0xa5c14d81751151) (w 0xb32454c76b029a 0xa4c38481f70162 0x1dac0a6817b02ea 0x14dc29d803293bf))) (q (q (w 0x17d413d847b0e12 0xce45489df0532 0xca030c06f00c1 0x1d9c2d38061113e) (w 0x139c33c85910a62 0x544077875b0c3a 0x3940aa876b029a 0x2e2c3a383011546)) (q (w 0x1d3c0a4872b15d6 0x1d7c437862f0cf6 0x14e423d40338c26 0x1a143ab406f8bee) (w 0xa3c03784250866 0xa3e3af86130182 0x1bc0bd843b0e11 0x14ec03a406f853e)))) (q (q (q (w 0x11ec38481f70a6e 0x1bc2fa827b04f2 0x169c030889f051e 0x19e42c885310ece) (w 0x3bc3ad861d09ce 0x1d1c0a4872b0066 0x3945758b8b0602 0x19ec317874f1546)) (q (w 0x5543b5814d02a2 0xce437875f0c26 0x4d411d840d0b65 0x21bc514874f0686) (w 0x1512030c0330ee6 0x1d1c0148237170a 0x28a43a782b30b66 0x117c01987730ebe))) (q (q (w 0x28a45ce406f8c3e 0x1dcc3af806f0a02 0x13941c5845f0066 0x2e6c3ad8b9700c2) (w 0x1be2808a3280c3 0x2a8c0728061160d 0x1d7c0148b850eb6 0x1d3c15987471736)) (q (w 0x1dcc0a88153111a 0x5540a88b830066 0x1bc2030c0330ee6 0x275c1e980758dd2) (w 0x4f427a84f711da 0x175c3af80ef0012 0x2bac55186630cbe 0x1dcc0aa81530b32))))) (q (q (q (q (w 0x1074395423b8066 0xa3e11f82670b82 0x4dc0a588c10e55 0xa3c09087468a6f) (w 0x1d42eb428f847e 0x13e433084ad07b6 0x133c20e8aeb0b7a 0x14dc39584c9099a)) (q (w 0x2e5c1a381370296 0x1d3c17c823b051e 0xcc3b980611452 0x1d7c0aa800902a6) (w 0x1d5c5248b828013 0x54407785ff0eb6 0x27d2019c0e502aa 0x3bc3ad861d09ce))) (q (q (w 0xcc3b985ff0eae 0x240a98151055e 0x1d5c1ad88428013 0x14040be88830a46) (w 0x15643a387670ec6 0x242a5855f0aa6 0x19d2004c75f0c26 0x2532019c591098a)) (q (w 0x1992030c15502a2 0x13e203ac623099a 0x186c339423b8966 0x1a044dd8672851f) (w 0x139c30e83210012 0x2bac1808b9b0eb6 0x54c0a882af01ca 0x19d229bca290ee6)))) (q (q (q (w 0x5443408553156e 0x139c190800902aa 0x2bac1808b9b0eb6 0x1d9a29cca290ee6) (w 0x2dfa29bc5390a6e 0x69446e829912be 0x5340e781d7034e 0x14dc3a782b30ed6)) (q (w 0x14ee072847a8a73 0x280a3abc13d14c1 0x1dbc2fd87630ab2 0x9842c7475f8012) (w 0x147c291853906d2 0x1d7c30b850102fa 0x14dc3a780090aca 0x4d42738a9c8013))) (q (q (w 0x8fc395814b0142 0x2bac0908b8d0602 0x8dc02d896500b2 0x15842a2853f1522) (w 0x1d3c2af875f0a02 0x1d1c1c5861f0a6e 0x2e6c3ad40098012 0xbc45b440098012)) (q (w 0x422090c2b30c2e 0x1efc06085398272 0x1ec03c872b0e12 0x159c0eb806300e6) (w 0x214c0be82b30c2e 0x53429b874f0242 0x184188414d8ed6 0xfec1c086e70da6))))))) (q (q (q (q (q (q (w 0x54457585310a66 0x7840ee8155000e 0x1d1c2ab85371736 0x1d7c0048767029a) (w 0x18541b6845a800f 0x69c1c785448013 0x5361f1851c80c3 0x21ea0a8c2df050d)) (q (w 0x8642c64155859e 0x54c14541dd87da 0x33c003874b029e 0x1e003874b0c02) (w 0x28ec1f985cd114d 0x131420884f6829f 0x786106858c82a7 0x25ca29bc1470655))) (q (q (w 0xfb459e47098a9e 0xde61f283788e57 0x2b823a3c67b161d 0x153c4a1474b88fa) (w 0x1d6e2a78a348e9f 0x22123afc55510d1 0x182c3c747638a9a 0x1dae2a78a128ecf)) (q (w 0x221a3b7c4b51005 0x19ec39a47738c0e 0x636006818c8e6b 0x23aa3c7c60511c1) (w 0x171c46f47bf8612 0x42e2ac810a9007 0x282a3a9c60b0ea5 0x181452e48698c06)))) (q (q (q (w 0x21ee0fd8a3c90df 0x2a32442c3bd14e5 0x17942a34887849e 0x15444e845438a86) (w 0x636039818c8a8f 0x21a223cc60108f1 0x12d4437486987a6 0x21be301887a896b)) (q (w 0x215243dc0af127d 0x12a41dd48a982ce 0x182c28948df893a 0x27ba470c4fd02ce) (w 0x146a475c007019a 0x194c32a8a250bda 0x23862a788e08a37 0xaf405380511135))) (q (q (w 0x6e41458287043e 0x65c13788af055e 0x7f4143489b800e 0x65c137889b0372) (w 0x226c011828a9137 0x154430581bb04de 0x24fe0b384fd032e 0x6ea4a6c16d0515)) (q (w 0x2b324b9c19900ca 0x65c15749bb800e 0x277e1f3865493a3 0x27be21780e908d1) (w 0x1f724fac0ef0209 0x19ec1474a038052 0x1f9c3f6828f8c5e 0xc040cb84c5099a))))) (q (q (q (q (w 0x3bc15682af08ce 0x262450185c70b92 0x17f43ee85fd1316 0x282e3f48a449407) (w 0x42408380a7138d 0x3a42334a13800e 0x1a0c263842d1453 0x1c1b186d70d72)) (q (w 0x1af438284d89467 0x28f606f8a86946b 0x28f422d839908ad 0x187421c847a948b) (w 0xeec251844294bb 0x29be003868f1376 0x29ce0788277055d 0x5ca543c2270b45))) (q (q (w 0x3bc5b04a8d83f6 0x2a8e09f84f8953b 0x1ee255bc57515c9 0x2b362ba88a5914a) (w 0x186c2a4856d1279 0x4400d801c927b 0x13ca570c741002e 0x1702575c483090e)) (q (w 0x2b7a10ec21d044e 0x35c3a94adf8b9a 0x17040ff89ce960f 0x121c3784b0f8b7a) (w 0x9360a1824c890f 0x14441ec857910b5 0x2d7a59ec0070a26 0x13443324b5f86de)))) (q (q (q (w 0x204c3334b698c52 0x1b9e373838296ff 0x216a1afc35f088d 0x2e0e00384d109a6) (w 0x13d232cc2710cb1 0x1eca5c2c4f707a6 0x1c46b47b3800e 0x1a0e003868291af)) (q (w 0x266a005c0070015 0x1c347499b800e 0x231600388c48d1f 0x1afa346c0070d19) (w 0x1c36046bf800e 0x1aee00386ba8d83 0x1ada343c0070d0d 0x1c0f146b7800e))) (q (q (w 0x28560038a1483c7 0x298a42dc00710b5 0x1c5174a63800e 0x288e0038a22945f) (w 0x27324e3c007138d 0x1c4d949cd800e 0x2ab60038aac9367 0x2db25b2c00716c9)) (q (w 0x1c5bc4b6d800e 0x1a3435a81a0800f 0x1f4c58987d496f3 0x1be2b0806e9627) (w 0x1dfa5c5c68d0d7d 0x1a4a5c6c7d302ce 0x59c349c06d0d06 0x1aa25cbc28b129a)))))) (q (q (q (q (q (w 0x945cdc1710d1a 0x18344748b97036e 0x5c3934b9781ae 0x2e763f0801b0022) (w 0x298a5d0c68f0775 0x2e8e193832b0606 0x12ac22482831005 0xabc2e98530974b)) (q (w 0x277a5d4c197174f 0x15fc42d49df87ca 0x190c32386270c4a 0x23560ac88d49757) (w 0x2f605e84970229 0xa1c144802b1735 0x85c106834c892f 0x19941fa85bc975b))) (q (q (w 0x7bc17f4baf8b32 0x5ac1434bb183ca 0xe542a24bb38c02 0x1bb25dac61f034e) (w 0x24425dbc4cb098e 0xab2488c4b901b6 0x2eee1378bb981de 0x159458288190fad)) (q (w 0x2066300856f0ada 0x20643c381671191 0x2e4c3eb48198c02 0x15c43078650977b) (w 0x19543fa4bbf8ad6 0x2f062b5849b0956 0x1fa42b08b051779 0x2e7406d8bc11032)))) (q (q (q (w 0xf2c1e383c10ada 0x206619683370ade 0x15ac30a85611641 0x13343ff4b218ade) (w 0x2ef6180831b0fee 0x9bc15680e51491 0x1f2c1808bbd14ca 0xf041e38b9d1032)) (q (w 0x18443284bbd8796 0x1fd25e1c56b0ae2 0x20643e58bc3177a 0x11d240cc337065a) (w 0x1fa249dc7f71276 0xe642904bbd9642 0x15b42a0853f0382 0x150a5e2c56f0ad6))) (q (q (w 0x147c28e81c10732 0x15ac2b68bc50bb2 0x157c3c34bc58ade 0x152c2ac87e9178a) (w 0x2f1e1368bb8978b 0x174c5c04bc98532 0x2c84156815f1416 0x18643eb80ef1792)) (q (w 0xf041e383cb0bf6 0x1e6c180833108fa 0xcb45e187f51032 0x2c225c0c337178a) (w 0x2c262b7856d038e 0x2f162a0805f0a7d 0x116451f8b090a32 0xa6c2f485f504f6))))) (q (q (q (q (w 0x15bc2b681eb052e 0x15b45e245198c32 0xc041464bc58ade 0xe545e487d6851b) (w 0x2f2414685489793 0x15b42f4826d0526 0x622146c3010ade 0x7ac5848bc50ac2)) (q (w 0x1d0413381889613 0x3bc08181391642 0xa64584861f0fae 0x30430c81eb051a) (w 0x146406e80df0daa 0x1e6c198832d1702 0x109c576428d9032 0xdec1ca8b098fae))) (q (q (w 0x218c14c4b818f96 0x6e4077815f14ca 0x70c11a87870562 0x8fc5c08549031e) (w 0xf2c1e383c10ada 0x2f142a583010ade 0x30443887f4846b 0x57c14c82970c26)) (q (w 0x1e1c15581b90baa 0x1e6c11f818f0386 0xe742a448638a96 0x2f1411a88631703) (w 0x1e6c180856f0ada 0xe2c58442358f96 0x2d436a486386f6 0x15c44cc829b0bee)))) (q (q (q (w 0x70c0d540b58ade 0x7c42b688630a92 0x3044b048638ade 0x2c1414b87d712c3) (w 0x218c2a081ab0382 0xcc42b781f10ada 0x1fd414687cb065a 0x70640c879b0c26)) (q (w 0x2d2431cb810a81 0xcb414682350382 0x2d640c879b0662 0x70637686e30705) (w 0xa6c3eb89610fe9 0x2d42ec861f0ca2 0xcdc198856b0ae2 0x1f2c40c879b065a))) (q (q (w 0xe5458f40b5851a 0xaac0c78862846b 0x17a4180856f0ada 0x24ea146c0b504da) (w 0xc0415680e50636 0x17d413685e9051a 0xcb42f086510fea 0x2d42b583370ae2)) (q (w 0xa345dc87d6851b 0x2d618080b504da 0x15ac2b886130ca1 0xe560cb82aa851b) (w 0xe522f0c1970379 0x514563439584de 0x1fdc28689709033 0x153c464831b0892)))))))) (q (q (q (q (q (q (q (w 0x1f2c505879b01ae 0x2efc146849b0bf2 0x8fc32a86510c22 0xcb419b856b0ae2) (w 0x1fbc1e083c70796 0x2cdc3fb432d816a 0x2d43f783010636 0x147205ac32d0fea)) (q (w 0x15bc2b5836d0c2a 0xcde09f89aa865b 0x110a431c0d70209 0x190a49dc4ab174a) (w 0x10a431284450506 0x105c209893b1302 0x12ac33c84c509e6 0x15b42b88b9d0cfa))) (q (q (w 0x1fd41e583c70782 0x1e6c3e581b902ca 0x185c30a860f032e 0x2d411f85d90bf2) (w 0x24ee3f487870aaa 0x14cc347859514e1 0x111c2e8842b0a62 0x15542ff886700ca)) (q (w 0x36c14b879a92c3 0xdb43e589610182 0x94292835b0f0e 0x15ac0dc81bd02be) (w 0x25863c385550ade 0x258237ac6f5083d 0x1fa411f893b032e 0x24ee1a0833d0f0e)))) (q (q (q (w 0x2074167814b0695 0x1f5c077880092c3 0x19d430e84c514e3 0x12ac4b087f70ce2) (w 0x25863e5856d0ae2 0x1fd430784c10c9d 0xf2c1e0857112c2 0x26024b0c7e10ad6)) (q (w 0xe02563c443005a 0x64c0de853500ca 0x132453c885b0dc6 0x15ec2be82bd0826) (w 0x207403a85c10cca 0x164c3118b3712e2 0xb45374b098aaa 0x29cc07984170886))) (q (q (w 0x109c3fd8b93032e 0x13143eb880109e6 0x1fdc33886750c3a 0x1fd45ce8bc11612) (w 0x17fc4b08339177e 0x15b42b8823f0f96 0x2d41e583c70782 0x1fa40f881eb04d6)) (q (w 0x149219cc93b0f0e 0x18542b7856b06da 0x57c2aa8a929277 0x1fa411f83391276) (w 0x15f442d43398f0e 0x25860cb8a9c9277 0x19d430e84c50fae 0x15b405a87870ce2))))) (q (q (q (q (w 0xa643cd4a6f8ae2 0x65c0dc815f02ce 0x2a4e2a885d90bd2 0x2a4c33c84c512c1) (w 0x2d43c3833d047e 0xd0419c85710ada 0x59c3cd802914de 0x15d428285fd15ca)) (q (w 0xf1c5ce867b0fea 0xce453783cb0782 0x3144e34a6f8f0e 0x59c523889a9527) (w 0x141411f80290f36 0x17f43c3855109fa 0x2b2a44dc7e10672 0x1ac0de4acb86f6))) (q (q (w 0x2c7e33182b09613 0x65c4b080ef0a8e 0x226c53787f70f0e 0x10743f043398672) (w 0x2d3a2a3c5750b86 0x1764328889b859e 0x151c3fa867b1586 0x8fc2b8856d0ad6)) (q (w 0xf2c1e3826715c2 0x2d42a983390782 0x8fc5628b9c8a8f 0xf2c1e3826715c2) (w 0xce42ba85530782 0x250433d828c92c3 0x2584146c1f10fea 0xcb22a3c5470f36)))) (q (q (q (w 0x258640087cb0ace 0x15c4537c61d0a0d 0x3040044ba58ada 0x1f5c07781031793) (w 0x131433c85e70c3a 0x126c25587cb09ee 0x2e7420e814509f2 0xf2c1e3826715c2)) (q (w 0x15b405a83390782 0x2f2e2a387e90ae2 0x19ec5df889b0f35 0x1fa45e587f5051a) (w 0x107441945478a8e 0x99c570823f173a 0x164c1e083cb078e 0xce62a387f70672))) (q (q (w 0x19c22a3c0cf0509 0x24407c4ae18c36 0xf1c0f881ab04ce 0xdec2a14bbf816a) (w 0x2d84235818f1797 0x1f5c5ce84cd01de 0xf1c1e5856f160a 0x1fbc57087f70782)) (q (w 0x15c42b680b50672 0x11ac26687e0979b 0x4e40834bcf81de 0x2a74014879a97a3) (w 0x4d450584c51166 0x1ac3a0814b0ac2 0x6ac0de805b00b2 0x8fc0c781c30f0e)))))) (q (q (q (q (q (w 0xf2c1e383c103e2 0x152c19c87ef016a 0x1b9e34786e69167 0x15bc2b6861f133d) (w 0x2a4cfc3390fde 0x1e1c50586e1148e 0xfec2b285610706 0x2d84420842f00a6)) (q (w 0x3bc266846708d6 0x2e74459899f0fae 0x1fbc57087f7047e 0x15c42b680b50672) (w 0x152c1e083c70796 0x12ac37a48b3979a 0x16fc1fb88d90946 0x1fd42ba876f0b86))) (q (q (w 0x186430987cb0deb 0x126c5c980288edf 0xf042b88657173a 0x1bd42b583cb078e) (w 0xf2c5058a030ede 0x4c237ac3c70782 0xe3c2a4805b00b2 0x1f2c06f86d5022a)) (q (w 0xa642f480b30dea 0x1e6c14b80c10ede 0x7d42b6815f02ce 0xf041e58a0b0ade) (w 0x1522059ca03078e 0x6241c782990bd2 0x7ac06e80df0daa 0x4c630c856f0ada)))) (q (q (q (w 0xa6c28c85e91701 0x15bc2b686190262 0x33c45441318ac2 0x1e1c098879b0a33) (w 0xf041e585611416 0x34437a4131878e 0x4c43e5883f0f36 0x158405981b9031e)) (q (w 0xd141a0833d047e 0x152c05a83390fde 0x7ac13580930f0e 0x1fbc2b288b303e2) (w 0x2f3c3fb40938672 0x15042a1861b06f6 0x15bc0498b050fae 0x2ce19c87ef0ada))) (q (q (w 0xa640dc81670f35 0x8fc50581890ab2 0xf041e383cb03d6 0x63c4598341067a) (w 0x6ac00685e90bb2 0x4c63c380b303e2 0x61c1ad8b390535 0x2c8428f851d0f96)) (q (w 0x17a40d5800d0262 0x15ac0f881eb0bb2 0x1f5c4598341067a 0x15b42b78093160a) (w 0x4c605983390fde 0x2cc0988bc50355 0xce43f7809303e2 0x4c607789088167))))) (q (q (q (q (w 0x150429f818f06f6 0x15bc58287d70313 0x13145df426b8ada 0xd140c781a716c2) (w 0x1f5c45980b301de 0x15b42b78093160a 0x3e219ec3390fde 0xe3c2358091098a)) (q (w 0x7c419e854306f6 0x2cc0778267068a 0x2c143eb88b3016a 0x1fbc2b6856f0126) (w 0x1472048c3c70672 0x175a049c51f16de 0x186c56140b38cc2 0x184c2608656816b))) (q (q (w 0xf042b887f501f3 0x9a219cc56b0796 0x2440f881eb0aca 0xd164cd8442867b) (w 0xd521e3c4cf09d6 0x1fd201fc03f0162 0x7ac13446f585ce 0x1eb23b7c1f10122)) (q (w 0x23443d648b38282 0x184432748d18122 0x147a4cfc56b0ae2 0x7d40f887e91096) (w 0xca2501c56f0ad6 0x20341554ac38282 0x2ce61808ac2901b 0x279e07789e715d9)))) (q (q (q (w 0xc243fb861b0cf1 0x2dbe2b685710602 0x8fc5c0c13b0651 0x2dbe04887ad16de) (w 0x186c3fb830910c9 0x1abc10086b690cb 0x172c31481a1167a 0x213c02785990b36)) (q (w 0x29b45a08a2d0cd6 0x14a411f8309101a 0x152c5b784c5035e 0x1eb42b187e90bfa) (w 0x1fda5dfc76f0122 0x2efc3fb47bf8f7e 0x15b40f58543127a 0x2efe2b781f50eda))) (q (q (w 0x63c0e183970f7d 0x1eb42b7856d177e 0x2dbc262876f0122 0xcf429e826a8387) (w 0x21942a0453d8386 0xcf41c587d70a7a 0x2dbc26281c306f6 0x2443d6856f0ada)) (q (w 0xcf616e8bb28387 0x8145578aa910b5 0x173c2e5862907aa 0x20444b885c114ae) (w 0x1fbc11f85530b26 0x2443d683090386 0x2443d6823f1682 0x24409d87ac8a7b))))))) (q (q (q (q (q (q (w 0xa6c0e2829e8edf 0xc8c07781030182 0x71604887ad059e 0x116a3dfc1470fc1) (w 0x1dbc195486592ba 0x1f5c2f4823f038a 0x1eb429e87f70c3a 0x8fc5c085d90122)) (q (w 0x2eaa4aec0910f5a 0x122438184d909da 0x11a423385d706fa 0xabc0cf88c5085e) (w 0x1c140f186bb09fa 0xaa45b244d98d6e 0x5ac0b684d901e6 0xcac14382890606))) (q (q (w 0x2aa4300823f064a 0x1eb40e187ef04de 0x2443d682df0122 0x147c0af815089b3) (w 0x180413784d90fd2 0x18743eb895d0f36 0x15ac2ec853d0fee 0x54604887ad0ade)) (q (w 0x1c0e04882df0f59 0x141e18485070fed 0x8fc3f087030a6d 0x14da381c0910f5a) (w 0x1f8404887ad047e 0x1fa430b8a0292bb 0x1eb430986f49407 0xca237ac79b0122)))) (q (q (q (w 0x1eb411f81c50f7e 0x2a9408141c58122 0xab418183230d76 0x1efe0d7820101de) (w 0x19e426284f70fc1 0xc0418483230fee 0x712552c56d0ae2 0x1f5c4ae86f5178e)) (q (w 0x11925a0c7030f36 0x1bac262837b085a 0x10445578679075e 0xc2455286bf0fee) (w 0x8145a083010606 0x144c288835b07b2 0x13f42b685710f7e 0x1bd40e2826d1552))) (q (q (w 0x280c2fe854f12ba 0x1c0c3cd81c30fde 0x1f5c04887ad02a2 0x257c03986d48f7f) (w 0x71413d87bf0392 0x1f5c4ae86f5059e 0x141a0e2c7030f36 0x7262b685710602)) (q (w 0x141e10082050a21 0x8fc0e4876f0651 0x7140a880910f5a 0xc2430e87f682a3) (w 0x8fc56181c58392 0x252a0e4c0910f5a 0xcaa36ac37f01e6 0x231435d81470402))))) (q (q (q (q (w 0x2b0c18183070daa 0x8fc0e487d714e6 0x2443d681c30fde 0x54413441c9804a) (w 0x54604881f103d6 0x65c2f081c90371 0x152c0e187ef047e 0x8fc59c41c382a2)) (q (w 0x14da0e4c0910f5a 0x13643cd8299059e 0x17642f4861d0fae 0x159c3f481c90ce2) (w 0x196c11f856d0ae2 0x70c3c381cb038e 0x70e04887ad02a2 0x126c2f488e309e9))) (q (q (w 0x184c16786570532 0x1a043db879b0656 0x72c45988d10602 0x7ac0e18269038e) (w 0x15ac0f8856d0ae2 0x54404887ad047e 0x5bc35386ba8123 0x1894251863e82a3)) (q (w 0x71e16789268387 0x1fda048c0910fc1 0xa62048c0910a7a 0x1c7a0e4c5d90bd2) (w 0x188c32041cb8d82 0x14f6111885a89b3 0x216a37ac02f1465 0x2d32381c5790aee)))) (q (q (q (w 0x4f411d476f859e 0x1efe4d986ba8477 0x22f2459c03d030d 0x20fc3e548bd899a) (w 0x39c08148d182be 0x252e3b9879a91c7 0x167e267859f0cc9 0xa124aec4a314d5)) (q (w 0x4124afc16701ae 0xd842894a33818e 0xdfc3844aa582d2 0x2ac4624aa98332) (w 0x35c47486ed0206 0x27fa055ca0f13ba 0x26cc08149ff8c22 0xfcc56f84649673))) (q (q (w 0x2d3609d88749683 0xaf44234b6584a6 0x4040df4b6f90b6 0x1f5c1ad815f10ce) (w 0x1584582851d0a3e 0x1f2c2b7856b0ada 0xb6432c41019642 0x1e6c06b8ae910b6)) (q (w 0x16643e581010c2e 0x2c842be857b0b36 0x17ec2af85c30b82 0x216c0688ae89703) (w 0x2ece30f806e9757 0x107a5dfc1970a69 0x15d45de4bc580d6 0x2f1e0918108977b)))))) (q (q (q (q (w 0x164c5decbbd0fdd 0x424034868c979b 0x13e436089b6979f 0x8145e083050616) (w 0x19fc19489dd059e 0x196c19081470656 0x111406a89809783 0x17343148bd38886)) (q (w 0x105c20985b50cca 0x1fba5eac5ff09e6 0x4060808bd78b26 0x1334014895f0f35) (w 0x6e24afc50511da 0xf1c5ecc1bf0092 0x105c4e789810406 0x257c47684cf1356))) (q (q (w 0x157c09e89dd141e 0x19405543c78bfe 0x1e6c06b81670212 0x23b426784cd0052) (w 0x2ae2828577027a 0x105c2e0810110ad 0x2f5426484cf139e 0x1fa430786570936)) (q (w 0xf1c16782050156 0x1fd42af856b0ae2 0x40609e87e08157 0x295c3cd82bd0cb1) (w 0x133c266885b0052 0x13da1e3c5ff0992 0xf1a4afc7e10202 0x23121e3c5050aee)))) (q (q (q (w 0xabc4d5c6bb032a 0x17542e68667061a 0x110c07d80c701aa 0x2f6e2ff84ed0892) (w 0xf645ed83db09f1 0x132426783c7161e 0x92c2db85bb12be 0x157c3f080ab0486)) (q (w 0x1dbc3cd40ab8f0e 0x199433f89410b9e 0x126c2da899f0cae 0x7c42b884f509ee) (w 0x4f4308865b0ad6 0x23843f743c78fea 0x1e6c36d8363120a 0x291c2bb802914f2))) (q (w 0x13143e5855f0a0a 0x1d2a4afc4cd0fae 0x4b25edc4f90936 0x2c2c10382050182) (w 0x105c27589cf08fa 0x4f44af87e917b6 0x1f5c21984cf0992 0x4b63e583c7099a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,20771662175341759998300098717779378182),(4,1031445275242807444),(5,216055242866692),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(20,1026920227353051177),(24,62871669684270893737582734),(25,1153061705090981983),(28,35738154770464),(31,7342691439533838475398),(38,122060287959175),(40,468430992672219143),(43,72241878047170970334658756),(46,9076798002144061571207),(48,9076843046387410346119),(55,1108016365720871127),(58,572025879535558743),(72,1925297),(73,604186074354943536044875022504),(74,972894631594729605),(75,53330676514857),(85,8670726389208198258773),(86,369309464572100627),(89,38387674858794572700966962),(90,9408979019154983493822),(94,14161494171),(124,626473226449973437493975417013),(128,1925153),(133,68726255534148),(135,9224227824150620029075),(144,1031430430090764457),(146,2213753418328215461893),(148,663563669154990303189846409232),(150,581870206434184969650188976169),(152,5839044646),(164,76473782561597640269111313),(166,73753035317191154398240964),(167,4685909891720273322016),(168,17531343052985563626119172),(169,122609573044256),(170,1153060607592603709),(183,10773132750418941878276),(184,10773348923201055662084),(185,10773348927599370608644),(187,73752924623204367514050724),(192,495453140528414761),(195,810742502202318980),(196,9076870068535266394199),(197,1026919682362613892),(198,8523422683936004055175),(208,10847144907794660253702),(213,95668787273862),(214,126455515504774),(224,3763541157889266212870),(225,563013732344225877),(226,129207045201983),(227,12684107824),(228,1112492474403037348),(229,201764276387884),(238,15906668685),(240,130307430383793),(241,220455974060076),(249,73752887558569537844977832),(270,57179973738535),(274,3355828239),(276,990910679573176468),(280,968371786755506323),(282,9076838537839242788999),(285,8389402704),(294,35738154803217),(305,4612208486565254938669),(309,135255702700263),(319,12081062043),(322,32988905898004),(326,1148547110549233788),(327,9408979015306088816830),(331,846777897163456660),(336,1747442840008957956),(338,981897982156210240),(339,468430992672415785),(348,7084396500551491420308),(357,69827176046639),(368,562985691710398496),(394,9408893426020367302818),(406,129208187396309),(409,9408979022453853921468),(411,53332018855953),(412,1058462473282560124),(414,454899300049502253),(418,287229897544357175335179042820),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,4280027476154086752261),(444,125359158239381),(458,56629010014249),(459,9408911461862038323398),(477,224306412503116),(479,923326993851793540),(481,932334193106534532),(483,71032250787360193995612254),(484,986377388634980484),(486,119860593524899),(494,563003285440167968),(500,633902074024950215651345022992),(511,522471438348165179),(515,9076770979996205965462),(536,14351972260597132320786),(548,50583239688212),(554,990910679573102740),(558,4161183766),(569,999917878962077846),(572,4026966036),(579,14757823148216879308818),(587,2353007120167293719528285115924486),(602,68725181653069),(620,572025879938302012),(621,12913288357382778961998),(639,213861857525859),(641,15436906723),(643,4280113054993776877613),(644,9445872510600199241915),(652,6778429481),(653,5192923329947630627136762545610900),(656,1062977070777794724),(659,2576113625202888476894500503994372),(667,53330676514864),(668,1342316552),(669,9076798001593970114583),(670,27203708975712865310048295),(673,1071984270166769830),(675,4026966052),(708,16040902799),(710,130307430383788),(711,138554371571884),(719,572024229798355023),(726,139654017630414),(727,139654017630382),(728,131407076245678),(729,139654017433774),(752,468430989316923400),(790,14499708363666732302394),(798,309522188570411273565680205885),(804,9076798001594171539654),(810,1153060608667254972),(812,522464290046173237),(826,1153061708313116862),(827,125355601207437),(833,213856219611140),(834,522470888793849876),(835,213858904293420),(836,77380587633871627382005948),(837,9335097462319832473764),(838,222652312633348),(839,224851335888900),(840,9003074085041039228997),(841,1475820599486753849348),(843,3252489),(844,3318025),(846,3318029),(847,3350797),(848,3318031),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,3285287),(859,216057927548972),(860,213861052039244),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(868,3350833),(873,3350847),(874,468430991934144519),(876,2761029),(877,3252549),(878,3318085),(881,3252551),(882,3318087),(883,3763487110841554223108),(884,220458121805900),(885,222657145061452),(886,217709342736460),(887,14942268070955837972498),(888,14757800630218742456338),(889,15052948535398095282194),(890,240186664857344718455192199174),(892,3318097),(894,224307217989731),(895,216060880781411),(896,222108194734179),(897,4021845121114304888878),(899,3318111),(900,56631627399206),(902,3187055),(903,756685010740740136),(904,1026900988382969956),(905,954843394345042004),(906,1643868844672458756),(908,864771401797632064),(910,1134987379439861884),(912,1143994578694602878),(913,963850593599782998),(914,1035908187637710950),(915,80273342496864),(916,810728206269186100),(917,16913375373),(918,4612172464368527310884),(922,631425893227580086235621040293),(926,8523227183),(931,1148557008569901229),(933,125908847091925),(935,60480052568102),(937,3984965149811403989012),(938,9003042556542897651821),(939,68725987065941),(941,56631627014151),(943,69825901404201),(945,69825901404230),(947,3984965149812410720297),(949,59380540940324),(951,12684009522),(953,69827377766453),(957,4949474988140540958171541778694204),(967,563000536661000252),(976,3837377668281373466665),(985,287220224957064504802296365062),(986,604183654732200676539210301577),(987,35737685065760),(988,68727664844860),(989,77380587633871627382128813),(990,77380587633871626778149068),(991,261234070107906052),(992,15302557813),(1021,463924093772251215),(1022,46732801212438),(1023,69827377741886),(1024,51682885672982),(1025,68725651431484),(1026,69825297276990),(1027,8523332619641111781512),(1028,5704745013),(1029,9408812373322977894598),(1030,69825297104934),(1031,5838733332),(1032,69827176489022),(1033,8254898198),(1034,51682885394454),(1035,9445881522748330311893),(1036,6510313489),(1037,9408839395470833500310),(1038,69827377725500),(1039,35062833733974056664997893),(1040,35737349496864),(1041,63775701377074),(1042,532533),(1043,1053948428495978658),(1044,495453140528439366),(1045,9408979022452780179644),(1046,192970331111500),(1047,1148557007965921461),(1048,65288635762665729982890036),(1049,60480052396080),(1050,9445881521099733975233),(1051,9003074083391570215081),(1052,9076843046387410722982),(1053,1040450275608510614),(1054,69827377872990),(1055,5704687652),(1056,572017632124526614),(1057,6510256196),(1058,1139529467276443853),(1059,69827377872958),(1060,9445881522748867313852),(1061,6863004042621361627236),(1062,69827377799228),(1063,69827176415297),(1064,9113790554088039424148),(1065,8633945523490613698722),(1066,3557064724),(1067,5132068673494926748087891515539488),(1068,139104663273524),(1069,3320765255823988736044),(1070,9002970478057333629075),(1071,968383332164452484),(1072,9445872513898734166197),(1073,46732801130504),(1074,40545916528978668292919869428718125092),(1075,47834460618772),(1076,563007134804615245),(1077,1035926878865449012),(1078,5192923329947815094563755007525026),(1079,563007134804353069),(1080,68725181661204),(1081,1108004270019068039),(1082,69823350833184),(1083,4280113056093489889316),(1084,1044936279962443912),(1085,9076770979995400183955),(1086,69825498669118),(1087,9335052421375286984858),(1088,69825901346878),(1089,1044961022799683748),(1090,16913244367),(1091,68723839180832),(1092,68726255484988),(1093,74357940935342691024781490),(1094,69823350849574),(1095,35738154696721),(1096,8560320698775009263749),(1097,563013728652902436),(1098,522463190534496276),(1099,9445881522749001547998),(1100,633901773896676366566664143020),(1101,1548341),(1102,623995532908949338447685451972),(1103,9335106447525834768546),(1104,63775701377060),(1105,563017031416119393),(1106,37783211994028203464687652),(1107,572010484829143110),(1108,55528894308372),(1109,76473561146694288360972484),(1110,76473634987712128386293907),(1111,4161183782),(1112,4949492321115697447244426442874962),(1113,810742502202318997),(1114,572025879938302044),(1115,522471988305362964),(1116,42041825443638678169279933591151755396),(1117,5838979110),(1118,69825498636358),(1119,563017031415726125),(1120,53332622442513),(1121,114905475416096),(1122,218254266122244),(1123,4612100396326377136148),(1124,4280059002999135305748),(1125,3914975526336782513157837008306268),(1126,22542136033297),(1127,10133700628),(1128,129206844694581),(1129,81919790981188),(1130,8634116660276118233255),(1131,31131979875570177766735876),(1132,4612208495363965493268),(1133,4612172464368527114300),(1134,8633945525140149616802),(1135,1837521980522930254),(1136,463926291520200745),(1137,2147647507),(1138,76473634987712128721838227),(1139,9002839869819446468756),(1140,46732801359908),(1141,27179261958),(1142,53332622876704),(1143,6510329948),(1144,9408965512754617868478),(1145,122602056810528),(1146,2147549191),(1147,7121298999747529801873),(1148,9999482902),(1149,10134659104),(1150,9445881522749001547966),(1151,963876433934598160),(1152,3557081110),(1153,9194176534),(1154,127008492937429),(1155,499952891260706848),(1156,47833453740054),(1157,77380587570812985120686244),(1158,68727664844892),(1159,29139205685253),(1160,563013730800468021),(1161,29139205799955),(1162,9003002017000365522965),(1163,9371909852130196578344),(1164,563017031415668781),(1165,4649007398023202455628),(1166,69827176415279),(1167,79171279986697),(1168,9003056068993060806820),(1169,130299510718512),(1170,9003056068993060470893),(1171,4362567728),(1172,8389140528),(1173,4280131071041755045924),(1174,35738288914449),(1175,4058752127208035762198),(1176,77379886400858658551644305),(1177,5192928278684144909916849378164881),(1178,7859141737249454235781),(1179,636364051456599911014700556424),(1180,69827176489054),(1181,37782953658532082909397038),(1182,631419243840446821342454792354),(1183,56631627259945),(1184,869298644079460476),(1185,495453140528439334),(1186,69827377668156),(1187,77379886400860857776226449),(1188,828761847171096613),(1189,1058444877002416225),(1190,4280099517803394138117),(1191,554003234286264390),(1192,125356406022196),(1193,4612208493165546078244),(1194,436899746557460497),(1195,139653278580841),(1196,9076843046387409543207),(1197,1076417492459208774),(1198,563013731203326020),(1200,8671001131873198596118),(1201,16913170549),(1202,9076843046387410083975),(1203,69827377815646),(1204,1022420481855627428),(1205,8781690634858913120422),(1206,1143993478645424169),(1207,8449437547608159715461),(1208,572016533284118576),(1209,468430988847120391),(1210,522470889196527684),(1211,1071978770998018193),(1212,1035907085977919529),(1213,563013731270271035),(1214,14228299911),(1215,9335106449725394895010),(1216,3689754181594427990020),(1217,4612176960270029594628),(1218,138553766936681),(1219,125358553505876),(1220,16913301621),(1221,15302295669),(1222,57177356402705),(1223,454896551270432809),(1224,9003002017000365129797),(1225,9408965512753074126959),(1226,7969930302377627287687),(1227,6493974569610130817105),(1228,9002857885867424759941),(1229,3136320334185749331972),(1230,6174711876),(1231,1153060608600146133),(1232,53332488593440),(1233,130307430523045),(1234,1837529677238583372),(1235,752191854459879465),(1236,9445881522749001416894),(1237,17531121683047830522052612),(1238,5704515606),(1239,8633945523490613641361),(1240,68727262117947),(1241,26642407428),(1242,1153061708313116865),(1243,224306882363473),(1244,9076838537839242789014),(1245,3689691126247949647876),(1246,4685896383670841393178),(1247,2147663891),(1248,9408965508355497582782),(1249,495453140394049613),(1250,4612154448320481894436),(1251,3099395315889445421062),(1252,2751725573),(1253,225206922155048969),(1254,4648867771589669011500),(1255,37480722248671019093557292),(1256,56628204609558),(1257,3837206520499141869576),(1258,1148536666665402575),(1259,69825498669088),(1260,4160929811),(1261,507923),(1262,572010485097603104),(1263,1153060606586691772),(1264,140204712845505),(1265,3288719382),(1266,7674777876553801015436),(1267,5839044670),(1268,53332018831392),(1269,27491079413798),(1270,4612208486566060204064),(1271,5839044627),(1272,53332488609824),(1273,9445602263833278414911),(1274,5838635016),(1275,27490542338055),(1276,1144034165945630846),(1277,9408979023552426025150),(1278,9445881489759759892640),(1279,1139531666433941652),(1280,628942453377793197023903367204),(1281,1058473467928977508),(1282,486445940736655439),(1283,1108007568553975958),(1284,37783211994028203464949828),(1285,1026940575633997924),(1286,3837386693622905561120),(1287,46731995906053),(1288,4280131071041889673252),(1289,3099395315890183536646),(1290,287232617885737251576437850116),(1291,3837386691975785865248),(1292,1459212464192790532),(1293,1135029716073300092),(1294,4280131071041889673284),(1295,9445881522748330090677),(1296,4280113054993441464356),(1297,3320765255821505380356),(1298,77380587498732848476881044),(1299,77380587498735597255950484),(1300,51682885648403),(1301,69825297104955),(1302,69825297129531),(1303,3431436709216217350150),(1304,134702322122836),(1305,46730720731144),(1306,4649011904371877331020),(1307,9003002018100078477460),(1308,105016044560416),(1309,572024229395554336),(1310,7859209291242790887558),(1311,108312969494662),(1312,2751725575),(1313,3837107435808439205893),(1314,604181237950603219490953248902),(1315,468429889805295621),(1316,127008023158934),(1317,225202523840102409),(1318,76170185763930494244798588),(1319,972895730300797023),(1320,972895730300346391),(1321,6087948021261535060036),(1322,3837215527698396610568),(1323,69826370846779),(1324,76171329628733088586154132),(1325,70730204196258027511496836),(1326,9408839397120100843670),(1327,179776191578188),(1328,563003286044188704),(1329,1819489987478298665),(1330,981902380337037398),(1331,9408843900169905340502),(1332,7969952820926124441736),(1333,522468140417458244),(1334,69825297129494),(1335,1148555359906619582),(1336,129206978330709),(1337,5838782483),(1338,68725987065888),(1339,1824027674583752780),(1340,1783495277937418316),(1341,1004420928631717972),(1342,906210193905181372407999758382),(1343,1098981675520925859),(1344,9076798001593969074199),(1345,609136625549340423124380074134),(1346,77379074744119415330734096),(1347,13503584176538181550119),(1348,118211795656837),(1349,563013732344234075),(1350,10773348927599706152964),(1351,1108004270019068111),(1352,74357498236005667501834374),(1353,3099395315891592929286),(1354,77380661420849021262217422),(1355,972890232742617221),(1356,7674638264415596716172),(1357,604181540181999570305777287332),(1358,6308945958),(1359,8389304402),(1360,292768063793922070),(1361,53332488618001),(1362,35062686146509021791985669),(1363,1468220762757849127),(1364,463926292795170823),(1365,56628204453895),(1366,31131979902594524645572612),(1367,468430992672694351),(1368,7674638256168252850309),(1369,1148538315999994054),(1370,55531511914501),(1371,563013732008763428),(1372,959375034069352613),(1373,53332622876737),(1374,515044718053547161498277707908),(1375,563007134804508732),(1376,125355600715816),(1377,53330676531248),(1378,486445940870610961),(1379,2353007129840065493153653249900565),(1380,118761685311583),(1381,1044942874816946247),(1382,4612208493165546012708),(1383,604183654732200676539210301572),(1384,69826236964912),(1385,9003002020299101733012),(1386,103912372674657),(1387,116004785676310),(1388,7859128219301800099880),(1389,6510329941),(1390,97314161918056),(1391,69825297277007),(1392,9445881521099197178046),(1393,579414276066963901516975718545),(1394,522476937315917860),(1395,563003285842878496),(1396,522469789684899860),(1397,53332421533776),(1398,5839142982),(1399,9003002018649834406021),(1400,6509740052),(1401,6510313552),(1402,73751743860435318383739014),(1403,3557031958),(1404,6509994006),(1405,53330676203540),(1406,5704785973),(1407,9076870068535266394319),(1408,1148545463832297679),(1409,53330676531260),(1410,1071984270166999255),(1411,3984965149813551570985),(1412,468400752277372945),(1414,1153061708312993982),(1415,307042379040186887255003611212),(1416,68727261798450),(1417,70125593703468927250366550),(1418,1062977070777933988),(1419,9002984002601856114836),(1420,572025878663061569),(1421,130307430326444),(1422,628947897455209185317934907527),(1423,572018181947047958),(1424,129208120287445),(1425,5838733320),(1426,139102651064525),(1427,6510329873),(1428,11207688214),(1429,9002997515050206584980),(1430,118761685901447),(1431,14831853662),(1432,999917329072046230),(1433,9224480056518695862323),(1434,8389140542),(1435,69827377815614),(1436,218255205761028),(1437,22542136016913),(1438,2353017036080758040749745209983012),(1439,9003056070092773687460),(1440,572008835561693263),(1441,10133946418),(1442,563017031415767085),(1443,138554371571901),(1444,495453138984640553),(1445,4612208471721847963684),(1446,8523358256),(1447,491573),(1448,1062977070777794597),(1449,53330676457520),(1450,69825498456112),(1451,53330676531217),(1452,1108005919353659542),(1453,810740302977540228),(1454,7674714826158011154568),(1455,7969952820925654245509),(1456,51682885287958),(1457,981901280825409620),(1458,8523358249),(1459,9002857887516893552804),(1460,69826371084375),(1461,1837528577726980174),(1462,4685878361574743728172),(1463,2576175537922364293568152188862508),(1464,7852245014),(1465,51682885484566),(1466,6308945982),(1467,5192923331761572821935160869372066),(1468,30829305680793252013326340),(1469,4612235521359775965229),(1470,47834259144711),(1471,69826370846742),(1472,39050758179815273302008098966552780833),(1473,38386900045993434027507756),(1474,53332622811168),(1475,68725987065921),(1476,1026938924687958057),(1477,2140029502323630850052),(1478,8412679160296561352741),(1479,4362256404),(1480,563007134804705316),(1481,50583374045204),(1482,563017031416119361),(1483,1724136053067936960615024169132038),(1484,9335097462319832539309),(1485,30224768984008543076139012),(1486,119860593524832),(1487,125908511531156),(1488,3320765255821304053764),(1489,1819489987612450848),(1490,140203504885950),(1491,495453140527923222),(1492,495453140527947798),(1493,287230804238721886306389311532),(1494,9445800424966601416864),(1495,572024230133956687),(1496,105565801316527),(1497,130857387729111),(1498,8560329705974398263431),(1499,1783478785128718412),(1500,5838979122),(1501,5838979125),(1502,1058463018809925734),(1503,495453140528185385),(1504,71029077866299877642215472),(1505,1153060608600088764),(1506,101553310987325458780332041),(1507,51131384594440),(1508,1031445275242807317),(1509,1071984270166507591),(1510,8670929051191497056365),(1511,14942047364882987368454),(1512,1476534280),(1513,287232315654304869769733062732),(1514,38387416613385840339157077),(1515,129208052342895),(1516,468400752277356551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753783,get4 s2753783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c3cd82c30edd 0xf6c32b885b1282 0x16ec3d684f90936 0x94c121824b0b6e) (w 0xf1c26484cf025a 0x2ac3e58611027a 0x1f842b581f10ae2 0x1e6a055c7f50f0e)) (q (w 0x1fa4096c029160e 0x13343eb861f00de 0x15b44b887ef15b6 0x18ac42d406f8abe) (w 0x104c2dc86650c52 0x4f427b4207882e 0x1bc1258243040e 0x4b6282812c840f))) (q (q (w 0x16f42c98bb30fdd 0x295a1e3c55f0ada 0x16e442d895f861a 0x1fa41e38adb882e) (w 0x133c26687d7025a 0x90c12582070992 0x1b02037c55f00de 0x26dc142891d02c2)) (q (w 0x275c06785cf04e2 0xb3c4a0879b0ede 0x126c4cf86570cfe 0x7c42b884f509ee) (w 0x4f4308865b0ad6 0x4b63fa806f0f96 0x81e4b889050fdd 0x1e6c30f8b330edd)))) (q (q (q (w 0x126c01487ef0cae 0x16f427c83c70b26 0x157c2b7856b0ae2 0x90c1258adb0fae) (w 0x13343eb8433040e 0x4b426284c9099e 0x1bc3e58611027a 0x157c3f087f50156)) (q (w 0x2e045eb406f8f0e 0x2ae2af85c109f2 0x211c096c14b13e5 0x2ac20e85b50e82) (w 0x19f40488bc10f5a 0xb3c3f4865b0c76 0x15d42558bd5103a 0x90c2db8b6e8157))) (q (q (w 0x2f5426484cf0156 0x15f42ba84ab103a 0x24e45de40ab8af6 0x2db442342078c46) (w 0x13242bd857d179a 0x2ac3e58207099e 0x1bc2fd86231146 0x1fba037c7870fc2)) (q (w 0x18fa055c2b1032e 0x2aa103c6250902 0x2e4a055c61b01de 0x1f5a07dc80101f6) (w 0x127c4db43c794de 0x1fba48ec4f509ee 0xdec0c78197127a 0x7ac077846b16c2))))) (q (q (q (q (w 0x1fdc2b781f50eda 0xc041e3878700de 0x1bc3fb856d0ae2 0x1dbc18d8348878f) (w 0x19ec3cd82b704de 0x1fdc04887f5051a 0x3b4347428d80de 0x40453a497181d2)) (q (w 0x2b0c3d6828d133f 0x1afa1e3c3c70fc2 0x14c42e1822b0406 0x1a3c2e98275136e) (w 0x6e453982af0d1a 0x17840cb806900ca 0x1f5c3f784c701de 0xc0433c861d0c36))) (q (q (w 0x1bc3fb856d0ae2 0x13143f087870abe 0x2ac33c49f3878e 0x13142b685710636) (w 0x187418d86788157 0x1eb40558adb8fae 0xf1c26289f31586 0x1bc3fb856d0ae2)) (q (w 0x1f821e3c7e10f0e 0x94c3d6828d133e 0x19024cfc787078e 0x1eb24f9c62705b2) (w 0x1e1c1e38253051a 0x190c257885a851b 0x65c15785cf04ea 0x19e430d87ef01de)))) (q (q (q (w 0x131c05589cd0602 0x1fdc2b685710996 0x2b6c2fd84c50f5a 0x1eb44cf84c5051a) (w 0xf1c12982430496 0x1e1c03787f70fc2 0x216a037c56d0ae2 0x15942a140ab83fa)) (q (w 0x1bc2b689390fde 0x9aa146c5cd031e 0x2c143f7426b8aca 0x15bc2b6854b0aa6) (w 0x1e1e0ff85bc878f 0x143c29780530de9 0x1bd63b584fd1286 0x288a4cfc6130f35))) (q (q (w 0x41c21684130046 0x14c27b8b850206 0x2d8409e846b08ce 0x1e6a583c0ef0fc2) (w 0x183c196851f11a2 0x152c2ac87e91406 0xcb6037856f0ad6 0x1bc468c61f04d5)) (q (w 0x285c06a8a229617 0x14c09e8b850206 0x18a4298852f0552 0x1fbc2c989390b96) (w 0xcb458387d71616 0x19c2196c7f50fc2 0x15b42b8861d0cf6 0x28c57780849617)))))) (q (q (q (q (q (w 0x1d0403d814b08fa 0x13dc460849b0822 0x184409e843309ea 0x2c2c3fb832d0f96) (w 0x2c1c3eb81c50f5a 0x2441e081eb0602 0xcb63fa87e100de 0x267a583cb070fad)) (q (w 0xb3c42d865705a2 0x91424d849d0826 0x13dc5c28327049e 0x15c40a38ac309ea) (w 0xcb43fa87e10ad6 0xb3c3088656933f 0x13d419387cb0936 0x15ac2b88147133e))) (q (q (w 0x267e19687f50fc2 0x2204468c8d10fdd 0xc6c5854b3380de 0x1eb45998b0b8fee) (w 0xcb43fa8b07133e 0x12ac07d8a60865b 0xb860a382e081f7 0x15d431f84af0de9)) (q (w 0x2584296837d0fd2 0xa343fb893d0fde 0x119c0c7837b0b9a 0x3ec0778b6108d6) (w 0x15bc0fa876d03d6 0x1f8419685fb00de 0x1bc4b388d081f7 0xa3607d87d7065a)))) (q (q (q (w 0xc041468a6f0fed 0x3ec3eb856d0ae2 0x51c18d87ac851b 0x1ffc3fb8ba514ea) (w 0x1f8407d87d7051a 0x29c43e540fb865a 0x1fbc3f48b21078e 0x23ba146c5530ab2)) (q (w 0xa3407d432d8966 0x1a5c09c806c81f7 0x12c462428d8dda 0x2bb408380c701aa) (w 0x109c5db80ef101e 0x15c407c469781f6 0xb3c2b583cb0782 0x3e60a381c5064e))) (q (q (w 0x1ff4084804f172d 0x1e6c06b826f115e 0x276c12780f9125a 0x1a5c3eb81c50652) (w 0x3e621f814713d2 0x29e45b689b30559 0xce21e5c0fb099e 0x2c2a19cc1f11282)) (q (w 0x42410080250796 0x202442a826f15d2 0x1f5c19c879b01ae 0x1eb408089e90d2e) (w 0x3ec21f85ff01f2 0x242207cc7e10fea 0x3bc080c04b0092 0x131c2658a228673))))) (q (q (q (q (w 0x1bd601180fb0d2f 0x105c484c4b109f1 0x41c19c86f492c3 0x4f44b080ef0206) (w 0x2d0c50346f58fc2 0x19fc30e85f704da 0x71419382cf1786 0x13142b785710642)) (q (w 0x10cc09e861101f6 0x2540a58abc933f 0x10743a0847d00f6 0x195c24d84f90822) (w 0x10cc4cf87ad1282 0x15c40f586f50fae 0x2442b583c103e2 0x1f2c09e861100de))) (q (q (w 0x2563f087f501f2 0x1f5c1e0c0ef15ed 0xf2a37ac79b027a 0x215420b82e9004a) (w 0x132427c84790212 0x195c3fb849b019e 0x9bc3d6876f0666 0x2543cd86f5133e)) (q (w 0x3e43e58611027a 0x3ec2b585710fc2 0x1adc35740958fea 0xb3c3dc884a81f3) (w 0x18fc1e985bc8797 0x3e40d046f58af6 0x1d0637a885a81f3 0x1eb41598ad50691)))) (q (q (q (w 0x1bc0488301038a 0x25431d865b0cfa 0x71607d84cd0fae 0x1f5c0e28b3711a1) (w 0x1f8407d806f099a 0x13b446541c5812a 0xf2c14e476f826e 0x1dbc08180c10536)) (q (w 0x17ec04881f503e2 0x15c433c85e90bb2 0x1fdc33a86810566 0x15b407d84c5038a) (w 0x1bc04a863b0fc2 0x26dc2bd85bc8123 0xc4436586d30d7a 0xabc57682230a5a))) (q (q (w 0x2442e785cd0c4e 0x186c34087ef0642 0x15c418086790cea 0x25431d84c50ada) (w 0x131c26581c50fee 0x7c607d87e101de 0x14b40ce8b450e81 0x24f418d87ef0f5a)) (q (w 0xdec0488275031e 0x279c40982ad0562 0x132c26380ef03e2 0x15bc0fa876d03d6) (w 0x2543f085fb01f6 0x1a02048c1c50fee 0x187433786790636 0x7143fb80910fae))))))) (q (q (q (q (q (q (w 0x3ec262856d0ae2 0x1afa048c0950c76 0x2520e2c30b060a 0x31400341eb8ee6) (w 0x17ec48c89cd08f2 0x18ec33a86810642 0xabc0cf82230996 0x18743eb80ef04de)) (q (w 0xc0433c861b0fde 0x15b42b880fb098a 0x2443cd81eb0fee 0x98a003c7e1012a) (w 0x1b2c35e86b7095e 0x88c00386270622 0x3bc26584c7055e 0x1a043eb832104de))) (q (q (w 0x1fdc33c86750c3a 0x15b42b8830103d6 0x17ec31d80fb098a 0x2443cd80950fc2) (w 0x254048894a800f 0x2eec56d41eb8fc2 0xb843d681eb0fee 0x1f84048879b000e)) (q (w 0x3ec262856d0ae2 0x17643484007812a 0x1f2c06b826b10ce 0x1e6c1e38b210fae) (w 0x15643f787e91406 0x15ac003854b0aa6 0x2042003c06f0ade 0x1eca037c593129e)))) (q (q (q (w 0x1482048c28502c2 0x244204ac39f0736 0x172c29840fb8c02 0x11e20f5c5931272) (w 0x50427c41f1823a 0x9ae257895483eb 0x14c2170c19f0da9 0xeb2182c2230456)) (q (w 0x12b4279430b8822 0xe7e0c788ae8737 0xf1e37581630d7d 0xf2e03280ed0209) (w 0xe0c02580530379 0xff41fa85c08ad7 0x15be0a1892c8adb 0xc922b8c02f037d))) (q (q (w 0x94c337c3290236 0x1a3c1bf84688d23 0x12142eb46d392e2 0x1d061fd883c8dab) (w 0x2e3a3b6c4d308ca 0x29cc5d0476f81d2 0xd8419c81c1032e 0x111c4fa8ae907ae)) (q (w 0x2bb41fc85ff088a 0x1dce0778801084e 0x6ea3cdc0650209 0x3443b947ad80a6) (w 0xd8419c828c8ee7 0x203c4fa8ae907ae 0xfe42ff8445088e 0x3bc400842715da))))) (q (q (q (q (w 0xa3e18d828e851b 0xa363b980d10519 0x175a3b9c6270c81 0x2a340de47b38a56) (w 0x9c4dd47cb8376 0xfe401389808faf 0x4223f0c469020a 0x2ba43f047e9804e)) (q (w 0x111422383d71002 0xa342ff80ef084e 0x17fc342428d81a2 0x169c18f88fc884f) (w 0x5cc0dc46858c36 0x15c601385708fc3 0x1954512857314a5 0x1fd60118a428fdf))) (q (q (w 0x1fde011802b037d 0x20061f983fb0b79 0x149a425c30d1455 0x219e0b3826f02c2) (w 0x1aea380c7010bad 0x2082465c24b0486 0xf5c4dd42498492 0x1f8a410c445088e)) (q (w 0x23463f28795105e 0x1eb2488c5cf0c7d 0x11c0dd47ad8096 0x1eb63d68469009e) (w 0x1e9a496c03b16b5 0x253e3f2894b8cf6 0x25560b082e90509 0x197632e85930e01)))) (q (q (q (w 0x1472380c6dd0d51 0x3c44ec499f8bd6 0x276612985c281e3 0xc52501c1970705) (w 0x1c0fb4315800e 0x209e003882683ef 0x227239ac0070e69 0x1c46e489d800e)) (q (w 0x251e003894691bb 0x227a4bfc00712fd 0x1c008489f800e 0x24ce00389328023) (w 0x26ba436c00710d9 0x1c00b49af800e 0x6e003801a802f 0x296a498c0071261))) (q (q (w 0x1c5714a25800e 0x290e0038b769457 0x2352429c00710a5 0xa3c3cc4007800e) (w 0x175a147c78d0f3e 0x80c0b948d58546 0x168c12185c294a7 0x8fc1a34a5b8b7a)) (q (w 0x29be008872894c3 0x1afa0c9c1930371 0x25243234a71860e 0x6f24a4c5750e5a) (w 0x23443d34a75808e 0x2a3600d871c91a3 0x4400d80170e49 0x2b562b283aa957b)))))) (q (q (q (q (q (w 0xc5256dc26f16f9 0xd3e1a7835105ee 0x98446e83150695 0x29ba1a7c34f04b6) (w 0x1dea537c01b002e 0x9e4429477b86b6 0x29fc14b829b0e6a 0x1c3a39ac61305f2)) (q (w 0x7da571c0110036 0x17644284b07863e 0x2c2e2e7828690a3 0x2a322b1c563167d) (w 0x1e72546c011002e 0x2c2c3214b2181b6 0x2cfe18f86749667 0x2625a1c2d5064d))) (q (q (w 0x18c1854b5b8116 0xa92185c10909ee 0x14425b7c4e109d2 0xf8c1d74b7782be) (w 0x1236312848c9703 0xca2571c01715c5 0x6825c9c307048a 0x214c0eb4b978446)) (q (w 0x2e960be81210ace 0x2ef606380d50d1d 0x199a5e0c1fb0655 0x166c2df4bc38b36) (w 0x2f562b383ae979b 0x29825ebc20102e1 0x16240994a618602 0x1a2e0bc868a97b7)))) (q (q (q (w 0x2f325eec8c5176d 0x7ec2df4bdf8596 0x9e40ba81f697c3 0x14c25f1c29b052e) (w 0x24ea5f2c597033a 0xfdc2df493b8af6 0x14b43734be78b86 0x2fa6576866700a6)) (q (w 0x7225f5c48f0981 0x9145e64bed82fa 0x2fc62c8854297df 0x2fce09a85890cf1) (w 0x17962ec85e50a45 0xaba0d6c22f0359 0x8fc2e0422f831e 0x2fde11189cc97eb))) (q (q (w 0x50c4474bf9855e 0x2fee17589cc911f 0x2ff61bf837d1741 0x111a5f8c37b17e1) (w 0x18341458821005e 0x2ffe04581f69043 0x29c2600c2571589 0x267c3274a718606)) (q (w 0x267e307858506d2 0x2fa601c0250509 0x59443340bf8bd2 0x30163a3831490cf) (w 0x102c4d44c078ce6 0x2332338c62f0ce2 0x226443648cd828a 0x26bc12f82650c66))))) (q (q (q (q (w 0x51459d4899869a 0xa140aa87529677 0x302621083ae82ab 0x148a107c20f030d) (w 0x1512605c371030a 0x157c5604c0d80b6 0x21e442981d49583 0x303e2af878490f3)) (q (w 0x1d22608c55f0f15 0x169c05a4c138abe 0x30562ac87dc816b 0x158a60bc55f0eed) (w 0x2d22b1c37102fe 0x2d64bf82fb062a 0x111260cc0ed0121 0x2f5c4044c1b896e))) (q (q (w 0x154c3f34bd7907e 0x22ae1b488aa983b 0x147a2a8c5511421 0x2fc2049c0930412) (w 0xc745834209831e 0x2846210809a863b 0x273a20ac41509ed 0x1940834b0787aa)) (q (w 0xb2616482fe97e3 0x28ba52ec4dd14b9 0x17ec45a4a2f87ae 0x1cd61598734916b) (w 0x2dea605c6171815 0x182c4a64b7b8c0e 0x19663068658929b 0x2a0a2f0c5570bc1)))) (q (q (q (w 0x18245524a838c3e 0x24663038918954b 0x254a5d2c2b31749 0xacc1a749538c06) (w 0x29fe53f8be2869f 0x2912131c60704c5 0x18344644a458c32 0x2f8e2fd86429193)) (q (w 0x2d02304c6091429 0x17f44a44a1587ea 0x1f5e02587d69293 0x252207dc2ed01f5) (w 0x2c1c2e049498ab2 0x19440f08350960f 0x16642c986e683c3 0x1a26344884886a3))) (q (q (w 0x2d0627485a512ed 0x168a60fc1130599 0x59414541cb8396 0x184c17a81f28b47) (w 0x28460468a1083e7 0x1e02610c89f14fd 0x8243354c238abe 0x309626688a7101a)) (q (w 0x183c24d864b1161 0x309e1e889ba9163 0x30a63f6854f0fe5 0x30ae26583390dcd) (w 0x7da610c6131841 0x1426309889f0a12 0x3072616c13b101d 0x17743294c1d8ab2)))))))) (q (q (q (q (q (q (q (w 0x154c3cc4c2f8bd6 0x30ce1b28a6a9863 0x55261ac3fb0381 0x3a4081415582ce) (w 0x12f425f8ae2986f 0x1314266828e9873 0x30f605a882a9877 0x21b261fc03d08a9)) (q (w 0x205a436c34d04be 0x1eee308862f0f76 0x21021fdc3fb0dcd 0x10bc266846b06a2) (w 0x310661d879f08ce 0x1d4a621c22b0d0d 0xfe43734c458aba 0x14042b08882988f))) (q (q (w 0x52c48f81089893 0x13345974c4b826e 0x13a42708a6e989b 0x71612781c489c3) (w 0x313e16982e30d7d 0x71619381c50655 0x26f6268842d1379 0x279a628c0270a25)) (q (w 0x3bc5bf85911796 0x1e32594c0ef1652 0x15940e94bcb985a 0xabc4fa818f00c6) (w 0x3bc137885502be 0x1e525e5c2b51796 0xaf407c4c53827a 0x11e411183390402)))) (q (q (q (w 0x21545dd82af13ea 0x210262ac0ef04de 0x22f45b082098412 0x14a43ca8c3b18af) (w 0x15945e5832101de 0x316629481af18aa 0x29bc62dc31b0ce1 0x186c61e84bd097e)) (q (w 0x216462c879f0cf6 0x2f2c62a87910e9a 0x2f2e294828d035e 0x9bc42a8a4b18a9) (w 0x31043ca4a4b81de 0x292c07783390cb6 0x24ca620c52913ea 0x31043cf867b016a))) (q (q (w 0x1a43988c2d0f1a 0x292c3bb874d00d6 0xadc4fa8103026e 0x24ce07785291796) (w 0xb7616e8bc10509 0x292e26680ef18ad 0x209c04482190131 0x13344028c249783)) (q (w 0xabc029846a900b 0x2b5c22d4bcb81e6 0x5c00d835295af 0x30961bb8373079a) (w 0x16fa616c0cf1265 0x1941fd4c4187aa 0xfee083846b1082 0x20125f8c0ed17e1))))) (q (q (q (q (w 0x20162b287950612 0xc2440286910eed 0x1a4649980cf0f1a 0x1e54402c5651495) (w 0x33409e83fa98af 0x3bc61d8467085e 0x315c3bb87950642 0x24cc2948691185a)) (q (w 0x1a46115892287f7 0x248e2338c2b08d1 0x103a615c3390d25 0x315e04683870842) (w 0x25dc180856f0e61 0x186c2d283870cf2 0x1094491810698b3 0x21643c8836708b6))) (q (q (w 0x4443944c5d851a 0x116c24c818d06de 0x316453784350012 0x18bc2948c5d09c2) (w 0x1e3407787910f2a 0x1d341468859187a 0x29044758a70831b 0x94c19582e30cde)) (q (w 0xad40c6877709c3 0x30c0608c3d0f1a 0x1e5409e8933019a 0x1d3442c83fb0f3e) (w 0x1cc20c6cc2d051a 0xa3c1808b5718ae 0x29bc2d284e90cf2 0x14a40c684bd097e)))) (q (q (q (w 0x1e7c3ca861b0c5e 0x30b4146879107f6 0x12f425f8a6e831b 0xfee2168466851f) (w 0x10bc514466f89a2 0x28a600f83569267 0x22ba5abc11b131d 0x2d4a616c30f0322)) (q (w 0x22404d4b5384a6 0xf7c202801698af 0x3ce07989f687bf 0x24ae0b3892b131d) (w 0x1e844fbc0c11321 0x263a3d0c61102aa 0x3644a64c5984de 0x317e25e87bc98bb))) (q (q (w 0x31861428273138d 0x184425e843508a5 0x319617489cc98c7 0x27421e0c13d0781) (w 0x33c60c49d184de 0x306630080cf0206 0x2742633c13d101d 0x4f460c4c6981de)) (q (w 0x1dd4167897f0436 0x27de4fb87669833 0x219621285d110c9 0x2e9a635c30116e5) (w 0x2332636c19701de 0x5d414c4c6f81de 0x2a6c2924c718566 0x8be11785449537)))))) (q (q (q (q (q (w 0x33c048c3cb0121 0x1d94167897f0436 0x1494459845a8797 0x23e609b88f898e7) (w 0xbe430889910fdd 0x2e723f7c8610bda 0x1a32430c4bd097e 0x31406989918672)) (q (w 0x13f45bc82ae98eb 0x116c1ad850f0ba6 0x30406680c30672 0x17f40778103020e) (w 0xc0c63a86be98ef 0xcf40818107060e 0xcf613780ef1776 0xb845f282751715))) (q (q (w 0x1dac0b482af14e6 0x2dca63ac19709fa 0x3040484c79898a 0x86c16786010012) (w 0x1d84308882b12fe 0x16145ce84350f4e 0x18ec43088d1102e 0x2c32048c7810fca)) (q (w 0x3bc5d388d18b22 0x186c3ef81971846 0x301404887810ce2 0x2463d387e50ec2) (w 0x2fb617c82b317d9 0x271a63ac0ef18e9 0x3bc0cb810314e6 0x65c0984c7b9552)))) (q (q (q (w 0x6a41c9854898fb 0xb8454941a98b52 0x13f4287828d08f2 0x2a4e2168ba08727) (w 0x3825d0c6df06c5 0x31844c740af815e 0xf642b98333059e 0x59c55488e10a22)) (q (w 0x2386300828d09fa 0x40a630c22710b5 0x320609e8c7f819a 0x2e8a641c13d020d) (w 0x9041944ba3989e 0xcaa120cba3060e 0x23843ef4ba3989e 0x15440d8874e990b))) (q (q (w 0x30dc5e745518bfa 0x298c5d14bcf91d6 0x2e8e1b68c7294c7 0x30de04f82150061) (w 0x1ddc61e83930f09 0x1e0c3a487790f16 0x262c56082cf0c22 0x85c2c683cf0ae6)) (q (w 0xf2e1e587a88727 0x2b04495c2cf1256 0x31ea643c57318e7 0x1e3461e8799051a) (w 0x143c3cf86110e9a 0x1e7c61e879909fa 0x321c3cb878d0e9a 0x262c56086110726))))) (q (q (q (q (w 0x85c2c683cf0ae6 0x2a664d78a988727 0xbcc4bf813f0e5e 0x31ee09b87490ef2) (w 0x25fc09f8a990e61 0x2a663c6874d05e6 0xe4c09b8c7b190e 0x16341f683e31316)) (q (w 0x52c04f4393842e 0x1cbc643c9af0116 0x1de446082f312fe 0x1cc2644c4cd0e92) (w 0x2304179897f190e 0x3224639878d0e9a 0xfb41f185731316 0xe4c26682170b1a))) (q (q (w 0x31ec4958a988727 0xf8c1f68393026e 0x2b042b982170b1a 0x1e843cf42179316) (w 0x1e121c9c7ed0f16 0x31ca1f6c939031a 0x24ae26684f70b6a 0x24ac54cc18d10d5)) (q (w 0x133433283ed1316 0x1e841e5492b8726 0xfb454c83cb859e 0x18841c984cd0cca) (w 0x85c40b864f0bda 0x2b0416786111316 0x40c0668a22842f 0x1eaa3d0c0ef1482)))) (q (q (q (w 0x16442d385bf0aa2 0x128420987a098e7 0x2cfa63dc4f509ee 0x4f463d4c87898a) (w 0x15cc1e78c73190e 0x1ec431788170f7a 0x1ea43a885090c22 0x2b442c9855098e7)) (q (w 0x13dc0a787a098f7 0x4f4644c4cd13ae 0x31cc2c68c8b879e 0x2b0417c82fd0ef2) (w 0x18c464582a4991b 0x1de46398c8d0c9e 0x184410b82f905fa 0x108401842179582))) (q (q (w 0xfb217ec9af011e 0x17b449543ed899a 0x1ef4310862f059e 0x24ae5608611077a) (w 0x25fc09f82fd0e61 0xf2c3c6874d05f6 0xe4c1f6892b026e 0x17b456082cf1316)) (q (w 0x1ef431786330c42 0x322217ec611077a 0xe4e09e84cd170a 0xbf417c87790f62) (w 0x85c1de87bd0c5e 0x16ac58642178c22 0x23c01842fd8632 0x10443978319935e))))))) (q (q (q (q (q (q (w 0x13d42798137027e 0xbec4bf82fd122e 0x1d243bc8c3905e6 0x4fe25f849b08be) (w 0x27e447080b51579 0xbf650583cd14de 0x25fc18a85ab0ce9 0x31643a643cb85f6)) (q (w 0xfb616783cb0eca 0x174c138821b1679 0x1e7c0b3898f12fe 0xbf41f687ed0eea) (w 0x1e3217ec98b059e 0x131c17e87a918b2 0xb3c26284cd0996 0xfb660c879e85fb))) (q (q (w 0xbec179831912fd 0xbf617e88ee8633 0x23862d58b6f167d 0x23843d884cd11dd) (w 0xbe43a882a5113e 0x12f425f813f05fa 0x2b0430882170936 0xbf609b89fc842f)) (q (w 0x1074397814b13c9 0x86417e84f90822 0x126c61c858d041a 0x1844424882b07d6) (w 0x8ac09e8c769257 0x17b431086690cca 0x184432a86530ae6 0x245c3c58ac10f06)))) (q (q (q (w 0x2824c7c45f1256 0x2cbc4c743318662 0x117c3bc892b122e 0x18444fb81549257) (w 0x263e0608c6682ab 0x17f40aa879f0fde 0x194c3f685730bda 0x2796308882b0caa)) (q (w 0x1a3a4fbc31b1759 0x17441dd87ad0192 0x1d9c288881f07a2 0x131c2658167188a) (w 0xc6c15b83488ecf 0x207e424858d041a 0x6fc44c80630661 0x16ec4a3808d0296))) (q (q (w 0x59c20e87670e8a 0x1fb43ba89f90f3e 0x2b044c58411103e 0x18bc15b81e08663) (w 0x2d5c4544767826e 0x1d9c3f6879f04de 0x1844477833109f2 0x279425f84bd0936)) (q (w 0x15a198cac11256 0xa7c2b4844f08a2 0x19d44fd85e90c36 0x21242c6821308be) (w 0x104418d84bf0c22 0x15e262849b09f2 0x163402b813713ed 0x2cbc25f86111092))))) (q (q (q (q (w 0x2b0449589e50662 0x319c06688c480af 0xc045db80f11482 0x13e40a58899082e) (w 0x1dd440c813d0e8a 0x2cbc24d861100ae 0x15e560892b13ca 0x23404e80631645)) (q (w 0x13e4208841d0e66 0x834152813d0663 0x163410c849b097a 0x18bc424865307d6) (w 0x15e30880570f62 0x133449c818d0fcd 0x2a622b4c6530c42 0x19542b9856902aa))) (q (q (w 0x133456086650bda 0x15a630886530c42 0x289c22d82131571 0x15a44c787338c22) (w 0x184432a86530bda 0x15a610b80571256 0x15a23b3cbad0b19 0x15a610b8057189a)) (q (w 0x144428781691431 0x1b8c2b588a70ba2 0x275c2dc86ed0db6 0x31ec26684f7170a) (w 0x19945d7813d0bfa 0x195432985730c42 0x1ea42668611051a 0x15c2668569165e)))) (q (q (q (w 0x15e56082171256 0xf3c10bc6eb14e1 0x128410b45698f7a 0x13dc5c2824f0826) (w 0xb3c195832709ea 0x18bc2b4456b80ae 0x131c129878b049e 0xcac193856b0996)) (q (w 0x50416780570c22 0xc0c42d456980ae 0x15ae10f824f082e 0x13d427c84cb098e) (w 0x504167832b064e 0x15a602b85690936 0x7142dc8b690dd5 0x13dc5c2814f0656))) (q (q (w 0xb3c2b48141099a 0x914627414f80ae 0x1bac5388329064e 0x13d427c84c7082e) (w 0x16341f881f90282 0x194c1f5849b1872 0x15a6308862f1092 0x126c3298621109d)) (q (w 0x245c0a087e789ea 0x184422f85690f16 0x12843758c4e8ad3 0x19542b985bf0456) (w 0x13dc5c2849b0826 0x94c194832b09ea 0x8ac3758a62903f 0x15cc4ec85bf082e)))))) (q (q (q (q (q (w 0x85a453c2530caa 0x85e26584c7082e 0x216c495c22b0b7d 0xb8c10b49e5939e) (w 0x131c453849b09f2 0xca415e881f0996 0x15a456082530656 0x15e02b814f0282)) (q (w 0x23f42f3891508f1 0x304142414f8c22 0x96421a81fb08b6 0x16442d585bf15c6) (w 0x26dc1b686c9029e 0x13d427b84a1083a 0x1de43a48c050c22 0x205c2c285730436))) (q (q (w 0x3245f08496829f 0x11e41708591050e 0x53c262867504de 0x154c09f88170ae6) (w 0x2d43bb87850c02 0x1e2c4bf82f9180a 0xb3c28287490ef2 0xbfc15d885a829f)) (q (w 0xbfe0a58c36842f 0x2e1427a84a10f41 0xfb22b4c4f70826 0x85a1f6c7b105f2) (w 0x1644110824b136a 0x13e42de85c30962 0x1a3c4db42178abe 0x11e407980d90192)))) (q (q (q (w 0x26bc17f46c984de 0xb3c364821685ff 0x85e26284c70996 0x207e5df8463174d) (w 0x30140cb86750b22 0x85c3c6874d1876 0x207a10bc4c50abe 0x321c3d58591032e)) (q (w 0xbd43a881f70d0a 0x205c2b9821705f2 0x15a41f6855f0f76 0x1b2210bc057029e) (w 0x13d426384f9059e 0x1d341e58a6e85eb 0x238444f43cb85f2 0xf2c3a8878d054a))) (q (q (w 0xbd627a84c505ea 0xbfe179808d05fd 0x1ec43ba89f90e8a 0x13e4208841d05ea) (w 0x85c24d84bd097e 0x53e09e8057029e 0x52c2c88add0699 0x1074262872f0cea)) (q (w 0x16fa10bc4f909ea 0x85c17e823f11a2 0x19c430d87850aa6 0x20ac2b9849b1872) (w 0x1de43c58c051092 0x25e210bc6110e92 0x8fc1a6814b18da 0x19d430d85910b7e))))) (q (q (q (q (w 0x13d4262831b1352 0x194c24d88490ae6 0x85c2af86110c5e 0xae217ac057029e) (w 0xcc404280df030a 0x1e3415288e104d2 0x21242c2858705ea 0x18bc32984bd0936)) (q (w 0x15c0a783c10c22 0x2b143a24269827a 0x52c43642b992da 0x161c41382b905eb) (w 0xae63ba86550ae6 0x10bc29981991189 0x11a43f9801f0ba2 0xdec1c3838906aa))) (q (q (w 0x15cc2df8591081e 0x39405b86330ca2 0x4d4099823f135e 0x52c3ba882707d2) (w 0x149205bc745011a 0x194404f85eb0422 0x23405b858704ca 0x2edc3a2836d0296)) (q (w 0x104420b841d098a 0x12fc27c84f513f2 0x184415c849b097a 0x4f43d882171822) (w 0x2de02b814f04d2 0x2ac42c281871215 0x97c045814b186e 0x2304208872f06da)))) (q (q (q (w 0x1d244bf84cd09ee 0x1de417c813f05f6 0x15c05b8393027a 0x23040118c2a827f) (w 0x13340838c671266 0x1da417a414f81de 0x203a10bc6110e7e 0x85c0c687330182)) (q (w 0x188449c86690602 0x126c32a86530bda 0x133430884f51182 0x85e09e813f016e) (w 0x2bfa132c19703d5 0xa943d585910ac2 0x188431889390cca 0x194c61785850bc6))) (q (q (w 0x4f427a849b0caa 0x4fc10b84cd0c22 0x23aa05bc057016e 0x2d84633846b00a6) (w 0xcac193824f14e2 0x2ab209fc2cf01de 0x3141838303049e 0x2eec3c2832b01a6)) (q (w 0x1ddc0c6810304de 0x242442d421781de 0xc9c127856b0606 0x85c44f821b0656) (w 0x1d2409f84cb098e 0x2dc01c82cf016e 0x4fe05b8141059e 0x41c06680c31855))))))))) (q (q (q (q (q (q (q (q (w 0x5240a080ef18ce 0x85e308878b0c5e 0x126c2df803309e9 0x18bc42486530ae6) (w 0x9a6308851a8067 0x132c263841713c9 0xae624d84f509f2 0x1e7c15c898f04d1)) (q (w 0x141431d8b5305c6 0xc040198039057a 0x50430882530652 0x4fc05b8057042e) (w 0x14045808c388067 0x154c3178c0f0ca6 0xcc2a5855f1822 0xce09f80570c22))) (q (q (w 0x50426686110fcd 0xce05b813f0066 0xbe405a8c850f29 0x249a02bc7810ec2) (w 0x15c3d380b784a6 0x308c3c086110fba 0x71a02bc2cf0066 0x15c048878104a6)) (q (w 0x2e8a02bc0330fca 0x15cc32785eb0bda 0x2f2209fc61115a2 0x174c0998289017a) (w 0x6c40f58531098a 0x209c045814b0a8e 0x164c09f82550e76 0x1f74179818d0fbe)))) (q (q (q (w 0xbe43ca860118b2 0x15c17d876112fe 0xcc3c08c23059e 0x3640cc868e817b) (w 0x5844aa81b90192 0x17041ea83bb139e 0x3662c98ad116d2 0x23c0a58421186d)) (q (w 0x36411f82550e76 0x21841f8818d0fbe 0x1e5462c80bd097e 0x1d8431d82f912fe) (w 0xb3c0198c230f02 0x2dc3c0405780ae 0xcc16780570f4e 0x1f74067875280af))) (q (q (w 0xc04586408f8ae6 0x16fc1928591016f 0x23c048825305be 0x21242b98c230f02) (w 0x1f94317865310c2 0x23e01980570c22 0x2b8444b830118f1 0x31d43ef861b0b4a)) (q (w 0x16340fc862f01de 0x15cc61187810fba 0x194c430884907d6 0xcc02b86110c5e) (w 0x2de05b8324817b 0x6e4353802502e5 0x165c0cb85e10d76 0x186c274889681b3))))) (q (q (q (q (w 0xb8c16980d90fbe 0x94c2df8591016e 0x23c05e85050122 0x21242b98c230f02) (w 0x1f94317865310c2 0x23e01980570c22 0x1cec44c89af1781 0x40c031806b026e)) (q (w 0x37c39380ef13ea 0x1e543f780c101ba 0x15cc2f6863302aa 0x1d8430886550ca6) (w 0x1f742fe80570f02 0x41a048c0331846 0x2de09b814b123e 0xac440985d517d1))) (q (q (w 0x1d9c18080f1055a 0x1e9c3c080ef016e 0x178c1c38548817b 0x2c7c54e40d98bd6) (w 0x164406c818f01e3 0x15e45b640d981de 0x2da42df86670aee 0x1e043af87df01b2)) (q (w 0x18841f88c230fba 0x36405e865081b3 0x308c3ee8781148e 0x16444bb40bd87e2) (w 0x279c5bf84c506f6 0xd3439d830116e6 0x2dc05e823f04aa 0x24425f886101de)))) (q (q (q (w 0x23c02b87810c22 0x1f7a048c0330f4e 0x1e04140818d18d2 0x2b443ef40bd8066) (w 0x14245ce87270352 0x178c31880dd01be 0x9a42b985870b0a 0x184432a8653185e)) (q (w 0x164c5d440d98ec2 0xdec2b08542827f 0x3bc5b0846b031e 0x198c2b08b2882ab) (w 0x15cc2df859102aa 0x556077813f0fbe 0x1ac1a6825f0e75 0x60c0df882703ee))) (q (q (w 0x17bc3198a9b02be 0x1f7c28081550ca2 0x184407780b7027e 0x1e9c3ca80d90ec2) (w 0x9b454d865481b3 0x209c15685870306 0x2dc280834d0602 0x1844077813f0fbe)) (q (w 0x1e5406c823f0ec2 0x308c3c08091017a 0xcc3d3808f00ae 0x94c5a6808e80af) (w 0xce019878100ae 0x19ec3c5813d029d 0x210202bc0330ef2 0x29c2047c59301de)))))) (q (q (q (q (q (w 0x2461958327049e 0xb3c62786910cad 0x2f60a0832b1586 0x36606681250211) (w 0x3640b78a190a2d 0xc9c16182c51046 0x93c2dd8c4f0d7e 0x1aac36d80bd048a)) (q (w 0x104c4db86eb0dda 0x2e1427a84f70942 0x4960a085fd051a 0xb3c375841710ad) (w 0x6660a0832b017a 0x11a20d4c1410679 0x304511804b10ca 0x25c40b78b8f020e))) (q (q (w 0x216c35382c501b2 0x5042588bb70776 0x4a20d8c4c70996 0x216c34f81c7858a) (w 0x6c427c8417136e 0x5042fe83270352 0x4920d4c4c70996 0x4960a084f50936)) (q (w 0x9141278c4f0351 0x132c37581490332 0x494263814112c2 0xcc190867f0c5e) (w 0xb8c53841a98c22 0x6c60a0832b1586 0x216c62781c7064d 0x126c0d88245049e)))) (q (q (q (w 0x1bac1dd869f0352 0x258409284cb098e 0x19fc560862f0292 0x1e0c01986110282) (w 0x25c202bc0570642 0x4f42b4412580d2 0x4f44b087a08353 0x6a40d8c4cb098e)) (q (w 0x16541be88288353 0x15e0d48056842f 0x25c4347842f08d1 0x126c250819884d3) (w 0x19ec0a7878a8333 0x1b9a0a7c0330ef2 0x41c06180650da6 0x27244b884690206))) (q (q (w 0x53c0d885688573 0x128427a414f827a 0x273c49541b1898e 0x288a161c2e3189e) (w 0x2e3c083846b0096 0x2c0c16280d912e2 0x9141278c4f10b6 0x6c44db86eb017a)) (q (w 0x104c27a849b12c2 0x313c04840bd89ee 0x13e40cc824505eb 0x6664b086eb0c5e) (w 0x313c42d81c71605 0x1a6c3758245049e 0x2b0a0e3c9610d72 0x13ac0e3832b0586))))) (q (q (q (q (w 0x258431d86eb0332 0x2f4265862f0292 0x18440d8867f0c5e 0xc8402b85050066) (w 0x2f60a78141029e 0x6662fb82930011 0x10dc21a801706ad 0x2c04605864b0332)) (q (w 0x31240c688ab0a3a 0xdb431785010c36 0x18442a9867f181e 0x53c19080570066) (w 0x15e05e8c130a96 0x26da05ec11f03e1 0x53e27b84f50942 0x6660488b93189d))) (q (q (w 0x19ec4da41c78dd6 0xa4e4b081c683e3 0x11ac1f984a11445 0xb0e27b84f5170a) (w 0xb0c5db84191211 0x2314005869500da 0x41c19c80230186 0x4f407781af0206)) (q (w 0x30c349402380ae 0x1744230852e80af 0x243c0b68c508587 0xbf62b3888285f7) (w 0xcc601280270a2d 0xbf219ec0cf18a9 0x5f417c82b312d2 0xe4e0728af88713)))) (q (q (q (w 0xf2e0ab815d05f9 0xa1413980ed1735 0x33c144810305ba 0x422139c60105be) (w 0xb7c06782731806 0x31240be818c84e7 0xb760118780850b 0x1a321f4c75f129d)) (q (w 0xc1435f88eb0ede 0xcac19482d305c6 0xfa41298a470276 0xcc3ee84fd1552) (w 0xfa62a982dd0046 0x80c37b8bc5037d 0xf5450a89cf0d7a 0x164c5b48ad10b82))) (q (q (w 0x253c077813e8407 0x4ec3db43ed8046 0x2f3a274c253081f 0x1aec353817312e6) (w 0x16fc0b9c597189e 0xb4c17186570ae6 0x4ec4e4832b059e 0x13a431782530a0a)) (q (w 0x18441f683210cfe 0x9921f6c5530066 0x16bc4bb84e9898a 0x27c0f28211012a) (w 0x23421080310142 0x8fc12a873b0296 0x1e9c4a7894b0406 0x1c5a04ac5050c76))))))) (q (q (q (q (q (q (w 0x273c2c1842d0572 0xb8c5a485bf07aa 0x5cc129813b0656 0x272419582d305c6) (w 0x254129813b081e 0x12fc430864b07e2 0xcc1f4850507da 0xb742a980230c76)) (q (w 0x11e204ac0230fbe 0x2eec32d80cf18ca 0x2ce23080b282e7 0x5cc3f2808f0ec6) (w 0x2f94011826f1776 0xd3a0f2c5fd09fa 0x2352101c73511f2 0x250c23082118cc2))) (q (q (w 0x164c047876316fe 0x7943ca82030fca 0x13f4011876101de 0x8c3ee80950bfa) (w 0x8445bf41e5983a 0x84609c873a8407 0x250c23184610405 0x253c2c9808f0ec6)) (q (w 0x1f742fe84fd03ca 0x1e9a047cc1d0046 0xbd2047c08f0046 0x79609d8b8f11d6) (w 0x13f45f280ef05c2 0x8c3ee8c1d011e 0x6bc09d8272811f 0x24bc154853484e7)))) (q (q (q (w 0x210429580b285bb 0x5cc3f2859305ba 0x2eec13782af033a 0x2ce300802301de) (w 0x1e9c05983890f29 0x141413940b38046 0x2f940f241738166 0x3bc17082fd09f6)) (q (w 0x5cc3ca817d0166 0x11aa059c5530046 0x3bc4f3892f0cc6 0x254059808e82e7) (w 0x9145838bee811f 0x23c3ef409583b2 0xf3c0e0408f8046 0x134c268858d0f5a))) (q (q (w 0x119c234821302be 0x17d42128657053e 0x15dc5c140b38bda 0x219428b81f908ce) (w 0x7661ad815f1572 0x17a413685f3045d 0xc340ec8399053e 0x116c1d18b29061e)) (q (w 0x1e0429486110166 0x1f742fe808f031a 0x2620ecc0ef0046 0x195c2c68219041a) (w 0x10842118b9d0c62 0xd040f989ae8133 0x1cec04480990142 0x414393813900c6))))) (q (q (q (q (w 0x30406e80df0206 0x2dc17c87610c22 0x76422b40898f02 0x184407780890166) (w 0x63401982f90a52 0x2260118781011e 0x2662f485f31521 0x1cec0468421013d)) (q (w 0x57c33b8341131a 0x27e3c0829f0536 0x1524206840b0265 0xab408a818f0602) (w 0x17cc13d8279055e 0xeb2059c5e904da 0x4e4031873b0842 0x11442278103020a))) (q (q (w 0xe1c059809f0182 0x22405b84bd10c2 0x253c0c682f901de 0x23c30880330f02) (w 0x31c2044c0230f4e 0xc0441382ad04da 0x2ce13388f6813f 0x30840f781a510f1)) (q (w 0x41c06080630aca 0x2cc39d8139101e 0xbe415980ef013e 0x18443d38089031a) (w 0x2260118761011e 0x79204fc18d011d 0x3bc0838b930672 0x8c60a80890276)))) (q (q (q (w 0x179c2b280608113 0xf9c32b40618be2 0x45609d8106816f 0x4ce0c283770a49) (w 0x25945ce838f1811 0x179c21b843506ae 0x5545308b2883b3 0x4ec32687a7129e)) (q (w 0x30414a880f026e 0x263439d81d90012 0xcc3c08c230c96 0xa140af81570046) (w 0x18441b6851d1156 0x27c0c285010ac2 0x8e044808f1892 0x1512019c6870d85))) (q (q (w 0x25ba044c38b0aca 0x12ac5f1408f81be 0x5562ef8470813f 0x26aa0ecc8950889) (w 0x12cc44441f38322 0x15d42ad85be8433 0x7cc4d982ae845f 0x9ce13780c501a6)) (q (w 0xa163d180230f49 0x17da16ec0470211 0x1e4a1a7c15b02ba 0x1c4a1c4c791051a) (w 0xfb601183e9851a 0x103e532828d16c5 0x1e420aac5d902a9 0x244221ac5ff0c02)))))) (q (q (q (q (q (w 0xbbc4e644518b92 0x1714323446385ce 0x166433545098c8a 0xe441cb451b899e) (w 0xbb45a743978b4a 0x15f42ba84968ad3 0x67c1bf8130892f 0x27b44bd86ba8263)) (q (w 0x424023860886ff 0x19fa2b5cab50206 0x17be32a86570c5e 0x5fc291803703a1) (w 0x116424884c2806f 0x43a322c61908aa 0x1422087c63305e6 0x9c4cd464d8ae6))) (q (q (w 0x4242248445008e 0x12c299464f8206 0x19463ad81070092 0x41c13a80491715) (w 0x2a8415682b118fe 0xd5c238465593b6 0x13ac56b466186aa 0x14f415746858936)) (q (w 0x80431386251026 0x1424396863f08a2 0x17f443484130d0a 0x1b0438b85828a7b) (w 0x1a4620b89c28d0b 0x1a6e14680230f89 0x29fa34fc5fb1695 0x29ba361c2b311ba)))) (q (q (q (w 0xe22364c4e309ba 0x1aea37bc7930046 0x20040fd83810dc6 0x25aa393cae515a2) (w 0xd3a399c15d02b2 0xd3e31784330c22 0x2dfa39ac82d09a9 0x1d4e072873f8612)) (q (w 0x1cca3adc253045d 0x126c28447338716 0x1d7e1ad850d08aa 0xd3a3b3c4e50799) (w 0x10ac222434f8c3a 0x1d9e26f87668edf 0x24823c2c8030889 0x147c2c7815d02ae))) (q (q (w 0x1e860ae815703ce 0x22d2019c03304b1 0x102c48247ab8966 0x15dc51147338e66) (w 0x13dc2de87110992 0x5141e5810318fe 0x740cf8749083a 0x3944bb8ba7027e)) (q (w 0x154c2c9876708e6 0xe1439987250b5e 0x11f459281ed07e2 0xfb4391834f0eea) (w 0xf2e00a8019001e 0xb3c4a084790e51 0x3042c6867f0cae 0x18c44ff874b0f7a))))) (q (q (q (q (w 0xd3c1e583cd097a 0x7b40f38b250c22 0x3c1f687230c76 0x193a0f6c0150032) (w 0x258447684f907ea 0x17fc09e80d1095a 0xf2e52f8380869f 0xf362988aa70a5d)) (q (w 0x7b60f6834f0eb1 0x1dc22c6c4b30a11 0x2e4a10cc1ed0432 0x1a9438c8687028e) (w 0x1d240b786270566 0x271401482010c7e 0x1d64255828d01aa 0xb3c14b829f0c32))) (q (q (w 0x55c0ad874d0432 0x156428280c10bf6 0x15d400a8019001e 0x119a10cc1ed0ee2) (w 0x1d744b885af976e 0xd8c23e86df0db6 0x12bc1ad85d108aa 0x1cb428b85110936)) (q (w 0x6400787130bf6 0x3b42d7467f802a 0x11f41b1875d0db6 0x1d7c2e684af145e) (w 0xa0c46d87b90a12 0x34c06287130cfe 0x15642ba821901ae 0x6400781ed0ee2)))) (q (q (q (w 0x2a2a10cc0c1002a 0x1b4c1dd8283893e 0xfac00484250ff6 0x14942b9858f079e) (w 0x18541b6875d0e4a 0x3143898b9f1892 0x640f380d701a6 0x5740ab8015001e)) (q (w 0x16be06087710bf6 0xdb429285730b19 0xa7c167877102ba 0x19fe0ab815b0c2e) (w 0x1d64255877b0f1d 0x185c14f82cf0cfe 0x8643b285af0e9a 0x5740ab815b0182))) (q (q (w 0x8660f687710bf6 0x17341ad87550c7d 0x55c25584450892 0xae43ae45af82ba) (w 0x18943a58413136e 0x18fc1f584f90b9a 0x15cc2c784b3027a 0x16bc389836d0a4a)) (q (w 0x185c3d085670e1e 0x17ec0ae815703ce 0x6400781ed0ee2 0x1d7215cc219002a) (w 0x163c1f5874b18d2 0xdb4392870f0a4a 0x79c624861505fa 0x1ca40f6815d02ae)))))))) (q (q (q (q (q (q (w 0x5400c800f0572 0x79e2fd88d882bb 0x1c3c27988cb0ad9 0x152c2b384130db6) (w 0xbc290898106ca 0x1114224842906b6 0xb642fd81571192 0x79c2bd8573118e)) (q (w 0x1ca40ae87590956 0x3c10c87650572 0x7b43b880150032 0xa7c167858c82bb) (w 0x1c4c30c815702b6 0x640078029051a 0x1d34014898f002a 0x15d4282870f188a))) (q (q (w 0x7b43b8821902ba 0x56e00a8019001e 0xcc460080e70d25 0x51c0818109008e) (w 0x5742ac85750bf6 0x6bc0f687710432 0x2f9435f42b982b6 0x13f40b582d90b1b)) (q (w 0x1ca4392885508f2 0x7340e882b30aca 0x7403682670d32 0x7b43b8815902ae) (w 0x3c0ae85590432 0x56c0d780150032 0xb6603182b90ea2 0x1416c81450205)))) (q (q (q (w 0x39c082821901ce 0x15943b440058432 0x12402581d10e12 0x18c00e869304ce) (w 0x640818105028a 0x5640ab8015001e 0x127c4d2404b835e 0x9ac40c84f70b7a)) (q (w 0x3fc34782d9083a 0x1d44002804b008e 0x1dc42ba815b0572 0x8640ae855903da) (w 0x13f40b5858c808f 0x1ca439289f310aa 0x74434682b30aca 0x1ec13380eb039a))) (q (q (w 0x11c0848145003a 0x17ec0ac81570096 0x8640ae85590aea 0x6400781ed0ee2) (w 0xae43a8815b002a 0x9bc4a64005800a 0x99c0e682b30e52 0x4240a2801d00f6)) (q (w 0xae43a880050662 0x5742ac857502b6 0x7b43b885fb0432 0x55c00a800f0032) (w 0x1e12002c76102b2 0x412007c5fb01a2 0x152439240158092 0xac42c88593031e))))) (q (q (q (q (w 0xd6423d80e516fe 0x66002835706aa 0x2cdc023c61f0e49 0x139c23d404b8032) (w 0x2441728a7081ff 0x11c40a983ac82af 0x195407280fe82a7 0x93c30e835706aa)) (q (w 0x566002813b0652 0x27a41b28a6b136d 0x1c4c63f890d09f2 0x1884360847d0dba) (w 0x17ec339888702ae 0x4ec31d84b30d02 0xefc1e18321173a 0xc0c18383010792))) (q (q (w 0x139c23d866101ca 0x1874002835706aa 0x154c392415782b2 0x93c102893d0b7e) (w 0x1a3435f809103f2 0x41c0c78049018e 0xd641578c7f15f6 0x1c4a048c00506aa)) (q (w 0x9e42c8809108fa 0x184c2fb867904da 0x3940ab871d0c5e 0xc0c273847b0cc2) (w 0xd5c1aa8359060e 0xf0c5ce861d0276 0xc0400283c9077e 0x11f4330409182b2)))) (q (q (q (w 0x1c4a0acc0050c3a 0x4ec0ac815b8ffa 0x56a0acc0910e52 0x1164389415b8c22) (w 0x56c08180c101ae 0xd4c072815908de 0x1c74002813b06ae 0x3fc048872902ae)) (q (w 0x1874002835706aa 0x22045288b7e8123 0x241c5ce40ff8b26 0xe020abc4c50cd6) (w 0x1afc29786e507f2 0x22044088a570b96 0x187c39285530b26 0x394075815708f6))) (q (q (w 0xca412782450caa 0xf0c1aa83c90612 0x117c0028357077e 0x24604887210276) (w 0xf641e685d10885 0x7fc35f8b6d0dca 0xc3c18685bd1066 0x55e2ff85930aa6)) (q (w 0x13bc0acc0d10c9d 0x1c9422f8157082e 0x1c4c2ff84cf0992 0x216a0adc61f08fa) (w 0x12a42de883303fe 0x11f4389815b09d6 0xc3c18684c9099e 0x187c39285530b26)))))) (q (q (q (q (w 0xefc1e483c3173a 0xfe4381415b800a 0x104438885bd0ec6 0xd4c1d883ad0ace) (w 0x164c2a9800506aa 0x41c09c801c82bb 0x1c3c0ae806300f6 0x11cc0728553027e)) (q (w 0x576262800506aa 0x56c0ae84c91739 0x141df83c90786 0x187c392830f061a) (w 0x514362825882b7 0x104c50b86b71066 0x20dc38887030af2 0x141a983590ae6))) (q (q (w 0xf2a0aec70f0aa6 0x5742de8801082e 0x172c314852f173a 0x7ac1328939033e) (w 0xc342ec809108be 0x1c942c98553061e 0xf0c1e4815b0c3e 0x1c4a0adc005077e)) (q (w 0x8dc2d941ed81a2 0x15940fcc5450a7e 0xd541e1865b02b6 0x1c3a10cc359000a) (w 0x158438882190a32 0xf0c32d815b03f2 0x8661ac800506aa 0x117c01485650e1d)))) (q (q (w 0x7e42b082190e52 0x56c1ac83550cb6 0xf0c5ce80050786 0x86600283bf0792) (w 0xf6c26781ff16d9 0x23042de88330902 0x5142c985531032 0x24c400e82b9883a)) (q (w 0x1c9404882a50566 0xefc1e18b9d0432 0x11ea16cc0050792 0xf2e09f80e509d2) (w 0x140ad835706aa 0x1c9416c870f0aaa 0x2d98432 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163),(3,1040433780048076967),(4,1031445275242807444),(5,216055242866692),(7,68725651447868),(8,119860593524869),(10,21441953300487),(11,119860593524871),(12,609133602644153258086407069758),(13,119860593524883),(14,657604719426961424),(17,16980287575),(20,1026920227353051177),(24,62871669684270893737582734),(25,19344953156848290564997136),(27,604184865318429918686031954053),(28,35738154770464),(31,7342691439533838475398),(35,9113659926605745651814),(37,549710362592565952822899613758),(38,122060287959175),(40,468430992672219143),(43,1475834110285635960836),(46,9076798002144061571207),(48,127007754363015),(55,572014334193483838),(58,572025879535558743),(68,9076838540038265708710),(71,8449568153646822473861),(72,968354193227153473),(73,604186074354943536044875063464),(74,2576173062042802330728555782610991),(75,53330676514857),(76,8560329690578819547270),(79,563017030140862524),(85,27203708975711765798461486),(86,369309464572100627),(87,98966181159044),(89,7121298999747529744529),(90,9408979015304142626978),(91,76473782561661419192361148),(94,6241558561),(95,9113637413006729183379),(108,32987496529925),(120,572018181410177046),(121,47832111587335),(124,30829748429675369062522886),(125,8389304373),(127,7969961822622585774142),(128,47830232276999),(133,68726255534148),(135,9334921800491271078035),(138,4362256392),(144,1031430430090764457),(146,1842020079101992969),(148,663563669154990303189846409232),(150,9445602263833278292031),(152,6912925703),(153,73753182891143744342892677),(159,572014334193246230),(164,76473782561597640269111313),(166,73753035317191154398240964),(167,224306882396192),(168,17531343052985563626119172),(169,4990007617582793537187543876640800),(170,1103503968993730758),(171,2576121063120469584603971437838399),(172,4280059003000813355040),(173,74659102118754268379865151),(174,182595814245245299924860533131941766168456723255640104),(183,10773132750418941878276),(184,10773348923201055662084),(185,572014334193623110),(187,73752924623204367514050724),(192,495453140528414761),(195,810742502202318980),(196,9076870068535266394199),(197,1026919682362613892),(198,139103724535895),(201,3837386664484639416356),(204,27112513568),(208,10847144907794660253702),(212,6510272553),(213,95668787273862),(214,126455716831366),(216,53332421566496),(224,3763541157889266212870),(225,563013732344225877),(226,1819524072808611872),(227,405366852517634080),(228,1112492474403037348),(229,38085258954455229361668140),(236,4280059002999605207060),(238,15906668685),(240,42540427933790804335859852463794749600),(241,220455974060076),(242,35737215090694),(243,563009333223923732),(245,572014334193680422),(246,954843394345041941),(248,1148557009174118593),(249,2140020493476518051844),(250,53332488618049),(251,102266259734690),(252,76775866388575340004491462),(257,314471832885980515282333261846),(259,563013732344258651),(260,574473998380395573308752715798),(263,851279296895164548),(264,9664462881),(267,468430992874070095),(268,69823398840295751681040447),(270,57179973738535),(274,3355828239),(276,990910679573176468),(279,563010433339228201),(280,968371786755506323),(282,9076838537839242788999),(285,8389402704),(288,222105711222816),(292,35737148137504),(294,35738154803217),(305,563000534513369133),(306,572014334193680425),(308,1842020081048010756),(309,563003284902903825),(313,14646976032443782733845),(319,12081062043),(321,563013732344275035),(322,1139528366354497600),(326,712789),(327,9335047913926496256052),(329,436898647113211936),(331,846777897163456660),(336,1747442840008957956),(338,981897982156210240),(339,468430992672415785),(348,572013784034959377),(353,4058752127208572772435),(356,864796144500637868),(357,69827176046639),(364,633890286555297940971084308543),(366,17593729712135),(368,57181517570055),(378,222105711263776),(381,35062686146509019644428293),(382,1031448573777354916),(383,626460531658893266771336511633),(386,468430992672546863),(389,65289300052602024003633172),(394,1148524020670759074),(396,5131964675349653641390788703420561),(398,140200551743650),(406,8389402718),(408,4280131071041754701829),(409,9408979022453853921468),(411,53332018855953),(412,5838544903),(414,56080931921960),(418,287229897544357175335179042820),(423,794709),(424,4685972933314735030276),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,4280027476154086752261),(444,125359158239381),(447,119688268350334854356123680),(452,117661972725812),(457,10134233141),(458,56629010014249),(459,9408884439714182652111),(461,53332622876752),(463,11207688245),(477,224306412503116),(479,923326993851793540),(480,6510272565),(481,932334193106534532),(483,250091091644622525645348741157),(484,986377388634980484),(485,609131486839735675078709141545),(486,98531513050719486512644174),(494,563003285440167968),(495,1076480171736342663),(500,954843394345042007),(502,1139490979067232343),(509,51683154124822),(511,522471438348165179),(515,9076770979996205965462),(519,981902380739707084),(522,436900846203306001),(531,53332018872340),(536,14351972260597132320786),(538,14228553845),(548,50583239688212),(552,68726725247027),(554,990910679573102740),(558,4161183766),(561,567522276753776686),(569,999917878962077846),(572,4026966036),(579,14757823148216879308818),(582,4612109407376003186714),(587,2535588435491015443722943890341894),(602,68725181653069),(620,572025879938302012),(621,12913288357382778961998),(624,35736879628309),(639,213861857525859),(641,15436906723),(643,4280113054993776877613),(644,68726725247036),(653,69825498570814),(656,1062977070777794724),(659,2576113625202888476894500503994372),(667,53330676514864),(668,1342316552),(669,9076798001593970114583),(670,2720980867366440665707662413646997078906904598),(673,1071984270166769830),(675,4026966052),(680,4058770141607484596265),(689,1099005318040723589),(692,1024053),(693,3726656680789526446100),(694,57180980633648),(695,4362584081),(696,468412297619251205),(708,16040902799),(711,138554371571884),(719,572024229798355023),(721,4279883343371408932869),(726,139654017630414),(728,131407076245678),(729,139654017433774),(752,56628070391816),(754,1112516666678870180),(759,9335151509363249119420),(772,30528771529027799841030148),(790,14499708363666732302394),(798,309522188570411273565680205885),(802,76170296588540364503556244),(804,9076798001594171539654),(806,130300517253180),(807,35062243352582663004487700),(808,3837386693625120030727),(810,292768063592595478),(812,46733271195701),(814,1000293939417504606236000796722),(816,609133602681357510002217107588),(823,69825095983126),(824,9445881522749001294014),(826,1153061708313116862),(827,125355601207437),(833,213856219611140),(834,37480722248663321169739820),(835,213858904293420),(836,77380661434362020106969276),(837,9335097462319832473769),(838,222652312633348),(839,224851335888900),(840,495453140394188877),(841,1475820599486753849348),(843,29319956398883712733855748),(845,16979329111),(846,3318029),(847,562985691106394148),(848,3318031),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,3285287),(859,216057927548972),(860,213861052039244),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(865,73751596254952032952402068),(868,9408843898519966613556),(874,4280086028997496553522),(876,2761029),(877,3252549),(878,3318085),(881,3252551),(882,3318087),(883,3763487110841554223108),(884,220458121805900),(885,222657145061452),(886,217709342736460),(887,14942268070955837972498),(888,14757800630218742456338),(889,15052948535398095282194),(890,4612235521360984342605),(891,139102583685172),(892,3318097),(894,224307217989731),(895,216060880781411),(896,2662693),(897,4021845121114304888878),(899,3318111),(902,3187055),(903,756685010740740136),(904,1026900988382969956),(905,954843394345042004),(906,1643868844672458756),(910,1134987379439861884),(912,1143994578694602878),(914,1035908187637710950),(915,172882718392533380575669655389389560594438),(916,810728206269186100),(917,16913375373),(918,4612172464368527310884),(922,3542202753600629358668),(926,8523227183),(927,69826370871318),(928,572025878461669447),(931,1148557008569901229),(933,125908847091925),(935,60480052568102),(937,83021651624001),(939,68725987065941),(941,563010433339367465),(945,69825901404230),(949,59380540940324),(950,572025877991931983),(951,522468140014272531),(953,563013732343971899),(963,495453138984509485),(967,563000536661000252),(973,22541464928263),(981,69827377856609),(982,3837314625581896466439),(985,36876517606787136805552167),(986,604183654732200676539210301577),(988,68727664844860),(989,9445881522747256512685),(990,77380587633871626778149068),(991,261234070107906052),(992,15302557813),(997,722988418703555085364703068164),(1003,3689691127350883926025),(1008,5922721126019523290836145675747332),(1012,37935298805765),(1018,468396903785209861),(1019,468400752277233669),(1022,46732801212438),(1023,69827377741886),(1024,59380607868999),(1026,1040424431178752087),(1027,8523332619641111781512),(1028,5704745013),(1029,9408812373322977894598),(1030,69825297104934),(1031,5838733332),(1034,51682885394454),(1035,9445881522748330311893),(1036,6510313489),(1037,9408839395470833500310),(1038,69827377725500),(1040,247613700556247612207537471494),(1042,532533),(1043,106115691282594),(1044,495453140528439366),(1045,9408979022452780179644),(1047,1148557007965921461),(1048,65288635762665729982890036),(1049,60480052396080),(1050,9445881521099733975233),(1052,9076843046387410722982),(1053,1040450275608510614),(1054,69827377872990),(1055,5704687652),(1056,572017632124526614),(1057,6510256196),(1058,1139529467276443853),(1059,69827377872958),(1061,8523595835),(1062,69827377799228),(1063,69827176415297),(1064,1112492474403037332),(1065,869296994543542434),(1066,3557064724),(1068,139104663273524),(1069,3320765255823988736044),(1070,9002970478057333629075),(1071,968383332164452484),(1072,1139532216055480416),(1073,46732801130504),(1075,38385534833790349327089670),(1076,563007134804615245),(1077,1035926878865449012),(1079,563007134804353069),(1080,68725181661204),(1081,1108004270019068039),(1082,69823350833184),(1083,4280113056093489889316),(1084,70124818818631641123307656),(1085,9076770979995400183955),(1086,69825498669118),(1087,9335052421375286984858),(1088,69825901346878),(1089,1044961022799683748),(1090,16913244367),(1092,68726255484988),(1093,74357940935342691024781490),(1094,69823350849574),(1095,4362567697),(1096,8560320698775009263749),(1097,563013728652902436),(1099,9445881522749001547998),(1101,1548341),(1102,76171329691790631067287748),(1103,1139514621721690274),(1104,63775701377060),(1105,563017031416119393),(1106,37783211994028203464687652),(1108,55528894308372),(1109,9335151507164830122189),(1110,76473634987712128386293907),(1111,4161183782),(1112,5213205735924504865742813250887762),(1113,810742502202318997),(1114,69827377856604),(1115,522471988305362964),(1116,42041825443638678169279933591151755396),(1117,5838979110),(1118,69825498636358),(1119,563017031415726125),(1121,114905475416096),(1122,218254266122244),(1124,414377898519330836),(1125,217707195015209),(1126,53329065590801),(1127,10133700628),(1129,81919790981188),(1131,31131979875570177766735876),(1133,4612172464368527114300),(1134,869298644079460514),(1135,1837521980522930254),(1137,2147647507),(1138,76473634987712128721838227),(1139,9002839869819446468756),(1140,46732801359908),(1141,27179261958),(1142,53332622876704),(1143,6510329948),(1144,9408965512754617868478),(1145,122602056810528),(1146,2147549191),(1149,10134659104),(1151,963876433934598160),(1152,3557081110),(1153,9194176534),(1154,127008492937429),(1158,68727664844892),(1159,29139205685253),(1161,29139205799955),(1163,9371909852130196578344),(1164,68727664451629),(1165,4649007398023202455628),(1166,1837537373954228256),(1169,252569087675446006927650267140),(1170,9003056068993060470893),(1172,8389140528),(1174,98967322140813),(1177,6308945939),(1178,7859141737249454235781),(1179,636364051456599911014700556424),(1180,69827176489054),(1181,4612176960270029504558),(1183,56631627259945),(1184,869298644079460476),(1186,69827377668156),(1187,9445602263833815302289),(1188,6789217052029918945372),(1189,1157565308946088000),(1190,454892702778163205),(1192,125356406022196),(1193,563007134804508708),(1194,29140078370836),(1195,139653278580841),(1196,9076843046387409543207),(1197,1076417492459208774),(1198,563013731203326020),(1199,8523726907),(1200,6510190624),(1201,16913170549),(1203,69827377815646),(1204,1022420481855627428),(1210,522470889196527684),(1211,1071978770998018193),(1213,563013731270271035),(1214,14228299911),(1215,1139516821281816738),(1216,3689754181594427990020),(1217,4612176960270029594628),(1218,138553766936681),(1219,125358553505876),(1220,16913301621),(1221,15302295669),(1222,57177356402705),(1223,10000015447),(1224,1824005679048892420),(1225,9408965512753074126959),(1226,7969930302377627287687),(1227,6493974569610130817105),(1228,9002857885867424759941),(1229,3136320334185749331972),(1230,6174711876),(1231,9445872504003733717197),(1232,53332488593440),(1233,130307430523045),(1235,752191854459879465),(1236,9445881522749001416894),(1238,5704515606),(1239,869296994543485073),(1240,68727262117947),(1241,26642407428),(1243,224306882363473),(1244,9076838537839242789014),(1245,3689691126247949647876),(1246,572007736318550042),(1247,2147663891),(1248,9408965508355497582782),(1251,3099395315889445421062),(1252,2751725573),(1253,225206922155048969),(1254,4648867771589669011500),(1255,37480722248671019093557292),(1256,56628405936150),(1257,3837206520499141869576),(1258,1148536666665402575),(1259,69825498669088),(1260,486445939729899561),(1261,507923),(1262,572010485097603104),(1263,1153060606586691772),(1264,140204712845505),(1265,3288719382),(1267,5839044670),(1268,53332018831392),(1269,27491079413798),(1270,4612208486566060204064),(1271,5839044627),(1272,53332488609824),(1273,563013732343963701),(1274,5838635016),(1279,1139531666433941652),(1280,628942453377793197023903367204),(1281,12027628455864977121286),(1282,486445940736655439),(1283,1108007568553975958),(1284,37783211994028203464949828),(1285,1026940575633997924),(1286,3837386693622905561120),(1287,46731995906053),(1288,932333093527847048),(1289,3099395315890183536646),(1291,3837386691975785865248),(1292,1459212464192790532),(1293,1135029716073300092),(1294,4280131071041889673284),(1295,9445881522748330090677),(1296,4280113054993441464356),(1297,3320765255821505380356),(1298,8043748802220791185540),(1300,950348591616016389),(1301,58337681405932864185581713),(1302,69825297129531),(1303,418872699906048006),(1304,134702322122836),(1305,46730720731144),(1306,4649011904371877331020),(1307,9003002018100078477460),(1308,105016044560416),(1309,572024229395554336),(1310,7859209291242790887558),(1311,108312969494662),(1312,2751725575),(1313,633901773896676362166604251298),(1314,66498779337645340180627590),(1315,468429889805295621),(1316,127008023158934),(1317,1044962115666583639),(1318,76170185763930494244798588),(1319,972895730300797023),(1320,972895730300346391),(1321,10773389486384832880644),(1322,3837215527698396610568),(1323,69826370846779),(1324,76171329628733088586154132),(1325,906210193905181372408134221865),(1326,1148538315932745878),(1330,981902380337037398),(1331,9408843900169905340502),(1332,7969952820926124441736),(1333,522468140417458244),(1334,69825297129494),(1335,981897982156111924),(1336,222105711403052),(1337,5838782483),(1338,3837138962656239214599),(1339,1824027674583752780),(1340,1783495277937418316),(1341,1004420928631717972),(1342,906210193905181372407999758382),(1343,73751411801025943365296276),(1344,9076798001593969074199),(1345,70126220933327874010955926),(1346,77379074744119415330734096),(1347,13503584176538181550119),(1348,118211795656837),(1350,1135026966690889852),(1351,1108004270019068111),(1352,74357498236005667501834374),(1353,26297199087456973920190468),(1354,77380661420849021262217422),(1355,972890232742617221),(1358,6308945958),(1359,8389304402),(1360,292768063793922070),(1361,53332488618001),(1362,3837377684775725506565),(1365,56628204453895),(1366,31131979902594524645572612),(1367,468430992672694351),(1368,7674638256168252850309),(1369,1148538315999994054),(1370,55531511914501),(1371,563013732008763428),(1372,959375034069352613),(1373,53332622876737),(1375,563007134804508732),(1377,53330676531248),(1379,2353007129840065493153653249900565),(1380,118761685311583),(1381,1044942874816946247),(1382,4612208493165546012708),(1383,604183654732200676539210301572),(1384,69826236964912),(1385,9003002020299101733012),(1386,8523368653935823323305),(1388,7859128219301800099880),(1389,47834259169287),(1391,69825297277007),(1393,981897982156013608),(1394,522476937315917860),(1395,563003285842878496),(1396,522469789684899860),(1397,53332421533776),(1398,5839142982),(1399,9003002018649834406021),(1400,6509740052),(1401,6510313552),(1402,73751743860435318383739014),(1403,3557031958),(1404,6509994006),(1405,53330676203540),(1406,5704785973),(1408,1148545463832297679),(1409,53330676531260),(1410,1071984270166999255),(1412,468400752277372945),(1413,554006529867948068),(1415,307042379040186887255003611212),(1416,68727261798450),(1417,70125593703468927250366550),(1418,1062977070777933988),(1419,9002984002601856114836),(1420,572025878663061569),(1421,130307430326444),(1422,628947897455209185317934907527),(1424,1135006070466060309),(1426,139102651064525),(1427,6510329873),(1428,1044962115666501694),(1429,9002997515050206584980),(1430,118761685901447),(1431,14831853662),(1432,999917329072046230),(1433,4612208486565724725284),(1434,8389140542),(1435,69827377815614),(1436,218255205761028),(1437,53329065574417),(1438,2353017036080758040749745209983012),(1440,1148544912465641617),(1441,562985691710447648),(1442,563017031415767085),(1443,138554371571901),(1444,495453138984640553),(1447,491573),(1448,1062977070777794597),(1450,69825498456112),(1452,1108005919353659542),(1453,6494042131851214160008),(1454,7674714826158011154568),(1455,7969952820925654245509),(1456,51682885287958),(1458,8523358249),(1459,9002857887516893552804),(1460,69826371084375),(1461,1837528577726980174),(1462,4685878361574743728172),(1464,7852245014),(1465,51682885484566),(1466,6308945982),(1467,6087948021261535060066),(1468,30829305680793252013326340),(1469,563017029805056045),(1470,47834259144711),(1471,69826370846742),(1472,8744801638765108428936),(1475,68725987065921),(1476,1026938924687958057),(1477,2140029502323630850052),(1478,8412679160296561352741),(1479,4362256404),(1480,563007134804705316),(1481,4362461216),(1482,563017031416119361),(1483,10847144917140509089798),(1484,9335097462319832539309),(1486,119860593524832),(1487,125908511531156),(1488,1837514832556367876),(1490,8449478080004202184840),(1491,495453140527923222),(1492,495453140527947798),(1493,287230804238721886306389311532),(1495,572024230133956687),(1496,105565801316527),(1497,130857387729111),(1498,8560329705974398263431),(1499,1783478785128718412),(1500,5838979122),(1501,5838979125),(1502,224855832305670),(1503,495453140528185385),(1505,69827176153135),(1507,51131384594440),(1509,51682885386247),(1510,572016533283668015),(1512,1476534280),(1513,287232315654304869769733062732),(1514,8449545643346273575048),(1515,10773348945741916471300),(1516,468400752277356551),(1517,8818579617206003564698),(1518,29319956398883712532529156),(1519,572024230133956655),(1520,495455339618344997),(1521,68727664771132),(1522,57181517660207),(1523,59380607868976),(1525,122610379292876),(1526,9335165016312028504233),(1528,47831507533831),(1529,631424986976103888759909777558),(1530,97314161885264),(1531,4648867771589668995111),(1532,38083524784862568810643478),(1533,38085775292144261253210158),(1534,31133160660864922755940356),(1535,837764099563724943),(1536,486445940870750225),(1538,9408979014204631015586),(1539,5192928284428645743144262272819362),(1541,1044961022799421573),(1542,74357498236005667501695111),(1544,139649252049001),(1546,15301681248),(1547,98967321649204),(1549,522464291522715668),(1550,15436906601),(1551,9224358429639392583858),(1554,1031444175731146949),(1555,3689713644246086500356),(1556,1144040764491153513),(1558,69822545518633),(1560,126455917649972),(1561,802220207995458438321811324932),(1562,4095636601008636354566),(1563,62871669742819887916654734),(1564,9335047913926496157736),(1566,77078356151939224357576866),(1567,8117540287062857785477),(1568,495453139051847728),(1569,1751961282170798124),(1570,486444288650321940),(1571,3763563672035219521540),(1572,127008962683044),(1573,869283245211328532),(1575,222105711386670),(1577,12080021537),(1578,459414994304696340),(1579,7674566190327542120583),(1581,9445881522749001294017),(1582,55528894382085),(1583,633901773896676366566530130124),(1584,33551012259561783586816039),(1585,1139531116745236676),(1587,6510272532),(1589,105009669398550),(1591,53332152754193),(1598,56630687875113),(1599,2147663877),(1600,6509740037),(1601,6509740040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c262853b027d 0x18cc51582b31272 0xae433e801d05f2 0xa941ab83550aa6) (w 0x56c180865b0122 0xf0c5ce82190e4a 0xb6400283c9077e 0xd5c1ac85f70c42)) (q (w 0x1c3a1edc00502b6 0x7451582b30796 0x19f42a982b905f2 0xd5416c83db04f2) (w 0x196c04882a506ae 0x864392815b0602 0xf241df83c3173a 0x188c48642d9800a))) (q (q (w 0x1c7438884ab0797 0x186430986170e26 0xf0c1e48b9d05b2 0x2db216cc005077e) (w 0x1bd42cf83db8992 0x164c3118919107a 0x1c942a982d90e52 0x1b8c1e6446f8432)) (q (w 0x24e42cf8a7909d3 0x864392859308be 0x111c28687268a33 0x173c2e682c70516) (w 0x35c18280530a32 0x13f43a787630d22 0x183c30887110e26 0x117c2a9846f0e3a)))) (q (q (q (w 0x1ca410c87250b26 0x1bb2182c5f905b2 0xc145ce446f89d2 0x141df83c90786) (w 0x13bc2768156860b 0x133c23e87130ffa 0xb64394845f0992 0xf0c5ce82190e4a)) (q (w 0x11ec07283c9077e 0x56c330835706aa 0x13c42224157800a 0x1c4c06785bd0ffa) (w 0x24409f847d02ba 0xf0c5ce83050b26 0x11ec07283c9077e 0x56c330835706aa))) (q (q (w 0x172c0f58223000a 0x24e431482c70b9a 0xb64394860102ae 0x55e10c87250aa6) (w 0x1c9c2088bd51415 0x1c3c03d815d0b7a 0xae4154813f003a 0xb1c314852f00a6)) (q (w 0x7ac49c82230b96 0x154c5ce8157098a 0xd541a983c90c02 0x117c00283bf0786) (w 0x86439285930122 0x55e18282d90e52 0x2e720adc55504c9 0x1c7440e82198966))))) (q (q (q (q (w 0x24415282cf05f2 0x141df83c90786 0x156444e8a0a8573 0x185c50542d98a96) (w 0x6216cc55905b2 0x12a182c7250c3e 0x55c38e87ff098a 0x13142c983048097)) (q (w 0xc160ab86690cce 0x1c440af870315c9 0x1c3c1598bed0392 0xaac392819d032e) (w 0xa9426280190c3e 0x146c02582b90122 0x18ac2e7815710fa 0xefc5ce83050b8a))) (q (q (w 0x12e00283c90786 0x187c2a4818f1019 0x220433587250b22 0x55c1aa83590096) (w 0x7e4392404b800a 0xd541ac854b0aa6 0x154c02380050786 0x39459840478cb6)) (q (w 0xd5433385cf055a 0x142c98881098a 0x7260ab861f0e4a 0x35c410815d0e4d) (w 0x1764048845f13b6 0x18a42e685c514ae 0x172c2978be5072a 0x12c39488af033e)))) (q (q (q (w 0x11c2c986670b9e 0x1c4c0ab861f0e4a 0xf241e18b9d0392 0x1522023c005077e) (w 0x1ca43928591073e 0x131402588810cd6 0x55c023835506b2 0x55c0238019000a)) (q (w 0x41c03181528033 0x1c82023c47701ca 0x1924025c01909ce 0x1874002835706aa) (w 0x40c0f680190e42 0xd54025847b01ca 0x1c8430e800506ae 0xefc5ce813d0032))) (q (q (w 0x6600283c90786 0x1152025c3ed0e39 0x3112048c4c301c2 0x24438941538aea) (w 0xd4c14083ed051a 0xefc1e1801914ca 0x1c92048c0050792 0x23142b086bb054e)) (q (w 0x34c06287ad113a 0xa2c2e585cd1416 0x114431f872d04c6 0xd4c1ac849b089a) (w 0x27cc048828d0e26 0x29941f6871d0abe 0xf241df83c30032 0x271a048c601000a)))))) (q (q (q (q (q (w 0xf5c06285d10f5a 0x254c0a9872d0a22 0xd5c04880090e22 0xa3438983ed0e3a) (w 0x18042af801914ca 0x141df83c30792 0x282c26180088123 0xfb41ab816702a7)) (q (w 0x64532828d0e26 0x141e483bf0786 0x2442ba815282bb 0xfb438e835702ba) (w 0x64532828d0e26 0x141df83c30792 0x2272048c28101c2 0xd6430a856707da))) (q (q (w 0x1944074869282a7 0x57627e81090206 0x9440b3c4cb10b5 0x170c27b849f048e) (w 0x51420e881904d6 0x12bc24f81668393 0x170c27c84f70442 0x3140ae41678b7a)) (q (w 0x194417d8a130d26 0x201c39284fd143a 0xd541a98411082e 0x27cc0e4801d00f6) (w 0xfb438e85750c16 0xf2400c8a650ab2 0x1c3c00283bf0786 0x21bc0b3415d8122)))) (q (q (q (w 0x15644f9815d0b86 0x29941f6871d0aea 0xf241df83c30032 0x2c2a0aec60b000a) (w 0x182c48c82eb02d6 0x2e7409e815c82cf 0x141df83c30792 0xd4c0a98711087e)) (q (w 0xf0c1e4801914ca 0x2443878005077e 0xefc1e48019081e 0x2ca048c0050786) (w 0x310c35241538636 0x10440b782ad0b7a 0x42c1d7802f01de 0x114416082010b96))) (q (q (w 0x15d43968509121a 0x6bc1aa889d0e22 0x206400e807b0c32 0xa343898b9d0966) (w 0xd4c048872905b2 0x29941f6871d06b2 0xefc1e183c90032 0x2f94343401d800a)) (q (w 0xbc283816f0d4a 0x287427e85090c4e 0x1c942ba872d121a 0x742b385650e22) (w 0x17ec0d78b9d0966 0xd4c1f682d90e3a 0xf0c00c8a6506b2 0x1ca400283c9077e))))) (q (q (q (q (w 0x4e4407401d8122 0x11442cb893a82bb 0xabc5d384c704ea 0x31f40778a9d06fa) (w 0x15843928197173a 0x1c3c31d8359113a 0xefc00c8a65003a 0x141e483530786)) (q (w 0x3bc29e8af282df 0x5bc3888575131e 0x29941468713173a 0xd4c1e183bf0032) (w 0xf2410c80050792 0x12c00283bf0786 0xf0c1e4801914ca 0xfa2025c005077e))) (q (q (w 0x64532804b0c32 0x141e483bf0786 0x1c3c2af80910e52 0x173c5f14019803a) (w 0xbbc5ef885a803b 0x1ee425d84a705b6 0x10b410384648097 0x5be2e684688123)) (q (w 0x22720e4c61915a5 0x7b61d5814d829a 0xf8c0c38035075d 0x86644e851d0426) (w 0x1b0449d82ef0c81 0x17ac1f280b68443 0x2ebc02540b78bba 0x12e2ba8623116a)))) (q (q (q (w 0x2c18180a70559 0x1c462b40a78d6e 0xa2e25784f884c7 0x1c82152c041187d) (w 0x1a7a15cc0f501ee 0x255c56642c184de 0x40a16cc7f90fda 0xbae09e830b14a2)) (q (w 0xbaa17dc0c110a9 0x3743908305871a 0x57c3f282fb0f3e 0xf4060836d08fa) (w 0x11ca17dc7cf173e 0x2a42185c4090816 0xbb45994355981a 0x117c014818a86b3))) (q (q (w 0x1fe20c5c2fb0f16 0x116424d861106b2 0x104219815f054a 0x4f40844359807a) (w 0x1e7c23e8358872b 0x1fb42fe818b1712 0x1f943e782fb0f16 0x1fcc61488768317)) (q (w 0x17f4219815f1076 0x10415c835b0fda 0xd663e782fb08fa 0x126c3088b910ff1) (w 0xf4152839f88b2 0x116201ec43302be 0x7e439085dd10f6 0x2b541d8840300e6))))))) (q (q (q (q (q (q (w 0x187c1c589050aca 0xe7c22a42a58866 0x17f455b87f8873f 0x1f9451282ea877f) (w 0x3041df8c63108a 0xf415287f3073e 0x1fb4219815f0eea 0xbec0c5835912ae)) (q (w 0xc444ed403d8f9e 0x11f401e418b8d96 0x7fc195403d8f9e 0xc0422e42a5840a) (w 0xd6631c8c1e85f7 0x40c09c80b30e89 0xefc5bc439f8566 0xd1c09b8c7f0186))) (q (q (w 0x9b410d825b055e 0xe7c060829b14fe 0x1f6c077802302be 0x5f43f681af007a) (w 0x186442e8721008a 0x209c0bd87cf0566 0x271a1cfc1750eea 0x17ec16c43bf87b2)) (q (w 0x5f41cf82cf0ff2 0xf43ed87cf0046 0x88c5fd42d982be 0x9bc5dd82af1142) (w 0x17ec0af82d90f3e 0xc843e780230ff2 0xb6601e87db01de 0xe7e1c78071075d)))) (q (q (q (w 0x14221e1c3f90381 0x26c435f43c98236 0x92c0ca88eb023a 0x27d40df81bb13c6) (w 0x3bc3fc85fb020e 0x57c608878b0046 0x232c53988c487d3 0x15f428443ed836a)) (q (w 0x62c0f9440f85de 0x6e40c8840f0d6e 0x1a403289b107da 0x30441f487e50966) (w 0x57c19082d90f16 0x1f3c01187f90bf6 0x7920c5c03d0fb6 0x51c27042d99726))) (q (q (w 0x2e3c3f2818b0f62 0x1f6c077818b0f62 0x5f450043e9807a 0x2284320879f0b96) (w 0x2df41e143ed82be 0x1734242816f08ce 0x142c284864107ae 0x19042e5851482df)) (q (w 0x2e5c19c81148787 0xc0c15786b70d5e 0x45607782ad060e 0xb942c0816f0785) (w 0x153c07785fb022a 0xf0e09e8aa082df 0x1fe42fd85cf1729 0xf43ed87cf0046))))) (q (q (q (q (w 0x1fe2226c18b0f62 0xf0a228c7b105ce 0x12043608a35060e 0x15fc2288be316d6) (w 0x11a41fc844d0b02 0x173c2ea8275102a 0x5f43f680ef02de 0x62c3d882c10f3e)) (q (w 0x1f6c3e780230ff2 0xfa43c5815f007a 0x5f42ba87ec82df 0x62c3d882c10f3e) (w 0xf43ed80230ff2 0x1f3c1f4878b02be 0x1dac17281148787 0x1fb42fd83c307da))) (q (q (w 0x1ec4160879f02fa 0x1f3c01187f90316 0x1e2c0af803d0fb6 0x113208ac16f07d2) (w 0x5f43f681150aea 0xfa43c582c10f3e 0x1f3c01187f902be 0x62c3d8803d0fb6)) (q (w 0x4565fc82ac807b 0x2a4a0b7c5cb0c79 0x144c2eb8169085e 0x12ac25a84f88317) (w 0xf0e53b86be8583 0xe5603180c10729 0xfa651283850021 0x22439488e5000d)))) (q (q (q (w 0x158c5da861f0d16 0x305c618860f0a02 0x29ba003c54b12a2 0x226247840307c2) (w 0x3bc54e895908d5 0x29e4314893887db 0x100e37086e30d7a 0x11364f48a1708dd)) (q (w 0x382228c4e90d75 0xadc1a3446f801a 0x2b440fd8ae4890b 0x1e620fdc5fd0af2) (w 0x123e1bd838b0ec6 0x20c225ac27503e5 0x95458444e181ca 0x142e1bd8bbe89d3))) (q (q (w 0x1cc228ac4030799 0xfd40ac4519828a 0x2241d5415987ba 0x1d2c61889050716) (w 0x2264a8854b06da 0x22229dc5730f55 0x1b2440d408988fa 0x152614687908a7b)) (q (w 0x2bca1d0c3a108a9 0x16063ca849b0822 0x1e322c6c3e10985 0x2f6c33c45af83ea) (w 0x7d22fcc61d0636 0x13f408541f58822 0x3e25c800e8c17 0x4ec327463985ce)))))) (q (q (q (q (q (w 0x144555463d81a2 0x34409e88ce80a3 0x137c2728a6e8c83 0x198607a87288c93) (w 0x22c2003c0070ded 0x2602334c5d109f6 0x2bca220c4410fd2 0x19fe2088795095a)) (q (w 0x108439883370f29 0x1d2c3c8841114de 0x1e42345c6f70b02 0x1bdc2c0874b0cfe) (w 0x16445d9886a8b03 0x187460286708cff 0x199c4d7812c8d33 0x1d3432986210c66))) (q (q (w 0x4b63c6874d05fe 0x27a44ee8251139d 0x10740a285c10b7a 0x19fc096873104a3) (w 0x14143a686990f3e 0x1c3c887950b02 0x1e3431d86f70e96 0x94217fc3f10c1e)) (q (w 0x1bdc33f8505000e 0x3dc51f42518c76 0x11ec28e851f01ea 0x195c2f185eb0bda) (w 0x39448146338c1e 0x209c11f81350142 0x18cc2b985870b7e 0x19240a5808d0632)))) (q (q (q (w 0x1cc433f86f70e9a 0xbfc33d879f04a2 0x1e343ca800707e2 0x160437b874b0f22) (w 0x3d407b81568ca7 0x8fc09a866b1562 0x16f42df882709de 0x23431985730b0e)) (q (w 0x194c09b83190c92 0x1e7c33f82510e62 0xfa41f882ff0cf6 0x1e542c0874d14de) (w 0x1bdc3a580070f22 0x1ec43c408d8f1a 0x164c2988083031e 0x5e43cf833b05e6))) (q (q (w 0xec32b8799041e 0x13ec28085210cf6 0xda44cf83ef0bd6 0x183c00385851156) (w 0x52c0458c368077 0x1e343a6897f04be 0xc40898bfe8107 0x8fc324814b10fe)) (q (w 0x15cc2c3867f0b7e 0x20c41586570f3e 0x183c3c680070e9a 0xc631886f70872) (w 0xc4398841d066d 0x1e443ca803b011a 0x16043c686f70e96 0xc424d8af28063))))) (q (q (q (q (w 0x20e56384268077 0x187c1c5850103f1 0x246c33f83cd0f32 0x1c37b845f13c2) (w 0x11fc35e86e1078a 0x19ec30e8c06811b 0x174404688ec8227 0x105c2098083027a)) (q (w 0x12f43c884350076 0x126c3c6850508fe 0x14543cc403b8062 0x130445584fb0a02) (w 0x183c003845f087e 0x104c20b86f70cfe 0xdb41f483aa8107 0x2bca046c47d164a))) (q (q (w 0x2343c8849b0106 0x1e7a041c74d0dee 0xec041813593c2 0xc42c0878d0dee) (w 0x10fc26040318f2a 0xeb201dc3c5077a 0x1e445cf836d072a 0x1a2c1c287950076)) (q (w 0xee37b83bd078a 0x2e9c0728a4f03d5 0x1cc2041c6f7032e 0x1d2c3c88251025a) (w 0x1a643cf867f0076 0xfc43ca860f0e9a 0xef41e2868b0dee 0x19fc041403b8f1a)))) (q (q (q (w 0x1c01d867b0f3e 0x1e642b387770f1a 0x1bdc1c280310ac2 0x20e33d86988077) (w 0x4b63c689e10ded 0x1d2a0abc00704c9 0x2f4a0f5c6f7051e 0x113458785d109d6)) (q (w 0xf644ce420f93d2 0x13bc27685bd161e 0x55c26484cf041e 0xec0f58791086a) (w 0x1ddc282800708be 0xc42b087990ace 0x4b43cf867f0f2a 0x60201dc63b0dee))) (q (q (w 0x28c496852509f6 0x1cc43bb87990296 0x16f411f82550ae6 0x83a051c7770b82) (w 0x172c33284c909de 0x105c2098403079a 0xea43c884350146 0xec23e83a70746)) (q (w 0x1e54096879f0cfe 0xc42b085670f32 0x18ec37b845f0f1a 0xc63078505000e) (w 0x172c51d820f0cc9 0x71201dc9dd089a 0xfc404a86eb189e 0xe2c280856103f2)))))))) (q (q (q (q (q (q (q (w 0x277401d87990c3e 0x10d4282845f0cb6 0xc40a3800713d2 0x1bdc3ca847d0f22) (w 0x158c00c403b8c76 0x17dc02d80b90132 0x22ac537843914ba 0x14042b085450b4a)) (q (w 0x1874307838b1766 0x17da02dc62f0dee 0x19a421c849904fe 0x18743078a9514de) (w 0x25637b86c90c5e 0xfc404cc4ad0c79 0x63c29880950147 0x1e440a389e9086a))) (q (q (w 0xc4003879508fa 0x183c455805b0f32 0x25601d879f0dee 0x14ac5de80eb055d) (w 0x110422684470ba6 0x2e64f4849d11be 0x31c3eb88f51375 0x2e43278443005a)) (q (w 0x28c53740b993d2 0x51c4f4843514ba 0x22ac3ca847d0f22 0xc401d879f0c1e) (w 0x31c34940a38dee 0x40c0838197033e 0x28c0728ba718fe 0x5240a3847d0f22)))) (q (q (q (w 0x1bdc30787950c5e 0x16c3cc8031000e 0x1dda051c03b0f3e 0x8fc12988b9006e) (w 0x15cc24c85bf0176 0x2a5428e85f70cd2 0xe6423683e90a5e 0x28c1bd8385071a)) (q (w 0x1d3445586c9012a 0x11f421a87910c1e 0x1bdc30e8031000e 0x1e7c02d87990c5e) (w 0x10a405c40378076 0x13ec297844d142e 0x10d43c8850508be 0x1bdc3ca814708fa))) (q (q (w 0x16c3cc8031000e 0x64a04ac03b0f3e 0xa94292868502be 0x16fc19482bd0ae6) (w 0xe8c3bb82530072 0x1e6404a80370ace 0x141401d879f00b6 0x51c00389e90c1e)) (q (w 0x1e5423e87910062 0x246a01bc63b0dee 0x165404c403b893a 0xdc2c88bb30f32) (w 0x1e4421a814713d2 0xc437b847d0f2a 0x13e44f4803a806f 0x1d2c2dc879109ee))))) (q (q (q (q (w 0x225c180864b0652 0x117c2c286c90cf2 0x18bc3ca85950c3a 0x2ecc3cc867f0f3e) (w 0xee01886f70b22 0x126c33c8a390cad 0x18bc27b84f9098a 0x19e424d88f2812b)) (q (w 0xca416783010bde 0xec04a85b90656 0x18bc30e83210c1e 0x164433f879f0f2a) (w 0x1e540a080310dee 0x2754147403b8062 0xdc37b84330e96 0x13e4209820e812b))) (q (q (w 0x117c23f814111da 0x1e4401d85050dee 0x1e640188095086a 0x126c003863b00b6) (w 0x13e4209863c8147 0x28c53783cf0282 0x25421a87910936 0xdc37b89d50062)) (q (w 0x131416486788147 0xfbc0a088ed042a 0x16141b484230cae 0x1bdc30e83210c1e) (w 0xc404a87910c5e 0x14bc2e982ac8173 0x11c4072830106f6 0x2e4364853d0cf2)))) (q (q (q (w 0x187401d80370146 0x183c0a487310dee 0x16c3cc80310c5e 0x34421340b9800e) (w 0x2e4096c4250177 0x1e4205cc0950f22 0x1094222809501a2 0x10d43c8849b0146)) (q (w 0x94c52a40a3812a 0x18c0a3807b0eee 0x18bc30781490e62 0x273a0abc0070062) (w 0x105c2098137054a 0x94c5a480a10b7e 0x16c423f87770466 0xecc1c283e90ace))) (q (q (w 0xdc282874d075a 0x183c0a487310076 0x162400380310c5e 0x1bdc0ab805b0172) (w 0x110c1ad81f50c76 0xc404a84350f22 0x11c41bd852e82af 0x55a0c0c4250ba2)) (q (w 0xdc3648181095a 0x1e4437b861d0076 0x1c02d8799012a 0x16c45d88656812b) (w 0x28c04a83bd0b0a 0x18bc190860f0172 0x16e3ca805b0062 0x14042b082370a89)))))) (q (q (q (q (q (w 0x16b42d9861f0716 0x28e3a98472812b 0x1ba05cc3090cd5 0xdec1c587990612) (w 0x1e7c05c84c50146 0xc401b803b00b6 0x1bda018c0070dee 0x27a404c40378146)) (q (w 0x1e543c884cf028e 0x262c37b803708fa 0x1bdc24784c50062 0x1bda01bc0310f2e) (w 0xee0188797091e 0xf1a01bc0370171 0x1e44287877706ba 0x292459e87030aca))) (q (q (w 0x3942e586290a86 0x29b4516884f031e 0x166c2c88797101a 0xdc435838b0b32) (w 0x262c00383090dee 0x51c149405b8062 0x16643ca84c900df 0x2bea01bc05b006e)) (q (w 0x24143c8879501a2 0x39401b879f09ce 0x29c34a405b8dee 0x1944349806d0152) (w 0x394081810718fe 0x16c3cc879709fa 0x9141278031000e 0x1e52036c25304ae)))) (q (q (q (w 0x1b603680a3828e 0xaf428388eb0d7d 0xcac50681030ca2 0x13f403680a30652) (w 0x1c072805b0f32 0x16e018898b0f2e 0x18742bc89930b7d 0x15b404c406d8f3e)) (q (w 0x29e4f486c1029e 0x8ac2e084130131 0x29243c889e9014e 0xc043ca806d057a) (w 0x18bc02d832b0652 0x1e5c4c580370f3e 0x2a637b80070062 0x53c3c884c5140d))) (q (q (w 0x1e6450686c1014e 0xaf43ca806d0152 0x1e5c194832b0602 0x18bc37b861d1316) (w 0xc401b879f00b6 0x2c9429e406d800e 0x29e37b843308fa 0x63c2db8b7703a1)) (q (w 0x1e6427e85331052 0x11ec1ce837b0716 0x1e5c00386c90a7a 0x1e7c30e80311316) (w 0x8fc02d86f7006e 0x1cc4129877700f6 0x285c04c40a984ae 0x1e444c5879709fa))))) (q (q (q (q (w 0xdc3cf805b014e 0x2c1204cc0070062 0x11ec05b89df0cda 0x18741c58565100e) (w 0x2e604c8794816f 0xf3c21180b70f32 0x1e7c02d86f70152 0x94c3bb807b006e)) (q (w 0xb3c03682570e62 0x2de1e780b88153 0x184403836b06ad 0x108c05b87990716) (w 0x94c3bb807b0e9a 0x10ec03682570e62 0xe5a030c6f70152 0x27a404c87990aca))) (q (q (w 0x10e40308a6f0f2a 0x1e4437b80a90be2 0xdc3cf805b014e 0x18603682530eee) (w 0x1e62036c12d0f29 0xdec1c585911052 0x1b4273847b0cf2 0x1c03083270602)) (q (w 0x1bdc30e80310f2e 0x16c05387910c5e 0xde05180370f3e 0x1bdc219812d0f21) (w 0x2774226405b8f2a 0x13d434883da80c3 0x21ac24d80ff03f6 0x178c30f87bd0f32)))) (q (q (q (w 0x1c3248a8f02aa 0xfa43ca80310f2e 0x27543cf83f10e9a 0x1b602d86f714de) (w 0x1b204cc8ed0f21 0x216462f406d98a6 0x2a52051c6310f22 0x123c3cf861d0d92)) (q (w 0x190423940a78716 0x28c3ca86f70c92 0x18c4053803100da 0x1e5c37b806d078a) (w 0x123c09a406d8062 0xdc3c680310f2e 0x133c1cd40a38dee 0x1e7c43585150826))) (q (q (w 0x117c3cc84fd13c2 0x1c1e780370f1a 0x2c943c880310f2e 0x29e3ca86f700da) (w 0xdac54b8519008d 0x21cc07a8019008f 0x187c3ca806d0146 0x1bdc02d80a71076)) (q (w 0x19ec01d879e80db 0xee01b878d00da 0x1e6449c85cd0175 0x1bdc239883b098a) (w 0x1e7c3ca803b00b6 0xdc3c6806d0cf6 0x13f409e80608147 0x1e5422f879910d6))))))) (q (q (q (q (q (q (w 0x1e7c0188797000e 0xdc3c6806d0cf6 0x11c32440a78dee 0x64053861f08e2) (w 0x1bdc05180f701ea 0x11e3ca803b00b6 0x641f8828f15dd 0x3d427e86910a2a)) (q (w 0x11cc026879910d6 0x21645928649120a 0x1e7c01d80470f22 0x1bdc22f806d0cf6) (w 0x1e340188797000e 0xee3ca805b006e 0x1adc362826504b1 0x5142e0821d0c56))) (q (q (w 0x18420984cf0b3e 0x7ec29886910a2a 0x117c4f0879f10d6 0x11f43c880370f1a) (w 0x1e543cc84fd0dee 0xec0188797000e 0x131423e8098800f 0x4f437b87950076)) (q (w 0x314c4d640318f2a 0x16c018847b01ca 0x187c01d847d0f22 0x1c1c586f7000e) (w 0x13433040078dee 0x3541a2403188e6 0x19240708b16806f 0x4c23b84730bb2)))) (q (q (q (w 0x10cc23e838d001a 0x1c3ce403b81ee 0x1e542628b2e808f 0x18607b866080b7) (w 0x1922036c2010a2d 0x2fa02dc05b0452 0x1841f48475092a 0xec1b787290062)) (q (w 0xc602d84330e9a 0x176423a836f00c1 0x16c219803108ae 0xac413a8c608063) (w 0x13245b68847055a 0x23bc267803b91de 0x22d407282050afe 0x11d43ce8797103a))) (q (q (w 0x176430886150936 0x1e54018845908aa 0x182018c05b0866 0x176423a845506ea) (w 0x10cc0188b1700b6 0x133c177803a80c3 0x126c3ca8b2f103a 0x11d43ce80e500c2)) (q (w 0xf3c58b85d90c22 0xc6219805b0062 0x2db430f886b108d 0x81426284c908ea) (w 0x207421988b511de 0x1314196403b8966 0x1e541e7803a80b7 0x26609e8a3a80c3))))) (q (q (q (q (w 0x11c3ca862300c2 0x394578879480c3 0x18601880c100c2 0xfa2009c01308dd) (w 0xf5401d40a38e9a 0x2bcc3ce84cf116a 0xf1424d828f09ea 0x40c07284730146)) (q (w 0x18409e80310182 0x114c01f84988077 0x178c051803b007f 0x1d3423984750bb2) (w 0x40c07280610866 0xc400980c1027a 0x4e3ca80610c92 0x4a018c1fd0651))) (q (q (w 0x17ec26c401388fa 0x18625980468077 0x28da051c6351529 0x1e52053c61506ee) (w 0x8e444b406180c2 0x2a631786731486 0x191c2e58051092d 0x154c23c80c90c86)) (q (w 0x2de176826f0bf6 0x243c069802510a9 0x2fe21182628173 0xd8a064c6030505) (w 0x10f444540e1804e 0x4b617387a281ff 0x556291889106a5 0x185c0aa81850031)))) (q (q (q (w 0x55e1f58b4682ab 0x5de30b818302ed 0x60621484a30919 0x191c10f83d510b5) (w 0x27b44bd832b064e 0xab45cb82ae8327 0xde01b8448833f 0x18842e5895b0cf1)) (q (w 0x7ae30c885c838b 0x4ca0fac60f1155 0x181c4f941338c2e 0x43e189810e83fb) (w 0x5ba0e1c6050385 0x155c5df416f8b8a 0x8561838aa0841f 0x12a09fc555027d))) (q (q (w 0x153c328404b8ab2 0x8a62af8788843f 0x62119c2e50499 0x17ec11040118022) (w 0x190a110c3bb0c46 0x195211bc6250902 0x8e61848875049e 0x2c42122c9eb0371)) (q (w 0xdc4291424d8c0e 0xaf415642518ac2 0x158441c4265857e 0x1f2213fc61f0a02) (w 0x1cd2141c28d0046 0xa0c3ea428f95d2 0xa4e1fc87408507 0x47608d811d1039)))))) (q (q (q (q (q (w 0x1df2059c2b30165 0x21d2152c7890046 0x1d0a15fc14304ae 0x172415742c98272) (w 0x73e42981ce85e7 0x19cc34081210566 0xc0426284cd0ff2 0x17942f58b7108ce)) (q (w 0x1e240be856705fa 0xdb4179818f032e 0x171c30089890f3a 0xa343e687e30ee2) (w 0x5f409081ce85e7 0x5143a141218566 0x73e031807b020e 0x5cc266852d1081))) (q (q (w 0x320400542fd81de 0xbfe19083110d96 0x1b2c234862d0f65 0xa8c17f8311085e) (w 0xa8e190819d01de 0x73c5d28b3d0fd5 0x132c295845d0f3a 0x1dc45b989e7098e)) (q (w 0xac413a819d01de 0xa8a189c0ef055a 0x24cc17f42a3898e 0x67409880ef0546) (w 0x3bc17942a385fa 0x14441df887685e7 0x7340be87eb09fa 0x319c061810700c6)))) (q (q (q (w 0x22843ce82b3027a 0xa8c15d82bd10a6 0xa343b8818f05e6 0xa8e3c4813101de) (w 0x29cc266827505fd 0x2e9c1158a9d055e 0xa8e09880ef0546 0x1e2415182f30625)) (q (w 0x57c0e781d08547 0x159400083630a26 0xaec3c4819f10a6 0x1ebc157818f0ee2) (w 0x1fc413a82ad0606 0x271c070810485e7 0xbcc0ca818b0627 0x2a1c34886ed0db6))) (q (q (w 0x9d4157871b0d5e 0xac01281048317 0x1b6c462831310ee 0xf5c55141058dda) (w 0x15dc2e18a1d04b2 0xb840cb8105082e 0xabc15683030316 0x1fac13a81df03b6)) (q (w 0x10b44c486c5051a 0x13f410b800b0bae 0x7442b287f105c2 0xa1c0b680c502be) (w 0xabc0c787eb0512 0x1dc4429830d058e 0xc0c3d781cf0576 0x262413a8265055a))))) (q (q (q (q (w 0x159415187f0820b 0xacc0e6887902be 0x214c0e781050f3a 0xab40c783030f5e) (w 0x1dc413a82bb055e 0x4164c287e30f12 0x11ea0c5c9af16b5 0x10e430f84df06aa)) (q (w 0x77e5908b3a83b7 0xa1e0048a451165 0x11943d680e917b9 0x1c7400f87e308d2) (w 0xf3c1438425086e 0x22740af821307d6 0x1854624836d0a3a 0xe3c3ec828d0f9a))) (q (q (w 0x1e243b8837b0716 0x862143c5010452 0x8662808c4906da 0x1e740af8b2110a9) (w 0xa1c2ef82190f9a 0x1f8c0ef874285e7 0x1641ef820d013a 0x1cac38e858f00aa)) (q (w 0x148c28f825106d2 0x1f6421d843905e6 0x151410c87cd051a 0x1e242f385df0a7e) (w 0x7e202cc2870a02 0x187c23d840b09ce 0x140414687d91766 0x86630a821883bf)))) (q (q (q (w 0x77c3ec861f06a9 0x16410c87cd051a 0x147202cc2870a02 0x288a0efc3691702) (w 0x111c22180d50952 0x102c4ba847b084a 0x76c3f18a8d07e2 0x11430f8bb30a02)) (q (w 0x1540ef889d06b6 0x9fc30f83551522 0x140414685ff0fb2 0xbce02c8617050e) (w 0x1c43fc861b1521 0x1f644c687431496 0x7b40ef847d0fc6 0x31241b6815f113a))) (q (q (w 0x16430b82f30f9a 0x8a43c48501050e 0x1a3c5db814e80b3 0x44452c41ed918a) (w 0xa1e25687cc8223 0x238a0bbc37302ed 0x2724120868d11d6 0x146c03742418276)) (q (w 0x2872037c30910fa 0x422179c5fd0a9e 0xa2a092c103024a 0x132c26383bb136e) (w 0x45c40e428b923a 0x133424f89bd09ea 0x281c47d8b9e8627 0x71448687968633))))))))) (q (q (q (q (q (q (q (q (w 0xdec030831b0632 0x1874219847d08e2 0x24143cc80130f3e 0x4c3cf84e70112) (w 0x2062044c047027a 0x1e7439881c58966 0x185404943198dee 0x1e5c2b985610a02)) (q (w 0x1ddc11f822f0b7e 0x31244d385408127 0x2fc2195c5610a02 0x170c4db868f027a) (w 0xcde2ba80c9148e 0x24cc19b832b0f2d 0xc5430d8679098a 0x1bdc3ce874d0c6e))) (q (q (w 0x7a63c9838903d2 0x2fc409287f70d1d 0x24cc2e184f1136e 0xc4c266893b11de) (w 0x7a43cf859b0b32 0x305c1c480930b22 0xaec18c82670eee 0x8fc37b879d0f26)) (q (w 0x3a43fb81ec8127 0x2cec0a2826b01da 0x1ddc60b8731119a 0x1d340498853135e) (w 0x8fc37b879d0f26 0x3b635c82a08127 0x189411583c70a21 0x1dcc3dc83250b96)))) (q (q (q (w 0x94c11783f70c06 0x156c2ba89d910d2 0xf720a2c04705ce 0xf240f341e9828e) (w 0x12e406881e68543 0x8ba189c0470aea 0x1b6c34388cb0b3a 0x189c0b783630dae)) (q (w 0x2434284816302d2 0xed42ba855b0e5a 0xc560db8bc682df 0x284c09286df01c1) (w 0x5ba18ccbf1138e 0x21320b7c04700c2 0x170c52d88b5062a 0x1a3c38f83bb10d2))) (q (q (w 0x15d430189ef0122 0x11c2ad8bf102d2 0x1af443485c28123 0x24cc0838207036e) (w 0xe0c37386e101d2 0x15d43018bf10122 0xc4c0b780470ab6 0x2243ca409182d2)) (q (w 0x24cc10381c081d3 0x254c510831913de 0x5bc5f880910e5a 0x11c2ba86030ab6) (w 0xc4c3c880e90f26 0x1e5409e81450f1a 0x15d42a8822e8123 0x15d406489b681d3))))) (q (q (q (q (w 0xf442578af2828b 0x189c255890c82df 0x15d4064885b01da 0x5a42ca879502de) (w 0x2b9415380e902c6 0x15d4301855b05e6 0x246023809109fa 0x2d72074c11d020d)) (q (w 0x24c0c3873100ee 0x1e5410983e3131a 0x147444e815f125a 0x1bdc3bb836d1892) (w 0x24e1c486150a02 0x1a0208ec2531251 0x18e402341638c5e 0x61e435807482df))) (q (q (w 0x12cc173819309f1 0x6de1fa8a348327 0x12bc27983d50c7d 0xa9e3dc8796845f) (w 0x14ca08dc11b0891 0x10942e882af1502 0x5bc3c642f38baa 0x1bd41e1416f8f22)) (q (w 0x22d42be883d061e 0x211c4af84ab0c46 0x1e44003867f0f3a 0x2443cb8389086a) (w 0xc4e3bb8795182e 0x941b2870114a5 0x246c0de81b914d6 0x273412181910ada)))) (q (q (q (w 0x244321863f040a 0x1c3ce84ab051a 0xd9436d88ca862b 0x110c5e9802d0ada) (w 0x17343128627088a 0x29bc49680be864b 0x14040ed85211522 0x1cc43cc838b0ac2)) (q (w 0x13e412a820f026e 0xfc4209856d07f2 0x2fe3bb80910f2e 0x4dc3cf831b0909) (w 0x12ac11f85bb09f2 0x2ea0edc0070f3a 0x76c2b889830852 0x1e7c30e835b017e))) (q (q (w 0x18fc2b98643059e 0x1e742558091064a 0x2ee3bb8c17000e 0x63c0cb827f0f31) (w 0x26ec2db8a74817f 0x1114221802d0176 0xaac15885d504ee 0x305c192863f062a)) (q (w 0x1c3ce84ab0642 0x1ddc0488797017e 0xb042bd82a08177 0x17345e941db8956) (w 0x30ca150c1c30c7e 0x1a9435486b90dba 0x6f40dc802514a6 0x13cc20982a10b76)))))) (q (q (q (q (q (w 0x12ac05f81db0176 0x2443cb80070f3a 0x5bc1898777182e 0x1e543c884350712) (w 0x18fc25786bc8177 0x165c188893b0d96 0xac426385cf04ea 0xdf454e82af174e)) (q (w 0x2fe07785fb032e 0x2fc3cc85610431 0x1e5c190863b06f6 0x2fe3bb80890f26) (w 0x1e64049c5610125 0x1e4c3cb80bf18fa 0x2ec04887770112 0x2e3a05fc7770f2a))) (q (q (w 0x11f45cf80c109c2 0x9020b7c43f08be 0x1e340edc1471482 0x2fe3bb8795017e) (w 0x2443cb8093030d 0x4c3c98b190f1a 0x2ec3ca80bf0eee 0x246003879d182e)) (q (w 0x1c3ce8805030d 0x24400987930f2a 0x602049c5490027 0xfdc187885b022e) (w 0x212c41e87ff09e6 0x22d410284f5045e 0x188c04f84ab0bf6 0xb041ec811a8177)))) (q (q (q (w 0x12ac45a820516da 0x133c2648623013e 0x19fc3cb409f8176 0x211c003879d0796) (w 0x12ac0498793013e 0x1c3ce80130f22 0x99415340138f2a 0x1b341f683110a02)) (q (w 0x1ac40a385650c36 0x17340cf84f70f32 0x88c02983f306fa 0x2a742358467102a) (w 0x6bc26580ef16ea 0x1e74009879f0122 0x24e3ca845f0dee 0x40c04881af00ad))) (q (q (w 0x3bc083833918fe 0x15c20c8a2280af 0x41c0818c7f0672 0x1e54077809315ce) (w 0x4f422f86f70f3a 0x12cc3ca8af30f2a 0x1e5422f86f70f3a 0x2460a0819280af)) (q (w 0x15c3c980130269 0x24c3ab879c8127 0x1e4c3ca80890f22 0x18427a409f80ae) (w 0x1e5404f878d028e 0x1e5c3608144813f 0x25ec4f6816f1726 0x16bc003879d0bf6))))) (q (q (q (q (w 0x1e4c009879100c2 0x1e543c6814700ae 0xdfc36d8364800f 0x29ac0a38b930aea) (w 0x193c48d80d50386 0x12ac16081e907ea 0x51c04f80570026 0x1e543c680070bfe)) (q (w 0x63c13f4007808e 0x314c16081588027 0x1e4421a879d0956 0x1e5400380890126) (w 0x1e04f80570f26 0x28a023c0d10a71 0x7fc0194057878a 0x3c2019c5bd0b82))) (q (q (w 0x24dc46e406181de 0x28ac13c83588113 0x27e0c882448127 0x1a051c8dd000d) (w 0x2fe44d80bb85f2 0x3563b885670241 0x250406e81a30e39 0x9b414c829d126a)) (q (w 0x186406a818f055e 0x5f4159802301de 0x1b0c0f58a4c81ab 0xacc3b8861911ba) (w 0x1ec164810681e3 0x45e2b2887900c6 0x96c42988dd16cd 0xa8c0e7815f039a)))) (q (q (q (w 0x3bc06a89850fc6 0x8c3b88619035e 0x46e01187f10566 0x8c3fc84cd0fc5) (w 0x3040ae87428243 0x186446e86c302a6 0x4d601187710566 0x3c60d381a501e1)) (q (w 0x51654e81350241 0x4d4059812118d5 0x30408181390e86 0x186407788dd0d86) (w 0x45a059c0230ee2 0x2cc0f780ef0566 0x1f8a059c02301e2 0x4141588a7305fe))) (q (q (w 0x26140988ba700c2 0x3bc0c787f1035e 0x2cc08d821b0046 0x46c0c7814501aa) (w 0x3f40dd40b38166 0x3c606e8a4c81ab 0x1f64082cc670fc5 0x1f8a08bc0c108fa)) (q (w 0x1f8a08dc103027a 0x4d60c181218052 0xc5c41388dd0532 0x186406081050ee2) (w 0x18644738826820b 0x4163c481050ee2 0x1f8c00b81770051 0x394203882716b2))))))) (q (q (q (q (q (q (w 0x1dc406081170236 0x4d414b411788be 0x1dc418b882711ba 0x45e08b845f0237) (w 0xc0408b8bb90fb1 0xab4077811a822f 0x17d408b80f10602 0x4142f4826d0be6)) (q (w 0x55c14b41058f12 0x4840c28133014e 0x29e15680ef0fb2 0x20403b842316b9) (w 0x20613c8771135e 0x43208bc7711455 0x10c03e812b058a 0x1a8c1b7813d00ee))) (q (q (w 0x130c061847f118a 0x45c167829118ce 0x29c00f82790936 0x23343a1826d01e6) (w 0x1f6407785f30fc6 0x10c1b7845a8087 0x1f8c46687430102 0x186454487d901de)) (q (w 0x3c42fa827b0e3a 0xdec2c683ac8087 0x124422587d915da 0xc6203ec4250866) (w 0x206289851107b2 0x2042e884fd1245 0x319c09e80c3020e 0x11f43ec87e301de)))) (q (q (q (w 0x1fac4c4807d08b2 0x7c04780350082 0x10c14e815f087e 0xaba01ac61901e2) (w 0x65c45d831104ea 0x3bc2338923099a 0x158402c407d80d2 0x1b44230807c80b3)) (q (w 0x40c053c8eb153a 0x65c0988c7d020e 0x4f407780590fe2 0x1e245cf87e30fb2) (w 0x1c7456780f3814a 0x250410d8321006a 0x8a408280430536 0xd630c80f10f12))) (q (q (w 0x4dc09c818b0e85 0x3cc38e410d8ee2 0x250410d8321011e 0x1e2408280430536) (w 0x1f62047c61901e2 0x43451b810701de 0x1ed456786770082 0x2504178829d011e)) (q (w 0x1e2408280430536 0x10601a861901e2 0x30c47586d100f9 0x10943ec80ef0206) (w 0x1f8c22d8a37027a 0xc8402080651572 0x250410d88e7053a 0x1e2408280430536))))) (q (q (q (q (w 0xd601a861901e2 0xe3423e836d05d5 0x117c3f180290182 0x117c3f18029173e) (w 0x29a020c0350f12 0x41c081822b0186 0x65c63e88bb174e 0x10e3f1813d01de)) (q (w 0x174415781b30101 0x30c567892304da 0x41c08180690182 0x1fc402c87eb1312) (w 0x1e243f1813d0086 0x1043ec80ef0452 0x186401a800d008a 0x19ca006c43f0642))) (q (q (w 0x216a01ac61b0c6a 0x1ffc33383fd1786 0x10e13b84b48083 0x1663ec828d0f99) (w 0x29e202bc4dd00ad 0x35442a407d9366 0xc3407380eb10ce 0x2060cb88af13a2)) (q (w 0x23e26682fd1539 0x2be4053c0b91365 0x1cf411640d5827a 0x8942d0819d01e3) (w 0x27c42b540f3861e 0x43613586ec820b 0xccc41789a3052d 0x12cc00e411785f2)))) (q (q (q (w 0x1c00ec24d05da 0x164059800c8237 0x1a6c3e8400d8fb2 0x2ce256810480b3) (w 0x1dac43b83d901c1 0x416168865881c3 0x1b02090c28d0fa1 0x1a3c145413385ca)) (q (w 0x496092828a826b 0x5161c884e508f5 0x2292014c029000d 0x64a0a9c5750c06) (w 0x131c1fd4157846e 0x15d43018a0882b3 0x5be1818b4282bb 0xac2090c1210f89))) (q (q (w 0x2d02021c2ad0086 0xb9c3c44177870e 0x82c04241818ef2 0x4204dc0a10136) (w 0x225a008c01b002e 0x231200bc5a509c6 0x1754446401b93b6 0x62e2cc893a830f)) (q (w 0x29045078bbd1671 0xde4dd80368327 0x42059c13d0165 0x212a0cec4bd097e) (w 0x2acc00841a394f2 0x126405883528377 0x119a058c45315de 0xfc22b41c3988e)))))) (q (q (q (q (q (w 0xfe31884bd0c22 0x60e0c182f70531 0x138c4058409112d 0x309458d41cf8c3a) (w 0x2a43dd845309ba 0x10cc0e78c39102e 0x8c308877f0c3a 0x1e2a054c7490cf6)) (q (w 0x2c5c32241e989ce 0x1a0f7c61915b2 0x176c30c867305f6 0x82e00e878883ff) (w 0x296422b84931069 0x7fc105800715b2 0x11d4072805d0152 0x2bd20ffc4330c3a))) (q (q (w 0x282105c335065e 0x1cbc20889050b12 0x41c031881909f2 0x12cc1a08343027a) (w 0x23742d385f88143 0x19e40508af5067e 0x115c2498b2b0416 0x1d2456c81ef14b2)) (q (w 0x39402e80a90f12 0x7fc219861d08ea 0x28605487890236 0x1c3c182ed1111) (w 0x7a405086190c2a 0x1e2c05487890966 0x33408086928143 0x4f408388190186)))) (q (q (q (w 0x2a43c484b301de 0x1e2c050877f18ce 0x2a61a7877c8143 0x43434940a18142) (w 0x30c19c84cb118a 0x41c1968ae718fe 0xa94077813d18ce 0x1df423e877f069e)) (q (w 0x1a050c0a1069e 0x2843c041019332 0x11cc07a870e8143 0x137c02680b0821b) (w 0x2c944ff8ae30c62 0x18443bf843308fa 0x1d243c482a51872 0xc1456c40b18efa))) (q (q (w 0xdb45cf82b70182 0x1cbc1678783128e 0x1d2440c8be30796 0x196c31d867d0c46) (w 0x30d208dc4b30142 0x259c117815900a6 0x3bc54e88bd00ea 0x17ec32d877f122e)) (q (w 0x46a03ac0a10c46 0x80a03ac07508fa 0x5cc1618ba70a56 0x46e07785931272) (w 0x1bd4269830f0441 0x2da441e884712be 0x1e020b9c6230bf6 0x10fc058807580ea))))) (q (q (q (q (w 0x1dfc23e8b2c8163 0x7a621f8075054a 0x25844eb80d50dd9 0x7a456c8007027a) (w 0x2844ff80b107e2 0x1d4152877f0f12 0x11ca050c781087e 0x131408640b181ea)) (q (w 0x107439784f516be 0x11f409e84f90822 0x30e41c2849b0f02 0x28421f82a50efe) (w 0x30e40f480750f12 0x1d603a87890142 0x2862bc8be10a21 0x35656c8825000d))) (q (q (w 0x1a086c4e515c5 0xb2c2e041e984f6 0x23c02c41ef8b36 0x154c22f828d0f92) (w 0x1a6a047c28d0f92 0x23c2a581ff9496 0xd440b48b3c8407 0x14c2e88adf061e)) (q (w 0x2d8449988411096 0x564235846716ea 0x1f1c3e08121099a 0x5a614680ef08be) (w 0x5a42b08a4b00b1 0x117c101828d0efa 0x15940ff4169811e 0x1f1a047c08f02d2)))) (q (q (q (w 0x5d400341698096 0x7fe14c800682eb 0x1a101c29d000d 0xa7c003420b8536) (w 0x8a614b80068433 0x1a06ec0dd000d 0xa5400340df81be 0x8be3098006845b)) (q (w 0x1a11bc619000d 0xacc00342418c2e 0x5ee0bd8006848b 0x1a126c279000d) (w 0x614003417d82fa 0x99614082b6830b 0x1a135c2810569 0x25a40034279913e))) (q (q (w 0xa46518800684f7 0x1a14ac82f000d 0x2a240034297950a 0xa6e52280068533) (w 0x1a14eca3d000d 0x2144003429f9292 0xa8e5cc80068543 0x632152cc0b000d)) (q (w 0xa04057418d8502 0x7ae0f58006815f 0x1a0e4c1c9000d 0x34003415582aa) (w 0x24e0498006801b 0x1a044c089000d 0x45c0034281943e 0x1e0c18006822f)))))))) (q (q (q (q (q (w 0x1484120815f1125 0x3ac3cd41838a3a 0x9462808250854f 0x9bc1578c2d0f7d) (w 0xab606985a28557 0x584457830d0555 0xb2c055416182ca 0x2ebc2df8207057a)) (q (w 0x1bd441e88470076 0x19d201dc6230bf6 0x2ae30d867902c6 0x2752099c2d50265) (w 0x11aa0b1c43308fa 0x2e9a104cb610412 0x46a030c19700c2 0x12ec45a411b8aa6))) (q (q (w 0x134449d82210557 0x824187830d09a6 0x1f24077854b1652 0x17ec3e186230236) (w 0x2ca433182088443 0x15840b4420981de 0x46c3e481730412 0x1f0c11085fb0c46)) (q (w 0x26c401781508237 0x5462ba872d02ba 0x76204ac0951765 0x8ac45741698c1a) (w 0x1b3c1884173844e 0xba43df41d983c6 0x3141df41e385ae 0x23a4288885510ee)))) (q (q (q (w 0x9bc27e854f0bfa 0x13d426581568413 0x17ec3bf87810302 0x886210899482af) (w 0x186077855700c1 0x18fa113c64d0a41 0x1c411042b38bf6 0xad606181ec8443)) (q (w 0x2e7c14c80dd0031 0x4d663f8134856f 0x1e2215ec47f0021 0x1e043bc814102ae) (w 0x55e19087890966 0x117c0ab80750ef1 0x199a0abc7810046 0x137c08642c182e6))) (q (q (w 0x2441fa8b86821b 0x246321862509f2 0x51c0c082c38966 0x18ec3c080750ef2) (w 0x1bc3c041818bf6 0x58c3c580750ef2 0x1dfc0c087891872 0x13406a416382ae)) (q (w 0x1de40b189ff021a 0x1e2403a847d108a 0x55c3bf84330302 0x356201838080eb) (w 0xc9a03ac0750151 0x1e1c2b640318062 0x66c45740a987ea 0x13c22e410d861e))))) (q (q (q (q (w 0x234c10c404f915e 0x1d603a878082af 0x2e82036c20500d9 0x144401385770d1e) (w 0xc3c16041638a26 0x39c07586828303 0x218c024819e8337 0x1a94356819b1202)) (q (w 0x12cc143404997ae 0x7600e87cc833f 0x1302024c26f0091 0xd2a143c3bd078a) (w 0x99418d881911fe 0x6bc308882b0936 0x99644d87d10cf6 0x164414181f30a61))) (q (q (w 0x2fac2608675006a 0x3014199882b07d6 0x5945c682d70c1e 0x23240b485d10856) (w 0x1d74256842712aa 0x226c3e8867b035e 0x36c2af82650f86 0x19e206dc2650f86)) (q (w 0x45a0b2c8f114ce 0x75c03a4117845e 0x8bc05d820a82d3 0xa541f5833283af) (w 0x82a132c22f0176 0x1d2160c5dd0be6 0x934166417d82fa 0x1f1c0cf829e858b)))) (q (q (q (w 0x74c03a42c98f8a 0x139426f8b9c83a7 0x2c9401f83e88597 0x1a4a01fc38d0866) (w 0x40c08480e701d6 0xb461878bc2859b 0x1a2216ac1470e75 0x138c00842e98c5e)) (q (w 0x9f408742eb89ba 0x9f633d8280821f 0x85a140c14305a9 0x187402b42178a9a) (w 0x5e30d801680af 0x2572003c241000d 0x18bc08942d58c0a 0x23e011808e8227))) (q (q (w 0x2320aac00502a9 0x166c0c5408d800a 0x22619f80888317 0x1d210fc4fd043d) (w 0x5d403a426184c2 0x96e12d807482eb 0x1d2133c26700e9 0x159403a42f18ace)) (w 0x916122807485ef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163),(3,8449478081654073696308),(4,1031445275242807444),(5,216055242866692),(6,9298122889585092427828),(7,8389304380),(8,14631420108),(9,127008962699303),(10,21441953300487),(11,9445881522747994726607),(12,9798992004),(13,218257218912260),(14,1135023660840157237),(17,16980287575),(20,1026874047126208553),(24,35738289020960),(25,272378243665860954894954201104),(26,9445881510652762874046),(27,2353007129839880994184416200802308),(28,35738154770464),(29,572025879535648872),(30,139649050722388),(31,76472749417889753648914594),(32,314474553411760466723284140076),(33,279247368904425476),(35,5704392712),(36,3763586197732286857220),(37,8523849829),(38,122060287959175),(39,4161183751),(40,468430992672440327),(43,1153061707776221399),(44,16980295776),(45,14966300769),(46,9076798002144061571207),(48,69825901289513),(54,4280113054991763611693),(55,8523620417),(58,1376296),(62,4685909896117983830020),(64,572014334193344553),(65,77078356084376432981581986),(68,636364051456599903866868269108),(70,76473118411319672397537488),(71,16979583063),(72,37783211944482008077926432),(73,542276074888402492169013829684),(74,1144041314314805454),(75,53330676514857),(76,69827176439887),(77,62871669612198455084646532),(79,468401852191678500),(80,4280140078241010171949),(81,869298643609600052),(83,218256615145495),(84,495453139991388205),(85,9408911461311678251198),(86,369309464572100627),(87,83023128199221),(88,999917878962077843),(89,55531847458836),(90,9408979015304142626978),(91,563006584444592168),(92,3557031941),(93,139101174472756),(94,6241558561),(95,16980123837),(100,563009333828001883),(106,314467903397397369279287451654),(108,32987496529925),(109,77078356016810335821799465),(110,117107988783156),(111,117107988668468),(112,802220208143081936004879515657),(116,572025873629356040),(118,3320792278522472734724),(120,4685968424769251753998),(121,69825900986415),(124,30829748429675369062522886),(125,8389304373),(127,74357940935342691024519315),(128,9002857885867223064628),(130,46733606740021),(133,68726255534148),(134,69822545518599),(135,139101174456467),(136,623995532244780972951095902355),(137,77078356084380281809150114),(138,4648867770489419169814),(139,77078356079860737182433332),(141,963886877013680212),(142,8389140521),(144,14363033696),(146,4612122915422750375956),(148,663563669154990303189846409232),(150,954868682508107837),(152,6912925703),(153,1842040971433844782),(154,37782510923138222606401542),(159,69825900912662),(162,9076838533990616522902),(164,76473782561597640269111313),(166,76171329691790631067328708),(167,224306882396192),(168,2535588433981370977860186987135016),(169,563007134804443172),(170,70126147164364874680680500),(171,604171565252566992884712636468),(172,53332421566486),(173,69825901346857),(174,563007134804705348),(176,571986292485963813),(177,2353017036080758013705055016919046),(178,631424986976139913159822000214),(179,68726255165485),(180,8560118009300698333224),(183,68723839295520),(184,10773348923201055662084),(185,7449518127),(186,95118829191208),(187,140203236384913),(189,92919806599220),(190,125905154768936),(192,69827176079407),(193,584377824689863845279809044530),(194,125905155432500),(195,69824558932006),(196,9076870068535266394199),(197,4686036005705858367546),(198,139103723774005),(201,1842190506357235744),(204,27112513568),(205,26105536516),(206,139103053717710),(207,138552692973661),(208,10847144907794660253702),(209,1783495277937262651),(212,6510272553),(213,95668787273862),(214,126455716831366),(216,53332421566496),(219,4649011904371877355596),(221,9408812373322709434566),(224,3763541157889266212870),(225,252566065176379990021716885508),(226,8389402641),(227,405366852517634080),(228,8117553797861739757620),(229,38085258954455229361668140),(231,77380661434343326463181007),(233,8560118003803140194344),(235,9334921797192131969076),(236,4648867771589467684908),(237,6510092329),(238,15906668685),(239,73753035317191154129748104),(240,42540427933790804335859852463794749600),(241,274748717414932484),(242,35737215090694),(243,563009333223923732),(244,12013690932),(245,959370087072161844),(246,29319661201414748022816772),(247,572024229865324591),(248,1148557009174118593),(249,2140020493476518051844),(250,1139538264443338957),(251,102266259734690),(252,76775866388575340004491462),(253,69825901404205),(254,68726724976693),(255,9002857885867223318580),(257,9002839868169239298100),(259,563013732344258651),(260,463926290513428486),(261,9002857885867223187508),(263,60480052314153),(264,9664462881),(266,35737282281494),(267,56631627538511),(268,9002857882567748780084),(270,57179973738535),(271,56631627087879),(272,972891332120027271),(274,3355828239),(275,70126147029229946415054908),(276,846777896022474804),(278,101715899752500),(279,16980549684),(280,968371786755506323),(281,68723839180817),(282,9076838537839242788999),(283,16443416628),(284,69823350702102),(285,8389402704),(288,16443547700),(290,106115287646248),(292,35737148137504),(294,12550823988),(296,1099005318040682629),(301,106114751782952),(304,106114751766568),(305,936836693155217543),(306,1148557006959288372),(307,106114751537192),(308,1842020081048010756),(309,12886417461),(313,14646976032443782733845),(316,1139514621251829812),(317,1022420481855488052),(318,1148557009039663156),(319,127008962699430),(320,9664208929),(321,139103657705574),(322,1139528366354497600),(323,14832795855),(325,1837537373954170912),(326,712789),(327,287231106839147705184037732372),(328,134698496589876),(329,69827377619015),(330,1148557007965921332),(331,77379074744119408820912144),(332,118211795263540),(333,66498779337645338905329716),(334,7859209280796557885492),(335,6789068420596221313076),(336,1112492474402766900),(337,9335097462319832473652),(338,1044961022799028276),(339,2751627271),(341,69827377856589),(342,522446697188892677),(345,68727664902236),(346,29319661201414748224143364),(347,1031442526463115316),(348,1144032512986611838),(350,13826097243),(351,8523358225),(352,1022420481855356980),(353,4612208489314839396384),(354,9224227824150619832372),(356,623990696393797923368652668980),(357,122609976574048),(358,180161578623172612),(360,8523825199),(362,68725584339012),(364,35736275566598),(366,17593729712135),(368,57181517570055),(372,9445881522748867059900),(373,140202699579596),(376,15638241320),(377,74357129228999522687541286),(378,222105711263776),(379,15638257704),(389,1076479072627450006),(398,140200551743650),(406,8389402718),(408,4280131071041754701829),(412,5838544903),(414,56080931921960),(423,794709),(424,4685972933314735030276),(431,4280027476154086752261),(444,125359158239381),(457,10134233141),(463,8560329696077518348423),(464,8117540287063730061449),(477,224306412503116),(480,6510272565),(486,98531513050719486512644174),(500,981902929958592674),(502,9076843046387409731671),(511,522471438348165179),(519,8389361709),(522,436900846203306001),(536,14351972260597132320786),(548,50583239688212),(552,2231322579063310909998977780138028),(561,567522276753776686),(569,999917878962077846),(572,4026966036),(579,14757823148216879308818),(621,12913288357382778961998),(628,57177356419089),(639,213861857525859),(641,15436906723),(643,4280113054993776877613),(644,68726725247036),(645,896276805966422057),(656,1062977070777794724),(659,2576113625202888476894500503994372),(667,53330676514864),(669,130300651741281),(673,1071984270166769830),(675,4026966052),(692,1024053),(694,57180980633648),(695,4362584081),(711,138554371571884),(728,131407076245678),(752,56628070391816),(754,1112516666678870180),(759,9335151509363249119420),(772,30528771529027799841030148),(773,68726389776452),(796,8389304385),(807,35062243352582663004487700),(814,1000293939417504606236000796722),(823,69825095983126),(824,9445881522749001294014),(826,1153061708313116862),(834,37480722248663321169739820),(838,222652312633348),(839,224851335888900),(840,495453140394188877),(841,1475820599486753849348),(843,29319956398883712733855748),(845,16979329111),(846,3318029),(848,3318031),(851,3252517),(853,3350821),(857,3285287),(859,216057927548972),(861,217707194990636),(863,222105241501740),(864,224854020571180),(874,4280086028997496553522),(876,2761029),(878,3318085),(881,3252551),(882,3318087),(884,220458121805900),(885,222657145061452),(886,217709342736460),(887,14942268070955837972498),(888,14757800630218742456338),(889,15052948535398095282194),(890,4612235521360984342605),(892,3318097),(894,224307217989731),(895,216060880781411),(899,3318111),(902,3187055),(906,1643868844672458756),(918,4612172464368527310884),(922,3542202753600629358668),(926,8523227183),(927,69826370871318),(931,1148557008569901229),(933,125908847091925),(935,60480052568102),(941,563010433339367465),(945,69825901404230),(949,59380540940324),(950,572025877991931983),(951,522468140014272531),(953,563013732343971899),(967,563000536661000252),(992,15302557813),(997,722988418703555085364703068164),(1008,5922721126019523290836145675747332),(1018,468396903785209861),(1019,468400752277233669),(1023,69827377741886),(1024,59380607868999),(1028,5704745013),(1036,6510313489),(1042,532533),(1043,106115691282594),(1045,9408979022452780179644),(1049,60480052396080),(1054,69827377872990),(1055,5704687652),(1057,6510256196),(1059,69827377872958),(1061,8523595835),(1066,3557064724),(1069,3320765255823988736044),(1071,968383332164452484),(1072,1139532216055480416),(1076,563007134804615245),(1080,68725181661204),(1081,1108004270019068039),(1082,69823350833184),(1083,4280113056093489889316),(1086,69825498669118),(1088,69825901346878),(1089,1044961022799683748),(1090,16913244367),(1095,4362567697),(1102,76171329691790631067287748),(1104,63775701377060),(1105,563017031416119393),(1108,55528894308372),(1110,76473634987712128386293907),(1111,4161183782),(1114,69827377856604),(1115,522471988305362964),(1119,563017031415726125),(1121,114905475416096),(1122,218254266122244),(1124,414377898519330836),(1125,217707195015209),(1126,53329065590801),(1127,10133700628),(1131,31131979875570177766735876),(1133,4612172464368527114300),(1141,27179261958),(1142,53332622876704),(1143,6510329948),(1152,3557081110),(1154,127008492937429),(1158,68727664844892),(1161,29139205799955),(1165,4649007398023202455628),(1170,9003056068993060470893),(1177,6308945939),(1183,56631627259945),(1186,69827377668156),(1189,1157565308946088000),(1190,454892702778163205),(1199,8523726907),(1200,6510190624),(1201,16913170549),(1203,69827377815646),(1210,522470889196527684),(1211,1071978770998018193),(1214,14228299911),(1219,125358553505876),(1220,16913301621),(1222,57177356402705),(1223,10000015447),(1224,1824005679048892420),(1227,6493974569610130817105),(1229,3136320334185749331972),(1232,53332488593440),(1236,9445881522749001416894),(1240,68727262117947),(1241,26642407428),(1243,224306882363473),(1244,9076838537839242789014),(1247,2147663891),(1248,9408965508355497582782),(1252,2751725573),(1253,225206922155048969),(1254,4648867771589669011500),(1255,37480722248671019093557292),(1256,56628405936150),(1257,3837206520499141869576),(1259,69825498669088),(1260,486445939729899561),(1261,507923),(1264,140204712845505),(1267,5839044670),(1268,53332018831392),(1271,5839044627),(1274,5838635016),(1279,1139531666433941652),(1281,12027628455864977121286),(1282,486445940736655439),(1283,1108007568553975958),(1286,3837386693622905561120),(1287,46731995906053),(1288,932333093527847048),(1291,3837386691975785865248),(1292,1459212464192790532),(1293,1135029716073300092),(1297,3320765255821505380356),(1300,950348591616016389),(1303,418872699906048006),(1305,46730720731144),(1306,4649011904371877331020),(1309,572024229395554336),(1312,2751725575),(1315,468429889805295621),(1316,127008023158934),(1317,1044962115666583639),(1324,76171329628733088586154132),(1326,1148538315932745878),(1332,7969952820926124441736),(1336,222105711403052),(1337,5838782483),(1339,1824027674583752780),(1340,1783495277937418316),(1341,1004420928631717972),(1342,906210193905181372407999758382),(1345,70126220933327874010955926),(1358,6308945958),(1359,8389304402),(1362,3837377684775725506565),(1366,31131979902594524645572612),(1367,468430992672694351),(1370,55531511914501),(1373,53332622876737),(1375,563007134804508732),(1377,53330676531248),(1380,118761685311583),(1381,1044942874816946247),(1389,47834259169287),(1391,69825297277007),(1394,522476937315917860),(1396,522469789684899860),(1397,53332421533776),(1398,5839142982),(1403,3557031958),(1404,6509994006),(1406,5704785973),(1408,1148545463832297679),(1409,53330676531260),(1415,307042379040186887255003611212),(1417,70125593703468927250366550),(1418,1062977070777933988),(1422,628947897455209185317934907527),(1426,139102651064525),(1427,6510329873),(1430,118761685901447),(1432,999917329072046230),(1434,8389140542),(1435,69827377815614),(1437,53329065574417),(1442,563017031415767085),(1444,495453138984640553),(1447,491573),(1448,1062977070777794597),(1450,69825498456112),(1458,8523358249),(1462,4685878361574743728172),(1468,30829305680793252013326340),(1469,563017029805056045),(1471,69826370846742),(1477,2140029502323630850052),(1479,4362256404),(1481,4362461216),(1487,125908511531156),(1492,495453140527947798),(1493,287230804238721886306389311532),(1497,130857387729111),(1501,5838979125),(1502,224855832305670),(1509,51682885386247),(1510,572016533283668015),(1512,1476534280),(1516,468400752277356551),(1521,68727664771132),(1522,57181517660207),(1523,59380607868976),(1525,122610379292876),(1528,47831507533831),(1529,631424986976103888759909777558),(1530,97314161885264),(1531,4648867771589668995111),(1534,31133160660864922755940356),(1536,486445940870750225),(1546,15301681248),(1549,522464291522715668),(1550,15436906601),(1555,3689713644246086500356),(1566,77078356151939224357576866),(1568,495453139051847728),(1572,127008962683044),(1573,869283245211328532),(1578,459414994304696340),(1581,9445881522749001294017),(1582,55528894382085),(1585,1139531116745236676),(1587,6510272532),(1591,53332152754193),(1598,56630687875113),(1599,2147663877),(1601,6509740040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d212ec25d00e9 0x1cc03a407b80f6 0x5ee0bd807480e7 0x1d20d2c1a500e9) (w 0x5e403a41a7834e 0x5fe0bf807482f3 0x1d203cc07900e9 0x75403a41cd839a)) (q (w 0x1d60e8807483ab 0x2ca0d5c1af0355 0x39c48940b381a2 0x5463018150835f) (w 0x746120817d0a45 0x1f3217cc6150a49 0x914006411b8236 0xbf62ff876e85f7))) (q (q (w 0x2aa140c2810211 0x216a17fc31f0b4e 0x12bc26784eb03de 0x9d432e41ef8c46) (w 0xae0158170860b 0xc4e3ee8c15157d 0x252c41581cf10c1 0xb7c3f187a70c22)) (q (w 0x73e21982cf05da 0xb7e1c781a70a85 0x73e06781cf08f1 0x74a176c69b0fc5) (w 0x28d20d6c169035a 0xb442a431587a6 0x7f40ec402d805e 0x119a0b3c57502ce)))) (q (q (q (w 0x1f7a18bc46907f2 0x278402c43198aa6 0xcae0358046864b 0x1a197cba90f91) (w 0x9841a44007848a 0x18dc2d381f70146 0xcce12286730cea 0x183c2c381790a3d)) (q (w 0x834109816882f3 0x84e57e87a6841b 0xb6219ac0e71189 0x120c36a42d985c2) (w 0x12cc0968090866f 0x26cc05640918282 0xcee4f087e2815b 0xb419fc0bd0891))) (q (q (w 0x16444e043418172 0x1f340cf80b68687 0xd160728bf2816f 0x84a053c0a70205) (w 0x20943d14213869e 0x1e8a109c2130693 0xb32048c7cd0122 0x1a12012c109004a)) (q (w 0x20cc2df841b040a 0xc0418189c10b22 0x223c2b782571726 0x2abc20042578286) (w 0x1bac26b837b0b2a 0x174421484b708f6 0x21c2238449084a 0x1c1c07280eb004e))))) (q (q (q (q (w 0x42408182cd0d42 0x4ec0688b9305ea 0x1874146865b04ae 0x17fc27387e30c5e) (w 0x1aec0338334810f 0x141c169804703ca 0x2f940a1888f043e 0x21da033c5ff09fa)) (q (w 0x4241668025004e 0x19c09d85ff01a2 0x1f7a033c34f010e 0x18e40338087869e) (w 0x50e1a787a680cf 0xd3c3e8406780ce 0x19c19ac28d04af 0xd6c2f9815680cf))) (q (q (w 0x15cc12085210a3e 0xe94106858e82af 0xbc40e8851f06d2 0x21a0e8c24102fa) (w 0x19e03380878aa6 0x89a1a5c34f0fc5 0x2492113c78f06b6 0x165450b85bd09f6)) (q (w 0x93c03f43538826 0x258429b80d90256 0x84093407f8282 0x2ab2010c109059a) (w 0x30c066821904da 0xb8c16980210182 0xbd434e807f059e 0x13d424581411726)))) (q (q (q (w 0x5241a981c70942 0x154c178817d12c2 0x382010c22f0282 0x87c4758109004a) (w 0x283417a86dd0292 0x8bc01087c10f8e 0x1f242a982130c5e 0x19c3d187c50282)) (q (w 0x964b180908043 0x8603387c50042 0x3b2033c1410361 0x3bc16c40918976) (w 0x6b206cc13b0aa6 0x4202fc1d300be 0x20c307805705d2 0xcea070c0050cf6))) (q (q (w 0x84093c34f01f6 0x3ec3f1412b866a 0x6b605d80e081f7 0x6c6133807b02d1) (w 0x79c0abc2cf02ad 0x3443f184b9001e 0xbc40be81ad069e 0x1302007c0210256)) (q (w 0x19ec132829500ae 0x12e42078150835b 0x1f8c3ee84fd17ca 0x3c0d6834f0fbe) (w 0xcd404380210256 0x16145a888a0801f 0x15c00882cf06d2 0x1433d808301c2)))))) (q (q (q (q (q (w 0x1f243e282f1016e 0x15e3008021001e 0x15c041c3c10f85 0x2ab202bc00f0f8a) (w 0x15d40b381fd13b6 0x2784041408784de 0x5ac0b680870f9a 0x9bc5f280510412)) (q (w 0x1f1c27e83210cb6 0x842a987c500ae 0x2682028c00f0f92 0x15d43e64057895e) (w 0x1f043e381ad15ca 0x3c3e4815f02fa 0x542043c02100a2 0x63c3e3874f0b2e))) (q (q (w 0x1ec0d881cd05e2 0x2064207873704ce 0x21c0d687cd033e 0x154c02887c5048a) (w 0x86010800f0f92 0x319c4b08c7f0569 0x1f0c0778131027a 0x3c3e487c50042)) (q (w 0x8609e8960801f 0x22b400c817f04a1 0x5e400881f70872 0x140417b81f50c1e) (w 0x14613f81a5034e 0x21e031807b0501 0xc1c19180a70d75 0x21c0e9818f115e)))) (q (q (q (w 0x202442a820102be 0x9ac06b82f7020a 0x1302043c00f0286 0x44c61e82e909ba) (w 0x19ec00280b50c1e 0x21e0938086816b 0xcd205bc2670e71 0x2c040284087810e)) (q (w 0x14617b861b0a02 0x38603980790031 0x1a340d3843b1451 0x3ac0738a8308f6) (w 0x2e4c17a810301ca 0x1e9c273813b01a2 0xbdc30d8005069e 0x41619a800f0716))) (q (q (w 0x41400780b50695 0x4dc4678a5c816b 0x78400b80110182 0x99405d822f022e) (w 0x2d41a5867b0c5e 0x3c1c58087048a 0xf9c0dd4017820a 0x147c29181d11602)) (q (w 0xbdc280817d0482 0x3040f340b58716 0x1f742ba84b9053e 0xd3c00b863b016a) (w 0x3c0438105048a 0x8340f480e0802f 0x148c1f3858f000e 0x14040be82410a3e))))) (q (q (q (q (w 0xcd2043c2f7048a 0x2d61a48017802e 0x71c20984cb09ed 0x19e0a0806712c2) (w 0x1f1400e89e10169 0x2dec5fb4105802e 0x41c2e684ed17c6 0x2de419c8adb1796)) (q (w 0x34c06289010446 0x31540778bbb0f9a 0x9bc08287c3031a 0x1f1400785290cb6) (w 0x2d605a8321002e 0x16fc2de823f132d 0x246c1f282bc820b 0x13d42088413075e))) (q (q (w 0x1fa089c49b09f2 0x16f427589b70916 0x2ac3608591029e 0x2c0c12783010606) (w 0x51c5c983210a6e 0x11fc1f3801080ff 0x49e20889b7075e 0x13e42de83fd09b5)) (q (w 0xb4c360814f024e 0x17bc2b9807f05c6 0xbd434e87070226 0x5dc03d827912c2) (w 0x52453d873705fe 0xe2c02889871726 0x196c317822f05ee 0x117c05a800f000a)))) (q (q (q (w 0x5c3e281470642 0x5c3e28321004a 0x1464f087a2804b 0x22203fc017004a) (w 0x52c208834700f6 0x4f439b84f904ce 0xc6c199819f1032 0x1e8c122807f14f6)) (q (w 0x186c002865b004a 0x5c3e280b5001e 0x1f0c03387c4804b 0x22600b802500ff) (w 0xa5418d8beb1351 0x2243d1867b04ca 0x5c05a800f0c36 0x22c12e823c8227))) (q (q (w 0x22e2d381a5063e 0x914043898f0591 0x44c3e680890f46 0x3c3e280250f86) (w 0x1e92007c0b5002e 0x32c17e401781b6 0x21e19287a6804b 0x2152044cafd01f6)) (q (w 0xd3c04440b58366 0x32e4d988ca8113 0x36e280856103e9 0xac45d483010685) (w 0x86c5d540fb832e 0x15cc32b82870b62 0xc044e085910b7e 0xca41fa82cf05a6))))))) (q (q (q (q (q (q (w 0x258427c80390492 0x17fc25681411576 0x18bc007855f04a6 0xbca089c089045e) (w 0x126c17e844511ae 0x16442df85730cae 0xb3c16983011382 0x272401c82490652)) (q (w 0x44c3ef813b01a2 0x157c129861d0bfe 0x224117862f001e 0x49e5f3841e8227) (w 0x25d2089c4e70225 0x8144e785830e2a 0x17fc41985bf0826 0x164450d86748257))) (q (q (w 0x14144f483010256 0x51c29b8ac3141e 0x1f8c3f886810052 0x196c19082530226) (w 0x3c2af845f0112 0x44c1a780868227 0x18741a280fa8227 0x44e089834a8257)) (q (w 0x111407284251371 0x195c24d80d10206 0x2ac2c885bf0ae6 0xc84317861d0bfe) (w 0xca41808039059e 0x139c09d855f04a6 0x2241178113001e 0xe61a5834f010e)))) (q (q (q (w 0x29040638505006d 0x105c014864f141e 0x17fc27a84f907ea 0xe409e84ab08be) (w 0x2a7a01bc00f0112 0x18743ef819705e6 0xdc01c800f0abe 0x14042b08182810f)) (q (w 0x24342b9835b0fba 0x17542e681e70892 0x21c06888710972 0x139c01b80390bfe) (w 0x40a01bc28d04ae 0x14144d9802904e6 0x81420b86850d76 0x1a42c885bf1692))) (q (q (w 0xc0c18389d30cf2 0x14dc1948a7b0602 0x196c3e6862f028e 0x1f1430e845f0abe) (w 0xe6007803704a6 0xe4190812d012d 0xe601b87c5001e 0x74028c03700a2)) (q (w 0x11ea00ec0370f8a 0x13e407285b50a16 0x188409e82b30206 0x52c09584b30bda) (w 0x157c30e8b3b0e6e 0x1f3418d865b14f6 0x1e8c00787c500a2 0x21e01b87c90072))))) (q (q (q (q (w 0x66c07e86a50f95 0x15f445140898fea 0x165c310827503b2 0xcbc07d82b1055e) (w 0x1f240cb80870112 0x196c53d85050abe 0x1f3422f801d0052 0x3c3e2805112c6)) (q (w 0x4201cc0370072 0x3dc02a8a5d03be 0x14042d285a70356 0xe2c5d9827f0ac2) (w 0x7401482410072 0x117c01b800f0f8a 0xdc04187c4803b 0x7403f4039803a))) (q (q (w 0xd42d84051806e 0xa1c260825f03e2 0xc6c0a5834d17d6 0x19ec13282950176) (w 0x31bc39b80510f46 0xe43e287c30f9a 0xd60078037003a 0x8ac111875b0fc1)) (q (w 0xb9435581330fee 0x51c29b828b024a 0x1462af82531586 0x173c276857b0565) (w 0xabc034813517fa 0x178463e8a9d14e6 0x3bc0ac819705c2 0x6cc53940558abe)))) (q (q (q (w 0x3bc5f88107026a 0x1f143e1800f027a 0x1fe01b8035003a 0x105c4db81c104d1) (w 0x26c40ec40838826 0x170c2be84b30086 0x2f640c880690106 0x15403f81b9037e)) (q (w 0x3bc0ac85fb0cb6 0x157c01c803500a2 0x3c3e2801d0f86 0x9d40ec4055806e) (w 0x320a03fc2b1055e 0x90c125807f036a 0xd402880ef00aa 0x3c32d87c50072))) (q (q (w 0x3e01b801d0f86 0x2f9c284831508cd 0x15f42e6862513b2 0x7612982e5168a) (w 0xd603487f713e9 0x24cc4f7856d0705 0x94c0cb819503e6 0x7453886e50606)) (q (w 0x26440de403781de 0x74538803714e6 0x94c01a85fb01de 0x7401a80430abe) (w 0x3bc2fd855f04a6 0xde434841e803b 0xe65f182050c7d 0x2c94175803f08e1)))))) (q (q (q (q (q (w 0x11f400284330c3a 0x14617382c28087 0x57c0be81530fb9 0x7a40f58203059e) (w 0x73a02ac23701ba 0x281c072847d15f2 0x5a2041c00f0c3a 0x21e03c82f102fe)) (q (w 0x17ec028c14100a1 0x22c0518346812f 0xc6c12282670296 0x26cc48040a3800a) (w 0x31e07f8a588157 0x31a07bcaf90fc5 0xa7414d81e90a06 0x174238885f056e))) (q (q (w 0x187423e89050532 0x17600282370866 0x3c02e8043001d 0xe82021c4e70106) (w 0xeac03c83e1015e 0x11f41c58a490762 0x5cc335405d86ce 0x137c0084079861e)) (q (w 0x2be12385c08107 0x3c2063c61f0469 0x3c61878225043a 0x114207dc10f0031) (w 0x140fb40fd97ca 0x44e002882681ff 0xfa2095c00504f1 0x1461e412d800a)))) (q (q (q (w 0x4d6002831c8267 0x217a049c0050125 0x1401f4137800a 0xfe0758380800b) (w 0x3fa076c02f01d9 0x884008414184c2 0x1084008415398c6 0x1aec07c80aa82b3)) (q (w 0x2f342bb87348157 0x1e439e84890ada 0x80416b80ab05a2 0x9bc0b980f08157) (w 0x59e1a787c281e3 0x13fc2eb8aeb0861 0x5ae30081710d4a 0x1fc20b6c0cf067d))) (q (q (w 0x8c00b417f8506 0x96c0a040178086 0x1fcc02187d48283 0x1261a080488307) (w 0x6463fc80430fb1 0x6563d880430f49 0x66e3e880430fc9 0x67e23c820110a9)) (q (w 0xae2a3802b08f1 0x26dc137833711dd 0x29dc59382590b86 0x1bf435f86010d0a) (w 0x8435b86c50d82 0x112437783fe835b 0x1abc35a84ed0dfe 0x68405c802d01a6))))) (q (q (q (q (w 0x276c457804f16f2 0x212c1868b4f0992 0x170a0d6c1ad0c02 0xca093c685024e) (w 0x1bcc2eb865f1882 0x3e44578127076e 0x401682590892 0x5c409c80bd0006)) (q (w 0x9bc0678855014e 0x1b0437e86fb0c02 0x1aec35386b70d8a 0x10a42434001835a) (w 0x1bfc38385d709aa 0x68435786b50d66 0xff44ed88af009e 0x1804425830d12be))) (q (q (w 0x6b4000862b04e2 0x16fc20b89ce8003 0x1cf40788629099e 0x42cd818100f2) (w 0x15b41ea87348007 0x166c39e80f10b7e 0xb4418786290cd6 0x42cd8003017b)) (q (w 0x31740f184788003 0xe13780cf15f2 0x13e457804f16f1 0x180413882d70511) (w 0x1afc53b814e81e3 0x4f401080f10d82 0x544804127819e 0x215423c80ab01d6)))) (q (q (q (w 0x5613780cf18ba 0x2ae06782dd15ed 0x520b8c2dd0205 0x29e200ac001024e) (w 0xc3c086894d0036 0x2ba00dc26f00f2 0x1a4400d4079883a 0x166c05e80cf0b36)) (q (w 0x53a000c001002a 0x3c436081cb07fa 0x107412c4015827a 0x1adc2de85bf0d8a) (w 0x5401080f10d0a 0x9642c18a7c802b 0x105c38687170d8e 0x1aac353841d0826))) (q (q (w 0xac2a3816b0d4a 0x13c0ec89cd058e 0x5406b80d3018a 0x1a4a001c00304de) (w 0x39c09e81090172 0x11e403c811501d6 0x66c001826f02e6 0x1f4a000c001019e)) (q (w 0x2001c7ed0086 0xbc6134001904a 0x2ac46484f9004a 0x4f405984ad1086) (w 0x2c94165401581ae 0x543e7401b920a 0x30424d89fe802b 0x394262810309ea)))))))) (q (q (q (q (q (q (q (w 0x232015ca49120a 0x126c25e813d1186 0x133c327404f8e96 0x4f401084ad11da) (w 0x13c3e480d70c02 0x43ef854b183a 0x434293404f8fe2 0x3c442a80b9035e)) (q (w 0x9bc067813d024e 0x174008408d8ab2 0x17648284e509be 0x122046c08d0001) (w 0x156400d87c501ae 0x4027808d0fc6 0x13e1a787ce8093 0x10c000854b00ba))) (q (q (w 0x1243f280490306 0x2343e840018086 0x316c0ce40498002 0x186c0ca867b0266) (w 0x20943ed800f0c22 0x43ea87d90092 0x33c0cf4001867a 0x1f7a000c0010093)) (q (w 0x5840d98109027a 0x117c0c180cf10aa 0x29241c9801a80bb 0x2be407385268037) (w 0x9bc30082ad01e2 0x23642a82a71152 0x2be13f818f02c1 0x1f72046c0cf0119)))) (q (q (q (w 0x35c41f88a9015e 0x17400d808d0f8a 0x4f4015401b8002 0x117c021819b009e) (w 0x124000805d0036 0xae21181588037 0x12652480e501ed 0x22a40b080130fd5)) (q (w 0x1243e680d7107e 0x43f8845f0322 0x57c62440138036 0x33c45488550fa6) (w 0x43e88167031a 0x6e009817f031a 0x3bc48080b513e9 0x4c00d87d9019e))) (q (q (w 0x165c03c40018002 0x39c05c86930d76 0x3c40cf8109014e 0x33c57c813d0156) (w 0x2e45c540138aa6 0x3c40cf80eb01ce 0x3cc0678af9027a 0x4c000401b84de)) (q (w 0xc2c4bb87448027 0x67459d812d09ca 0x2e7c3a580c1097a 0x1f6c001847d164a) (w 0x274449f80e50102 0x4c00b80230aae 0x20400a40178002 0x4c00b800f0aae))))) (q (q (q (q (w 0x2bda009c8250002 0xeb4631802b0422 0x3d4070801906de 0x14026847301ca) (w 0x16592847d0596 0x47c01680251559 0x202413780a702da 0x3cc06b80f10d76)) (q (w 0x1f1406b826f033e 0x202002c059000a 0x117c0cd80050aae 0x16000801300b2) (w 0x143f1801b0001 0x41e081908003 0x600287e3000a 0x22d2002c15f05f1))) (q (q (w 0x1ffc43e818b03de 0x13940414013908e 0x5e00787ce802b 0x200dc2f11629) (w 0x2b7c3b640018ad2 0x2c400c402589a6 0xdbc09684e5165a 0x27fc22c84bd033a)) (q (w 0x2c94308843308fa 0x13ec00281b8805b 0x19c0378190800b 0x14c1a840498fc6) (w 0x1cfc4f389db0562 0x94c01a80ef0612 0x1794439404f8abe 0xdb415b847d05e2)))) (q (q (q (w 0x14e000817d0866 0xdec598405d8fb2 0x56c10780e5098a 0x252033c593027e) (w 0x1fc403cc74b110a 0x1f64021819100ce 0x292c176405d80ba 0xbec030817f0ac2)) (q (w 0x17402487af08be 0xd400540618002 0x1fc188824b0d96 0xabc158859704ea) (w 0x4c40cb8ba914e6 0x117c17d855f01de 0x62033c0010f5e 0x1d0c004839f086e))) (q (q (w 0x53444e898d07d6 0x57c11681850a3a 0x5fc2808c490ac2 0x9041b6806100ce) (w 0x117c17d855f001a 0x402e80490f5e 0x14bc56585bc8093 0x4d403d81650b22)) (q (w 0x1bc3ed8c010e72 0x9ea02ec0230aa6 0x17414280bb048a 0x16142f584fb0fa2) (w 0x2c4c44185730b0e 0xdb4178801b0bca 0x14c0be843f0a0a 0x17600080490046)))))) (q (q (q (q (q (w 0xadc23e8b2d0339 0x18600080490e96 0x19e09f807d02b5 0x10fc142825316a9) (w 0x26cc0d188ca80fb 0x24a040c107037e 0x67400881c9045a 0x52c04080631422)) (q (w 0x44c4c680850e72 0x36c151815f030a 0x5fc2808c490ac2 0x4f44b089c900ce) (w 0x1742af807d0176 0xdb4024802300c2 0x76c14240678002 0xaec465407d887e))) (q (q (w 0x2ea42df80ff1366 0x19d40bf85910b56 0x13d433884c50c36 0x126c0ce813d1392) (w 0xa5418d87470ae6 0x157c03e827d0cf6 0x8c03387db00ba 0x1f4400080610092)) (q (w 0x12603080490046 0xea02ec61f0289 0x1242c9801b0ae6 0x2c4a030c00102fa) (w 0x1414030805305e2 0x2c4a030c00102fa 0x1842a5855300a6 0x186000817d0a0a)))) (q (q (q (w 0x1ce2033c0970091 0x65412281b1038a 0x66c178805300ce 0x4024817d00c2) (w 0x7a406e820280a7 0x30c19c81ec80c3 0x8463380cd020e 0x14c033c0ef027a)) (q (w 0xf8c02f83ae80fb 0x1c02a858f01c2 0x17cc06c87a7048a 0x312444183190fbe) (w 0x18ec1b682f10036 0x1f4000817d0092 0x8cc349400780a6 0x30c19c868d0d7e))) (q (q (w 0x41c63f816f042a 0x18200dc13b171e 0x47402440538002 0xc5c5014055800e) (w 0x23142178a7313de 0x7202fc0ef0dc6 0x2db4020401d809e 0x12cc4eb80391362)) (q (w 0x188c2fd8a3b00ae 0x2b244b340418092 0x1243ef82b708fa 0x106020804f8002) (w 0x1adc15786e1007d 0x14c42be82930ba6 0xc34187803b0a6a 0x1f540cb8b370b26))))) (q (q (q (q (w 0x4f4027403b8abe 0xee024803b0082 0x16d42dd80050a61 0x104c48d82070ae6) (w 0x17ec02b832d0476 0x157c024819706da 0x4f40cd40058336 0x1601d8183000a)) (q (w 0x15843e8853b0a39 0x1404024824106da 0x1e40008007000a 0x14024863b0cb6) (w 0x374004403b800e 0x1ce41cf8155086e 0x5344c6804307d6 0x57c01e889d0a3a))) (q (q (w 0xec1b68c490ac2 0x10fc12080050a02 0x1c024855f0c76 0x3a44fa40058002) (w 0x15ec155400981de 0x194034805f0dda 0x94077866f0012 0x2600280070092)) (q (w 0x1fa012c0670009 0x165c2e78463117e 0x65c5d482b1055e 0xee2af80ef0bf6) (w 0x164410381b70b79 0x14740c483cf0ae6 0x158430d83ed113a 0x18ec12087e506da)))) (q (q (q (w 0x1f7c00085010092 0x1542fd80250076 0x157c0048049000a 0x1a5c0924005800e) (w 0xcb401089c917e2 0x55c45a4007827a 0x2c3a004c001044e 0x164c0ad84cf09d6)) (q (w 0x3c03787ce804b 0x105201fc34f000a 0x2cec4d98a2314f2 0xa5a020ca41119a) (w 0x3c3e6867d038a 0x38a024c001048a 0x1407f825b010e 0x7fc12681e90452))) (q (q (w 0x4122824102fa 0x13c1788178809f 0x91402480bb04f6 0x13e000800502fa) (w 0x211c00986f10609 0x29dc3748b6d13b6 0xe4477857b0992 0x117c04c84b3116a)) (q (w 0x1f344b1811b0c46 0x157c00787cf0a0a 0x6aa009c005009e 0x16a4151808504c6) (w 0x15840a582a5080a 0x2ecc13f809501b6 0x1f2439b87c30a02 0x27240128041011e))))))) (q (q (q (q (q (q (w 0x141409e84a10962 0x18ec027855f0f9e 0x3c01f87a30026 0x2312009c001000a) (w 0x13d453c89b3137e 0x4f44b089c91482 0x1f3c3d1804f0026 0xd3c01f8005001e)) (q (w 0x9607d80fe8027 0x6201cc35b05a9 0x7fa01fc07100ee 0x410540418002) (w 0x1560008228809f 0x37a02bc00101b9 0x40f4405f8002 0x196000822e80c3))) (q (q (w 0x902034c001046d 0x412640778002 0x1f6000812a80f3 0xa4203fc00104f5) (w 0x414a40818002 0xa600080288107 0xa62042c0010201 0x414f40878002)) (q (w 0x23e00082a0811b 0x7aa049c0010549 0x400640978002 0x2660008116801b) (w 0x5f2053c00102a1 0x413240ab8002 0x2c60008244815f 0xb12059c00103ad)))) (q (q (q (w 0x416040b58002 0x2ee000817a8173 0x22205ec00102e9 0x405140898002) (w 0x2625c80088003 0x111a01cc0390e69 0x9c0c780a3830e 0x3ac11f869300ea)) (q (w 0x4ec5c788750212 0x276c39d807b01a2 0x143e285ff057e 0x4c17883090156) (w 0xbc404980e2804f 0x1540208061000a 0x1e9c05f80b100fe 0x4c03b80ab004e))) (q (q (w 0x4c3f18b65004f 0x65c13f87de80eb 0x306c39a407f831e 0x14c457483f90ba2) (w 0x17fc2c9815b041e 0x1c40d540c58abe 0x10342d480930136 0x9fc06d8561080a)) (q (w 0x1f7c2808bb3012a 0x1cec068814b018a 0x1f1432d855f09d2 0x1d43d3845f000a) (w 0x4c3f1802700fe 0x4fc04480c4804f 0x243e24071832e 0x2ac0138013000a))))) (q (q (q (q (w 0x1bd401c400985e2 0xef41f8889d107a 0x2ecc04a85610b22 0x181431d865b00ee) (w 0x1c43ef85010c46 0x117c004855f004e 0x4c28280050f8a 0x2600980050242)) (q (w 0x1c2c0058bbd06bd 0xfe439a84d50e0a 0x172c2e686290a5e 0x199c4ed888101d6) (w 0x2e2ff859316fe 0x9e12582430d7d 0x1f9201cc0e71465 0x140098009001e))) (q (q (w 0x11f40268018800b 0x15c00a8009810e 0x1f8a009c02d164a 0x1f441848013166a) (w 0x1eba00ac06f0f8a 0x143d480130096 0x5600a87a30f4a 0x1a3407c83610145)) (q (w 0x1f74068819905a6 0x3ac0028309064e 0x17fc5c982390062 0x276c5b2813b0612) (w 0x3054184800b0612 0x50c0028015069e 0x2ec02a4015802a 0x442088a68805b)))) (q (q (q (w 0x131427284df09ee 0x21c07081370012 0x444118400988fa 0x24018c06100ae) (w 0x10cc23e8013027a 0x1d8c50b80d480af 0x17c016406f89fa 0x20402b402d8032)) (q (w 0xbdc58e80c680af 0x23c05c87c90bea 0x25f41c6806f0166 0x1f1c058865b008a) (w 0x17e0028987017e 0x26cc3478a79029d 0x3040b8810301ce 0x4f400f80bb00aa))) (q (q (w 0x1740fc401f8042 0x1f2430f82f70716 0x4240b1806f09f6 0x104060815f02e2) (w 0x18421d80f5009e 0x17c00f8019014a 0x2fc09e89870042 0x15c3e387c10f9a)) (q (w 0x54058865b0102 0x16c026401f800a 0x10401880188083 0x1a431d808708fa) (w 0x7c31d80490866 0x25c0164019802a 0xb602587e2803f 0x1f743e280318026)))))) (q (q (q (q (q (w 0x1401480050032 0x1401887dc8033 0x75200cc0190f8a 0xb7c0d3859117ea) (w 0x62018c07305ee 0xb43ee4041869e 0x92016c0050082 0x2f405d81a7034a)) (q (w 0x96058816903aa 0x18c03d80470e75 0x2cc04280e2808f 0x2fc0328079021e) (w 0x40c09c80328093 0x1d3c07e82a9155e 0x7ec0058be512be 0x92005c4fd0b26))) (q (q (w 0x11c00587df05ee 0x1460a87dd0642 0xb406880490282 0x1040588019087e) (w 0x14014400b802a 0x143404f86be805b 0x2ad431f85d50d1a 0xa9c17e844905de)) (q (w 0x251425c8a9f1362 0x17fc3f1862301a2 0x1401687dd0aba 0x2dfc065856c8067) (w 0x1062cc895f0cd6 0x291c347899b0159 0x212c0c980270232 0xa3c1dd86ed0dd6)))) (q (q (q (w 0x11e25b84a5054e 0x10433385cb1549 0x2a92020c5990aba 0xfa024c361116e) (w 0x1afc082868d014a 0x195c050857303ba 0x1403286210b96 0x9dc4e58038807f)) (q (w 0x1afc35d868d1366 0x199201cc0a90ada 0x1041878039007e 0x126c023859912be) (w 0x17fc2ae8049054e 0xb444af8038807f 0x18242e68adf0b32 0x312c024803f088a))) (q (q (w 0x344153832b0e76 0x15742ff8033017e 0x2c00a802d0fba 0x1f62005c0050032) (w 0x1400587d30096 0x9420e80b68033 0x1f5407082f70062 0x4f42ac802100de)) (q (w 0x2fc04b801f008a 0x1f4401480b10032 0x1400a800b0fa6 0x2e00587d102ce) (w 0xbb4005401580ce 0x543ee804b002a 0x364001400b800a 0xcc200ac00b000a))))) (q (q (q (q (w 0x13e41e681090b6a 0x128437288eb0d1a 0x25840e3819901ce 0x87c50685fd03ca) (w 0x153c27e8147142e 0x2c0c8801300b2 0x66a009c01501b2 0xa3400cc00b069e)) (q (w 0x4e0058013002e 0x54009860300a1 0x4e06c800b0336 0x1fcc04382b91491) (w 0x5600587db0026 0x2c00a8019002d 0x1fe4077801a802b 0xa3400b800b0046))) (q (q (w 0x281200ac00b002a 0x2d200cc1c7136e 0x3fc09a809d025e 0x4142df858b047e) (w 0x11fc0e5802b0022 0x1b040a780190772 0x1f431782e305a6 0x1400581dd0ae6)) (q (w 0x128424581288023 0x93c360814f0032 0x4458185370606 0x67403e85ef0ae6) (w 0x1ce403d81770116 0x2e4c0cc81490d3a 0x64431785590042 0x10c190814700a2)))) (q (q (q (w 0x4c0c1800f00d2 0x1400580030bfa 0x4600580150336 0xabc2ea81c315d9) (w 0x31fc061833916f2 0x4ec5c78107042a 0x46008801301de 0x14c00480670fb5)) (q (w 0xf409e80690162 0x5c00580110f62 0x2c3f2834f0016 0x4403387a48013) (w 0x1ce2009c0090086 0x113c1bc881902a6 0x2bc041801f0936 0x10c00680bf0132))) (q (q (w 0x3600280b10012 0x574396841301d9 0x32401084b30476 0xc2ac800d0aea) (w 0x140058013002e 0x103c053400380ce 0x342538090801b 0x182c5f2876b005e)) (q (w 0x362ba84fd042e 0x4600180110f4d 0x23451781230625 0x40c19c80c10186) (w 0xbb43ee80ef020e 0x4e00580050336 0x4c09c80010e75 0x1f7460a800d0fbe))))))))) (q (q (q (q (w 0x44058819b05da 0x2c00280030012 0x1b42e981148003 0x15d42fe88db0216) (w 0xb6c3b940038016 0x421f800e801b 0x260ed80018012 0x240cd801d05d9)) (q (w 0x2004c00b0002 0xa40cd400f8abe 0x2c00080050023 0x1be401b85bc8027) (w 0x90c12a80270396 0x40058575001e 0x4c0d482ec802b 0x1c3ee40178002))) (q (q (w 0x1e00080050026 0x66000806b17a1 0x540ec880113cd 0x24007824b0486) (w 0x56000800b0aea 0x21a420f86d91431 0x545f385c3006a 0xec00680190006)) (q (w 0x24003857500ce 0x5c31d8989001e 0x2c000801301de 0xa340084003800a) (w 0x1400580030002 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h44 h53 h56 h60 h64 h76 h79 h91 h100 h112 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753783 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1081 21),(R Z1983 u167 167),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z286,Z1288,(R u37 Z2278 37),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨(R u12 Z576 12),Z1553,(R u121 Z2516 121),Z3704⟩,⟨Z926,(R (R Z1787 u33 33) u36 36),Z2771,(R Z4025 u112 112)⟩⟩,⟨⟨(R u1 Z36 1),(R u21 Z1133 21),(R u100 Z2044 100),Z3105⟩,⟨Z404,Z1340,(R u14 Z2333 14),Z3388⟩,⟨(R u14 Z689 14),Z1606,Z2590,Z3854⟩,⟨Z959,(R u100 Z1857 100),Z2824,Z4066⟩⟩,⟨⟨(R u65 Z71 65),Z1187,Z2135,(R (R Z3180 u64 64) u190 190)⟩,⟨Z459,(R u21 Z1456 21),(R (R Z2377 u78 78) u112 112),Z3525⟩,⟨(R u14 Z793 14),Z1650,Z2642,Z3913⟩,⟨Z1016,(R u101 Z1892 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4102⟩⟩,⟨⟨Z139,Z1219,Z2181,Z3227⟩,⟨(R (R Z506 u76 76) u78 78),Z1513,(R u79 Z2424 79),Z3644⟩,⟨Z894,Z1732,(R u100 Z2676 100),(R Z4000 u112 112)⟩,⟨(R u21 Z1053 21),(R u101 Z1933 101),(R u121 Z2934 121),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z2954 57)⟩,⟨(R u79 Z331 79),(R (R Z1311 u28 28) u154 154),(R u37 Z2290 37),Z3321⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u27 Z1560 27),Z2551,Z3756⟩,⟨Z932,(R u100 Z1798 100),Z2798,Z4032⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1143 21),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),(R u27 Z1358 27),Z2340,Z3495⟩,⟨(R (R u14 Z694 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3870⟩,⟨Z981,(R u100 Z1864 100),Z2851,Z4071⟩⟩,⟨⟨(R u1 Z91 1),Z1193,(R (R Z2143 u44 44) u170 170),Z3187⟩,⟨(R u14 Z465 14),(R u85 Z1475 85),Z2385,Z3551⟩,⟨Z797,Z1654,Z2646,Z3982⟩,⟨Z1032,(R u101 Z1898 101),(R u57 Z2918 57),Z4117⟩⟩,⟨⟨(R u12 Z155 12),(R Z1230 u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),(R u14 Z1517 14),(R u79 Z2428 79),Z3661⟩,⟨Z899,(R u100 Z1750 100),(R (R Z2695 u120 120) u124 124),Z4004⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R u121 Z2938 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1108 85),Z2011,(R u121 Z2978 121)⟩,⟨(R Z349 u69 69),Z1319,(R u101 Z2307 101),Z3328⟩,⟨(R u79 Z657 79),(R Z1577 u15 15),(R Z2563 u178 178),Z3773⟩,⟨(R u27 Z941 27),Z1808,Z2806,Z4039⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R Z2086 u33 33),(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3501⟩,⟨(R u79 Z771 79),Z1637,(R (R Z2616 u59 59) u179 179),Z3901⟩,⟨Z990,(R u100 Z1868 100),(R Z2855 u120 120),Z4078⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1198 56),Z2161,Z3206⟩,⟨(R u14 (R u12 Z472 12) 14),Z1501,Z2394,Z3611⟩,⟨(R u21 (R u1 Z842 1) 21),Z1658,Z2651,Z3988⟩,⟨Z1038,(R u37 Z1906 37),(R u57 Z2926 57),(R Z4124 u112 112)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1242 57),Z2217,Z3259⟩,⟨(R u27 Z528 27),Z1527,Z2450,Z3668⟩,⟨Z906,(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z4014⟩,⟨(R u85 Z1068 85),Z1958,(R u121 Z2942 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1112 85),Z2026,(R u121 Z2982 121)⟩,⟨Z400,Z1336,Z2325,Z3357⟩,⟨(R u14 Z675 14),Z1588,Z2583,Z3818⟩,⟨Z946,(R u100 Z1846 100),(R u56 Z2814 56),Z4043⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1445 u76 76) u91 91) u124 124),(R u14 Z2348 14),Z3519⟩,⟨(R u14 (R u12 Z788 12) 14),Z1643,Z2632,Z3908⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1879 37),(R u56 Z2869 56),Z4088⟩⟩,⟨⟨(R u65 Z126 65),Z1203,Z2167,Z3210⟩,⟨(R u14 Z476 14),Z1507,(R Z2406 u15 15),Z3633⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u60 (R u56 Z2658 56) 60),Z3996⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R u121 Z2930 121),Z4131⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1268 121),Z2221,Z3263⟩,⟨(R (R Z562 u76 76) u91 91),Z1539,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3694⟩,⟨Z922,Z1763,(R u56 Z2766 56),Z4019⟩,⟨Z1076,(R u37 Z1969 37),Z2946,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1083 21),(R u101 Z1986 101),(R u57 Z2951 57)⟩,⟨(R (R Z294 u69 69) u78 78),Z1305,(R u37 Z2281 37),Z3317⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u27 Z1554 27),Z2537,Z3706⟩,⟨Z927,(R (R Z1788 u33 33) u36 36),(R Z2778 u53 53),Z4026⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1140 21),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨Z405,(R u27 Z1352 27),Z2335,Z3445⟩,⟨(R u14 Z690 14),Z1609,Z2591,Z3866⟩,⟨Z968,(R u100 Z1858 100),(R Z2832 u53 53),Z4068⟩⟩,⟨⟨Z87,(R u56 Z1189 56),(R (R Z2138 u44 44) u170 170),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u21 Z1458 21),(R (R Z2379 u78 78) u112 112),Z3545⟩,⟨(R u12 Z794 12),Z1651,Z2643,Z3916⟩,⟨Z1022,(R u101 Z1894 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z141,Z1220,Z2188,Z3231⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1514 14),Z2425,Z3645⟩,⟨Z896,(R (R Z1734 u33 33) u36 36),Z2677,Z4001⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1934 101),(R u121 Z2935 121),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1105 85),(R u101 Z1998 101),(R u57 Z2955 57)⟩,⟨(R u79 Z334 79),(R (R Z1312 u28 28) u154 154),(R u37 Z2291 37),Z3322⟩,⟨(R u14 Z625 14),Z1562,Z2553,Z3757⟩,⟨Z933,(R u100 Z1799 100),Z2799,Z4033⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1144 21),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R u1 Z420 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2341,Z3496⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3898⟩,⟨(R Z983 u91 91),(R u100 Z1865 100),Z2852,Z4072⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1195 56),Z2144,Z3198⟩,⟨Z469,(R u85 Z1490 85),Z2387,Z3608⟩,⟨(R u79 Z811 79),Z1655,Z2647,Z3983⟩,⟨Z1033,(R u101 Z1901 101),(R u57 Z2923 57),Z4119⟩⟩,⟨⟨(R u12 Z158 12),(R Z1231 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1518,Z2437,Z3663⟩,⟨Z901,(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨(R u85 Z1064 85),(R u101 Z1939 101),(R u121 Z2939 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R u56 Z2019 56),(R u121 Z2979 121)⟩,⟨Z353,Z1322,(R u101 Z2310 101),Z3351⟩,⟨(R u79 Z660 79),(R u79 Z1582 79),(R Z2565 u178 178),Z3774⟩,⟨Z943,Z1810,(R u56 Z2811 56),Z4040⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1159 85),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨(R u65 Z440 65),Z1431,(R u14 Z2345 14),Z3503⟩,⟨(R u79 Z774 79),Z1638,(R (R Z2618 u59 59) u179 179),Z3903⟩,⟨Z992,(R u100 Z1870 100),(R Z2856 u120 120),Z4082⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1200 56),Z2164,Z3207⟩,⟨(R u12 Z473 12),(R u14 Z1503 14),Z2399,Z3612⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u60 (R u56 Z2652 56) 60),Z3990⟩,⟨Z1039,(R u37 Z1907 37),(R u57 Z2927 57),Z4125⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1245 57),Z2218,Z3260⟩,⟨(R u27 Z532 27),Z1530,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨Z908,Z1755,Z2753,Z4015⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),(R u121 Z2943 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,(R u56 Z2027 56),(R u121 Z3036 121)⟩,⟨Z401,Z1337,Z2329,Z3372⟩,⟨(R u14 Z683 14),(R u79 Z1589 79),Z2586,Z3820⟩,⟨(R u27 Z953 27),(R u100 Z1848 100),(R u56 Z2815 56),Z4045⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u121 Z2106 121),Z3158⟩,⟨(R u65 Z449 65),Z1447,(R u14 Z2349 14),Z3521⟩,⟨(R u14 (R u12 Z789 12) 14),Z1645,Z2639,(R Z3909 u112 112)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2875 56),Z4090⟩⟩,⟨⟨(R u65 Z128 65),Z1213,Z2168,Z3211⟩,⟨(R u14 Z478 14),(R u14 Z1510 14),(R Z2408 u15 15),Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u56 Z2660 56),Z3997⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),(R u121 Z2931 121),Z4132⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1271 121),Z2222,Z3294⟩,⟨(R u12 Z566 12),Z1541,Z2488,Z3696⟩,⟨Z923,Z1765,(R u56 Z2767 56),Z4021⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R u60 (R u57 Z2947 57) 60),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1085 21),(R u101 Z1987 101),(R u57 Z2952 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1309 u28 28) u154 154),(R u37 Z2284 37),Z3318⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1557,Z2541,Z3752⟩,⟨Z929,(R u100 Z1796 100),Z2796,Z4027⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1141 21),Z2064,(R u57 Z3111 57)⟩,⟨Z406,(R u27 Z1353 27),(R u14 Z2336 14),Z3488⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2592,Z3867⟩,⟨Z969,(R u100 Z1859 100),Z2849,Z4069⟩⟩,⟨⟨Z88,(R u56 Z1191 56),(R (R Z2140 u44 44) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z462 12),(R u21 Z1461 21),Z2382,Z3546⟩,⟨(R u12 Z795 12),Z1652,Z2644,Z3917⟩,⟨Z1026,(R u101 Z1895 101),(R u57 Z2915 57),(R Z4115 u112 112)⟩⟩,⟨⟨(R u12 Z149 12),Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1515,(R u79 Z2426 79),Z3649⟩,⟨Z897,(R (R Z1735 u33 33) u36 36),(R u100 Z2683 100),Z4002⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R u121 Z2936 121),(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1106 85),(R u101 Z2000 101),(R u57 Z2956 57)⟩,⟨(R u79 Z335 79),(R (R Z1314 u28 28) u154 154),(R Z2299 u173 173),Z3325⟩,⟨(R (R Z644 u5 5) u15 15),(R u27 Z1566 27),Z2560,Z3765⟩,⟨Z934,(R u100 Z1800 100),(R Z2802 u120 120),Z4035⟩⟩,⟨⟨(R u1 Z44 1),(R Z1154 u151 151),(R u57 Z2076 57),(R Z3129 u53 53)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3498⟩,⟨(R (R u14 Z697 14) u142 142),Z1634,Z2613,Z3899⟩,⟨(R Z988 u91 91),(R u100 Z1866 100),(R Z2853 u120 120),Z4074⟩⟩,⟨⟨(R u1 Z100 1),Z1196,Z2155,Z3199⟩,⟨(R u14 (R u12 Z470 12) 14),Z1496,Z2388,Z3609⟩,⟨Z830,Z1656,(R u56 Z2648 56),Z3984⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4122⟩⟩,⟨⟨(R Z164 u36 36),Z1235,Z2198,Z3245⟩,⟨(R u12 Z521 12),(R u14 Z1519 14),Z2439,Z3665⟩,⟨Z903,(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R u121 Z2940 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1110 85),Z2020,(R u121 Z2980 121)⟩,⟨(R Z378 u136 136),Z1328,(R u101 Z2311 101),Z3352⟩,⟨(R (R Z669 u69 69) u78 78),Z1583,(R Z2566 u178 178),Z3816⟩,⟨(R u27 Z944 27),Z1811,(R u56 Z2812 56),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2346,Z3505⟩,⟨(R u79 Z775 79),Z1639,(R (R Z2619 u59 59) u179 179),Z3905⟩,⟨Z995,(R u37 Z1873 37),(R u56 Z2862 56),Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1201 56),Z2165,Z3208⟩,⟨(R u12 Z474 12),Z1504,(R Z2404 u15 15),Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3992⟩,⟨Z1040,(R u37 Z1908 37),(R u57 Z2928 57),Z4126⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1248 27) 57),Z2219,Z3261⟩,⟨(R u79 Z551 79),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z920,Z1756,(R u56 Z2764 56),Z4016⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),(R u121 Z2944 121),Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1130 21),(R u56 Z2031 56),(R u121 Z3037 121)⟩,⟨Z402,Z1338,Z2330,Z3378⟩,⟨(R u14 Z684 14),(R u79 Z1595 79),Z2588,Z3823⟩,⟨(R u27 Z954 27),(R u100 Z1852 100),(R u56 Z2816 56),Z4048⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u121 Z2109 121),Z3167⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2361,Z3522⟩,⟨(R u14 (R u12 Z790 12) 14),Z1647,Z2640,Z3910⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1889 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2169,Z3225⟩,⟨Z495,Z1511,Z2420,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R u60 Z2662 60),Z3998⟩,⟨(R u21 Z1049 21),(R u37 Z1914 37),(R u121 Z2932 121),(R Z4133 u112 112)⟩⟩,⟨⟨Z247,(R u121 Z1280 121),(R u100 Z2251 100),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R u12 Z567 12),Z1544,(R u57 Z2490 57),Z3697⟩,⟨Z924,Z1782,(R u56 Z2768 56),Z4023⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R u60 (R u57 Z2948 57) 60),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1086 21),(R u101 Z1995 101),(R u57 Z2953 57)⟩,⟨(R (R Z321 u5 5) u15 15),(R (R Z1310 u28 28) u154 154),(R u37 Z2287 37),Z3319⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u27 Z1558 27),Z2547,Z3755⟩,⟨Z930,(R u100 Z1797 100),Z2797,Z4029⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1142 21),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R u27 Z1355 27),(R u14 Z2339 14),Z3491⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2593,Z3868⟩,⟨Z972,(R u100 Z1861 100),Z2850,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1192 56),(R (R Z2141 u44 44) u170 170),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u12 Z463 12),(R u21 Z1462 21),Z2383,Z3547⟩,⟨(R u12 Z796 12),Z1653,Z2645,Z3981⟩,⟨Z1028,(R u101 Z1896 101),(R u57 Z2917 57),Z4116⟩⟩,⟨⟨(R u12 Z152 12),Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u14 Z1516 14),(R u79 Z2427 79),Z3651⟩,⟨Z898,(R u100 Z1749 100),(R u100 Z2689 100),Z4003⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),(R u121 Z2937 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1107 85),Z2009,(R u121 Z2977 121)⟩,⟨Z336,Z1317,(R u101 Z2304 101),Z3327⟩,⟨(R u79 Z656 79),(R u27 Z1571 27),(R Z2562 u178 178),Z3767⟩,⟨Z936,(R u100 Z1801 100),(R Z2803 u120 120),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3500⟩,⟨(R u79 Z752 79),Z1636,(R (R Z2615 u59 59) u179 179),Z3900⟩,⟨Z989,(R u100 Z1867 100),(R Z2854 u120 120),Z4077⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1197 56),Z2156,Z3205⟩,⟨(R u14 (R u12 Z471 12) 14),Z1500,Z2390,Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),Z1657,(R u60 Z2649 60),Z3987⟩,⟨Z1037,Z1905,(R u57 Z2925 57),Z4123⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1239 27) 57),Z2203,Z3258⟩,⟨(R u27 (R u12 Z522 12) 27),(R u14 Z1520 14),Z2444,Z3666⟩,⟨Z904,(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z4013⟩,⟨(R u85 Z1066 85),Z1957,(R u121 Z2941 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),(R u56 Z2025 56),(R u121 Z2981 121)⟩,⟨(R Z379 u136 136),Z1335,(R u101 Z2320 101),Z3353⟩,⟨(R u14 Z674 14),(R u79 Z1587 79),(R Z2567 u178 178),Z3817⟩,⟨(R u27 Z945 27),Z1817,(R u56 Z2813 56),Z4042⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1444 u76 76) u91 91) u124 124),(R u14 Z2347 14),Z3517⟩,⟨Z777,Z1641,Z2626,Z3907⟩,⟨Z1001,(R u37 Z1875 37),(R u56 Z2863 56),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1202 56),Z2166,Z3209⟩,⟨(R u12 Z475 12),(R u14 Z1506 14),(R Z2405 u15 15),Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60),Z3995⟩,⟨Z1041,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4128⟩⟩,⟨⟨(R u100 Z180 100),(R u57 (R u27 Z1251 27) 57),Z2220,Z3262⟩,⟨(R u79 Z556 79),Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z921,Z1758,(R u56 Z2765 56),Z4017⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z2945 121),Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1131 21),(R Z2033 u36 36),(R u121 Z3039 121)⟩,⟨Z403,Z1339,Z2332,Z3380⟩,⟨(R u14 Z687 14),(R u79 Z1599 79),Z2589,Z3825⟩,⟨(R u27 Z956 27),(R u100 Z1854 100),Z2823,Z4049⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2117,(R (R Z3179 u64 64) u190 190)⟩,⟨Z455,(R u21 Z1452 21),Z2372,Z3524⟩,⟨(R u14 Z792 14),Z1648,Z2641,Z3911⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1890 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z130 65),Z1216,Z2170,Z3226⟩,⟨Z505,(R u14 Z1512 14),(R u79 Z2421 79),Z3641⟩,⟨Z883,Z1730,(R u60 (R u56 Z2665 56) 60),(R Z3999 u112 112)⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),(R u121 Z2933 121),(R Z4134 u112 112)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1282 u91 91),Z2276,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨(R u12 Z570 12),(R Z1547 u78 78),(R (R Z2511 u33 33) u53 53),Z3703⟩,⟨Z925,Z1785,Z2770,Z4024⟩,⟨(R u21 Z1080 21),(R u37 Z1973 37),(R u60 (R u57 Z2949 57) 60),(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
