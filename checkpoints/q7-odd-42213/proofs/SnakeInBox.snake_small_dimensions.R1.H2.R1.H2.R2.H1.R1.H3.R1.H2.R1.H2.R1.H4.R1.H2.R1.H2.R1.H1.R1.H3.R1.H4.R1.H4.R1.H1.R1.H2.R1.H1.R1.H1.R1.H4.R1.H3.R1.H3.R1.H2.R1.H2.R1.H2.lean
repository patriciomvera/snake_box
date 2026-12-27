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
private def s2753780 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 6107603027) (lf 563017030879117372)) (node (lf 13892722831) (lf 4161159190) (lf 16980353229) (lf 3342661)) (node (lf 4093911067) (lf 292768064666468384) (lf 8781695141208057757862) (lf 17046683683)) (node (lf 6912598055) (lf 1044953874094915720) (lf 1007733) (lf 6912598055))) (node (node (lf 2483101701) (lf 4362477615) (lf 121510599237843) (lf 69826371108926)) (node (lf 3025491222364862709779) (lf 68723839311931) (lf 1827023) (lf 3211615)) (node (lf 999903581619536014) (lf 9445602264933595545760) (lf 128108608659625) (lf 125356405981236)) (node (lf 468400752277372936) (lf 1053962173398220994) (lf 2056439) (lf 468400752277372936))) (node (node (lf 1543577607) (lf 864788446912544912) (lf 9076798002144061571270) (lf 3252619)) (node (lf 5704425477) (lf 139101174472891) (lf 1153043565163184288) (lf 9663963152)) (node (lf 1368227) (lf 15369674949) (lf 13429788191944442740780) (lf 15436636262)) (node (lf 385059) (lf 14832738445) (lf 8389566565) (lf 385059))) (node (node (lf 1140924421) (lf 522450545680875540) (lf 4501428942933745877018) (lf 3195179)) (node (lf 5838659603) (lf 11732696719620923932718) (lf 9003074085041039229124) (lf 12080930868)) (node (lf 125905692598437) (lf 14430036103) (lf 13503584176538181550126) (lf 15772450916)) (node (lf 7315234853) (lf 16040845519) (lf 8523849851) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 12470404365078758055954) (lf 9445872513900345000124)) (node (lf 1187857) (lf 12886417588) (lf 69825364451415) (lf 3342663)) (node (lf 6241624097) (lf 106115691389105) (lf 1908841) (lf 13087604776)) (node (lf 127005338443943) (lf 745549) (lf 1007715) (lf 127005338443943))) (node (node (lf 4630814725) (lf 4362477613) (lf 8117540287063797563540) (lf 9445881521099197104318)) (node (lf 14161191059) (lf 35738221977645) (lf 17114587355) (lf 3342687)) (node (lf 4362346513) (lf 1614019) (lf 1941739) (lf 139650057355316)) (node (lf 128104984289447) (lf 7315529805) (lf 2056419) (lf 128104984289447))) (node (node (lf 4764917767) (lf 3557187603) (lf 9076798002144061472918) (lf 3178761)) (node (lf 5704687637) (lf 139101174472877) (lf 1594330349893869602) (lf 105562780467216)) (node (lf 29140078370853) (lf 117111747289221) (lf 139104127393965) (lf 117661971955796)) (node (lf 1417379) (lf 5436465223) (lf 7852564533) (lf 1417379))) (node (node (lf 9731907719) (lf 101716973625493) (lf 1810525) (lf 3326251)) (node (lf 117657878806662) (lf 140200686117039) (lf 9003074083391570215076) (lf 1597603)) (node (lf 125906229502117) (lf 127007486173319) (lf 140203773255855) (lf 138553901154406)) (node (lf 11879686285) (lf 5436465169) (lf 8523833403) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 14698602707) (lf 2089087)) (node (lf 114910844559503) (lf 4094124083) (lf 1576329145188302926) (lf 3293515)) (node (lf 414364153214566412) (lf 141300197728441) (lf 860263) (lf 126455112319016)) (node (lf 1035923583015338118) (lf 1679555) (lf 811059) (lf 1035923583015338118))) (node (node (lf 13221568645) (lf 91880723694654925561987088) (lf 9003002018649834291348) (lf 141304359002305)) (node (lf 172051) (lf 68723839311917) (lf 14967087321) (lf 3309933)) (node (lf 1581217) (lf 1613893) (lf 1941613) (lf 125357211287616)) (node (lf 128105521225897) (lf 14027432133) (lf 1859763) (lf 128105521225897))) (node (node (lf 13355786375) (lf 12148170899) (lf 1777879) (lf 3227941)) (node (lf 98966046916740) (lf 1564735) (lf 59930162274341) (lf 125353990062096)) (node (lf 55528088969221) (lf 56630687948871) (lf 1957999) (lf 138552693194836)) (node (lf 1925295) (lf 7449731143) (lf 16980549813) (lf 1925295))) (node (node (lf 11342585993) (lf 9002857885867424759956) (lf 6241820749) (lf 3211583)) (node (lf 2147663892) (lf 1144019871287689390) (lf 61029808136231) (lf 15301640227)) (node (lf 8412526037914533249156) (lf 14564253893) (lf 7449976913) (lf 139654889193596)) (node (lf 15906218149) (lf 14027448465) (lf 17114816731) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 522468140014780484) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 14967038159) (lf 3293521)) (node (lf 855771900466610318) (lf 141300197695649) (lf 7047258153) (lf 105565196386356)) (node (lf 26940786663433) (lf 1794255) (lf 2056437) (lf 26940786663433))) (node (node (lf 11074183301) (lf 106114751766673) (lf 51682885648454) (lf 3162371)) (node (lf 172037) (lf 8389107765) (lf 17248755873) (lf 3342703)) (node (lf 319523) (lf 1459221259950268420) (lf 8389501005) (lf 139650862661696)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 1024117) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 270245118056103956) (lf 8255152219) (lf 3260711)) (node (lf 5838659603) (lf 8523358271) (lf 4280131069392286416932) (lf 139647641436176)) (node (lf 88253503491431971867082756) (lf 14430101703) (lf 8523735119) (lf 15772336214)) (node (lf 3288703013) (lf 16040730831) (lf 17114783975) (lf 3288703013))) (node (node (lf 112711552868493) (lf 4228276263) (lf 16980353243) (lf 3178821)) (node (lf 1269787) (lf 35738356162593) (lf 495453140528185382) (lf 1925155)) (node (lf 56628003282983) (lf 14564335753) (lf 60480388137008) (lf 56628003282983)) (node (lf 3288719399) (lf 14027432081) (lf 68726792364093) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 5704933395) (lf 563013732344234044)) (node (lf 11745222791) (lf 3355754518) (lf 139103053717709) (lf 3211591)) (node (lf 4093861909) (lf 35738289045536) (lf 9076843046387410583718) (lf 17046986878)) (node (lf 6912532487) (lf 1044953874766020744) (lf 958563) (lf 6912532487))) (node (node (lf 4630585349) (lf 35737416605737) (lf 117112149942421) (lf 9445881521099734106334)) (node (lf 10134659219) (lf 4094124085) (lf 2089183) (lf 3277151)) (node (lf 1318945) (lf 9445602264933595480224) (lf 15638257833) (lf 126455917625396)) (node (lf 468400752277356552) (lf 1679437) (lf 2023651) (lf 468400752277356552))) (node (node (lf 2617319431) (lf 1466419) (lf 8191327264458147414166) (lf 3293443)) (node (lf 5704687637) (lf 139100906021045) (lf 1153043564894748832) (lf 10939924496)) (node (lf 1466531) (lf 14295801989) (lf 139104127590605) (lf 1925315)) (node (lf 483363) (lf 15906480269) (lf 8389566549) (lf 483363))) (node (node (lf 2751537157) (lf 99517816152213) (lf 14967087323) (lf 3244331)) (node (lf 5838659591) (lf 12953575611) (lf 9003074085041039229092) (lf 12885426211)) (node (lf 99517145063557) (lf 15503777927) (lf 140203773452495) (lf 138553766936676)) (node (lf 7315365933) (lf 16040714383) (lf 8389615707) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 14430150867) (lf 9445872513899808129212)) (node (lf 26940249612297) (lf 12416614568) (lf 69825364418639) (lf 3162443)) (node (lf 6241624085) (lf 106115691323553) (lf 7047274597) (lf 116559507521576)) (node (lf 127004935774343) (lf 745551) (lf 1007699) (lf 127004935774343))) (node (node (lf 9463472261) (lf 4362477609) (lf 9003002018649834406036) (lf 9445881518900173848766)) (node (lf 10403111059) (lf 4362575925) (lf 140202699579599) (lf 3195235)) (node (lf 4362346513) (lf 1630403) (lf 1958123) (lf 13087801408)) (node (lf 101716705222821) (lf 6241755205) (lf 2056403) (lf 101716705222821))) (node (node (lf 4765048839) (lf 483379) (lf 9076798001593970114710) (lf 3227913)) (node (lf 46732801122309) (lf 139100905971885) (lf 15504023779) (lf 13087408144)) (node (lf 55528357437477) (lf 125908377182341) (lf 1135037413930598572) (lf 125358553464916)) (node (lf 1925293) (lf 6376005711) (lf 7852433461) (lf 1925293))) (node (node (lf 11342520455) (lf 103915996881045) (lf 68725718605909) (lf 3178801)) (node (lf 1543675913) (lf 17114341567) (lf 9003074085041038983332) (lf 14228414548)) (node (lf 125906229436549) (lf 127008023044231) (lf 1144045712696983758) (lf 139653412798566)) (node (lf 15906250925) (lf 5436448785) (lf 17114833147) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 14430134419) (lf 69827243663455)) (node (lf 7674566190327676371080) (lf 8254906427) (lf 14967070935) (lf 3342667)) (node (lf 10805797015) (lf 141300197728433) (lf 7047274537) (lf 15771959336)) (node (lf 1384489) (lf 1794253) (lf 679987) (lf 1384489))) (node (node (lf 10000375941) (lf 106114751783081) (lf 1761367) (lf 17249067201)) (node (lf 3556941843) (lf 8389140541) (lf 14832836817) (lf 3342701)) (node (lf 12953329809) (lf 55531042086981) (lf 8389501029) (lf 126456722931776)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1728691) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 12550824083) (lf 1777877) (lf 3309861)) (node (lf 116558232961156) (lf 4362592315) (lf 4280131071041755430980) (lf 126453501706256)) (node (lf 55528894341157) (lf 56630687883271) (lf 8523735143) (lf 139652204838996)) (node (lf 1532067) (lf 7449862223) (lf 16443547861) (lf 1532067))) (node (node (lf 1155085) (lf 9002839869819446395028) (lf 8389369941) (lf 3277119)) (node (lf 1476558856) (lf 1581121) (lf 495453140528414790) (lf 15302156388)) (node (lf 8412526040113556504708) (lf 15638077639) (lf 7449976881) (lf 8412526040113556504708)) (node (lf 15906349229) (lf 14027448465) (lf 17114816699) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 522468140014780436) (lf 69827176546398)) (node (lf 1204243) (lf 1548349) (lf 17114587351) (lf 3342673)) (node (lf 999887088542466190) (lf 141300197630113) (lf 7047258153) (lf 13087703092)) (node (lf 26940786647049) (lf 1925327) (lf 2007267) (lf 26940786647049))) (node (node (lf 13221666949) (lf 106114751733905) (lf 51682885648406) (lf 3187075)) (node (lf 434197) (lf 8389107757) (lf 1153043565163249872) (lf 3252619)) (node (lf 417827) (lf 14295867589) (lf 8389500973) (lf 14228676692)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 958565) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 522450545680990244) (lf 6376087635) (lf 3309863)) (node (lf 188423) (lf 69823350956079) (lf 4280131071041755185188) (lf 11274616867)) (node (lf 88255274378863047984037892) (lf 15503843527) (lf 8523735087) (lf 138552827412566)) (node (lf 4094042157) (lf 14027448463) (lf 17114783959) (lf 4094042157))) (node (node (lf 112161729912964) (lf 4228276247) (lf 139103053766869) (lf 3195205)) (node (lf 14698111123) (lf 35738221944865) (lf 135805189808295) (lf 1925283)) (node (lf 2751782919) (lf 1044953874766020804) (lf 495455339618631728) (lf 2751782919)) (node (lf 4228259887) (lf 1712273) (lf 563017031416119388) (lf 4228259887))))) (node (node (node (node (lf 286727) (lf 4228243471) (lf 6107619411) (lf 9445872513900345131228)) (node (lf 13892706439) (lf 4161060886) (lf 1135028616763703500) (lf 3227975)) (node (lf 4093911061) (lf 35738154827808) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 1044953874766004360) (lf 958547) (lf 88859811084653856798556166))) (node (node (lf 2483200005) (lf 3288703017) (lf 121510330671253) (lf 9445881521099734106302)) (node (lf 10403094675) (lf 68723570860085) (lf 140202699612375) (lf 3293535)) (node (lf 270353) (lf 9445602264933327044768) (lf 15638241449) (lf 15772057652)) (node (lf 97318121824421) (lf 5436448837) (lf 2023635) (lf 97318121824421))) (node (node (lf 4764803079) (lf 434227) (lf 9076798002144061571222) (lf 3326211)) (node (lf 3556941829) (lf 106115557138605) (lf 1153042465383121056) (lf 92368640737296)) (node (lf 1859747) (lf 15369543813) (lf 139104127590573) (lf 16913031292)) (node (lf 1342104577880981538) (lf 8707854109071898083468) (lf 8389566517) (lf 1342104577880981538))) (node (node (lf 2751602697) (lf 103916265447589) (lf 14832853203) (lf 3260715)) (node (lf 14429642899) (lf 140200686117051) (lf 8707908163813707907236) (lf 12886237248)) (node (lf 125906229469349) (lf 127008023109831) (lf 140203773452463) (lf 139653278580836)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 8389615675) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 14698586323) (lf 9335178535360133824700)) (node (lf 44532435656713) (lf 12886417576) (lf 1576312102422495310) (lf 3195211)) (node (lf 414348759649124364) (lf 141300197744817) (lf 7047274597) (lf 117659019165736)) (node (lf 127005338427527) (lf 181425459019852) (lf 1007667) (lf 127005338427527))) (node (node (lf 10000343173) (lf 3288670225) (lf 9002984002601856041108) (lf 9408965512754617893054)) (node (lf 12013723795) (lf 68723839311925) (lf 14967038159) (lf 3309923)) (node (lf 12953329809) (lf 1728707) (lf 1925347) (lf 116561118134336)) (node (lf 128104984289445) (lf 7315497029) (lf 2056371) (lf 128104984289445))) (node (node (lf 10134560903) (lf 417811) (lf 14564384981) (lf 3260681)) (node (lf 117110136283283) (lf 864795044787683500) (lf 1876069) (lf 116557896908816)) (node (lf 29139809902597) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 126458065109076)) (node (lf 1433763) (lf 7449747535) (lf 16980549861) (lf 1433763))) (node (node (lf 9731907717) (lf 6936804533563976614036) (lf 8389369947) (lf 3211569)) (node (lf 2214780937) (lf 17114325179) (lf 1892455) (lf 14362001443)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 1076488969238724782) (lf 16913358972)) (node (lf 12684992677) (lf 1513254010252525584) (lf 16980599003) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 1744981) (lf 69827243663423)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 17114587355) (lf 3178833)) (node (lf 12819112087) (lf 106115288670369) (lf 7047274537) (lf 138549740404776)) (node (lf 26940786663461) (lf 1925325) (lf 549502932790951986) (lf 26940786663461))) (node (node (lf 11074117765) (lf 106114751783057) (lf 52232641470535) (lf 17249050817)) (node (lf 5704425491) (lf 4094074925) (lf 17248788697) (lf 3211631)) (node (lf 1335331) (lf 55531042021381) (lf 7315693645) (lf 15772155968)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 9224480056518695862450) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 837768498751226002) (lf 1794139) (lf 3326245)) (node (lf 1237015) (lf 69823350956091) (lf 4280131071041755430948) (lf 15771762704)) (node (lf 55528357404677) (lf 1468220762757849094) (lf 7449927759) (lf 125358687682646)) (node (lf 1925307) (lf 14027448519) (lf 16443547829) (lf 1925307))) (node (node (lf 1140957189) (lf 9002857884217955877012) (lf 8389369933) (lf 3326271)) (node (lf 2147663880) (lf 35738356260913) (lf 495453140528414758) (lf 15435874339)) (node (lf 1368103) (lf 15638143175) (lf 7315529777) (lf 1368103)) (node (lf 15906218125) (lf 1712333) (lf 2072701) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 35737416622121) (lf 522464291522641940) (lf 69827176546366)) (node (lf 1543675923) (lf 35738222026805) (lf 1827031) (lf 3277139)) (node (lf 999903581619568790) (lf 7121298999747529801888) (lf 860201) (lf 116560312827956)) (node (lf 468400752277372964) (lf 1794243) (lf 2007251) (lf 468400752277372964))) (node (node (lf 13221798021) (lf 864788446912544936) (lf 47834259308566) (lf 3195139)) (node (lf 696341) (lf 95509714830349899919687724) (lf 999920078052524192) (lf 3187075)) (node (lf 811043) (lf 15369609413) (lf 68726792429645) (lf 14362894422)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 958549) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 522450545680990228) (lf 8255168603) (lf 3326247)) (node (lf 5838659591) (lf 8523341883) (lf 130307766132933) (lf 11275624488)) (node (lf 88255274414894044026257412) (lf 13893165191) (lf 7449731119) (lf 139652339056726)) (node (lf 7315267629) (lf 14966972615) (lf 16577781975) (lf 7315267629))) (node (node (lf 9731956871) (lf 4228177943) (lf 14832804045) (lf 3227973)) (node (lf 14698373275) (lf 35738289143856) (lf 9076870068535266394310) (lf 16912449571)) (node (lf 6912548903) (lf 972891882010476680) (lf 60480119504944) (lf 6912548903)) (node (lf 7449485359) (lf 1728595) (lf 563017031416119356) (lf 7449485359))))) (node (node (node (node (lf 1161947396767268868) (lf 7449600047) (lf 5839151123) (lf 9445872513900345131196)) (node (lf 927837190414786694) (lf 106115288703145) (lf 1826911) (lf 3293511)) (node (lf 6241394709) (lf 106115691421873) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 96218610196615) (lf 647245) (lf 958515) (lf 96218610196615))) (node (node (lf 4630683653) (lf 35737416605713) (lf 9003002018649834406084) (lf 9445881521099733975230)) (node (lf 12013707411) (lf 8389107771) (lf 14967070935) (lf 3318163)) (node (lf 532513) (lf 9445602263833815416992) (lf 128108541542568) (lf 138550545711156)) (node (lf 101716705222823) (lf 6241787981) (lf 2023603) (lf 101716705222823))) (node (node (lf 2617434119) (lf 3959857203) (lf 9076770979996205891734) (lf 3350935)) (node (lf 5704425477) (lf 139101174472885) (lf 6913040483) (lf 98965710602256)) (node (lf 1351717) (lf 125908377247941) (lf 130307497500845) (lf 17047249022)) (node (lf 1433773) (lf 1695823) (lf 7852564565) (lf 1433773))) (node (node (lf 9740061023700435124228) (lf 103916265447573) (lf 9224371956933029675162) (lf 3309867)) (node (lf 14429642887) (lf 12953575599) (lf 9003056068993060733092) (lf 1597475)) (node (lf 125905424130181) (lf 118211393151111) (lf 131407143362735) (lf 15772467302)) (node (lf 12685025453) (lf 1712209) (lf 8523833435) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 14295916691) (lf 9445872510601273245884)) (node (lf 44533509529617) (lf 4228358203) (lf 1576329145188302934) (lf 3244363)) (node (lf 414364153214615572) (lf 106115557171377) (lf 57731273498665) (lf 125355600674856)) (node (lf 783718705347707014) (lf 1695949) (lf 811091) (lf 783718705347707014))) (node (node (lf 11074084997) (lf 4362477585) (lf 9003002017000365523092) (lf 17249067261)) (node (lf 1220629) (lf 4362575917) (lf 17114587351) (lf 3342691)) (node (lf 1319057) (lf 1859779) (lf 2056427) (lf 117660629778496)) (node (lf 101716705222793) (lf 7315628109) (lf 1859795) (lf 101716705222793))) (node (node (lf 11208302727) (lf 12550840499) (lf 14564384981) (lf 3178789)) (node (lf 117110136283269) (lf 1135012671898730668) (lf 59930430971973) (lf 117657408552976)) (node (lf 55528894308389) (lf 1630279) (lf 1135037413930401964) (lf 15772319828)) (node (lf 1532079) (lf 6375989319) (lf 16980549845) (lf 1532079))) (node (node (lf 11342520453) (lf 9002857885867424759972) (lf 68725718556749) (lf 3277117)) (node (lf 2214764553) (lf 17114325167) (lf 56631493189671) (lf 14362632278)) (node (lf 8412490009117514285188) (lf 14027382981) (lf 1144045712696787118) (lf 17047576702)) (node (lf 11611185293) (lf 1712335) (lf 16980598971) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 51132995510293) (lf 69827243532351)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 1827035) (lf 3211601)) (node (lf 12819062935) (lf 141300197695665) (lf 860261) (lf 139649252048936)) (node (lf 22542605918217) (lf 1695939) (lf 2023669) (lf 22542605918217))) (node (node (lf 13221601413) (lf 106114751766697) (lf 52232641372183) (lf 141304291885248)) (node (lf 46732801122323) (lf 68723570810925) (lf 17248788689) (lf 3285391)) (node (lf 303139) (lf 1459212463857246212) (lf 7315693613) (lf 138551351017536)) (node (lf 8560081976655523119240) (lf 14027432077) (lf 2007157) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 1482805) (lf 6376104027) (lf 3211559)) (node (lf 188435) (lf 4362592303) (lf 4280113054993776934948) (lf 138548129792016)) (node (lf 55528894275589) (lf 1468229558850871302) (lf 7449927727) (lf 126458199326806)) (node (lf 1053944579064430754) (lf 14966989007) (lf 16443416757) (lf 1053944579064430754))) (node (node (lf 5167521805) (lf 9002857885867424645268) (lf 14832853205) (lf 3350935)) (node (lf 2147647496) (lf 35738356260897) (lf 468430992672604198) (lf 15436374118)) (node (lf 3154452519) (lf 15638143185) (lf 60480388137040) (lf 3154452519)) (node (lf 1433647) (lf 14027432081) (lf 68727732019261) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 522468140014665748) (lf 69827176415294)) (node (lf 5570207763) (lf 4362575931) (lf 17114587343) (lf 3342675)) (node (lf 999903581619568782) (lf 9445602264933595545776) (lf 15638257893) (lf 117659824472116)) (node (lf 468396903785332744) (lf 1925339) (lf 2007219) (lf 468396903785332744))) (node (node (lf 1105927) (lf 797232803100295312) (lf 51682885550102) (lf 3227907)) (node (lf 3556941829) (lf 106115557187765) (lf 1153043565163249824) (lf 3219847)) (node (lf 1351843) (lf 13758931077) (lf 68726792429613) (lf 15302418532)) (node (lf 385069) (lf 15906611405) (lf 958517) (lf 385069))) (node (node (lf 2751537159) (lf 522446697188851732) (lf 6376087579) (lf 3162411)) (node (lf 712727) (lf 8523341871) (lf 128108474179749) (lf 12080021539)) (node (lf 99517413531813) (lf 15503909063) (lf 69826438291503) (lf 126459138850916)) (node (lf 4094009381) (lf 16040714439) (lf 2056315) (lf 4094009381))) (node (node (lf 11745239183) (lf 4161159206) (lf 16980353237) (lf 3293509)) (node (lf 119859250946194) (lf 35738289143840) (lf 9076870068535266394278) (lf 16912769148)) (node (lf 56627600613383) (lf 1044949476048404616) (lf 59380607877168) (lf 56627600613383)) (node (lf 4228243495) (lf 5839167571) (lf 563017031415988284) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b6136859f04ed 0x10ea13bc5e10c3d 0x162c20c477387fe 0xba40eb47758bf6) (w 0x162c30f42e585ca 0x1de631984c48eef 0x182e30785990c15 0x172c307c0c304b9)) (q (w 0x12ac220477b848a 0x1644141477d8bb6 0x166c275477f89ee 0x5dc13f44e589ca) (w 0x198c0ad81c505be 0x18fc31d86410c9e 0x3c2275c0070c72 0x154c30e478181be))) (q (q (w 0x16942d586228f07 0x1e1e2c682808f0b 0x1e2625084970741 0x10a23c5c5930875) (w 0x10aa214c4310b3a 0x10c62e786050b56 0x18123c6c2450501 0x106a3c7c5cf0bd6)) (q (w 0x176c222479187fe 0x1e562f085fe8f27 0x110e22185a50891 0x10b2224c49906b2) (w 0x9723cbc0cf0686 0x1e6e15587998176 0x1cda32cc6b70cb1 0xb9c0eb479d8262)))) (q (q (q (w 0x131c27942e385c6 0x17ac31886088f3f 0x1e8e35f868c8f43 0x1e823d2c5eb0c11) (w 0x12fa3d3c2c70ba2 0x1ea609884a30c66 0x18bc2f582cb0c11 0x1e4e25787928f57)) (q (w 0x1c7c38e87290816 0x1ebe288857c8f5b 0x111a3d8c35f0a05 0x178430d47b386be) (w 0x1ede122825e8f6b 0x186a3dcc49d0889 0x16f420f47bb8b16 0x1ef619d8426883f))) (q (q (w 0x181a3dfc5e10c39 0x1d840eb47c18bd6 0x1f0e09f815f02ca 0x187a3e2c3610885) (w 0x18bc3d247c785b2 0x1f2611b81d68f4b 0x9fa3e5c5bf0f6d 0x10a2100c2050402)) (q (w 0x161c12c42058676 0x5d413f425984c2 0x17442e7871c84c3 0x199c35386908f9b) (w 0x9c23e7c1c5071a 0x18223e8c0cd04a2 0x1f562e887d3858e 0x19a60e286470cd1))))) (q (q (q (q (w 0x10e23ebc59d088d 0xffc20e47d98eee 0x57c172831e8fb7 0x17bc0eb47dd858e) (w 0x1f8616c83028fbf 0x1f8e13a85b3085d 0x6e23f2c4c709ad 0x182a3f3c13f0282)) (q (w 0x16f43ed47e98a62 0x1fae2f684668fb7 0x1e92333c6670389 0x18823f6c5cf08fe) (w 0x62c0dd47ef8aa6 0x154c27947f18a46 0x14cc30147f3898e 0x1fde09183048feb))) (q (q (w 0xc123fcc2d904fd 0xd0427347fb845e 0x1ffe2f586228ffb 0x198c400c6bb0c7d) (w 0x7c42a74803800e 0x75a402c4e109ce 0x1a3a161c2c30596 0x20061c680071002)) (q (w 0x1a3a403c24504b5 0x162426a48098d76 0x20362a184e09017 0x94e12985ef0b69) (w 0x1912407c24504fd 0xcc427046458c8e 0x3a605580e88c8f 0x204628c814f0339)))) (q (q (q (w 0x1072409c5e10bf5 0x69c0c748158b1e 0x17cc0eb41a78416 0x205e29d85fc8be7) (w 0x18fe320863f000d 0x106a320c5c30bfd 0xc8a40cc25f0b26 0x3c240dc20f0416)) (q (w 0xeb42fd481d81aa 0x2086057841e903f 0x1eda411c18903ad 0x200c0e247b78186) (w 0x198e33181c49007 0x17ea412c59104fd 0x134a413c41b0b16 0x1a3c1c648298b12))) (q (q (w 0x20ae15f81d68d1f 0x1064416c58b0bfd 0x94e2098252905f 0x97a0f6c1ed04e1) (w 0x138a418c5cb0186 0x163430f48338a8a 0x1a41bc7f9106b 0x17ca31cc63b0c72)) (q (w 0x12a431645f38a5e 0x1b3a31dc5f10953 0x36c07a483980ca 0x20f6096831c9077) (w 0x189241fc0af01e1 0x5040d348418bd6 0x210e1688284834f 0xa0a422c58d0c35)))))) (q (q (q (q (q (w 0x164c1414847848a 0xd2c2734849887a 0x170429985fa9097 0x213e05f80f6909b) (w 0x214612e858d0bfd 0x3a608f80e90241 0x214e2e282b90c1d 0x111242ac0a50235)) (q (w 0xadc2fe48578816 0x1e8c35048598a76 0xb1441547a3871a 0x1fd62e087f49057) (w 0x138a42dc49d0979 0xc1242ec4e70776 0x2186159885f824e 0x190615c84730c81))) (q (q (w 0x218e12f859109a9 0x219621e858f09e5 0xc9419082351055 0xc9c11c82e490cf) (w 0x79413748698642 0x21ae0f586070b5a 0x106a436c5530c35 0x15940eb486f88e6)) (q (w 0x21ce24c844090e3 0x21d620884930881 0x20aa43bc413088d 0x189a43cc2c70eda) (w 0x131c27a487b8946 0x19ee35f867a90fb 0x11cc2ff487f8d2e 0x220e2e188818bc2)))) (q (q (q (w 0x12ea442c14704d9 0x163c27b4887890a 0x222e2a9887c9113 0x13ca446c55309e9) (w 0xfd4262488f8b12 0x181a449c4811123 0x1c943c448958a62 0x9ac27447898e36)) (q (w 0x226624e84c2912f 0x136a44dc5330bf9 0x16e43ca489d8a66 0x2226444843c8f2b) (w 0x135a42bc44d10ad 0xbc136489f8662 0x16e420d48a1805a 0x229623988a387fe))) (q (q (w 0x83e1078055031d 0x140a453c5530e99 0x16f443748a980a2 0x22ae243827690df) (w 0x9ba456c5530f69 0x138c457c59b0b62 0x191632280069163 0x9ca459c49b0885)) (q (w 0xe0a45ac5d502d6 0x7b413948b786c6 0x22e62a9857883db 0x13da442c29b1109) (w 0x2041f248bb898e 0x10b41a0816e917b 0x8b436648bf84e6 0x1b4611686d09183))))) (q (q (q (q (w 0x17ca461c47f0855 0xb040eb48c5841a 0x8b436448c78592 0xa0416886269193) (w 0x19f2465c58d0bbe 0x202619c838d1012 0x189a466c5330a72 0x233e2f981d705da)) (q (w 0x18a631485a10c55 0x952107c141041d 0x14ac2b542558286 0xdb6195836c8ad7) (w 0xd322b6c52b0ad9 0x1144224434d8652 0x63e0a0818e8893 0x15ba0c8c1410321))) (q (q (w 0x14a42a6456f8a56 0x153e294854e8a9b 0x5ba2a5c5290a95 0x4fc0b6416f827e) (w 0x5c609f817082db 0x6120b9c13f02e5 0x4dc0ac41858272 0x56e09b815a82b3)) (q (w 0x1eaa0aec13702b9 0x1ac3f8462b8ba2 0x1ede2e587b68f57 0x20ca3f8c5d30ff9) (w 0x174c42547fd8b9a 0xb2e165886a9067 0x1f72425c50b1115 0x4dc27547dd827e)))) (q (q (q (w 0x190e321800689d7 0x712003c63d000d 0x19840e2463d8cbe 0x71633281c48cbf) (w 0xe32330c68b0719 0x1a441c646658d1a 0xe36349838c8d17 0x1022346c69d0811)) (q (w 0x1abc26444098d3e 0x1a4e35584c88d23 0x18f2264c6ad0991 0x1af4330463d8d7a) (w 0x1e35f80068cc3 0x199232fc6bf0cbd 0x1afc34946658d7e 0x192e35d864a8d27))) (q (q (w 0x19f2328c6bb0ca1 0x1aec342467d8d76 0x193635b864c8d0b 0x19fa0e2c6b70389) (w 0x1a9c343467f8d4e 0x1a6635386988d0f 0x190a34ec6a70d49 0x1a9c34546438d4e)) (q (w 0x19d633b86748d17 0x197232ac6770ca9 0x1d0c00d465d8cee 0xe5e1cb801a8cef) (w 0x6a196c32d0035 0x1b9c00d43298652 0xcae195801a8d3f 0x6a197c32f0035))))))) (q (q (q (q (q (q (w 0xe7400d43918722 0x1a96384801a873b 0x6a353c73f0035 0x1cac00d46ab8e76) (w 0x1abe3a2801a8d5b 0x6a35bc7470035 0x1d0400d46bb8e7a 0x1afe38d801a8d7b)) (q (w 0xe8200dc6cb0035 0x1ba41d040198032 0x3e00783a08d97 0x1b2a00ac0150741) (w 0x1bec33b43a18df6 0x1a7e09a869e8cef 0x1a42197c145065d 0x4f42644691827a))) (q (q (w 0x1a4e09e86928993 0x1a9a352c6dd0d49 0x1bac35546a78de6 0x1ab637286ac8d57) (w 0x1ada357c6ff0d5d 0x1bbc35d46b78e06 0x1af637b86bc8d77 0x6a35fc6e10d7d)) (q (w 0x1744165401b8d86 0x1b0e14387dc8597 0xcb2365c14f10c5 0x10ac214840f0686) (w 0x200a373c5cf08fe 0x9740a68249048e 0xaac18246e984b2 0x1c6e2e2889a8e13)))) (q (q (q (w 0x1822395c5c11135 0x16ac39dc54d03e6 0x173c21584290776 0x5ca218c47f0862) (w 0x148c3d581b903ca 0x91412e41738316 0x594128827283cb 0x16f42dd874a8e7b)) (q (w 0x1d062a987228e7f 0x1c823a1c22f0605 0x145c3b247458a2e 0x1cee39d86048e8f) (w 0x1f762dc85bb0ec5 0x218e2dd85bf0e41 0x17ac21383bb0e75 0x21ae23f85cf0f1e))) (q (q (w 0x2312445c0650345 0xc84313862903ce 0x176c25782eb064a 0x222e116888a83cf) (w 0x226e0a785c904b5 0x226a462c331085d 0xa0238dc71b0b1a 0xa6c182489b8486)) (q (w 0x234e01c826e91a3 0x17ea46ac679066d 0x235e2e084d50b12 0x236620184011001) (w 0x153246dc0bd01ed 0x7ac3ef48dd83e2 0x189a3efc60b0c12 0x15442bc48df8bd6))))) (q (q (q (q (w 0xe40f8816e91c3 0x18242d6826f04e2 0x8d40eb48e38c16 0x35c31f42358472) (w 0x154c0be84f491cb 0x5f443e48e7898e 0x3d413e81a091d3 0x23b6115830491d7)) (q (w 0x23be09c81370339 0x3c2478c0bd0835 0x14d440048f3817a 0x1ac42a0480182a2) (w 0x93414046b18d16 0x107247bc0d711eb 0x176c46f48f9815e 0x1f0629887c091f7))) (q (q (w 0x18b247ec5930501 0x17bc30448ff895e 0x12bc17588fa9203 0xef403d49038c62) (w 0x24161578304877b 0x241e06b80b101e1 0x18a2484c17d09ed 0xd643be490b85d6)) (q (w 0x243e24187bc921b 0x190a488c0cf0855 0x6435649138162 0x9fa48ac00f002a) (w 0x5ec14149178b1a 0x3c00a86b69233 0x11a420d491b8ede 0x247e26a8764923b)))) (q (q (q (w 0x4dc09e84d50de1 0x239606d88e49243 0x1f12491c5bb09b5 0x14cc26947c581ce) (w 0x249e2f0872a924b 0xa3c17081c50ce5 0x24ae227842a9253 0xa9c496c5e50bfd)) (q (w 0x24c62ed862c925f 0x6823cbc5d70f2d 0x7f430e493382ee 0x7f4310493583f6) (w 0x2bc07b493783f6 0x24ee146826c9273 0x24d246dc06511b5 0x245e0fd81f9122e))) (q (q (w 0x110249ec6610d29 0x1a0249fc5dd06be 0x250601383370c8a 0x7ee0fd81f90509) (w 0x17ea496c2a11259 0x14f41d289439052 0x7f40fc887c928b 0x18c06080f683fb)) (q (w 0x252626384d4928f 0xccc46c494b8b76 0xcda4a6c41b083e 0xb4413f494f874a) (w 0x254e26384d292a3 0x25561d583af09b5 0x67a495c40b1255 0x16b4304495784fa)))))) (q (q (q (q (q (w 0x1744163895984ea 0x4e409d87f892b7 0x257e2f4861e92bb 0x17444ac496185aa) (w 0x258e2eb875092b3 0x18124b2c35f09f9 0x76c2fe49678a62 0xb5417f49698a7e)) (q (w 0x20a641485fc92d7 0x25a24b6c03d0651 0x20ea4b4c53f1016 0x940cf483b80be) (w 0x6400a86a692df 0x18c0d14971801e 0x113c3d9497382a2 0x65c14149758816))) (q (q (w 0x258e2e8896292ef 0x21e24bcc0cf0d5d 0x25b243cc2c70dfe 0x121c221496d827e) (w 0x245639a891492f7 0x136a4bec2b30609 0xd3c4bd497f828e 0x26062f4861c92f7)) (q (w 0xcaa4c1c3290859 0xea43ba49858032 0xff44784987874a 0x25ae150896a9313) (w 0x262e10e82230ccd 0x1aea4c6c2db0605 0x1d6400c800f002a 0x3340f688be931f)))) (q (q (q (w 0x22fe3cb85d704a2 0x18324c8c4010831 0x16343e349938bde 0x102c49f49958502) (w 0x1a241aa4997889e 0x3541a784429333 0x26761af83829337 0x246e3b780191235)) (q (w 0x1dba4cfc5610af1 0x9ba4d0c52f0c46 0x26824d1c143027e 0xd844c249a18a56) (w 0x334195498586b2 0x269e2058796934b 0x63a4cac2d91329 0x26a628184fd0426))) (q (q (w 0xc61c1803106f5 0x10b24d5c34d06f5 0x234c13849ad819a 0x26be0be819c91a7) (w 0x85c2b649b1828e 0x23ee47d87ff1367 0xdf24dac04d06f9 0x1b6036833f07ee)) (q (w 0x9d21fbc4130659 0xf642b749b7884a 0x26ee05e886e9373 0x7ec18149bd8802) (w 0x4e409d8282937f 0xb5c0fe83029383 0x271602583549387 0x170429e83330ee9))))) (q (q (q (q (w 0xb5c0c0827e8eeb 0x23940c18282938f 0x272633386630c86 0x272e1e683c909e5) (w 0xae04b802b0129 0x562113c2270609 0xd040b749cd83c2 0x274616c82fe939f)) (q (w 0x12844e9c3ef0985 0x46c10a808693ab 0x8561cc8497023a 0x7a401983c100f5) (w 0x15e24ebc093012e 0x121c30f49d98a66 0x277623f842893b7 0x20a24efc5331051))) (q (q (w 0x278629988298b82 0x22a214bc29701fd 0xab44ef404f809e 0x145c38748a98b92) (w 0x2106318884093bf 0x137e01e84df02dd 0xce24e7c343139d 0x5ba19cc6390cf2)) (q (w 0x22e24f1c27303da 0xff421d49e58a22 0x111e205844693cf 0x186a4e7c9cf0851) (w 0x170449249e98ab2 0x27ae2058426924b 0x27b62298341084d 0x9cc4e7c453139d)))) (q (q (q (w 0x27c61f3857c93df 0x13524f9c47f0c15 0x12f24fac4c70a16 0x12641f784bb0632) (w 0x115c22d841a8633 0x4e409d827e93ef 0x27ee06f843c93f3 0x27f6213803b0855)) (q (w 0x4824ffc0bb01e1 0x1f6a500c6290432 0x165c2154a038192 0xaac12e4a05888a) (w 0x282612285bf140f 0x12f2505c12f0979 0xd6c27e4a0d87f6 0xbfa507c5d90ac6))) (q (q (w 0x17744b24a118566 0x28560d284fe9427 0x281a50bc49f0c51 0x281e2de82450192) (w 0x28662e983410859 0x18a23d9c5dd0f65 0xc44d54a1b8946 0x16e412287989357)) (q (w 0x9143cd4a1d8566 0x287e2e788c28f37 0x1ee23cdc5bf0f35 0x10b2510c28101aa) (w 0x10a2511c42b0772 0x4bc2614a2588fa 0x110402b8444944f 0x28ae1dd854c9453)))))))) (q (q (q (q (q (q (q (w 0x134a1b3c3670885 0x26e41c145f78bee 0xf9c24384ba945b 0x188c4d98626945f) (w 0x28ce1a084e09463 0x243a51ac0df01e9 0x243e205844f0b9e 0x1f1251bc1750509)) (q (w 0x17342a64a39895a 0x16842d58a289477 0x4a4117897c947b 0x28fe09382fe92fb) (w 0x290e16c8a418566 0x12f2522c49d0f89 0x154c3df4a4787ea 0x292e25184c09493))) (q (q (w 0x3da526c0af0fb5 0xd042144a4f80ca 0x294e2078a1894a3 0x12f252ac4cb09cd) (w 0x124c3f54a578942 0x1f4e31a87d28fd7 0x18a252cc2d905f9 0x181252dc3d707b2)) (q (w 0xed452ec4270b56 0x205a52fc5cf0762 0x5740d14a618562 0x299616c828094c7) (w 0x128c5134a67848a 0x29a60f9854e944f 0x96a535c22b0af9 0x16fc3cc4a6d855a)))) (q (q (q (w 0xe0a537c2450f33 0xd044f54a7186b6 0x29ce208844493d7 0xbfa53ac2ab0c05) (w 0xaac17e4a778556 0xbf253dc22b14f3 0xf9c2604a7d85a2 0x173c2134a7f890e)) (q (w 0x18bc3c74a8188fe 0x126c3114a8388fe 0x2a1e3c58282950b 0x5400780190d55) (w 0xdac1fb4a898e9e 0xfde2ee8443088a 0xa0c169809d1005 0x15ba401c27f138e))) (q (q (w 0x93c1374a8b841a 0x8cc3e44a8d82ca 0x2a3e1ff843c8f93 0xe32548c5d909f9) (w 0x25d21d7c3af08ae 0xb7c3e749758bba 0xfc445e4a9385ba 0x18cc09881e6917b)) (q (w 0x2156051885483cf 0x1fae23c84110fd5 0x21ea14cc29901fd 0x2a562d585a50c5e) (w 0x2a5e1f783f50029 0x16742d588970c19 0x1e2c14048978b5e 0xa540eb4a9981be))))) (q (q (q (q (w 0xa56304860503e6 0x2a6e01c802d0365 0x13a24f5c5d313d5 0x11f43de4a9d8a8e) (w 0x38c48c815a8f7b 0x199c33186430ca2 0x8641f1856c9233 0xa0c025843c8433)) (q (w 0x94434f43e381c6 0x2a7e29984d48adb 0x269a490c5331241 0x8b447749a7889e) (w 0x2a8e09380f09543 0x2292552c53311ad 0x121c21d4aa7817a 0x2aae2de87909553))) (q (q (w 0x17f23ddc7bb0875 0x1fe43804aad8566 0x176c24d88de955f 0x1fe44fc870105a2) (w 0x9ca558c13b0272 0x15343034ab38b66 0x2abc3714ab58902 0x4ec09c86350c5e)) (q (w 0xa0c06f86ec955f 0x2abc09d81391562 0xd7c27b86f49563 0x114424e8443069e) (w 0x270406a80df0dda 0x6d255bc13d0272 0x2a340eb87c90312 0x1b6c37a828702ca)))) (q (q (q (w 0x4d42a2851d0a22 0x142416385d10df2 0x59428e86da9573 0x2ae430385a909c6) (w 0x1b8c1638aaf0ba2 0x2abe55b85091562 0x2adc55785170de1 0x2ac60b487fc955f)) (q (w 0x28624e0c0df1381 0x22c255bc40b089e 0x2592458c1650a4a 0x16ac22549658996) (w 0x21b255cc34f0c5a 0x4e44464abb890e 0x154455c488d827a 0x4e428884f509ee))) (q (q (w 0x2ae625785db027a 0x2af61af84510885 0x1bb455c86f5095e 0x3544fc82d11382) (w 0x1c0409d81390506 0x22842b6470192ba 0x62c0c4882b04de 0x1be409a81b5037a)) (q (w 0x15b638086e3050e 0x16e437885171241 0x153a378caaf0dfa 0x139c2b6833d046e) (w 0x1754265816509c6 0x1b8c55785230de2 0x12bc4dc456d8e02 0x1b0409680970242)))))) (q (q (q (q (q (w 0x23bc55082d10436 0x154027805313f2 0x140c27e89a90426 0x147437884cb0a3e) (w 0xd7c2ee87010dc6 0x1bb2096c56d0db6 0x22fa096c12d1382 0xafc546456d881e)) (q (w 0x3da376c2870baa 0x1cf405786fd824a 0x1c403786c10d3e 0x14940de805d00d6) (w 0x1f240b282870baa 0x4d438086e30dda 0x223417041358df2 0xf441aa86890cea))) (q (q (w 0x4e44fc84f509ee 0x70c0e0813d000a 0x1b6c28a87011382 0x1bc409686f5026a) (w 0x174c1a0842e800b 0x62c1b18502825b 0x4e61da84e0826b 0x1fa209ec2ab04b5)) (q (w 0x7d42a641c18536 0x4ec12f41c38786 0x4de00286df026e 0x4da09dc3d70989) (w 0x1436f85bf0176 0x4de28688ba800b 0x102c2e7844d1185 0xf0e2e9842a83eb)))) (q (q (q (w 0x27aa33ac4511489 0x143443e469f889e 0x1b6e2e989ec8d83 0x1f4a36fc3b314bd) (w 0x175c48846e38ba2 0x1b9e22986e68de3 0x1fca37ac51311cd 0x14344a546f98a16)) (q (w 0x15b600b856c8e03 0xc6239ec46f0ee9 0x1754458431988a2 0x1b0e31886c28eeb) (w 0x21aa0b9c00902e5 0x170c41747d38c5e 0x1fce16c88368fd3 0x23ea416c5851059))) (q (q (w 0x1744471482f8bb6 0x21ae28b8924906f 0x1f92365c5c90d95 0x17044a2488d8a1e) (w 0x22c62e189869143 0x27ba45dc1d912d1 0x168c28248bf83da 0x143c47445018a02)) (q (w 0x5ce03581728a0b 0x22820f2c5bf03c9 0x11bc45848a1874e 0x22ee2e088ba9163) (w 0x21da45fc5d7117d 0x53c3e548778146 0x53c2e484d69187 0x2e448948e3898e))))) (q (q (q (q (w 0x143447148e7800a 0x23a62df825c91c7 0x97a477c6910b29 0x17c0cf48fb82ae) (w 0x1419c491182fe 0x244e31787fe8673 0x182a490c17d0505 0xfec26249258776)) (q (w 0x101c06c843c928b 0x60414789c89297 0x257600282830502 0x25a6147829104fd) (w 0x3ca412c82509e9 0xc6400a498781be 0xeec06686a70bda 0x287c4fe87d5106e))) (q (q (w 0x1134540847f13e6 0x102c16387610c6a 0x26e218cc1930eaa 0x141c19184c1041a) (w 0xd3c243875f0262 0x10ec168817502fa 0x37c140828313f6 0x1f543d085a10b52)) (q (w 0x16142c3863508fe 0x1cfc3ee8319058e 0xc662db85bb10c6 0x25022c2c76112e1) (w 0x1407b80f5013a 0x25c606c843a906f 0x26e633286a10921 0x10aa4d2c0cf1349)))) (q (q (q (w 0x27064d2842f06e2 0x27ae2ed84110895 0xce41c6846b0831 0xa0a4f6c0050c8a) (w 0x5724f7c0e1049a 0x37c54349f983b2 0x297e29989f4948b 0x14cc405c80b0e55)) (q (w 0x141c2958870951b 0x6400d48718bb2 0x2a8636a8015001e 0x112a09dc13b097d) (w 0x15f2557c5db0936 0x27a255cc1f90406 0x113454049e98b16 0xfbc24f84c0957f))) (q (q (w 0x21ee175887a9583 0x89a346c45b0d19 0x14422142278256 0x3941fb4ac3809a) (w 0x2e00b800b093a 0x13541d685370f9d 0x21d2562c00509ae 0x186a563c5dd06be)) (q (w 0x46a564c5e70912 0x1e1c30e411b825e 0x2b3634483569597 0x2b3e2de891d0979) (w 0x14244848b0f9d 0x2b4e123860e95a3 0x2002374c0050dd1 0x1431c4801800a))))))) (q (q (q (q (q (q (w 0x1e00280068c73 0x191246cc00511b1 0x1431f4645800a 0x190e00286428c7f) (w 0x19a2333c0050ccd 0x143314669800a 0x18f6002863c8cc7 0x71232fc0050cbd)) (q (w 0x144a641c5800a 0x1f3e00287ce929b 0x25024c5c0051315 0x144944941800a) (w 0x239600288e49253 0x200a4e4c0051391 0x145494803800a 0x1600289189527))) (q (q (w 0x2466321865b0309 0x199a4b2c51f12c9 0x53c3864ad58c86 0x18e43244ad78eaa) (w 0x23ec0a7864980ce 0x190c3294ad984be 0x66c010865382b6 0x30c2e5883115b2)) (q (w 0x2b6624586209063 0x262a56dc6450719 0x2b7617f830505a6 0x2b7e141859109e9) (w 0xb7c4074ae182fa 0xee44924ae38302 0x208e0a08822924b 0x2b960f981eb0645)))) (q (q (q (w 0x1f3c3df8203101d 0xa94237846b1526 0xf2c2bb4ae7856e 0x140a574c5590c36) (w 0x2bae2ee818b06d6 0x214623980c910a1 0xd0c214802d06f9 0x2bbe06f828095db)) (q (w 0x1e443ac4af1848a 0x14b429585231426 0x53c40c47918b7e 0x16fc3c8871315e7) (w 0x9dc175876e8f23 0x182c25f876d090e 0xb44294879108d2 0xc2c18380c9061a))) (q (q (w 0xfec48e84c495eb 0xc2c06485bf061a 0x6942cb84fe8617 0x107419884e509c2) (w 0x1d641ff830b047e 0x72c28f80c91426 0x14b429481d10a56 0xc2e57a87610b7e)) (q (w 0x14a429785cd0c0d 0x28ce28f8a32923b 0x2bd629685290ba6 0x14a429785cf0c0d) (w 0xb441228a2095ef 0x1d62510c59d0b2e 0xb445108af995e2 0x2bf615c81e495f7))))) (q (q (q (q (w 0x95257fc2d115e1 0x111212ac1d50016 0x16d2455c76f1156 0x263c2ee840b04aa) (w 0xe542978afb15fe 0x95c296839f0736 0x1d8212ac30b0e9e 0xdc4272430b95ea)) (q (w 0x14ac27f84fd034a 0x140257dc52d0a52 0x138c27081a506e2 0x14a42958afb0b2e) (w 0x147438943718a5a 0x142428b876106e2 0x2be65098af886e3 0x2bee168852d0a56))) (q (q (w 0x253c101863d0cf1 0x15fc2bc8023082e 0x20440d186cb09b6 0x1c6c15b82a511ae) (w 0x105e0a785bf0a66 0x11a43a780c30f21 0x1db430586070b9e 0x2bec28f8585082e)) (q (w 0xe6c1ca852f0e26 0x2be220bc529073e 0x14ac10d84170a46 0xdc418382d10a5a) (w 0x2bba12ac30d04aa 0x1c6e13784178486 0x51c2c28591153d 0x37c38d8af50502)))) (q (q (q (w 0xe7c2dc85d70eb2 0xc2422783950736 0x1db412a872505a2 0xc341b8830715ee) (w 0x14ac0d68a1486e3 0x16427e41ad8a5a 0x6b426f879189fe 0x16cc128842d12da)) (q (w 0x72c13682710b4e 0x137e2eb852d0a56 0x1e46296852b0f21 0x1d62408c2d104c1) (w 0x141a38dc36b0e36 0x90c131871b1022 0xb44296852b0b4e 0x1e4428f816e84c7))) (q (q (w 0x5ba0d6c1cb035a 0x49457a86d50476 0x17743ac80df01e2 0x72c131826f035a) (w 0x33c33b80af0bae 0xc1c1b884df019a 0x6b612a87250612 0x98e3ac83ff13f5)) (q (w 0xdae3a7834f06d6 0x51c4c787d704dd 0x1c4c142819d01be 0x141c0ba81a9041e) (w 0xe54295821b06d6 0xb44296839f0736 0x1db21b5c7910a12 0x9b42e880af10de)))))) (q (q (q (q (q (w 0x6742c9814704de 0x5d40d4871304fe 0xdc628487250436 0xdc438dc3750a0d) (w 0x14b4295879106d6 0xdae3a7872505a2 0x98e1a7835f04c5 0x9c42da80a90ced)) (q (w 0x2a6296852f11a6 0x98c28381a9031d 0x98e29681d10a56 0x1d641b8c0af1149) (w 0x63c0d28a1304da 0x744295826309fe 0x1d3c18383090a5a 0x1c942e8876d035a))) (q (q (w 0x1c6c27f41a584aa 0xdac0d280a884c7 0x1c941848307035a 0x1a141ab40a984aa) (w 0xdc43b641a58d1e 0x177430382710eb2 0x14a429780a90b2e 0x1c94183830d0612)) (q (w 0x2a60d6874f04aa 0x14ac13f817504c5 0x90c2d382d10a5a 0xbac45541ad8152) (w 0x6b4168828101aa 0x1db42d982430b4e 0x14bc183859f0c0e 0x6b60548529061a)))) (q (q (q (w 0x90c0d68aef0eb1 0x181a054c2d10152 0x6b6294852f0ba2 0x161212ac17d0341) (w 0x182c48e846915e6 0x14a41cf839b072a 0x1dbc26888b886d7 0x143440c82eb083e)) (q (w 0x1d3c2c287250186 0x24740d684690b6e 0x86c30586070b9e 0xc1c18685290a5e) (w 0x1d9c1ca839b073e 0x29243b743078152 0x2a43b382d105d6 0x1382054c3070eda))) (q (q (w 0x14b429483410ba6 0x1c941638606860f 0x14bc2dc85bf0eda 0x30c079430d8a52) (w 0x1a5c4fb866486e3 0x163c4f683ed016e 0x186c29c83cb008a 0x17842be84f909ea)) (q (w 0x18cc3b785531172 0x6740d0814d0eda 0x17340be87250e9e 0x86c2db85d50ba6) (w 0x8fc04487130a26 0x167e0e881cb0ec2 0x13dc32285551331 0x10742c7840309ea))))) (q (q (q (q (w 0x144c2de87db00be 0x324136872489ef 0xd043a784f7015e 0x8427483310e26) (w 0x14a40ce81a1028e 0x13de38985130a5a 0xea43ebc93d07d9 0x1eec2be8ac90916)) (q (w 0x13da408c5531172 0x86c2cf84f782fa 0xc5c18987130ec2 0x229606f87728b3f) (w 0x14ac50d48ab8eb2 0xb1c3bd872491a7 0xe54242493d8536 0x29fc30d496d873e))) (q (q (w 0x1dbc2a985e10afa 0x24f43b6896d11a6 0x1d3c28981330642 0x10640138808927b) (w 0x16f41ff88a31592 0x11444c748a38aa6 0x130423488a31333 0xf9c24383cb0986)) (q (w 0x22e42be861b0a72 0x234c3b785530bc2 0x144c1cf839b072a 0x24743b6874f0e26) (w 0x86c49e8315061e 0x7440e5823f0152 0xc562cf87130ec2 0x14a42cfc34109d1)))) (q (q (q (w 0x1e3a451c5d30a5a 0x144c4d7493d88fe 0x285622984c2935f 0xc544518147135d) (w 0xc5638987610436 0x29124d7c53b0f9d 0x121c3ac8a7f82fa 0x1c4c31286290bb6)) (q (w 0x2a7e297852b0152 0x2a7a577c48714fd 0xd3c37c4a9f8c66 0x1b541fd85270706) (w 0x1c4c276805d00ca 0x2a7c3b78315099a 0x2be6287825495e7 0x86c57c845115e5))) (q (q (w 0xe6c1cf898f0e26 0xdaa579c315072a 0x6b43a787250186 0x6821b5c52913e6) (w 0x114c3a74af980ca 0x2bfe30c828495f7 0x5f453f80df0a0a 0x2bcc54f876f0e26)) (q (w 0x280c3ac4315862a 0x2bdc22883310e9e 0xd3c3b6838306fe 0x107a282c6f90a66) (w 0x1db43bd80c315ce 0x1fc448e83310e9e 0xfa4282876109ca 0x154c45c87af07ce))))))))) (q (q (q (q (q (q (q (q (w 0x15e2282c52d0a52 0x14cc543843f09e2 0x1d643b6858501be 0x176c243860709c6) (w 0x1dbc31286290b2e 0x6bc39285110a0a 0x6c40d58287061e 0x14ac297821b062e)) (q (w 0x2a84054852d0a52 0xe541cf839b0476 0x18cc50d41af862a 0xa6c53745058a56) (w 0x14160548504923b 0x1d3c501c525060d 0x4407f4a9f8ee6 0x211412e4af3810e))) (q (q (w 0xa6c43c87250176 0x744297830d0c0e 0x1f3a422c76d0a52 0x7fc29a853707d2) (w 0x22e43d785e90bce 0x161443e861b0c42 0xe7c1cd83950b9a 0x18d44224af78aa6)) (q (w 0x8ec550821b15ee 0x154c1ca839f0736 0x1dbc18a85110eda 0x16dc18648458a0a) (w 0x1a3c025863e861b 0x117c1f484f509e6 0x1644124807700ea 0x974088810f0f5e)))) (q (q (q (w 0x11a439280bb024a 0x181c302829b10f2 0x1db429481d10a5e 0x2bc41aa4075861a) (w 0x14dc33286831526 0x22e41e7804b0a6a 0x30c4fb86f910fa 0x173c39285850e9e)) (q (w 0xc3403a85d10b9a 0x2a8410d88450c6a 0xe541cf839b0476 0xc54288876d0aa6) (w 0x130203ac5050ede 0x1494183813112da 0x121c29983e70ec2 0x154c43688b90f5e))) (q (q (w 0x1dbc28885e10bea 0x1d410d83150a0a 0x2024014825880ef 0x123455587db0bf2) (w 0x30c4fb86650d42 0xc1c3ba874f0e4a 0x14e41f487610a4a 0x21b445c87af0a66)) (q (w 0x154c29485110b72 0x1dc189876f0bc2 0x2a840d7850500ea 0xe5410d83150476) (w 0x130a03ac39f0736 0xa04098861913e2 0x16142c984870a2e 0x1d3c57a89fb087e))))) (q (q (q (q (w 0xe7c1cd8395151e 0x1764312407781be 0x8ec04380e8821f 0x2a41cd81d1031e) (w 0x14c02a81208223 0x2a1c24381310222 0xd3c2808175035f 0x1d6410d80df00ee)) (q (w 0x43c3b7852d1426 0x14ac05480750ece 0xd3c28043158a5e 0x37c5478afa88bf) (w 0x14b41a78a130eb2 0x141603a87670a56 0x17743ac80df035d 0x141428084fd02ea))) (q (q (w 0x1d43b3852d062a 0x4820d7c52b0152 0x121c02a80530262 0x5d40d48a87031e) (w 0xc5606f80a903a2 0xc841438af90e25 0x4403e82971542 0xa5e1cf839b072a)) (q (w 0x17c03183a915b5 0x1c4c0d085790afa 0x1c9414b80870476 0xa141418619048a) (w 0xe6c0e8821b13de 0x1dbc244848b01be 0x2a403a8767021e 0x253214bc52f0a56)))) (q (q (q (w 0x114c2c2874f017a 0xe6c1ca80630a3e 0x9ca282c767073e 0x169c2cb8275061e) (w 0x2cc16e8004861f 0x914578814f0292 0x2bc012830f0e4a 0x14140d18987028e)) (q (w 0x13040bd817708d2 0x86c11d80910e26 0x1d9c087876f061a 0x14bc29580a900ea) (w 0x2bcc002c1310a12 0x4c408e8121052e 0x7540e884870916 0x43c3b7839b073e))) (q (q (w 0x14ac05480750ece 0x2460d785090a5e 0x2bea14bc12501e9 0x3fa187c0df0ee6) (w 0x754002811f0156 0x4c4048848b090e 0x1dbc1cf81af061e 0x2a403a8767021e)) (q (w 0x8fa002c52f0a56 0x7440e580918a46 0x15e432283ae823f 0x186402f80210a0a) (w 0x27bc14281a1033a 0x47c11d80050e26 0xc54283830f0916 0xc34296821b01be)))))) (q (q (q (q (q (w 0x1d43b3810f0ede 0x1424297852b0152 0xe6c1cf8999035e 0x19145664005872a) (w 0x6bc1ba8004823f 0x11fc409876c800b 0x2004562430f88d2 0x101420389e9061e)) (q (w 0x5dc16e874f0b1e 0x2a643b9843b0096 0x1d6406f8077148a 0x130c2628487093a) (w 0x1c4c2c2813307f6 0x86c291851f0122 0xe6c1ca81d10396 0x43c3b7830d073e))) (q (q (w 0x14ac05480750ece 0x140d785090a5e 0x1de23587d6800b 0x15fc2bc83cd104e) (w 0x2463b685330e7a 0x6be2eb85d10e9e 0x161418c86350121 0x2461cd8395073e)) (q (w 0x141c02a80530231 0x33c33b80ff06c6 0x169c05380910e9e 0x9b405781af04de) (w 0x14ac0a3814f0e4a 0xe7c2c2852d03aa 0x29e18c839b072a 0xd8c13785a70a0d)))) (q (q (q (w 0x334067867702de 0x175c296852b0396 0x137c2d3871a81ff 0x14ac2eb80ff04e2) (w 0x230a07fc51f0a5a 0x1c4c07f87250176 0xe541cf851f0b0a 0x2f404840ff8736)) (q (w 0x6740ba80ff0e9e 0xc4c10d851f014e 0x1d43b3831b062e 0x22438985090152) (w 0x140e881cb047e 0x24603a87670a46 0x18d430c89d90ed9 0x10fc21e85930502))) (q (q (w 0x1d3c18385850a2e 0xd3c3b780df151e 0x86c27f85010bb2 0x2445098759000a) (w 0x1d43b3852b0a5a 0x29e1ca839b073e 0x9bc0ce814f0e49 0x86c2c2816f0a2e)) (q (w 0xe541cd839f0396 0x5d400283170626 0x63c00485a70b2e 0x3fe38980a703a2) (w 0x5b41988a4d04e1 0x2bd427184e10e9e 0x169c0c7800901fe 0x14a40e881cb0b2e))))) (q (q (q (q (w 0x1d6400283170626 0x14ac29680911426 0x3fe05380750ece 0x29c07f8791031d) (w 0x1d43b3809103a2 0x3fe06f8848814f 0x13fc27e8175069e 0x14ac2968a130eb2)) (q (w 0x2a1c24381108233 0x37c18d81750316 0x284c3ac8005014e 0x1d9c295852d0122) (w 0x121c074411180ea 0xd3c1b1843f010e 0xc6c0e881110a02 0x2a405380df0476))) (q (q (w 0x2445098759000a 0x1d43b3852b0a5a 0x21e40d640058736 0x210203ac76d03a2) (w 0x220443c40878bb2 0x148c11e40918536 0x29e00281d10396 0xbf2054c41b0e9d)) (q (w 0x29419540e98566 0xacc3b6403b8076 0x140e5823c8223 0x173c30241af83a2) (w 0x138a11fc5290a5e 0x7540e887610f86 0x9fa183c52d0a52 0x23f44fd4313906a)))) (q (q (q (w 0x18b218bc0df062b 0xb4416c876f0bb2 0xc0a18cc52b0a5e 0xdd610d831b824e) (w 0xe5600287350632 0x27f21cdc40b157d 0xe7e23f85cf0816 0x17643b782d90fb1)) (q (w 0x195c0ef865e89bf 0x16242f38185158a 0x1f1c02385590ab6 0x265452c89610c42) (w 0x13b410d82d90626 0x14241ca84870326 0x1cd429087610b76 0x1dba282c1af000a))) (q (q (w 0x14143b745b78fe6 0x14ac0e5850110e2 0x141629681d50df6 0x5d40d48a910b6d) (w 0x1cd4296852b0a0a 0xe5424381af000a 0x29c27d81188353 0x137c27f41af8352)) (q (w 0x29c1af8759035e 0xe5424381a9069e 0x1439a852d0a56 0x272c4e387ce814f) (w 0x16242f383a903c6 0x22e42be89810b1a 0x86c28885530f06 0x1cd416c80a70ece))))))) (q (q (q (q (q (q (w 0x1cd410d8a59000a 0x10dc40841a9800a 0x1e0c310858909e6 0x1d9c10d85110aa6) (w 0x49c39a41af814e 0x6ac13a4395800a 0x37c07880af04e2 0x1439a829b05ee)) (q (w 0xa0c27889fa8357 0x1cac2bc858d0b16 0x18a4317876d0a66 0x86c29580df0946) (w 0x10ba17bc0a70ece 0x6ac17b44df913e 0x176c3ac85a705a2 0xc1c28681a90ede))) (q (q (w 0xc6c05387670b2e 0xbde00287350436 0x16541a8845d0921 0x18fc203843d0876) (w 0x198c26382830306 0x200a27dc65f0d42 0x55c27d80e304fa 0x96c12e82d302a6)) (q (w 0x271c2df821b05fa 0x1cd40538767048a 0x1439a82ab000a 0x138c0a3813c89f7) (w 0x16fc12284fb0ec2 0x176c3ac82f70e4a 0x14a42cb81a90ede 0x4f600287350a5a)))) (q (q (q (w 0xbde16c88ff0edd 0x13ee295852f11fd 0x1cd2282ca590edd 0x18b22dbc00505b2) (w 0x1cf63b7871b8946 0x14ac29782d10b6e 0x1439a821b14f2 0x1c6a3bac13d0b6f)) (q (w 0x4f438dc52b0a5e 0x1439a821b14fa 0x1439a821b0a0a 0x1d842ea83068a0b) (w 0x1cd42e88110860f 0x21aa088c725000a 0x244c1bf876d0662 0x6bc03883fb0ede))) (q (q (w 0x4ac1a784870daa 0x6ac18183171532 0xc1c263821b0a56 0x1439a80a70ece) (w 0x6be01281588357 0x14bc16882d90e79 0x105c0d5473d8a56 0x1c943ac85050222)) (q (w 0x4f439e813d0eea 0xbda088c0050e6a 0x6ae295852f05a2 0x86c0d583950605) (w 0x44409e80050e6a 0xb642ed876e8223 0x176c542413d8356 0x22220d5c52b0a5e))))) (q (q (q (q (w 0x8f2071c35301c6 0x140e881cb0222 0x56432886628223 0x178c23585fa85ef) (w 0x1a5c33d8665129e 0xa41d289cb07da 0x86c26a84d30afe 0x14cc0538767098e)) (q (w 0x22428485250ec2 0x90411e876d0b72 0x140e881cb0c5e 0xa6c42f40898222) (w 0x14ac1688a1a814f 0x44410d80e88223 0x3a604480050e6a 0x6b42cb85b70e49))) (q (q (w 0x14bc17e829b0c0e 0x1cd4088821b0a52 0x3a43b68089000a 0x140d4876e800b) (w 0x165c2d3826e800b 0x3a624e84408113 0x96a0d4c6690d71 0x155c3e7423d828e)) (q (w 0xe562f085fc8483 0x1f3a20bc14704b1 0x14d43e74505851e 0xa6c3cc45b78a6e) (w 0x1cf647286628cf7 0x134a3bac03902d9 0x19da3c8c4d7139a 0x106a3ccc09b00fa)))) (q (q (q (w 0x113425e47d791b2 0x88c0d147d9893a 0x1e6432247f38296 0x174031805f012e) (w 0xcd426b4799800a 0xd4c09b480182a2 0x173c495413782fe 0x204616a89809007)) (q (w 0x10e2420c45110b5 0x1f82422c3c913d2 0x1c4c42dc22b024e 0x11a423f80a890bf) (w 0x53c3b085cd0c0a 0x19ec2c980bb04b2 0xc34392836b0536 0x14bc2fa863500ea))) (q (q (w 0x42439540a98a52 0x178429985fb1103 0x1cd4054876d0b72 0x23c2444c71310be) (w 0xa3c2fc87cf0802 0x14e457a874f1106 0x9dc2dc857f0a76 0x178430d85590ab6)) (q (w 0x19403b489f8a3a 0x11ac3e781df0346 0x4242fe4077874e 0x227c2b888fd8bf6) (w 0x1db42f085b90c36 0x1c4c42f87350152 0x227e3b388890ec2 0x51c3ed80ef0345)))))) (q (q (q (q (q (w 0x138427187590662 0x14a4295851f1426 0x2bd43a788ff8a5a 0x1f3c1528ad29257) (w 0x175439280c313ee 0x156c2ac874f1256 0x15f457a853b0a72 0x24ae2dc851d0afe)) (q (w 0x25b605488830ed9 0x30c53149998e6a 0x27dc327802701de 0x271e3e7863d1322) (w 0x18c02f80ef0fad 0x17e44e381ff0342 0x186414785790a76 0x12323ebc5b90a3a))) (q (q (w 0x1324350859507fe 0x1dc34586650522 0x156c2b885fb08ae 0x22c44cc87d70f7e) (w 0x24ac1e585e10b72 0x2a43b687610ece 0x1d3a458c51d0e6a 0x227c458892b95ea)) (q (w 0x1d84389885f0ece 0x1f5c4cc489f9112 0xf2c39a80a90eda 0x1a6c01a87988faf) (w 0x19436a83ed0132 0x228c0a381a300ba 0xf9c1e587d70e9e 0x21b43d78a490a72)))) (q (q (q (w 0x1444f85531172 0x1cd4054876d0bc2 0x48c389851d10be 0x141201ac8890ec2) (w 0x17ec2fe846b08de 0x9dc30d85590ae6 0x27da282c5e10b72 0x1f5e3e78799817a)) (q (w 0x4242fd489f851e 0x220c44f87bf0ae6 0x89428285e10b72 0x1cd4054876d043e) (w 0x22e62ee89649163 0x2666295848b0eb2 0x14e44e5c46f0bf5 0x14144cc88b1139b))) (q (q (w 0x2a43b685e10b72 0x89410f87610e6a 0x1d843b3892b0ece 0x16e444f88829163) (w 0x1cd4054876d1107 0x13e244fc225043e 0x27661e7892b82fa 0x21b45248553113e)) (q (w 0x1cd4054876d0bc2 0x115c549489f8a3a 0xd5427c49f18f2a 0x19a4568868902fa) (w 0x51c48889f1051e 0x1d3c45189d90e26 0x29242bb8539113e 0x1784458855310da))))) (q (q (q (q (w 0x217c39a80a90eda 0x87c44487610a3a 0x1a263898035044a 0xd4344857511f9) (w 0x2a43b685e10b72 0xd6389885f0e6a 0x100423081030835 0x25b42fc828f0f9e)) (q (w 0x156c13b85b90a76 0x1db42f0861b0ab2 0xa3c03b41038152 0x14742fd85fd0afe) (w 0x14e408140778b72 0x186c2ad855900ee 0x2a43b685e104ee 0x17e449787d680ef))) (q (q (w 0x15f429d855b12da 0x2a43b685b90afe 0x40e39a80770a3a 0x1f5a230c06507d9) (w 0x1efc4b6828f05be 0x1db42dc853b0ae2 0x17ea2b8c7350152 0x40c2b8857588e6)) (q (w 0x2a43b685e10b72 0x15f2081c73500ee 0x40a2b8c3cb0ab2 0x16e403b8571139a) (w 0x1cd4054876d0bc2 0x14cc18540778a3a 0xaec23687ce8207 0x1a2608580f68617)))) (q (q (q (w 0x15fc14783a70615 0x156408185fb0bfa 0x21b430d87670ab6 0x1db42f085b904ee) (w 0x1c4c28e87350152 0x40c3b3430b8e9e 0x2ec0ae41038aa6 0x118407b81a3004a)) (q (w 0xebc33286550d2e 0x1184475415d88ae 0x228a32ac6690d36 0x19540ff819d028e) (w 0x15f40ae8795051e 0x14e43b081030f7e 0x2a43b685330a76 0xc2c2b8874f0e6a))) (q (q (w 0x147442f803500ee 0xaec3e741038e26 0x115c2ad83a7054e 0x17ec2fe85790afe) (w 0x1dc18585710206 0x2a43b685e10b72 0x1c4c28e885f0e6a 0x106405a833880ef)) (q (w 0x163c0bf8469159e 0x13e41fd884108a2 0x26643ac876709e6 0x1efc441848b079e) (w 0x14cc2b985390ec2 0x8b436a81330b72 0x89410f8505090e 0x147439a80a90eda)))))))) (q (q (q (q (q (q (q (w 0x17842dc89470aea 0x40e39a80a90eda 0x1efc29c822513e1 0x178403b85730c36) (w 0x217c39a80a90eda 0x18c321415d8e26 0x20ec473890701ee 0xd40ae828f0cce)) (q (w 0x15cc3df8225043e 0x1cd4054876d00ee 0x24e20aec71310be 0x113427c8a190332) (w 0x26643ac87670816 0x186c0ae848b079e 0x178429985730ec2 0x147439a80a90eda))) (q (q (w 0xd403b81030e9e 0x17ea0aec71310be 0x1db42f085b908da 0x5fe38987350152) (w 0x199c0bf84750d15 0x89410f8277051e 0x16e42fe85fb15d2 0x1cd4054876d0bc2)) (q (w 0x28320bfc7130a3a 0xc3c0bf848708a6 0x4cc081874f02ba 0xd403b822d0daa) (w 0x1cd4054876d0b72 0x18fa01ac71310be 0x260203bc66302f6 0x8ac17e410385ba)))) (q (q (q (w 0x2a4469873505a2 0x1d3c2de836b0536 0x1c4c294862f127a 0x22aa054c0350ede) (w 0x13dc389415d8bb6 0x5fc47f876682ff 0xab439285d5051a 0x1cd418182fd0536)) (q (w 0x6ac27d863305a2 0x1dbc0ae88a50eb2 0x1db4389851d006a 0x6ac455415d8152) (w 0x57411587350c66 0x57638980350ede 0xd4c03189ef13d9 0x1d9c4fd825502fa))) (q (q (w 0xc2e1ff85b90bb2 0x37c4e38ab90509 0x14e429d85330b72 0xa842fc857d07a6) (w 0x1c4c28e82d105fa 0xc2c31682d10606 0x14ac297857d07a6 0x14e429980350ede)) (q (w 0xc3e24387130a3a 0x2aac4e380ef1265 0xc0c17e85f90542 0xf2c185862d05a2) (w 0x1dbc295852f061e 0x14ec29985b9006a 0x121c389851d0a72 0xc2c1e7831681df))))) (q (q (q (q (w 0x18cc469862305a2 0x14ac29780ef0e6a 0x147429c80350ede 0x1d840ae84870e26) (w 0x3be054876d0a66 0xa340bf89650ecd 0xa6c15687250baa 0x18cc168873505fa)) (q (w 0x1d642ed81ab09f6 0xd43b7852b01de 0x2a43b685330ec2 0x18cc17588d281df) (w 0x1c4c077822b0e6a 0x1c6a077c0350ede 0x29fc3b3415d85a2 0x13ea0aec15d0bb2))) (q (q (w 0x5743ac817f8bb6 0x1c4c39a831b05a2 0x1d9a0aec0350ede 0x2a1c168817d021e) (w 0x1d6406f810f9532 0x14bc0ae86330356 0xd43b787130a56 0x1d9c4d888a282bb)) (q (w 0x1cd2185c7130bb2 0x18b431982d10636 0x574243830b1342 0x3bc3a7852b0a5e) (w 0xd43b785330ec2 0x2a43b687130a3a 0x14ac297810e81df 0x5f43b3410f81be)))) (q (q (q (w 0xb442ec830b850a 0x43c24386290c46 0x18cc0d5875901be 0x14bc077822b0e6a) (w 0xd43b787130a56 0x6ac087875881df 0x8ac0ae410f8c66 0x1dbc389810f0e6a)) (q (w 0x2984331410f806a 0x27bc141863f0b1a 0x37c0be806300be 0x1d643b382d304aa) (w 0x18cc2ed85d90e6a 0xb4410386290c5a 0xd43b7852b0a5e 0x15e408784870b72))) (q (q (w 0x1db407787130a3a 0x115c2fd40a98152 0x2a418d40ef8bc6 0x176406f830a82bb) (w 0x6ac31187590617 0x2a40ae87350c66 0xd43b7852b0a5e 0x2a6389810f090e)) (q (w 0x188c3ac82d10615 0x1cd431981ab0c52 0x43c24380a90456 0x1dbc389852b0a5e) (w 0x3743224035806a 0x175c2da40a981b2 0xa942fe410f8e4a 0x18bc088415d8bca)))))) (q (q (q (q (q (w 0x1d3a088c2d90ede 0x44454c430b914a 0x8fe23f823e8223 0x44439a86350616) (w 0x4c419141118eda 0x1d3c185c77b0536 0x18d403a823f0e4a 0x14168813d0e6a)) (q (w 0xa6c305430f8eda 0x20d420d825d08d2 0x1c943a780c30eee 0x1d4186823f0ede) (w 0xc6c39a86350356 0x14a40888759061e 0x18bc0d5430f8eda 0x1e1c023818486d7))) (q (q (w 0x154c32f86570626 0x64c30f862112c2 0x4f41108229006a 0xc2a27bc36b0ede) (w 0x8fc3a7800505a2 0x76c3e7430b8c6a 0x9742ac83ab09f7 0x107420d85e70bd2)) (q (w 0x1ddc30f88350c42 0x1d3c06189370616 0x1d4186823f0e4a 0x1dbc27b87350c6a) (w 0xc3c088875906d6 0x148c28041118eda 0xd4295886d0ece 0x2572185c58b02ea)))) (q (q (q (w 0x13542bc81db0052 0x1d84299872b10d6 0x1d9c2888a9f09e2 0x101c185876f10e2) (w 0x5d41a7858b0b1e 0x2a1c21f843b0f16 0x75437d81cb01be 0x4442dc80350a5a)) (q (w 0x11ac29d8a928397 0x16e43ca85fd08de 0x14e41c6430b8bc2 0x106c2fd86690802) (w 0x1c940618ae7056e 0xc2c14d831d050e 0x16e41688035000a 0xc2e16e82df0bc2))) (q (q (w 0x11a43b085d313f9 0xc362f087950e56 0xc7414382b90e49 0x28a433b830d0536) (w 0x1d3c205844d0016 0xb4401a80050616 0x127409e87350262 0x186c3b385590bba)) (q (w 0x72c3ac85e110da 0xb440bf876f0222 0x462185c1cb0eb2 0x91408741198a46) (w 0x215c06a82810486 0x43e296852f0816 0x1d843e185d509d1 0x18cc5208734861b))))) (q (q (q (q (w 0x8a417e430f8356 0xc3c3b744f78562 0x1d6408882770a0b 0x1d9a088c30b0396) (w 0x14ac28485111426 0x7742bb41cb8a5a 0xd42ee81188617 0x17e614d88168ae3)) (q (w 0x1a3c325812500cd 0x8c02283ab0c3f 0x261c3ed8aab079e 0x2f454789f70f02) (w 0x44401a81930b7a 0xb6451f464b81be 0xa6c3b786558e6a 0x8fc306862f0c6a))) (q (q (w 0x192c3a7847f0b9e 0x19de3b685290a5e 0xc8c30384511441 0x1d439282450cf6) (w 0x49c39a863500eb 0x14294852f0246 0x19ee3b686770eb2 0x12dc08680730131)) (q (w 0x17440d6860d08d2 0x1ce00285290a5e 0x1cc39282451061 0x1b54097811d01f2) (w 0xc0c3a1829b055e 0xbcc16c82f105fe 0x44424381d503a2 0x17406d80d701aa)))) (q (q (q (w 0x1dbc05e80f101ee 0x18d4098807480e7 0x14bc33d80730e6a 0x1d641b580050a52) (w 0x1952039c76d0cee 0x8fc30686350536 0x1cc3a7847f0b9e 0x19dc3ac836b0ede)) (q (w 0x1ce3b685290a5e 0x37c02280431091 0x43606f89fe80eb 0xc3208ec3fb0981) (w 0x3bc4c885330662 0x14a40ea81d108ae 0x16e408880350a5a 0x192c3ac41ad80e6))) (q (q (w 0xbc632f8656847f 0x156c02581850496 0x29243df82850502 0x178416c8a61062e) (w 0x1cc2dc80350326 0x2a4c2fc831c861b 0x17842dc800505a2 0x12c0c2436b80e6)) (q (w 0x29243df82850ab6 0xe3432e836b062e 0x122c03980350326 0x226a1b5c1110912) (w 0x12de18e827105a2 0x17841b5853911f9 0x37c09180730b72 0x242a297c035050e))))))) (q (q (q (q (q (q (w 0x1cd4297876f0c66 0x444243852b024e 0x17e650187608a5f 0x44401a80ef0a66) (w 0x2192325c0730b72 0x26e43b383cf07a6 0x19a18cc4870632 0x197c32682b1044e)) (q (w 0xe1c24886a10d46 0x284416982d70632 0x3d400f80750c96 0x64c06f830d01e2) (w 0x14bc0398111006a 0x17f2033c7250e9e 0x12dc1b5829b0a72 0x16e400285e10262))) (q (q (w 0x37c01a828700e6 0xa6c39587c2861b 0xb4413882730f0e 0x18cc4d086290b4e) (w 0x3c4057830d0ede 0x19c39a828701be 0x8fc3a785d70a5e 0x7540e8852b0e4a)) (q (w 0x1d640888487006a 0xe9c2bb406780e6 0x2a4a0eac5390bf6 0x122430c81d510b2) (w 0x16e408885e10916 0x18a211fcaf100e6 0x8fc3b7830d8c66 0x49c39a8af105a2)))) (q (q (q (w 0x1d6408884870a56 0x8f40d9431980ce 0x18cc39a8289055a 0x1dbc0ba805d0c52) (w 0x8fc14180f505a2 0xc6412280df15e2 0x14ac3ac806704ae 0x4442438035000a)) (q (w 0x1412033c0730b72 0x4f42b887671492 0x24211ec06700e6 0x24603985b903a2) (w 0x123435089cd0cc9 0xc74168861d0ab2 0x44400281ad0122 0x178401a82870b72))) (q (q (w 0x1a7c3b0409180e6 0xa6c3ca872b08d2 0x48c00282d1063a 0x1d9a0e8c0730bc2) (w 0x8fe524810f0bba 0x121c048874f03a2 0xa1c09184330222 0x19c11e8735006a)) (q (w 0x18cc0d541d180e6 0x8f439a81d10ede 0x272c3e741d180ce 0x6b418182210ae6) (w 0x8f603985b914c2 0x177411e810f0e9d 0x187452485590ece 0x444243896b027a))))) (q (q (q (q (w 0x24209ec0730bc2 0x1cac2fc40918262 0xb44098831d0536 0xa1c03985e1000a) (w 0x2443a7823f006a 0x444243813d0e6a 0x744033843300e6 0x1aa40d6848e800b)) (q (w 0xa8411086690e9e 0xbfc18184f7021e 0x5fc31982d10e6a 0x143b785db0356) (w 0x1cc088848703a2 0x612002c0670866 0x2bc1e1409185e2 0x17fc12e876108d2))) (q (q (w 0x43e03985b90e56 0x178400286410e49 0xae4087411180e6 0x1d3c226840b048a) (w 0x19c03985e10222 0xc3a002c0050e4a 0x143b7817f05a2 0x199a002c07300ce)) (q (w 0x191a033c2db05aa 0x30c08c87db0b2e 0x72c57a87590e9e 0x1d9c3b083070e4a) (w 0x1428485110a2e 0x1601a852d0a52 0xd62a9888f0f05 0x1ce12c81490dd1)))) (q (q (q (w 0x13d2087c5bf10a1 0x154c43681118b12 0x4f608381e48233 0x13d2071c18301c5) (w 0x96a0bfc1ff040e 0x91417e880f032a 0x1a2c0a586668357 0x17c06e80f2835b)) (q (w 0xf4c1e5857c8397 0x8f6095874283a3 0xbf211fc0290345 0xab61158303020a) (w 0x1ed216dc62f11bd 0x122c21c82f187a2 0xc3e09784c4860f 0x6940be89ef15b5))) (q (q (w 0x27dc1d5833500ea 0x16f420d841d130e 0x1dcc1ff89fb079e 0x17c079431981be) (w 0xf0e025819e86d7 0x187a18cc0bd0631 0x27dc1d5833500ea 0x106c20e8781130e)) (q (w 0xffc4fd83cf0b7a 0xc6405e80df0ee6 0x123e2f285fc8633 0x68225bc21b0645) (w 0xce227bc19f13f2 0x8c40445058046 0x27dc21e80f3079e 0x106c20e83ab0ee6)))))) (w 0xc642de80df07fe 0x633 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,235),(3,216055242866692),(5,127008090284179),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,7674638256168252850309),(24,1044953874766020741),(26,572014334193483838),(29,7342691439533838475398),(39,9076843046387410083975),(51,1819524072808636460),(54,972890232742617221),(57,35061062616829162982375430),(58,5838544903),(59,17531121683047830522052612),(67,9408979019154983493822),(68,1112492474403037348),(72,30829748429675369062522886),(83,12684107824),(84,224855966539780),(113,57181517570055),(116,1108004270019068102),(119,563013732344258651),(127,5839044646),(129,8523726907),(134,5838905376),(135,68725181481013),(136,554003234286264358),(140,572014334193680422),(141,999883789739106446),(142,1153043565162791057),(143,3763487110841554223108),(150,1031445275242807444),(154,9076843046387410346119),(155,463926292795170823),(156,73753035317191154398240964),(157,1153042465383112864),(158,51131317657633),(172,10773132750418941878276),(173,10773348923201055662084),(174,563013732343963701),(182,810742502202318980),(183,1026915284316102788),(184,1026919682362613892),(185,8523422683936004055175),(191,468430992672546863),(194,10847144907794660253702),(199,95668787273862),(200,126455515504774),(210,3763541157889266212870),(211,101716705206406),(212,201764276387884),(213,4279937393165282484265),(214,250091091644622525645348741157),(215,10773132750418941878293),(224,1153060607592603709),(225,15906668685),(226,220455974060076),(229,47831507435527),(232,57180980633648),(234,4612235521360984342605),(242,4026966036),(243,1148536115432980642),(246,9002839869819446468756),(250,139102651064468),(253,3288719382),(254,468430992873758767),(256,3355828239),(258,990910679573176468),(263,105014636109975),(266,8080394564897625735302),(268,16040902799),(275,35738154803217),(282,8633945523490613641361),(286,4362584081),(287,3837233542096905895941),(288,33551491928951996283306028),(297,76473634987712128721838227),(298,468430989316923400),(300,32988905898004),(304,11207688242),(305,9076870067985174962342),(310,846777897163456660),(315,69827377741886),(330,5192923331761572821935160869372066),(331,1476534280),(332,119859586490514),(342,35738288988181),(353,9335106447525834768546),(357,9445872477612233072813),(365,1148557009710989502),(369,1053948428495978658),(370,9408893426020367302818),(376,572025878461669447),(379,17531343052985563626119172),(387,572025877991931983),(389,495453138984509485),(390,1148548761762930878),(391,1153042465383121041),(393,69825297104934),(394,47833453936662),(395,5839044670),(396,5839167508),(397,4362584112),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(412,3689691126247949647876),(422,1026937276964839556),(435,8191327264457945694343),(437,22541464928263),(438,1035945575865442438),(440,46732801130504),(442,11878801470),(454,224306412503116),(456,923326993851793540),(458,572025879938302012),(459,932334193106534532),(461,139102651064516),(462,986377388634980484),(463,1139529467410686085),(464,119860593524899),(471,1837528577726980174),(478,108313439215748),(481,3837242545447534395399),(497,47834259144711),(507,69823657410009289765077124),(516,15052948535398095282194),(523,90713736257556),(527,50583239688212),(532,990910679573102740),(536,9445872501803837989012),(545,999917878962077846),(547,9076770979996407218326),(548,14430101654),(559,1071984270166507591),(560,12396576851988689788937),(583,563013732343971899),(596,9408965512754617868478),(603,9445602264933595349041),(612,222108194734179),(623,40545916528978668292919869428718125092),(626,1062977070777794724),(629,2576113625202888476894500503994372),(635,722988418703555085364703068164),(637,27203708975711765798461486),(640,1071984270166769830),(642,3689691126247949672454),(677,138554371768492),(678,130307430383788),(679,138554371571884),(693,139654017630414),(694,7969952807730374049939),(695,139654017433774),(698,563017031416119381),(706,1026940575633997924),(719,9003074083391570354340),(731,4021845121114304888878),(761,1148555905367113890),(763,309522188570411273565680205885),(773,1153060608667254972),(775,522464290046124082),(788,1153061708313116862),(789,1148557007965823149),(796,213856219611140),(797,1148553160883396798),(798,213858904293420),(799,218254266122244),(801,222652312633348),(802,224851335888900),(804,1475820599486753849348),(808,3252517),(809,30224768984008543076139012),(812,3285287),(815,216057927548972),(816,213861052039244),(817,217707194990636),(818,216060075294796),(819,222105241501740),(820,224854020571180),(826,1761415),(830,3252549),(831,3318085),(834,3252551),(835,3318087),(836,51131384594440),(837,222657145061452),(838,14757823148216879308818),(839,217709342736460),(840,224307217989731),(841,216060880781411),(844,3318097),(846,3318111),(847,125908847091925),(850,756685010740740136),(851,1026900988382969956),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(856,37480722248671019093557292),(859,1143994578694602878),(861,963850593599782998),(862,1035908187637710950),(863,810728206269186100),(864,60480052568102),(865,631425893227580086235621040293),(869,3984965149811403989012),(872,1026899886588960809),(877,125908847075538),(879,9445872495206566863053),(881,1139548159443738805),(883,1139527814585942150),(886,1031430430090764457),(888,8117540287063797440645),(890,69825901404201),(892,69825901404230),(894,1342316552),(896,59380540940324),(900,35737685065760),(917,68727664844860),(925,77380587633871626778149068),(926,261234070107906052),(927,15302557813),(928,1035926878865449012),(930,125356406022196),(931,139653278580841),(954,810742502202318997),(955,69825297276990),(956,9408830388271108858016),(957,5704745013),(958,9408812373322977894598),(959,468430990793293846),(960,5838733332),(961,69827176489022),(962,1153061708313116883),(964,122609238179892),(965,51682885394454),(966,4161183766),(967,9445881522748330311893),(968,5922750837791199965689772211765252),(969,1148536666665402518),(970,69827377725500),(971,972894631594729605),(972,63778050498645),(973,532533),(974,138549270642752),(975,495453140528439366),(976,9408979022452780179644),(977,192970331111500),(978,1148557009576755388),(979,1148557007965921461),(980,140202498261185),(981,1040432680804884615),(982,65288635762665729982890036),(983,60480052396080),(984,9076843046387410722982),(985,1040450275608510614),(986,69827377872990),(987,5704687652),(988,1108004270019068054),(989,572017632124526614),(990,1098997070630109389),(991,69827377872958),(992,9445881522748866920557),(994,122060287959175),(995,69827176415297),(996,8633945523490613698722),(997,3557064724),(998,139104663273524),(999,3320765255823988736044),(1000,9002970478057333629075),(1001,9408979013656418885842),(1002,9445872513898734166197),(1004,990910129817387168),(1006,16913301621),(1007,5192923329947815094563755007525026),(1008,69823350833184),(1009,604181237950540163048856125588),(1010,4280113056093489889316),(1011,1044936279962443912),(1012,563000536661000252),(1013,139102919516314),(1014,140204712829116),(1015,69825901346878),(1016,1044961022799683748),(1017,3837377666631099293704),(1018,68726255484988),(1019,88515048603696),(1020,69823350849574),(1021,35738154696721),(1022,9335097462319832473764),(1023,9445881522749001547998),(1024,35062686146509021791985669),(1025,1139531666433941652),(1026,623995532908949338447685451972),(1027,63775701377060),(1029,37783211994028203464687652),(1030,76473561146694288360972484),(1031,4161183782),(1032,69826370871355),(1033,572025879938302044),(1034,522471988305362964),(1035,563017031415726125),(1036,4280059002999135305748),(1037,9445602263833211363488),(1038,10133700628),(1039,4612235521359776161861),(1040,81919790981188),(1041,8634116660276118233255),(1042,495453140528119846),(1043,4612208495363965493268),(1044,4612172464368527114300),(1045,8633945525140149616802),(1046,68725651431484),(1047,77380661434351023514378446),(1049,8560320698775009263749),(1051,3099395315890183536646),(1052,963849490866184201),(1053,2751725575),(1054,7121298999747529801873),(1055,9999482902),(1056,120960709165216),(1057,12818104342),(1058,572008835561693263),(1059,3557081110),(1061,69825901404198),(1062,68727664844892),(1063,29139205685253),(1065,68725181423666),(1066,999887088206897294),(1067,1108007568553975958),(1068,563017031415668781),(1069,8523358249),(1070,9003056068993060806820),(1072,8389140528),(1073,15302295669),(1074,4058752127208035762198),(1075,5192876272810894574414864539975825),(1076,5192928278684144909916849378164881),(1077,68726255534148),(1078,69827176489054),(1079,68725181661204),(1081,9076770979996205965510),(1082,1108005919353659590),(1083,9076770979995400183955),(1084,869298644079460476),(1085,1153061709118619841),(1086,495453140528439334),(1087,2761029),(1088,563017030409363489),(1090,828761847171096613),(1091,633901470632086694593650360524),(1093,57177356402705),(1094,4280108551392136077348),(1095,554003234286264390),(1096,1153042465383096480),(1097,1153060607324954784),(1098,9445872513900344737901),(1099,626468994951359375908892221589),(1100,1153040266292756640),(1102,4612208493165546078244),(1104,563007134804615245),(1107,1035944471051493460),(1108,4612154448318535573557),(1110,69827377815646),(1111,1022420481855627428),(1113,1148536666665304214),(1114,8449437547608159715461),(1115,8560329700476370092167),(1116,130857387729111),(1117,563007134804353069),(1118,1071978770998018193),(1119,66498779220541854063067284),(1120,954842291477291049),(1121,55528894308372),(1122,9003002017000365129797),(1123,9335106449725394895010),(1124,864770297587703849),(1125,9445881518899099295766),(1126,4612176960270029594628),(1127,633902378211967181993612247202),(1128,103908211294240),(1130,1747442840008957956),(1131,4612172464368527310884),(1132,3136320334185749331972),(1133,46731995906065),(1134,130307430383781),(1135,9445881522749001416894),(1136,131398888128560),(1137,463926291520200745),(1138,26642407428),(1139,27179261958),(1140,32988906012692),(1142,35738154770464),(1143,123314935128719799530176562),(1144,63777849122898),(1145,5704515606),(1146,4160929811),(1147,507923),(1148,671100121857540164),(1149,4280099517803394138117),(1152,9445872510600199241915),(1153,140204712845505),(1154,35737349496864),(1156,468430992672604201),(1157,1153061708313116865),(1158,1148536666665402575),(1159,139102651064525),(1161,1148557009711120606),(1162,981897982156210240),(1163,8523227183),(1164,30829305680793252013326340),(1165,1144034165945630846),(1166,1548341),(1167,628942453377793197023903367204),(1168,56628204609558),(1169,486445941139210276),(1170,1153060606586691772),(1171,69827377799228),(1172,4648867771589669011500),(1173,495453140528185385),(1174,563013731270271035),(1175,68727262117947),(1176,9408965508355497582782),(1178,69827176046639),(1181,7084396500551491420308),(1183,1040453574210543826),(1184,3099395315889445421062),(1185,37783211994028203464949828),(1186,1153042465382727825),(1188,4280131071041889673252),(1189,5839044627),(1190,287232617885737251576437850116),(1191,1459212464192790532),(1192,12818202662),(1193,4280131071041889673284),(1194,4280113054993441464356),(1195,3837206516650515554312),(1196,77380587498732848476881044),(1197,77380587498735597255950484),(1199,69825297104955),(1200,69825297129531),(1201,134702322122836),(1203,9445872513900345000045),(1204,4094124070),(1207,3837107435808439205893),(1208,51682885648403),(1209,468429889805295621),(1210,127008023158934),(1211,225202523840102409),(1212,76170185763930494244798588),(1213,972895727079120967),(1214,8389140497),(1215,6087948021261535060036),(1216,69826370846779),(1217,4949442797771027124376360593703044),(1218,70730204196258027511496836),(1219,5838635016),(1220,116006262112341),(1221,1819489987478298665),(1222,571992890025566240),(1223,981902380337037398),(1225,9335151509363249086651),(1226,69825297129494),(1227,127008492937429),(1229,999917878961037335),(1230,8560329700476840444040),(1231,906210193905181372407999758382),(1233,1098981675520925859),(1234,7859209291242790887558),(1235,118211795656837),(1236,74357498236005667501834374),(1237,70126110225840185393381574),(1238,73752444949314404689027219),(1239,37782953658532082909397038),(1241,131407076245695),(1242,7969930297429825085575),(1243,604181540181999570305777287332),(1244,567505785891438668),(1245,8389304402),(1246,8389353557),(1247,292768063793922070),(1248,604181237950603219490953248902),(1249,3837386693622905561120),(1250,1468220762757849127),(1252,31131979902594524645572612),(1255,8117526753722108256404),(1256,69823350931488),(1257,1153043564894740640),(1258,140751985565856),(1259,66800826099900788803485832),(1261,122604070322238),(1262,1139529467276329108),(1263,125355600715816),(1264,563007134804508732),(1265,604183654732200676539210301572),(1266,69826236964912),(1267,116004785676310),(1268,69825297277007),(1269,9408839397120100843670),(1270,20771540441267034664251379689768140804),(1271,5838782483),(1273,1153060608667197628),(1274,522476937315917860),(1275,522469789684899860),(1277,5839142982),(1278,9003002018649834406021),(1279,3557031958),(1280,77380661294717441678770326),(1282,549711876332749477534313398420),(1283,5704785973),(1284,4362510356),(1285,999920078052524177),(1287,1148545463832297679),(1290,1153043564693422240),(1291,1153061708312993982),(1292,1031443076219551892),(1293,140754603065534),(1294,8389140533),(1295,1139529467276443796),(1297,9002984002601856114836),(1298,972894631259308180),(1299,1153061706836607121),(1300,9076798002144061571207),(1301,130307430326444),(1302,76775608134150059854250120),(1303,1153042465382195281),(1304,77380661420849021262217422),(1305,9003074084491283415253),(1306,5838733320),(1307,11207688214),(1308,118761685901447),(1309,1139545411805610156),(1310,1130525566757953671),(1311,4362584124),(1313,8523849793),(1314,6308945958),(1315,999920078052499616),(1316,69827377815614),(1317,1153061707105042592),(1319,22542136016913),(1320,1031445275444158612),(1321,1031443076219043987),(1322,9003056070092773687460),(1323,990910679237648544),(1325,1153061706366836926),(1326,633901773675279404486748709060),(1327,563013732008763428),(1328,563017031415767085),(1330,69823350849558),(1331,69823350874134),(1332,138554371571901),(1333,495453138984640553),(1334,4612208471721847963684),(1335,491573),(1336,8560329700476370673800),(1337,9076798003793396162710),(1338,4612208495363965329461),(1339,35738289086496),(1341,35738289086505),(1343,56631157776425),(1344,1139529467276443844),(1345,140204713017557),(1347,51682885287958),(1348,981901280825409620),(1349,139654017433777),(1350,4612208493165546012708),(1353,4685878361574743728172),(1354,140204712812734),(1355,128657491894407),(1356,6308945982),(1357,6789194545579406041221),(1358,73752924623204367514050724),(1360,981897982155816976),(1361,4362256404),(1362,563007134804705316),(1363,8389320789),(1364,122601385639958),(1366,563017031416119361),(1367,1148536116573946006),(1368,9335097462319832539309),(1369,9002961468658854166676),(1370,633901773896676366566664143020),(1371,125908511531156),(1372,57179973738535),(1373,122604070322279),(1374,127008492937366),(1376,1153061707105034400),(1377,999917878961578119),(1378,2353017036080758040749745209983012),(1379,127008291619031),(1380,69826371084375),(1381,69826370846742),(1384,38386900045993434027507756),(1386,2140029502323630850052),(1387,8412679160296561352741),(1388,572017631654699070),(1389,3320765255821304053764),(1390,1819489987612450848),(1391,495453140527923222),(1392,495453140527947798),(1393,69825901010991),(1394,9445800424966601416864),(1396,572024230133956687),(1397,8560329705974398263431),(1398,8117540287063663362181),(1399,122602459422761),(1400,5838979125),(1404,468400752277372945),(1406,8389042196),(1407,572018181947047958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753780,get4 s2753780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffe56584f10509 0x47c350849105b2 0x15fa248c3cf000e 0x2f418c4529845e) (w 0x14ae12586668633 0x14b61638635064d 0x1f3a297c4ed0a4d 0x8fa0bcc35102f2)) (q (w 0x14c44bf423f8046 0x25ba2b8c60b12b2 0x940d145f9803e 0xf442bb461f803e) (w 0xb744af43d18792 0x9140a484ea8c83 0x13242ca44eb829e 0x89410f86628993))) (q (q (w 0x88e11189048c8f 0x1652325c5d910f5 0x18cc32542938526 0x19362c685fa8c97) (w 0x246a20bc29b082d 0x1141e146558bda 0x11c020819e8787 0x1ce2020c3c3087a)) (q (w 0x2821e1c62f0c6a 0x185c477465d81c2 0x19de141828102fa 0x132630985530991) (w 0x184e2ec85651225 0x5b2070c0e111e9 0x8ac2bf467b8a8a 0x1aa60be83568d47)))) (q (q (q (w 0x75a172c00505c9 0x1417141d7800a 0x1b0e00286c285c7 0x20aa36ac0051009) (w 0x1446346e9800a 0xb0e00282c28df7 0x219a389c005119d 0x14007471b800a)) (q (w 0x1c960028868801f 0x8d239ac0050fbd 0x1400a4235800a 0x660028018802b) (w 0xa523a1c0051309 0x143e44295800a 0x1d660028a968e9f 0x1652002c0051045))) (q (q (w 0x87c2bf476184f2 0x1afa3b3c5770ac2 0xb5c333476d801e 0x235c44286028edf) (w 0x2a4c4dc47738a66 0x16f423986028f0f 0x18141fa854c8f87 0x18bc2f5862b0976)) (q (w 0x64357462b8ba2 0xfbc3ac800f0f93 0xfbc48d47d787ea 0x5435e47db87ea) (w 0xdf23efc00f0032 0x148c1bd480580e2 0xc8415f874e9013 0xafe1758633064a))))) (q (q (q (q (w 0x1db2411c2c505c9 0xb923b6c019002a 0x8de1908327046e 0x9c4361824f0e9d) (w 0x174416389a304da 0x3c00c86a4864f 0xb943a783248d87 0x18c411b82c90582)) (q (w 0x1bb42f78ab4846f 0x8cc165874f0e6a 0xb062e882c70a5a 0x2952192c58d04b5) (w 0x543e446318a42 0xaa433346ed801e 0x324393429d853a 0x18a410c81208f93))) (q (q (w 0x1c4c0eb85d905da 0x1c4e1778a0085db 0xbb2415c5510c51 0x9840db42ed8e26) (w 0x1c4e15082fe84c3 0x20e0c3808300b5 0xc02418c5431229 0x5436141fd83fa)) (q (w 0xb5c11083028603 0x20d60ff81848d87 0x17444d186350581 0x21260ec83048583) (w 0x15e2428c55b0c39 0xcfc1be485f8ab6 0x5843fe433f87ea 0x85607d821482c3)))) (q (q (q (w 0x14023fec553111d 0x64454d4867841a 0x21c649a885e90d3 0x9b4127815f03ad) (w 0x60427a488384e2 0x14e44d748858aae 0x223e2e184189113 0x226e2bf83cd0af1)) (q (w 0x244a44fc0230839 0x1db2451c5630bb2 0x217a452c4790902 0x154428048ab8442) (w 0x59c1a284e49163 0x168c27348c78a4a 0x82c0c848cf8b2e 0x82e0de81b90323))) (q (q (w 0xa0c469c1ff1251 0x23be14d877a91d7 0x2b6a47ac2b71251 0x2b5247ec35306a2) (w 0xd3c45848ff8306 0x241604080969163 0x9623b7c2d30edd 0xa6c3d249078042)) (q (w 0x24ce17183209223 0x140a275c14d09d5 0xf8446f493786b6 0xb8a312c5eb0c4a) (w 0xb2e29683210596 0xc8639d85ed1229 0x70612c81c10d95 0x139a296c1311265)))))) (q (q (q (q (q (w 0x19ee2e684e10cf6 0x277a365c0550a05 0x1d3c0dd49338a3a 0x1474388474f8fce) (w 0x24e628e87168fcf 0x1c12043c565010d 0x59c318493d8a3a 0x9143074947868a)) (q (w 0x219e40d88668c1f 0x1bec16482e5010d 0xb96238841a810f 0x20324acc5110ebd) (w 0x143c4a4480d867a 0x22c60ba88b08a1f 0x12ea4a4c4970601 0xa724aec3ef0942))) (q (q (w 0x17c07a429d8c86 0x12fc449878892bf 0x259606c86428f13 0x1e264ea88a50f11) (w 0x25ae30283b50e75 0x96a120c5550481 0xdc1de425b8292 0xef62288ac6806f)) (q (w 0xe7a252c4a513d5 0x18cc43d439f889a 0x204e2dc881290f7 0x23ea193c287064d) (w 0x145412a48fb8b92 0x20062e3880084ab 0x197242cc5c510b1 0x170444e465d849a)))) (q (q (q (w 0xafe14382be913b 0x29d2160c2870581 0x4410a496d8b8a 0x220e4d18882842b) (w 0x20624b7c5d71381 0x16e42ff45cb8b96 0x25362e3894c9033 0x1dca422c3cb1089)) (q (w 0x23644f647738b76 0x116022850492ff 0xb02282c4070cb9 0xae408742c1858e) (w 0x197628b8772821f 0xa522e1c5c312fd 0x2bc2309c8df0c26 0xf6c2b7477385b2))) (q (q (w 0x16c04183830a02 0x47a02dc3630316 0x3a041c5590aa6 0x15821edc3f507de) (w 0x53412f41a98352 0x15862a9892a84bf 0x23c24bfc07501e9 0x125c25f498588d2)) (q (w 0xfbc52b499188f2 0x1d94286876a9333 0xb0c48081d69343 0x49c3c049018ba2) (w 0x256628b8958935f 0x16a62d4859b0c11 0x1bca4d8c48b023d 0x144439149c18a2e))))) (q (q (q (q (w 0x7060a781c0938f 0x1cea4e5c0d901e1 0xfcc25e49cd8bda 0x21e04387a093b3) (w 0x20cc3d0c0390851 0x20c3dd49df8696 0x263610e898c93d7 0x11fc22983fb061d)) (q (w 0x114c4a2430f8db2 0x27b61e7811e928b 0x48625080810241 0x27c623c84811511) (w 0x27e6265851f0fe1 0x280631a84530f11 0x280e26581671065 0x283614f82af0ccd))) (q (q (w 0x176431784a30c25 0x117c18b46138bd6 0x28dc06f8acb0aa2 0xfec1c2445f81be) (w 0x284e20389189423 0x1d40ef828f0121 0xa0c4c381e503fe 0x37c12287cb15e2)) (q (w 0x22c645887ba9443 0x37c07881231401 0x34251bc3190e3a 0x11fc36d8429081e) (w 0x2882520c34108a6 0x37c12287cb12ee 0x25dc51b871892ef 0x25de4d784ed130e)))) (q (q (q (w 0x2a1c21d82df1425 0x962509c0df1532 0x10fa154c2a91092 0x114c52848498096) (w 0x5400c8328946f 0x29361a583470742 0x1b9a528c0bb12ed 0x15e20b9ca3702e6)) (q (w 0x3744af4a558752 0x2bc23f817292bf 0x5ce37083190e3a 0xb640b982ad0e09) (w 0x25dc14480bb0e32 0x2a1c4248a1282e7 0x4c450042ad81be 0x5cc52883190e3a))) (q (q (w 0x1ca423f861282e7 0x1c7437087cd02e6 0x1db20b9ca510632 0x15e2424c47b0906) (w 0x10ea4bbc6190b6e 0x25c2500c489080a 0x5dc4074971880e 0xf9c3514a1385be)) (q (w 0x294630284c50a62 0x295e115822f0d89 0x16a52cc07d0125 0xf6400a405b8a46) (w 0x190c26443b18762 0x31606288fa8993 0x173c23d840d084d 0xad615a892891f7))))))) (q (q (q (q (q (q (w 0x254a490c2451241 0x3444c14a638662 0x37c4904983865a 0xa1c0af826e94eb) (w 0x26de4db84e894f3 0x5141d0840d0b69 0x3442174a7d8286 0x640078015065a)) (q (w 0x173c2a18a4d0742 0x17ac1778294950b 0x1cec1dd842885df 0x1e3e2f585cf0f1e) (w 0x109a039c1cb00e5 0x2bbc3144a8f8b56 0x20fe091883e9523 0xb1c2e788c50ae1))) (q (q (w 0x285a2b8c7d50b56 0x1d432142e985d2 0x131c48c8282918b 0x10bc19884d30b22) (w 0x2bc05c80b100ea 0x16ec06f80f101ea 0x2a6e1778628952f 0x2a7e23f845312b9)) (q (w 0x38c442824b15a9 0x1c040a8828313de 0x1e92555c17d098e 0x2ad623f85cf123a) (w 0x27d40a580df1555 0x1c8404387231557 0x14c455a86e10e0a 0x1e9c43189331506)))) (q (q (q (w 0x2aaa043c47f0b9e 0x5f407f4aab8b76 0x2a1420686da956b 0x2afe23f87a71506) (w 0x1ca563c6550e75 0x1ca40fb80bb0b7e 0x1824371829b0df6 0x1ce381847f0b9e)) (q (w 0x1bda174c56905d1 0x1bec36e86e114ea 0x11fc3d287a705d2 0x15a624f88a30b9e) (w 0x159c0c683690a0d 0x224c41f878e831b 0x11fc39d80df08a6 0x9ba1b4c5cf0bd6))) (q (q (w 0xa1c3ea81650b5a 0x2aa446f4567858e 0x2bc21785a507fa 0x173c57881e505a2) (w 0xb44415483f81be 0x20ae06f831710ca 0x114c53ac3ef0975 0x2b3605180d09553)) (q (w 0xb1c53c854d13e5 0x173c23f873b0b5a 0x114c1fa84ba8b5b 0x13742d58a8094f3) (w 0x11fc2e789f30c12 0x2a0c24f8830959f 0x29345428a5c9063 0xcb252ec47f0b9e))))) (q (q (q (q (w 0x127c4514a858742 0x20ac243843e9147 0x2141f2482b81be 0x2b4e05c80f0810b) (w 0xc0a56dca0d15b9 0x87656d82d7043a 0x18a256dc08113ad 0x6543604add9086)) (q (w 0x154c287c5bb0a1e 0x177c4b346c193ca 0x2b9e057878092cf 0x2a3e2e78a8f0c11) (w 0x4620c6c18d0029 0x268c3704aef82fa 0x2bce11580a69347 0x259e436896713c9))) (q (q (w 0x5d457acaff1489 0x2bee2a98ae095ef 0x25da57fc51f0a01 0x37c3dd49778912) (w 0x8a43b74b018aa6 0x2a2581c30505fe 0xd443cf40a980c6 0x28345814b058aaa)) (q (w 0x210e0ba8842960f 0x6ce00d823b0365 0x283209ec1090279 0x1a2c581cb030d86) (w 0x29c61f88a709613 0x2412585c5b70afd 0x10d427943f187e2 0xcc43f149058b1e)))) (q (q (q (w 0x14c438084d3028e 0x131c2dd85cf0c1a 0x2c3629287f08fc7 0x1cca510c0bb1441) (w 0x3743294b0f8a22 0x3c415482590492 0x16fc15580bb04ba 0x37448380f681bb)) (q (w 0x1cc206ec2ab0176 0x5940b942498a2e 0x272c321425993f2 0xc1416a898b11ce) (w 0x137a154c12705fe 0x24ec3f181470b56 0xb5626385bb0b9e 0x2afa26fc1310e0d))) (q (q (w 0xa6c3fb45698ad2 0x8ac2f587a514a2 0x294436f86548ca7 0x11fc2e7813b098a) (w 0x1c3c37c87168cab 0x5e640881788dbf 0xfb4182808d0345 0x1ac434b81e303c2)) (q (w 0x29ac1d488450cca 0x154c1158ac913ca 0x1dac05387a4811b 0x1f8e115847f0b9e) (w 0x2c0424384df097d 0x18d423f80870e2e 0x257452e49078e0e 0xd0447d8a8f058e)))))) (q (q (q (q (q (w 0x11fc3838635120e 0x108c1bd490788a6 0x1f4c3c7896b069e 0x173c2f5862f1056) (w 0xfb2211c45308fe 0x19940338697047a 0x15f429b85350d16 0xcec4a440678af2)) (q (w 0x4bc1bd84bd1332 0x2b240338a5707f6 0x1c5c36f8553069e 0x149c3878b050846) (w 0x241c288845308fe 0x18bc1778a9480cf 0x183420b870485df 0x16bc2d5889709d2))) (q (q (w 0x4bc4cc4417815e 0x150c4f2830114ae 0xbbc38b84170a62 0xd0436d8a3711f6) (w 0x11fc229890700ce 0xf0a033c5cf0dba 0x11840d144178dea 0x1ac433281e10d2e)) (q (w 0x27942be83a9108a 0x1c22211c5531592 0x1a5e1158461824e 0xdb236fc48715dd) (w 0xe141c083ef0eb2 0x68c198805d11f6 0xdb6229814f11c6 0x2b2429b853502f1)))) (q (q (q (w 0x1d044f286f910fa 0x2aaa0bcc22b0e52 0x1e3e2888a830a62 0x1e2638c81310f11) (w 0x2494422c95d0029 0x1cc16385ed151e 0x114c23f87390d6e 0x259c517857c91c7)) (q (w 0x1bd447149078aa6 0x1e3c3c480cd019e 0x144423f80670382 0x1e262298431015e) (w 0x108c36881311289 0x1e2439880870eca 0x144423f80670bea 0x18d420b8730810f))) (q (q (w 0xdea043c067010e 0x293a20bc38500a2 0x241c32a830f0246 0x10c4057822b0ca6) (w 0xc3e229847f0b9e 0xa7c157817f15a9 0x2a8c182830301b2 0x29c16a80af024e)) (q (w 0xdb40bc84c705e6 0x11fc219813712e6 0x1444293830f0c5e 0x29e03380870456) (w 0x18bc053808d0ec9 0x14442fa8087061e 0x1b7c25d408780ce 0x2362a9857707ce))))) (q (q (q (q (w 0x15a44188aa91229 0x150c229834111f6 0x1b6c2d585cf0c0a 0x1cc39c40a788fe) (w 0x181429880a7011a 0x16ac22985110b9e 0x12f2039c47f0db6 0x1b241fd812f0dbe)) (q (w 0x18d41e18423045a 0x133428885f500e6 0x2942039c47f08a6 0x2a3c14d822b0fee) (w 0x114c1a085110b9e 0x1cc23f86db0b56 0x212046c067010e 0x2162a8835d0942))) (q (q (w 0x150c35b8579002a 0x1ca444b80cf0a62 0x8ac21187db08c2 0x103c039808d0c5e) (w 0xd0436d8a3711f6 0x11fc2298087099a 0x19e2fa851100ce 0x24942f688450d79)) (q (w 0x1b8c06780cd151e 0x2bc0e08723058e 0x11fc38886350862 0x19c3f3875f08a6) (w 0x16cc14688be80e7 0x114c23f8a1f010f 0x26344b28a0c811b 0x72c09382a91546)))) (q (q (q (w 0x1dcc391808d015e 0x1ccc11587e312e6 0x1c443f3875f00e6 0x25743ef407380ce) (w 0x173c31a86050a86 0x16ac229834111f6 0x19c23f80730db6 0x1ccc34b8710811b)) (q (w 0x212053c067011a 0xcb42bc87df0eb2 0x225c06785310a86 0x1ccc11580a70e46) (w 0x28dc47d840f011a 0x114c03983410db6 0x1f9c38886f708fe 0xcec547406780ce))) (q (q (w 0x1d82039c5ad058e 0x10d4042cacb0c2e 0x2c0437c887d086e 0x2b1a046c3c30aa6) (w 0x12fc09d84871602 0x11fc03940a79126 0x29a039c4530c6a 0xda423f85cf0262)) (q (w 0xc82053c63508a6 0x2c042438aa914f2 0x11fc2e783690e72 0x1cc42dd84c7011a) (w 0x2792046c959014e 0xffc18b40a78452 0x29da09bc0df05b2 0x239c5834179824e)))))))) (q (q (q (q (q (q (q (w 0x38c0e0c1271546 0x131c44281cb81be 0x20fa14fc959011a 0x1d943d2829b0c5e) (w 0x72a154c47f0b9e 0xaa4390890103ee 0x1e940f9854d0776 0x1d9423f8a830c5e)) (q (w 0x25642e7829f0de6 0x49c06e429f811a 0x4dc14f40dd8326 0x9f427c408d811a) (w 0x277c068413790ca 0x1b6c51b85af081e 0xa7e23f84530a4a 0x2c32154c6350acd))) (q (q (w 0x59416ac6db0b5e 0x37626680dc861f 0xc86520816705a9 0x1c6214fc257053d) (w 0x186421f4369861e 0x37c18b886506db 0xda415483208787 0x23423f85cf053e)) (q (w 0x6040e5408d80ce 0x72a14fc0df15be 0x236046829f0aae 0x23214fc7590709) (w 0x64c510408d8a22 0xda60918ae68643 0xc8439182c10ae2 0x16ec23f80670c6a)))) (q (q (q (w 0x19a1ffc08d0ebe 0x2a5a211c08d0642 0xb0c09381f705de 0x1e9429884230e46) (w 0x64c2e7876b1506 0x1d7c23f86f700ce 0xbbe04683ff0e66 0xff421e89b10875)) (q (w 0x2c43738a1f007e 0x2a8c07a80af003e 0xbbc06f8453024e 0x23437b83ff0e66) (w 0xaa41908722803f 0x23400f847f0b9e 0x37403342a980ce 0x23400f82a90e66))) (q (q (w 0xaa64bf81c081bb 0x7c06e830f0e45 0x7e046847f00ce 0x1ac14f40dd92b2) (w 0x23ec20781670d7a 0x114c1a086db05aa 0x11fc00f850901ba 0x26a200fc067011a)) (q (w 0x20f2033c5a70b62 0x7fc506408d8476 0x2a8c47383050606 0x5cc00f40dd824e) (w 0xa7e16c845e82cf 0x16bc2d285230269 0x183446e8274826b 0x1b9c0c682c285ab))))) (q (q (q (q (w 0x1534492842e831b 0x1b8c30581f10b56 0x173c31a82c712b6 0x287c04382ef88fe) (w 0x2a82043c45308fe 0x26440928893128a 0x11fc38386351332 0x6a187c12308a6)) (q (w 0x251426285ed0eb2 0x114c23f86350dc6 0xde0f480368643 0x1f404b809306fa) (w 0x1ab4364836307f6 0x48c18780650642 0x33c4c3878100ba 0x7c04380af019a))) (q (q (w 0x63416a408788a6 0x103419d86e5031b 0x16942d585b30b5e 0x173c50f89dd05de) (w 0x59a177c45308fe 0xcec0c64087810e 0x16ac2d985af081a 0x173c50f89dd0b4a)) (q (w 0xb520c6c45308fe 0x16cc19d86dd15e6 0x287c4ee818d0b56 0x636229847f0b9e) (w 0x63416ac0af135d 0x21e0438167003e 0x14c43d582670c19 0xec42bb8a8b0bda)))) (q (q (q (w 0x1f4c2a883e707de 0x4d41c085010706 0x1ab41b1818b00d6 0x1cc17780cd019e) (w 0x7c2e7852308a6 0x636043816708fe 0x6ee0db82650375 0x1b9c0a0893714f9)) (q (w 0x16ac2d781350676 0x173c50f89dd0b4a 0xb5409ac4530a46 0x21e00f8087031a) (w 0x4d403982d50491 0x7c0b380871266 0x21e09380f480e7 0x4d60b5834b09d1))) (q (q (w 0xcb43ac836306f5 0x273c36d88fb019a 0x59c0b5847f08a6 0x4fc27082590a8a) (w 0x132c4fc83410a3e 0x7e2e7801f00e6 0x1c5a039c63d0cd5 0x24942a6416785b2)) (q (w 0x126c2288440831b 0xd7c291850284b3 0x99e06788b484cb 0xbbe205844d0881) (w 0x1da187c59d0881 0x11dc25e407782ee 0x12844ec4321892e 0x14cc28c85788697)))))) (q (q (q (q (q (w 0x165c2d186d487ff 0x10be317882e8847 0x1f32218c8d10c11 0x1b3411784310e12) (w 0x17b418c801f0e5a 0x5ac1ce443188f2 0xdcc53988cf027e 0x10d633a844306de)) (q (w 0x118639787fb0d9d 0x48c218896b086a 0x3ec14d84bb025e 0x4c407e82cd0226) (w 0x182430281f3097e 0x118207dc5ed08f2 0x182414d80fb0fd6 0x48c09884310bda))) (q (q (w 0x3ee23c84bf025e 0x1b3c38f82ab0ff5 0x119c08984450e5e 0x3ec2cb859d0ba2) (w 0x17b4098812f0862 0x3ee23c84bf0246 0x1cba07ec5970889 0x1d220f9c72d003e)) (q (w 0x1b32166c0fb08a6 0x10d60918125023a 0xb3400f871d021a 0x14940dd410d88f2) (w 0x2a6c39d8213041a 0x19438589d10ea6 0xb0c14d839300ba 0x17d44b186090dd6)))) (q (q (q (w 0x4bc36685ed08f2 0x10c20ddca35003e 0x7c21a81bb023a 0x11e408686e303e6) (w 0x21ea086c2cd0bda 0x114408641bb8bb6 0x4944ff410d81f6 0xb3605e8aa2841b)) (q (w 0x16d208ec12f0239 0x182a218c143028a 0xc6438f42c98592 0xc6435544358e3a) (w 0x4322b3c01f08c3 0xd64220410d892e 0xe7c0688a1e8ad3 0x130a2b8c40b089a))) (q (q (w 0x126453a45a388a2 0x126422885688b5b 0x114424c89d28ad3 0x263c18c8a888ca7) (w 0x11042d785068cab 0x16bc220466b8bba 0x1a5e2e684e7119e 0x3ea368c5db1225)) (q (w 0x165c18746df8926 0x9662ed8258861f 0xfec06a820d1541 0x127409888990886) (w 0x83631a84510dbe 0x2bec09882c10601 0x3a2373c51101aa 0x110a074c4510bba))))) (q (q (q (q (w 0x83435f849d0dce 0x1af431a84510dbe 0x1adc1cb820d81d2 0x18d422886df0e86) (w 0x16f42df871c8dcf 0x11fc537871c8e13 0x181c163829b11e6 0xdf41c1834d09ba)) (q (w 0x28f41a6cac301aa 0x112423f8123061e 0x542d686530932 0x1b7c3a186e70eb2) (w 0x194a26ec63508a2 0x1b9e1d086078262 0x126422481230699 0x1d6400a85ad0ca6))) (q (q (w 0x16ac2ce840b065a 0x1b7c373874309ba 0x224a1a6c63508a2 0x114431a834d0262) (w 0x240c00c800f069b 0x181c22886350dbe 0x161c32644dd8c6a 0xacc15d89288b0f)) (q (w 0x18042c086028c0f 0x180e011841e8c03 0x3fa326c2b914dd 0x13521a9c18306a6) (w 0x126c16d415582aa 0x4cc04b42db8bb6 0x293423e84268dcf 0x96e15b825a8e77)))) (q (q (q (w 0x16ac2ef89db0889 0x14c430047598b42 0x92c0218ad48ec3 0xa041428ad301ea) (w 0x11023b9c8f7137e 0x11022d3c5a70b66 0x1ada3c4c32b065a 0x1e3e16882d905b6)) (q (w 0x7cc3d5c3190e5d 0x19a4359854083e7 0x1ace2dc8a6c8a83 0x1f3614386e91105) (w 0x1f4e38f801f0869 0x10c23edc34d0dfd 0x1f7e2f5840b0b9e 0x1b423d1c7a30919))) (q (q (w 0xb6456546d18936 0x18023f5c0d50fc7 0xcc4268842908d2 0x1f7e2ed87de89a3) (w 0xe823fdc4030835 0x130c23b847d07de 0x11f4448482f897e 0x127c24a83a11063)) (q (w 0x106a417c633105e 0x4fc42e483d905a 0x724271854f028a 0x8c241fc145027e) (w 0x2714279407380e6 0x16e4413484589ea 0x217624d8856904f 0x2a3a448c1311131))))))) (q (q (q (q (q (q (w 0x63623f89f3031a 0x11fc3ef89070e05 0xa6c13a80d3089a 0x174409f8143060a) (w 0x144409385670d76 0x225e0098017001a 0x293424e83f30975 0x11fc1cd818d0dbe)) (q (w 0x72413a80d3089a 0x4fc0068143002e 0x1e3c17f48b58ba2 0x22d4468c29b0f1f) (w 0x1aec44b822f0036 0x5c00981270ace 0x1e3c35d4897801a 0x4c00b800d0ace))) (q (q (w 0xd94281478f824e 0x63436f8acf149a 0x9d4069844d0736 0x1bdc2ee878f0536) (w 0x4fc0a181c9112e 0x1aec2e881450282 0x4c00b800d0ace 0x34c3ef834c831b)) (q (w 0x634372887904ea 0x17d40e6813f0286 0x342b386bb0ba2 0x1aea0c6c013002e) (w 0x5c00685670d3e 0x1d620e6c47f0026 0x28ac306881d05b2 0x113423f839b039a)))) (q (q (q (w 0x72413a80af01a6 0x1aec2e8813f0286 0x49c31787030ace 0x4c0c686350d5a) (w 0x49c468800d002e 0x1aec0c686350d5a 0x3400b80130ace 0x73605e883c831b)) (q (w 0x11cc14d87598b72 0x63437f86eb0f1f 0x142441f89c0907b 0x1cac34f86f2907f) (w 0x12fa43cc81908d2 0x177c43c489788ee 0x178443c48b58dfe 0x1bfc14d85db0e06))) (q (q (w 0x10c243cc18d107a 0x175c2058879116a 0x10c60c6829b107a 0x121c37b85d91195) (w 0xa0c21d870302fa 0x20f62c6858b0bc2 0x17f437985310b3d 0x1a9406f883d0e56)) (q (w 0x51409f82870622 0x16e421886ef0536 0x63416785d70dfe 0x5c00681c903a6) (w 0x167c37943118026 0x14c40a2813f0e56 0x1bfc2dc829b0bfa 0x1b722cfc18d0bae))))) (q (q (q (q (w 0x20f402e81250366 0x18cc06f89870f02 0x2bc2cf85e10e06 0x50c2eb831104e6) (w 0xb3c37f8141027e 0x340e481d3031a 0x10c43778013002e 0x27042ea883e8283)) (q (w 0x20bc57d87028367 0x37c4fc84530d7a 0x268c14381310d4a 0x4fc35585d704ae) (w 0x4c00b800d0632 0x50c16a82748393 0x1aac2eb8141027e 0x4c00b800d0632))) (q (q (w 0x1784440881283a7 0x14cc229882f0e06 0x4c40e486a70f02 0x9d405781d30dca) (w 0xc6435585d70282 0x6cc37f813f0286 0x4c00b800d031a 0x177c0dd87028283)) (q (w 0x726299884d1026 0x1b6a0e9c44d105d 0x1c0c4098531136e 0x9d4069840b03a6) (w 0x1bfc0a2813f0286 0x175400680170246 0x1aec21881c90de6 0x4c0c686ff0282)))) (q (q (q (w 0x1f620a2c00d002e 0x11a423986ab07f6 0x48c092801b028a 0x63437f81410d76) (w 0x5160098017001a 0x18cc35e85610e05 0x110c44c834f06be 0x11441fd8133093a)) (q (w 0x3c403280d50036 0x4c00b800d01ee 0x9d42eb86aa8393 0x50c00b80af017a) (w 0x50e09f8013001a 0x268c13685d701a5 0x95c09f800d002e 0x1a940a281c881a7))) (q (q (w 0x6cc0a180d3050e 0x50435d8431031a 0x34e0098017001a 0x2782074c35f01d1) (w 0x1a7c21386a70662 0x11340098017001a 0x2744381413f8816 0x4fc23b83a1121a)) (q (w 0x175c205844d0f7a 0x63437f82b30366 0x1aec06986ad024e 0x3400b80130282) (w 0x11cc416886e827f 0xacc0a1813f0dd6 0x1aec21880d30d5a 0x340c686ff0282)))))) (q (q (q (q (q (w 0x1bfa069c013002e 0x5c00985670c9a 0x3406986bf001a 0x20ba09fc013002e) (w 0x4c4525414188a6 0x4c40a041438c66 0x240c08786fe8283 0x34c35f813f0d76)) (q (w 0x51600b800d0026 0x1bac0a28a070d59 0x5c00680d30d7e 0x287435641458026) (w 0x1aec0a287df0dfe 0x4c06986bf027e 0x5120c6c017001a 0x3ca0a0c18d0282))) (q (q (w 0x193435f40438086 0x4c00b800d01a6 0x4fc35d81410fb6 0x4fe0098017001a) (w 0x1c0c35682d902f1 0x3406986bf0282 0x3609f8013002e 0x1af2009c3fb1081)) (q (w 0x15442a981750a0e 0x112c06a8acb050a 0x34196832b065e 0x29242ee86bc81a7) (w 0x23cc35540d381a6 0x126c55782ef01aa 0x49c006832d0656 0xfec402413f8bb6)))) (q (q (q (w 0x5161e783548283 0x162433384f30d0e 0x154c3f787831302 0x112c2ee86bd0a22) (w 0x1dcc06a80db093a 0xb6418182290442 0x10cc006832d0656 0x4fe09f86b7024e)) (q (w 0xeb4422858f0831 0x2d4060864282f3 0x1be41e785b6831b 0x14941f386a70aee) (w 0xcac194838106fa 0x6ce2a98511001a 0x1c407a81250035 0x2bec35281b300ba))) (q (q (w 0xcac22180d50a22 0x19da0d9c487001a 0x149442286a50b22 0x199c33484e10d0e) (w 0x2134298853b0b0a 0x83435785b90bf6 0x6cc1c5845b08ae 0x185c228844301aa)) (q (w 0xcac194832f090e 0x4fc48a8433065a 0x341c8839d072e 0x144416f82dd0b2e) (w 0x6ce2ee86bd0aa6 0x2454456834d0d5d 0x177435e8611027e 0xe441cb839d0366))))) (q (q (q (q (w 0x84c2b741b3801a 0x3a20e4c50309fa 0x1ed2074c00d065a 0x11443578441090e) (w 0x2454196832b041a 0xe441ce8397027e 0x1af42a981b3001a 0x178442640e981d2)) (q (w 0x74e34288448367 0x109a106c51315dd 0x121c06942cf8bae 0x34e07486af04ee) (w 0xe5c09f834d1229 0x18440068391073a 0xcac12c40d381a6 0x34c35b800d065a))) (q (q (w 0x3a61fd801a81a7 0x216415b81530649 0x95c06841538b92 0xca4229842905ab) (w 0xae43004311801a 0x1a9c357853308d2 0xc4618885d30b9e 0x3418882571305)) (q (w 0xe74069865508a6 0xc4600683970722 0x1aaa192c2eb0119 0x34c4c7831908a6) (w 0x341ce8391072e 0xd360928780865f 0x10b405781410036 0xc6435585d7065e)))) (q (q (q (w 0x263c196832b0652 0xe441cb839d01a6 0x6e18886bf001a 0x17403280e906f9) (w 0xcbc21680af130e 0xcac19483190d56 0xe74069898f065a 0x1a940068391072e)) (q (w 0x175c230401b8036 0xe5c069898f0036 0x1afc006839d0722 0x21c43e7401b8622) (w 0x11d423682a70576 0x3bc21c40d38e56 0x126451440e9880a 0xcae2498a288623))) (q (q (w 0x3ea197c58b0879 0x4e436a40fb8c5e 0xdfa1c5c37b0273 0x7c41da816d005e) (w 0x17f21c8c6d509c2 0xe8633488890576 0x17844098ae901a5 0x5fc0fe40d38a66)) (q (w 0x1a452c417f898e 0xeb601e87a083fb 0x1ada218c58d0e55 0x1aca22dc0e501ce) (w 0x1d1c5464461848a 0x159e3b885618eca 0x11dc48d845b0891 0x174c227840b0f7a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c55b80390d3e 0xf7c1f084428b0b 0x167e36589a887bf 0xd962ee836510e5) (w 0xeb423e8477001d 0x10b42cb85688b93 0x116c01e80390b92 0x3f233bc40b089a)) (q (w 0xe42e4842d0932 0xd9a07ec44d0816 0x33448d86b70932 0xb3c216847d08ee) (w 0x102c07e81710bae 0x22343b540fd889a 0x51c24e870307ee 0x113438b87650b76))) (q (q (w 0x19dc07e803d0662 0x281207ec7530b0a 0x5c6205849308ee 0x1f921b3c5970f71) (w 0x51c3d9876b1342 0xcc43b285bb0816 0x1614227803d08b6 0x175c4d6445b8ea6)) (q (w 0x173c55287708b93 0xe41d6842d08d2 0x10b233bc40b028e 0x72435b859b10ee) (w 0x20241c083d700d6 0x17741af89970a46 0x297c3b8459b8816 0x1dac1cd86a78b76)))) (q (q (q (w 0x1d940a386770b36 0x161407e845b0e8e 0xb8447b40fd8ea6 0x113c07e439b8ce2) (w 0x23436c40fd8ea6 0x23614380f1024a 0x2b4c05886a71231 0x8cc141831d0246)) (q (w 0x9c4441824303ee 0x7c0a3808d015e 0x64c07e875d01be 0x1adc01f81650eca) (w 0x1d4c14385d70fa2 0x57c38182e302c6 0x1dc42dc8566811b 0x7c0b2808d0536))) (q (q (w 0x51c07e875d0ea6 0x57e20785c8811b 0xa0c40381ff11e9 0x234394824515e2) (w 0x7c3b885b9028e 0x1d7406f82f30ea6 0xa9403b408d81fa 0x96c05980bf02c7)) (q (w 0x16e414187cb100e 0x51c39481f7848a 0x1c5c06f801f0ee2 0xd8c034837e84b7) (w 0xa961e781a484e3 0x239c083892f0ccd 0x67c0fd822502f6 0x16e407a89870346))))) (q (q (q (q (w 0x1c5c00f80df0ee2 0x18fa0d1c1471272 0x6660cc864713de 0x7ee15d853b0c01) (w 0x7ec32f839b00ed 0x24bc0cc819d02ee 0x1b6a0ccc06300be 0x12f42b0848713ce)) (q (w 0xfec0cc84690212 0x37c3b885b908a6 0x48c44586d9003e 0x51c49c871705e6) (w 0x135c3b241998346 0x163c2168a190662 0xd04297437f87fa 0xf3c1be8383023e))) (q (q (w 0xdfc21d843d069e 0x2bc058845307f6 0x17c031819901e2 0x222c36c81a300ba) (w 0x1c5c12d85d71272 0x16e40a380df011a 0x1d743a9801f0ee2 0x1b0c0e0408d81fa)) (q (w 0x8ac06e819c8333 0x2bc229837f0082 0x37c04687390b72 0x175c0a3801f0ee2) (w 0x3f43ae819304b6 0x23439c8aa30ea6 0x24e407e875d01be 0x59448f40418326)))) (q (q (q (w 0x201c2fe87290b12 0xf8c15240dd828e 0x162c22c832f0876 0x133c30085fd0756) (w 0x17f42c484d8833b 0x20d403a80868347 0xb4c141865f0cae 0x21e06f828105ae)) (q (w 0xac429f819d0345 0x143406f85b9010e 0x16e42c68aac833b 0x1d743a9801f0ee2) (w 0x68e046873901fa 0x96e39c82b30ee1 0x96c40c84571371 0x10f41e781a30a7a))) (q (q (w 0x6742c685930f16 0x1ca40b2876501be 0x1dc4046873908c2 0x3f43ae8753003e) (w 0x6760208717028e 0x1ca40b285330ec9 0x1dc4046873908c2 0x51c07e875d003e)) (q (w 0x96e3a980410e2e 0x37438082b1010d 0x5943b285b904b6 0x23439c84610e52) (w 0x1d743a9801f0ee2 0x10438b814701fa 0x14cc0d14087833a 0x1ca40b28765010e)))))) (q (q (q (q (q (w 0x51c020871708c2 0x1d743a9801f0ee2 0x106046873901fa 0x29ca043c8eb0501) (w 0x16242fb408d8926 0x103c066842a81bb 0x168423340fd8bae 0x5c40468493014a)) (q (w 0xb1c53441718816 0x2b340b880d0833b 0x11dc226842b13fa 0x3a068c4110ba6) (w 0x120b8c74306b2 0x58413286bf04a6 0x132c4a38aeb0bba 0x1d1449e89c70b9a))) (q (q (w 0xecc3b640058a12 0x28920b0c46307ae 0xfcc3b641a3868e 0x454261425387f2) (w 0x74e0e98662822b 0xfdc07380e50f11 0x99629986c084b7 0x14dc4f281d913e9)) (q (w 0x1be439142a58b76 0x1da197c34f06be 0x127c3b643478496 0x2be21bfc46308fa) (w 0x1640d3439b845a 0x1db202cc4fd09fe 0xdea0d3c5d30e76 0x271c4cb835f02c2)))) (q (q (q (w 0x1d1428483410d3e 0x49407843d7889e 0x2f436380d507c7 0x11fc1f984430e3a) (w 0x1f4c1ea81610966 0x2a9c38f4161914a 0xfce38e81610e4e 0xfde1f783bd0ed9)) (q (w 0xfce1d989c707e6 0xd042e984cb0da9 0xecc1fcc5090e8a 0xfce4e383f302c2) (w 0xecc22cc3ef0ed9 0xfdc38f445b88ee 0xecc22d871d0632 0x13cc02280f688b7))) (q (q (w 0x17ec42685390482 0x107c2c5858f0806 0x24bc0fd81250836 0x115423b871d017a) (w 0xfbc1fd876d0d8e 0x1c9c2dc83b308d2 0x116c39183f302c2 0xf543c2877c808b)) (q (w 0xb6430e416187b2 0xfec29486c687e7 0x1186263886a88b7 0xacc267c4730eb1) (w 0x129c256876c89b3 0x13fe07286be89fb 0x1812002c0050fa5 0x11438c85ed0c6a))))) (q (q (q (q (w 0x14a41fa84588a53 0x22e43a045298b9a 0x18d436f452f8aa2 0x14a41da845908a2) (w 0x224222cc7190fa6 0x1f4c22c84510c6a 0x251c00d44598e32 0x16d402a80ad00ce)) (q (w 0x20343b68411094a 0x132c28f85030ac6 0x176c2e6835f1172 0x1f4a033c5eb0fa6) (w 0x1b4439440ad88a2 0x12963e985510a5e 0x102c34f890d1091 0x13ca294c0ad0fa6))) (q (q (w 0x163c2208537869e 0x16b44c2853d87fa 0xb6c317849b1366 0x176c25280ad0da2) (w 0x14a4384871d0fa6 0x19e00280670e46 0x132c28f82130a05 0x15ac2b785dd06be)) (q (w 0x14a63f584428427 0xd229fc2d90c41 0xd3c1af872305b2 0x1ca429f84870a52) (w 0x116405684a500ce 0x1f4a033c0050fa6 0x121c3e984510a52 0x19c39087d3065e)))) (q (q (q (w 0xccc0d640ad8a7e 0x148c38e84d30e0a 0x14044ba8ac50b6e 0x5d406a85890bce) (w 0xc4c4ca89610f8e 0x15642ad85510e42 0x1f4c056874106be 0x19c431800505b2)) (q (w 0x2b455e8740800b 0x19e00284870fa6 0xa140ba84510cd5 0x14243806701aa) (w 0x1d041af855105b2 0xb6a002c7d3015a 0x1439487d305a2 0x18bc1fd8a2680cf))) (q (q (w 0x19c11e86c708a2 0x1600287290fa6 0x2242033c49b085d 0x1f4c228863507ea) (w 0x1438c87d309ba 0x130c02284be800b 0xc4e24d8633015b 0x1c9a197c5370885)) (q (w 0x11f43b6442f800a 0x118e231849908b3 0x136a073c0e709fd 0x81427e44a583be) (w 0x2adc390446388c6 0x287c39385e1109a 0xe7226dc4690816 0x5c41a184670156))))))) (q (q (q (q (q (q (w 0xc3c2228a290816 0x10ac21485970b32 0x118c20586e109b6 0x10a41a480e6873b) (w 0x288c2318597088a 0xe7423e840b073a 0x102c1b387bc873b 0x1c841eb80d286cf)) (q (w 0xe3c0d385710e4e 0xd9c05183930816 0xec2334367873a 0x275c3ec403b884e) (w 0x17436382530102 0x3c40798123024a 0x3542244253815e 0xd9c1ce876d04a6))) (q (q (w 0x14069872684a7 0x94c068872107ae 0x94e2cc846681a3 0xe52068c44f01a1) (w 0x113418943678b72 0x28c21cac0d10e52 0xfdc3b6839d8be2 0xbbc25d83d507ea)) (q (w 0x176c226849b0c66 0x11a41eac0d10e52 0xa5410b87fe87af 0x116210bc5eb0c4e) (w 0xf0425e429588ee 0x843e543b7876e 0x1b9a1e0c84f017e 0xbe41424235846a)))) (q (q (q (w 0xcda12ac25502fa 0xacc39642f98046 0x139c419832888b3 0x118c0b5801a88c7) (w 0x15d438a44638baa 0x17540b48a9c89b7 0x13f614d88ec89bb 0x1c2c27fc3190e19)) (q (w 0x14de11588c88a53 0x1d2438f88530eb5 0x11dc23e83008a7f 0x1c8443587268ac3) (w 0xbfc15787728acf 0xb1c31a82ca855f 0x152416442cb8262 0x15262ed885c8593))) (q (q (w 0x15ae14088350505 0x63a2b7c4130d7d 0x14041f280530422 0x63e28887e680a7) (w 0x280a108c47f13e1 0x18cc17443e58a42 0x15d62eb87d085d3 0x203207dc49501f5)) (q (w 0x4bc09045858b9a 0x4d62ea81348243 0x16b22cdc4530f79 0x17140ae45ad88a2) (w 0xcae208832a82bb 0x582009c12f0025 0x160406e41618956 0x96e2ee825a81bb))))) (q (q (q (q (w 0xbb21fbc3f507ed 0xaac15a42ed801a 0xad628a892a8557 0x26fa02dc06b00b5) (w 0x144c57d458185ae 0x34e28b80d28a27 0x16d63b4850d0ec5 0x89a2e2c5110ed1)) (q (w 0x3c00d45c98562 0x17842dc83a08bef 0xaec1b343a1871a 0x181618c874a8bfb) (w 0x139a0ecc1d909a9 0xa0233bc51f068a 0x1ec2353c291051e 0x1aae2ee84cb0a3e))) (q (q (w 0x30603180c101e5 0x1ade18c801f0e99 0x1e8a35dc5410aed 0x1adc3ab46c193ee) (w 0xbc61e782f08d6f 0x41608281070f29 0x41e38a801f0e15 0x1f82365c497112d)) (q (w 0x1da379c12b045e 0x15942f947038fe6 0x14644b987028acb 0x5f43bf45f38456) (w 0xa4c47b47038a2a 0x18f431c824b013e 0x940f087910c9e 0x27e26387e512a6)))) (q (q (q (w 0x2c3413a819d0519 0x1c9c133816b026a 0x1bb41ae80bb0d5e 0x286423b85b30b5e) (w 0x2bc51b81a314a6 0xc643a885d308a6 0x11dc36d41358eb6 0x2ad438a419d881a)) (q (w 0xd0422983850a4a 0xc643a8819d0fae 0x68c02e89868347 0x4d61a7875b026a) (w 0x20ac31981c10e6d 0x219421f86190ee2 0xd4c0d1c181062e 0xd3c09a85b501fe))) (q (q (w 0x4d63ad80df09da 0xd4c06f81a301fd 0x2c2a07fc4ed0b6a 0x15da0d1c2d3045e) (w 0x154c16e81c18b6e 0x68c39b87a90ee2 0x92c27881c08347 0x11540d18281050a)) (q (w 0x68e263888508ee 0xf9c3eb83fb0dae 0xc643a8845301be 0xd4427685b50ec6) (w 0x72c39b41c181fe 0x1d8c26388850266 0x23f20e5c4ed0b6a 0x19404f83eb0166)))))) (q (q (q (q (q (w 0x22140e586d70346 0xd441a98763098e 0xcc456980f508aa 0x48c07880af0852) (w 0x37c27685b50fba 0x12f418c875108ee 0x1d442298477092e 0x2ce0e080ff0632)) (q (w 0xcc42938193013d 0x27fc02e837d0706 0x27e27680f101ea 0x2b7c3dd89050109) (w 0x18cc45e87710aa2 0x49426187370dae 0x1bb404f8123024e 0x1d4422980df08fa))) (q (q (w 0x2cc0e083530632 0x1f743b184c7110a 0x27a059c4ed0b6a 0x221405984bd0246) (w 0xc643a8845301be 0x16d41a98763098e 0x27e0e087dd09da 0x23f41be853514c5)) (q (w 0x2ce07a8ad300ba 0x23f40108025130d 0x131c26b84d30a6a 0x68e09286d6804b) (w 0x2cc01283310282 0x3fc18c875108a6 0x10ec20289710382 0x1f7427685b501be)))) (q (q (q (w 0x27c2438a7f0e2a 0xb4418640258ec6 0x29141428737090e 0x2b7c2a880f504aa) (w 0x144c3b880df02fa 0x17428485250e2a 0x6743eb837d06f6 0x114c09a80250682)) (q (w 0x1d6c06f83190ea2 0x4b44b78774804b 0x1abc01c8a36813f 0x7c41df809f081e) (w 0x27e41a084e10daa 0x1d6c18c87510ba6 0x132c37f835f06c6 0x27e41a083908073))) (q (q (w 0x1f243e5409f8996 0x27c3a88727028e 0x1122059c0390b3a 0xcf435786ed00aa) (w 0x104405984e70cee 0x1d4418c875b0826 0x16942ce8503013e 0x722059c0390996)) (q (w 0x177422583e1095e 0x132c18c875b1172 0x27e2e9809e81ff 0x3fc3ad85dd0b3d) (w 0x2cc04f87510632 0x26a2059c0390996 0x1d6c2ee80ff8cea 0x4d601c84cb0632))))) (q (q (q (q (w 0x1d441a084530715 0xe405985d5026a 0x167455940398996 0x4d640881d28167) (w 0x2a607880a901ed 0x25f436383fb1415 0x198446a414188a6 0x5442f180dd0383)) (q (w 0x146446b884d0c02 0x6b426a41cb8a66 0xbf42c485e3040e 0xf342e0848f0e56) (w 0x1a8c450822b07fe 0x10bc15985190a66 0x11cc05e8826835b 0x95621781e18a66))) (q (q (w 0x18f4323855d07fd 0x37419b86790cfa 0x18040a581510bca 0x14cc28c88d7109a) (w 0x66c0e840dd870e 0x159c26a8439106e 0x17d426685890b16 0x14cc1e883870b82)) (q (w 0x52e217851912be 0xbe2133c19b0d11 0x250441b80a90d02 0x74421c40a992be) (w 0x134c44e858f04ce 0x252c0a5872b0152 0xf4406e83d70e3e 0x1c7429985c1070e)))) (q (q (q (w 0x249a06ec42f0a32 0x15fc3b3881304ce 0x191435c838d1142 0x14cc2e0894b01d2) (w 0x10bc28c895f02a2 0x1994450857e81d3 0x25c407a80ef0336 0xd5c08f868301b2)) (q (w 0x14cc2e0895f01d2 0x95406e842f0a32 0x3660a881ad0e32 0x3444cb849b0e51) (w 0x25c407781a481d3 0x22744aa80a91296 0x3744af80d911ae 0x10bc29985c10a32))) (q (q (w 0x95438e80e90e3e 0x2a60d687190e46 0x22042c580df0875 0x15fc45083cd0396) (w 0x10bc299851907fe 0x2a409183950e3e 0x6b438c82550e3a 0x376145872481b3)) (q (w 0xa6c39585df10f5 0x1b842ec863301ba 0x374069872881bb 0x36406ec22d0d8e) (w 0x2a409187230326 0x36621781ad0e32 0x48c391819301b9 0x10bc0d687190152)))))))) (q (q (q (q (q (q (q (w 0x1a5409283ec81bb 0x15fc0e888a10cc2 0x2a406c80ef01ba 0x10bc29985c10a32) (w 0x14cc28783fe8153 0x18cc24d890a81b3 0x1c7c1758a9081bb 0x3642a8863301ba)) (q (w 0x10bc05482650e52 0x2a40d687188153 0x36608280f48153 0x10a2054c0a90e41) (w 0x63433340dd8692 0xd14037838481d3 0x47e0698720820b 0x10ba0a5c22b10c1))) (q (q (w 0xa54523419b89b2 0xa520d2c4530eda 0x6b620583d50ad2 0x1c8204fc51f013d) (w 0x1439381b30a5e 0x9560ba86aa8397 0x6b2132c5f10375 0x1bf20d6c7290bb6)) (q (w 0x14cc22d4267817a 0x10ac2e987210e8a 0xf9c3e98727081a 0x1c7c18c871d008a) (w 0xbe63d487188527 0x1143d442fd92fa 0xfbc149876c861b 0x4ac3c080af07ea)))) (q (q (q (w 0x4ae18687190e3e 0x4ae09583fb0d8d 0x4cc056837f0ef1 0x49c58440ad8c66) (w 0x18041e385e30a72 0x50423482950bfe 0x2b438c84a30566 0x16e438f83190e3a)) (q (w 0x2b609587d30e4e 0x1b1c3e9897d0e4d 0x50617c80ad815a 0xa5424f81310985) (w 0x2b438c86330282 0x1c7c18c871d0256 0x1c7c18c871d08a6 0xbf439440ad8e52))) (q (q (w 0x11441fd86c7008a 0xe641ce4045815a 0x1ca40228a268257 0x1c620a0c0ad08a2) (w 0x5043948633059a 0x218410d802a8527 0x1eb414a80e70102 0x10cc25a82930e3a)) (q (w 0x18cc38c812f015a 0xae39480450282 0xac3ec82cd0e39 0x5043198719025e) (w 0xae0228729015a 0x116015897d0d8d 0x6b438e80bd07c5 0xac36380450e32))))) (q (q (q (q (w 0x240c056402b815a 0x11601587270e52 0x11438c8127055d 0xac39382db05a2) (w 0x1c62015c729015a 0x1144393831309b2 0x3542a4871d000a 0x11639480ad0056)) (q (w 0x1140cd81310e31 0xac06a85490e3a 0x1ca015c729015a 0x1162bb857d03ba) (w 0x1c7421784730395 0x2a2039c02b01a2 0xcec4048705013e 0x10bc2fa83f508a6))) (q (q (w 0x2a6069802a813f 0x37c57b855115fd 0x1ce01580730e3e 0x47a056c0df15e9) (w 0x1ce015842f00e6 0x10bc2fa809f07f1 0x4142b78568813f 0x2bac22883f70392)) (q (w 0x1c7418c871f0bba 0x24f43a284cb013e 0x27e01586110a12 0xc40d9851f0e41) (w 0xfdc420825b08d2 0x10bc01586e108a2 0x1c640988415086a 0x10bc01587b5090e)))) (q (q (q (w 0x14ec2fe414180e6 0x1c74068871f15a2 0xb7c3da81410337 0x27c3df81d505ba) (w 0x10bc2f085b900e6 0x7540cd40738056 0x1efc16f82dd0bc2 0x1d042dc89c70f6a)) (q (w 0x16e43cc409f8056 0x3cc04580f08283 0x19b40c682310117 0x9f40c1865f0cce) (w 0x74415a84f90a76 0x5043d182f115d2 0xb7c3da809f0632 0x271c3df81d505ba))) (q (q (w 0x16e403987230e82 0x290c015842f0bc2 0xaa039c02b085e 0x67408f409f9486) (w 0x1cc015835b034a 0x10d404f87190262 0xd7c0158277090e 0x2a4390409f80e6)) (q (w 0xa5421c83fd0db6 0xd7c1ad871f086a 0x27c30c8073069e 0x103c35f409f8056) (w 0x114c1f2819d034e 0xd8c38f83190e3a 0x24f43a2835f06b6 0x66c3da40a980e6)))))) (q (q (q (q (q (w 0xd7c21a411f8056 0xb7416f811f082a 0x178404f87bf03aa 0x2a4039802b0b72) (w 0x39c046409f885e 0xdbc463842302e2 0x14228837307ea 0x14c430e81370e3e)) (q (w 0x13cc2bb87210b12 0x1b8415a87050df2 0x1d043918073069e 0xf9c04f89c70056) (w 0x106c0638338811b 0x11a40ea809b111e 0x19d442087270d7e 0x142288525020a))) (q (q (w 0x1c8415a8705011a 0x160c27c81830df2 0xfcc38c81310b1e 0x4dc38f80d10e3a) (w 0xd3c27985890c3a 0x271c391874100e6 0x263a002c02b013e 0x263a015c8931322)) (q (w 0x131409d83b501f6 0x1ce23f8a8308a6 0x15ec34183a50cc9 0xc8c2a8821b108a) (w 0x165c3e0408d8c52 0x10041758625011a 0x2f420f841b0b1e 0x11a437d87570a22)))) (q (q (q (w 0x2b0424f82e91146 0x1d242de86ef078e 0x165c488408d80e6 0x1254276812b11d2) (w 0x192c3ab409b88f2 0x914061809b013f 0x263c23c87a7000a 0x1cc3a485eb011a)) (q (w 0x12041fa8a4a80e7 0x1ba4002407380e6 0x11e4240898e811b 0x2a616380048137) (w 0x25e2068c3ab103d 0x175c37487cd0aea 0x3d2073c2870dfe 0x1d3c02e80710346))) (q (q (w 0x943b441058a46 0xa1c06f8433020a 0x7c37f87cd039e 0x10cc012411f8bae) (w 0x4de00f8769003e 0xc740da826b023d 0xa1c11982e70312 0x28b4280411f8a46)) (q (w 0x1ac02d805500ae 0x1da4291811f01ce 0x10cc3ce802508a6 0x1b5a02bc01f05e6) (w 0x1f3419280af069a 0x1bfc14385d70dd2 0x624073405b803e 0x16c02b40e78316))))) (q (q (q (q (w 0x37c143810480af 0x7c0738057039e 0x3ac0cf4057826e 0x39e066897880b7) (w 0x1e5a082c49d10ad 0x16cc12886af08a6 0xd3c3eb837c823f 0x1194210875b13f6)) (q (w 0x10b209bc3fd0816 0xbc01e813708a6 0x175c073811f04e6 0xe628f8038807b) (w 0xf435784530ad9 0x39c08f88be807b 0xc4400a403d807a 0x19d401e40e78656))) (q (q (w 0x7f401b86e6823f 0x4cc1fd837d00fa 0xde02e80650dae 0xfec034824f0469) (w 0x2bc36b89e300fa 0xdc07a8987024a 0x943b4803906c6 0x37c38a86ff08a6)) (q (w 0xf4004811f0eb6 0x8e419140098bae 0x17c43134025858a 0x7c30240378bb2) (w 0xf4c42887ce8073 0x1f3a01ec2770c3a 0x27a454940698442 0x1ff4436407d8eee)))) (q (q (q (w 0x37623e80dc823f 0x1ab209bc24d068d 0x4ee2eb80fd13fa 0x5063ad83190ea1) (w 0x36c275805b0f95 0x203c49082dd01ae 0x19d400d405b82fa 0x67e1e088e48337)) (q (w 0x6040d1c9170411 0x69616f82010abe 0x23fa0a7c14f03ed 0x9143c6828303fe) (w 0x6b623e8204834f 0xe2a0dac0e50891 0x24cc0c783410996 0xd7c29383848393))) (q (q (w 0x11f406e8aed005a 0x3761a1845107ea 0x1b3a0e5c2b906cd 0x73e3a4870d11b6) (w 0x7de3ae83190ea5 0x1d320d6c4530359 0x220fec7570632 0x263ad814100ae)) (q (w 0x1d5202bc02d072d 0x125401b40398072 0x14cc2e0880a806f 0x6560ca8282840b) (w 0x82629985c11285 0x1a211ac2d30e25 0x8a4300892d0a72 0x14041d8838280d3))))))) (q (q (q (q (w 0x4dc14242298702 0x158c50b41378502 0x6409f86548473 0x120423f800f002a) (w 0x58e15b8162827f 0x93639288230e35 0x32e05b80cb02c5 0x14cc41484d10409)) (q (w 0x13e02788b682c7 0x2a12127c3db0061 0xacc38a426b801e 0x13402a82288527) (w 0x33c1d68ab280ab 0xa4c38340cf8de2 0xa56159872e8453 0x25c04981e900f5))) (q (q (w 0x6400a85f680f7 0x7a63d5872c8127 0x24a00ac01504d5 0xca2135c47b0906) (w 0x109c4fe8467014a 0xade1fa8092814b 0xf7a15cc9ed0875 0x19c3688161022a)) (q (w 0xf6444340678936 0x4ac5188623071e 0xb9e24e8754822b 0xba61fd897d0d89) (w 0x12fc1fa84930601 0xbe63298451098a 0x10aa095c5db0255 0x17b423d85cf0076)))) (q (q (w 0x182c51d860885fb 0x15845268426861b 0xc4e1c989cc8623 0x1664486849b1461) (w 0xb1413743258b3a 0x11ec189426f82d2 0x18cc24d85a2858b 0x128c38b43138e2e)) (w 0x1c2c38b8633142a 0xc4e189870d0632 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1474612),(3,216055242866692),(4,9298122889585092894844),(5,127008090284179),(6,163),(7,119860593524869),(9,14765711505),(10,981900731069595794),(12,119860593524883),(13,9798992004),(15,16980287575),(18,77378373754332165681971345),(21,77380587480732745296248918),(24,1044953874766020741),(26,572014334193483838),(27,1153061707843330238),(28,139103523487844),(29,2787925302296982284059550938786404027631575174),(30,314474553411760466723284140076),(32,139649050722388),(33,21441953300487),(34,272378243665860954894954201104),(39,74357498236005668710121607),(41,589329584920774334878307631272),(42,70126220915314025257164935),(43,7637681711578803675270),(44,74357719601440902302081201),(45,572014334193344553),(51,77380661434351023111725247),(52,309520072064720169385184428081),(54,972890232742617221),(57,77380661434342225474748502),(58,5838544903),(59,2140020493476518051844),(61,62871669612198455084646532),(62,4685896382570792845356),(65,4685972933314735030276),(66,314471832885980515282333261846),(67,4648867770489419169814),(68,1112492474403037348),(69,26939511439377),(70,869298643609600052),(72,30829748429675369062522886),(73,14631420108),(77,1139532216122589270),(79,9408965495159410966614),(82,340322912878049595222113151707322227269766),(83,572016533216698413),(84,139101174472756),(86,69826438160422),(89,950360688592978068),(96,46731995824133),(98,55528894382085),(101,37782068084198409412861973),(103,73752592536779441709686917),(104,563017031415865413),(105,8523849829),(108,572025873629356040),(110,8412683688643187245189),(112,5838979091),(113,57181517570055),(115,9076770979996205940871),(116,3136207726600731664390),(119,563013732344258651),(125,140204712878296),(126,990910679572979859),(127,74357498236005668642930856),(129,8523726907),(130,135254360367254),(131,756672912958324776),(134,140754468692052),(135,8389304373),(136,554003234286264358),(138,5192928284126414288241154735145172),(140,572014334193680422),(141,999883789739106446),(142,140752388325521),(143,572014334193680454),(144,113812205387921),(149,9445881510103007060183),(150,1031445275242807444),(154,21103725755664602793257936060200370220),(155,279247368904425476),(156,76171329691790631067328708),(157,544758907139085347818329653312),(158,6241558561),(159,1139532216391024705),(160,138552828133500),(161,140202498195649),(162,1468225711097044998),(165,8389140521),(167,563005482315620374),(169,68726255165485),(170,35062833733974060490399749),(172,10773132750418941878276),(173,10773348923201055662084),(174,68726724976693),(175,972894630655205523),(176,9445881502405955821775),(177,65289853238766847010840636),(179,1144006668691431464),(182,810742502202318980),(183,1026915284316102788),(184,981902929958592674),(185,139103724535895),(188,443747482502177596402517306465518596243533),(191,31435871794158843229233184),(194,10847144907794660253702),(198,222656809050118),(199,15436415081),(200,126455716831366),(202,225206922155171862),(204,35736275566598),(205,14429601924),(206,15369724117),(207,218256615145495),(209,4685968424769251753998),(210,69825900986415),(211,31131979916104222539661316),(212,38085258954455229361668140),(213,4279937393165282484265),(214,14295867540),(215,10773132750418941878293),(217,69827377799260),(218,14430101651),(221,140204511518913),(224,3320792278522472734724),(225,15906668685),(226,220455974060076),(228,623995532835090295760836952169),(229,69827377856565),(230,563013731270434876),(231,7896161319037331750944),(232,57180980633648),(233,2231322579063310909998977780138028),(234,4612235521360984342605),(235,102266259734690),(236,35062833733974060490432557),(240,8389435477),(242,4026966036),(243,1148536115432980642),(244,117661972824128),(246,9002839869819446468756),(249,139102583783488),(250,139102651064468),(251,139652339761278),(253,8389361709),(254,126458200227942),(256,3355828239),(258,563007134804443172),(260,563007134804705348),(261,70126183868677649702387846),(262,69825901346857),(263,105014636109975),(264,139103053660244),(265,1144045712361316558),(266,986376289391894672),(267,633902378470275654318923940002),(268,16040902799),(270,222105711222816),(273,35737148137504),(275,35738154803217),(276,1135012670488420392),(282,68723839295520),(283,77078355922229801415622816),(284,1153061707843231934),(286,4362584081),(287,468412297619251205),(288,4095641104608263618604),(292,125357211328576),(294,633902376256387107658237477009),(295,1044954974814519429),(297,9039904516195934159002),(298,127008962699303),(300,140202162667718),(301,8523395679932774629508),(303,4279883343371408932869),(304,70124191552760944001531954),(305,9076870067985174962342),(306,140202431144129),(307,5704392712),(309,139103053717710),(310,846777897163456660),(311,73752924474574033932140717),(312,8560329696077518348423),(315,69827377741886),(329,1134999469436674088),(330,963875881762865213),(331,1476534280),(332,119859586490514),(334,19647295310230786880356356),(335,1044962115666501697),(338,69825901404205),(340,391848904796405782),(341,567488191759032366),(342,4685932413567103205380),(343,35738288914454),(346,60480052314153),(347,14631444686),(348,252566065176379990021716885508),(351,9408708771837098868896),(352,1139516820744904864),(353,1139514621721690274),(354,9445872510600736366805),(356,9445872497405053116589),(357,1139516820946329762),(358,5704785942),(359,8117540287063797563573),(362,81923415244853),(365,140204712845502),(369,106115691282594),(370,522464291522715668),(371,125359291662422),(372,941344689486307368),(374,9445881505701604622486),(375,1108007568553976006),(376,69827377619015),(379,17531343052985563626119172),(380,9445723875866087522344),(382,5131999341297973902823682334802054),(384,981897982156013608),(387,572025877991931983),(389,495453138984509485),(390,77380587633858431027740844),(391,1103503968993730758),(392,4949474985723427409428348837101608),(393,7674714821760971161640),(394,47833453936662),(395,5839044670),(396,712789),(397,4362584112),(400,986407079945830560),(402,77380661402834072996872407),(403,9408978994412616229012),(406,950348591616016516),(407,549710667369743584149977751650),(412,3689691126247949647876),(415,972890232742543493),(421,990910679170154641),(425,6912925703),(434,1040450275608510671),(435,69827377856572),(436,10805747799),(437,22541464928263),(438,4685972942114318180374),(440,46732801130504),(442,11878801470),(461,57177356419089),(463,139102651064453),(464,38388006864149756202401838),(470,990910679572848773),(471,1837528577726980174),(475,999917878290677901),(478,15503941847),(481,572014334193623110),(488,59380607868999),(504,932341890627543176),(511,563010433339228201),(516,15052948535398095282194),(523,1044953874766004359),(527,50583239688212),(532,990910679573102740),(536,68726255222835),(545,999917878962077846),(547,9076770979996407218326),(548,14430101654),(556,954868682508107837),(559,1044962115666501694),(560,68726389776452),(561,574473397570477072627467960454),(583,563013732343971899),(584,235235810914893985925635817476),(594,35062833733974058477264941),(596,9408965512754617868478),(603,9445602264933595349041),(612,21103847467452478448212598383330770948),(615,8389304380),(620,8389304385),(621,76168525291233337877897256),(622,8449626711987857039533),(623,92369781784616),(626,1062977070777794724),(635,722988418703555085364703068164),(637,27203708975711765798461486),(638,103908211236896),(639,117659019157544),(642,47830500802579),(649,69825900912662),(660,117661972627496),(661,222104771739692),(662,9445602263833815384226),(667,105562780344361),(670,609133602681357481412095959123),(671,9298122900030184144946),(672,37480722248663321169739820),(677,138554371768492),(678,130307430383788),(679,138554371571884),(688,995412629463040040),(690,9408970012505484394658),(692,135254360342735),(693,10847144909993683369990),(696,1139528917520384146),(704,35737282281494),(706,1139538264443338957),(707,68726725247027),(717,134154714497229),(719,74357498236005667501834391),(723,999917878962077875),(724,1153060608063275196),(726,140752254066895),(731,4021845121114304888878),(737,309515236103133249538357248004),(738,138553901154409),(740,68723839180817),(741,414377898519330836),(761,30527775283230289896292360),(764,468396903785209861),(768,68726725247036),(769,414377896304517125),(771,567522276753776686),(773,1153060608667254972),(775,63777379156021),(777,9408979022453518598306),(783,468400752277233669),(788,1153061708313116862),(789,77078356079876682517512373),(792,9003051565391419875492),(796,213856219611140),(797,1148553160883396798),(798,213858904293420),(799,218254266122244),(800,8523595835),(801,222652312633348),(804,1475820599486753849348),(806,1024053),(808,3252517),(809,140751918456992),(810,981902380739707084),(812,3285287),(814,6789217052029918945372),(815,216057927548972),(817,217707194990636),(819,222105241501740),(820,224854020571180),(821,71939609662750368669941926),(826,1761415),(827,9003051565393433100421),(829,626467786025566774630070681732),(831,3318085),(834,3252551),(835,3318087),(837,222657145061452),(838,14757823148216879308818),(839,217709342736460),(840,224307217989731),(841,216060880781411),(843,5132024103121295533908185363021988),(844,3318097),(846,3318111),(847,125908847091925),(849,486445939729899561),(850,756685010740740136),(851,4094124054),(852,12027628455864977121286),(853,127008962699430),(855,1134987379439861884),(856,37480722248671019093557292),(857,562985691106394148),(859,139103657705574),(861,2515291169097210935354792943665196),(862,1035908187637710950),(864,35062354037554553314443284),(865,4362461216),(869,1153041915627348128),(872,140204713033943),(874,76171329691790631067287748),(879,1153060607526371543),(881,1139548159443738805),(889,8523358225),(890,69825901404201),(892,69825901404230),(896,59380540940324),(897,56629546786838),(900,14228553845),(917,68727664844860),(922,633901773675207329297907171490),(926,261234070107906052),(927,15302557813),(944,130300517253180),(951,222105711403052),(957,5704745013),(959,468430990793293846),(960,5838733332),(961,69827176489022),(963,3505286740857332424748),(966,4161183766),(967,12684599381),(969,1148536666665402518),(973,532533),(974,138549270642752),(975,495453140528439366),(977,427891448395448396),(978,1148557009576755388),(979,1148557007965921461),(980,140202498261185),(983,60480052396080),(985,1040450275608510614),(986,69827377872990),(987,5704687652),(989,572017632124526614),(991,69827377872958),(993,68726725189692),(994,122060287959175),(996,1135006070466060309),(997,3557064724),(999,3320765255823988736044),(1002,9445872513898734166197),(1004,990910129817387168),(1009,69826370871318),(1012,563000536661000252),(1014,140204712829116),(1015,69825901346878),(1016,1044961022799683748),(1018,68726255484988),(1019,88515048603696),(1020,69823350849574),(1021,522468140014272531),(1024,3837377684775725506565),(1025,1139531666433941652),(1031,4161183782),(1032,69826370871355),(1033,69827377856604),(1034,522471988305362964),(1035,563017031415726125),(1037,9445602263833211363488),(1038,10133700628),(1040,81919790981188),(1042,495453140528119846),(1043,563009333223923732),(1044,4612172464368527114300),(1048,1153040266158514336),(1052,963849490866184201),(1053,2751725575),(1056,120960709165216),(1057,12819161110),(1058,98531513050719486512644174),(1059,3557081110),(1061,69825901404198),(1064,69827176153135),(1066,999887088206897294),(1067,1108007568553975958),(1069,8523358249),(1071,572016533283668015),(1072,8389140528),(1075,5192871332535827907674167399800992),(1076,569508035153014832595291127941),(1077,68726255534148),(1078,69827176489054),(1079,68725181661204),(1082,1108005919353659590),(1085,140204511772865),(1086,495453140528439334),(1087,2761029),(1090,57181517660207),(1092,4612176960270029504558),(1093,57177356402705),(1095,563000536661114948),(1096,1153040266292756673),(1097,1153060607324954784),(1098,9445872513900344737901),(1101,59380607868976),(1103,4280027476150261456901),(1104,563007134804615245),(1105,140204712976591),(1107,1035944471051493460),(1108,4612154448318535573557),(1109,572016533283807279),(1110,69827377815646),(1111,1022420481855627428),(1112,574473998380395573308752715798),(1113,1148536666665304214),(1116,130857387729111),(1117,563007134804353069),(1120,954842291477291049),(1121,55528894308372),(1122,1824005679048892420),(1126,4612176960270029594628),(1127,1112516666678870180),(1129,4648867771589668995111),(1131,4612172464368527310884),(1132,3136320334185749331972),(1135,9445881522749001416894),(1136,131398888128560),(1138,26642407428),(1139,27179261958),(1142,35738154770464),(1143,12684271669),(1144,63777849122898),(1145,5704515606),(1147,507923),(1148,671100121857540164),(1152,77380587498728999716487330),(1154,4058752127208572772435),(1156,468430992672604201),(1159,139102651064525),(1162,981897982156210240),(1163,8523227183),(1164,30829305680793252013326340),(1166,1548341),(1168,56628405936150),(1169,486445941139210276),(1171,69827377799228),(1173,495453140528185385),(1175,68727262117947),(1176,9408965508355497582782),(1177,15302197353),(1178,69827176046639),(1183,1040453574210543826),(1189,5839044627),(1190,30528771529027799841030148),(1191,1459212464192790532),(1192,12818202662),(1194,4280113054993441464356),(1195,3837206516650515554312),(1196,15436906601),(1198,140752254075087),(1201,134702322122836),(1204,4094124070),(1206,563009333223759925),(1207,66498779337645340180627590),(1208,6308945939),(1209,468429889805295621),(1210,127008023158934),(1211,21103604053776922390019474803512442926),(1213,972895727079120967),(1214,8389140497),(1216,69826370846779),(1219,5838635016),(1220,116006262112341),(1223,981902380337037398),(1225,9335151509363249086651),(1226,69825297129494),(1227,127008492937429),(1229,999917878961037335),(1230,8560329700476840444040),(1231,906210193905181372407999758382),(1234,7859209291242790887558),(1235,118211795656837),(1237,70126110225840185393381574),(1242,7969930297429825085575),(1244,567505785891438668),(1245,8389304402),(1246,8389353557),(1249,3837386693622905561120),(1250,1468220762757849127),(1252,31131979902594524645572612),(1258,140751985565856),(1266,69826236964912),(1268,69825297277007),(1269,314465182945300770104824348676),(1271,5838782483),(1274,522476937315917860),(1275,522469789684899860),(1276,127008962683044),(1277,5839142982),(1278,9003002018649834406021),(1280,69825095983126),(1283,5704785973),(1284,4362510356),(1286,222105711386670),(1287,1148545463832297679),(1288,1044953873960280200),(1289,69822545518633),(1292,1031443076219551892),(1293,140754603065534),(1296,56080931921960),(1300,9076798002144061571207),(1305,9003074084491283415253),(1307,125908847075476),(1308,118761685901447),(1311,4362584124),(1313,8523849793),(1316,69827377815614),(1322,495453139051847728),(1325,1153061706366836926),(1326,633901773121796015282944852148),(1328,563017031415767085),(1330,69823350849558),(1331,69823350874134),(1336,8560329700476303057032),(1337,9076798003793396162710),(1341,35738289086505),(1344,1139529467276443844),(1347,51682885287958),(1348,981901280825409620),(1349,139654017433777),(1351,77380587498748243787415740),(1353,4685878361574743728172),(1356,6308945982),(1359,140754468643023),(1361,4362256404),(1368,9335097462319832539309),(1371,125908511531156),(1372,57179973738535),(1373,122604070322279),(1377,999917878961578119),(1378,2353017036080758040749745209983012),(1380,69826371084375),(1381,69826370846742),(1382,98966181159044),(1385,2147663877),(1387,8412679160296561352741),(1388,572017631654699070),(1389,66800826311576018872311944),(1390,9445881514501052088342),(1391,495453140527923222),(1392,495453140527947798),(1393,69825901010991),(1394,9445800424966601416864),(1396,572024230133956687),(1398,8117540287063663362181),(1406,8389042196),(1409,27112513568),(1410,468430992874070095),(1411,222105711263776),(1415,126456722956352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc0b082650601 0x1c3418986330966 0x1c3417c87170632 0x58638b86330632) (w 0x9960b084530e15 0xbac52d85610f51 0x1c2c13283130c66 0xc020b0c71702c2)) (q (w 0x24cc1fa83ef033a 0xbcc26f816084cb 0x6040c180e882c3 0x60618c870a81d3) (w 0xbe60b080d30e1d 0xc440af8acd0891 0x6742e98341156e 0x102c22986a505f2))) (q (q (w 0x269c326800485f3 0x21217cc67505f2 0xf0c4828adf09de 0x21606f855310da) (w 0x75424582df0741 0x2b243da87bf0206 0xc5a188c5e10b72 0x196c343835706da)) (q (w 0x156c2ac80ad030a 0x17842dc80850622 0xd8c0e4431381be 0x1424499818f0ba6) (w 0x17d40b0803f0626 0xfe17c870d08a6 0x11f435280fd02d9 0x138436a802f0a8e)))) (q (q (q (w 0xd044fc84cb070a 0x24cc0c782650ba6 0xc5a0b6c4530a12 0x402582ad0c32) (w 0x2141888313015a 0xbe4386803f02da 0x5842fa85b90bc2 0x16b436f8300807f)) (q (w 0x243c227847f0c6a 0x1c5420a81070e1a 0x167c224403f807e 0x132c2ee835f0a12) (w 0x24cc0c788b90426 0x41a0e4c1610c22 0x132c51941078632 0x14c4299870f0ba6))) (q (q (w 0xbe62fa8228855b 0x15f2128c2510009 0xb2a189c55b126a 0x7c3758173050e) (w 0xb0438480848653 0x2b2c3dd81070c2e 0x17d409888a70a26 0xcae18c874d01be)) (q (w 0x7a43f184f10159 0x37c21983c30656 0x1d3428883190e9a 0x1474385432b8632) (w 0xcf619583190652 0x142419e829f03d1 0x17ca19ec32b0866 0x12443a5870b00c6))))) (q (q (q (q (w 0x148c244824b0096 0xa0414280e10a3e 0xb6414f8995062a 0x544562429f81be) (w 0x164412581518106 0x2b2c2458489062b 0x37c54c828101c2 0x25da1a2c17b02ee)) (q (w 0x25c44f543478916 0xc8c10d8973068e 0x37c1a282d105ba 0xd1a1a2c17b02ee) (w 0xb4416e8347896e 0x5dc1a28317087e 0xb7c1a3434581be 0xa14543824b05a2))) (q (q (w 0x18d409883450506 0xc643a5873f01be 0x15e42f78894868b 0x14c433855103ae) (w 0x86c1f784a106b6 0x4c408683231512 0x161455882d10c6a 0xd1428f84cb08be)) (q (w 0x17d44b186eb0e16 0xc6414f81f3058e 0xcac0b98433067a 0x14c18c832880a7) (w 0x10cc195829f03e6 0x34c3a540538632 0x7ce1398004821b 0x12139c2750009)))) (q (q (q (w 0x334002426d84da 0x9a61348004819b 0x1213ac5d10009 0x1754002429f8bae) (w 0xa1e1438004858f 0x120b2c1650009 0x5ac002416982d2 0xa2e12b828a82d7)) (q (w 0x12144c2570511 0xb0c00241ed83da 0xca645780048587 0x12195c9630009) (w 0x1f54002433d8f4e 0xd1e3718004868b 0x121a4c9a70009 0x2694002434d92de))) (q (q (w 0x226044800486a3 0x121adc65d0009 0xafc002435d8c56 0xb061608004857f) (w 0x19ea193c3270009 0x2404002436384ae 0xdbe12b8a5c86db 0x2b320b9c25702e5)) (q (w 0x95c2b8437f84ae 0x3f607e80048703 0x12167c2cf0009 0xb2c002415f82be) (w 0xe2e12b87c88597 0x121c6c4630009 0x95c29f439189ba 0x2ce059800484af)))))) (q (q (q (q (q (w 0x1209dc13b0009 0x9400240098012 0x9361268004804b 0x12067c0cf0009) (w 0x64c145400584de 0x18d44ea809a84df 0xdae06d836a8517 0x49402e8adb0d9d)) (q (w 0x73a1c9c0f101e6 0x3b602e80ed15b6 0x20408d88550531 0x3dc09286cf0242) (w 0x2f41c980d501da 0x94413940ed8e92 0xb8c14c809503de 0x484040811b0612))) (q (q (w 0x1b3c09281ce812b 0x48626586768237 0x1ec3ab875502d6 0x30402e817d129a) (w 0x25406a80f30506 0xdac076811b0102 0x2f420d82cb0b26 0xb0413a80a90e1a)) (q (w 0x11a43a485bd0dde 0x26c1e3848108f2 0x1ee14584b30962 0x132c28f812106c5) (w 0x1e8c03e40818c62 0x7dc04080390666 0x51c04d83c71146 0xcc430785cb03be)))) (q (q (q (w 0x32420d8401083e 0x1d242de846900f6 0x1ce03981f680fb 0x1f43ab89c915c6) (w 0xa40ef82450c6a 0x183c151841f0b96 0x1ec064841b0806 0x1f63a485bd08d2)) (q (w 0x253454980db0501 0x21ec01c81f70666 0x1f42cb85990b9a 0x106c0ef80290802) (w 0x3242e5860f083e 0x26c1e3807b048a 0x1ee3a485bd08d2 0x1f61f784a10981))) (q (q (w 0x1cd43ab859700b1 0x8cc54581b113ca 0x14b456b83230436 0x1bbc164854305c6) (w 0x182c29885a90c22 0xb4413040598c6a 0x7ac1bb837915ae 0xc3426085cd15ca)) (q (w 0x19542f684970c12 0x51c305802b00b2 0x9143bd87b70536 0x18d43a4807b00fa) (w 0x1d5a015c63500e6 0xf741f0820d0a0e 0xfbc40d84c1090e 0x150c2a2865506da))))) (q (q (q (q (w 0x182c160870d0dde 0x17b42d080a90b52 0x98a02cc635068a 0x1304243861b0aa2) (w 0xdb444983f51036 0x2a42d4860b0a9a 0x18d41a285df0b42 0xb2403e865480e7)) (q (w 0xe437a875700e6 0x1c342f681f700b2 0xac1608345067a 0x4c403d86350dde) (w 0xac12282568057 0x35425182ec80b3 0x59419484e880e7 0x1d542988331058e))) (q (q (w 0x34c409841f0536 0x1e8a03dc473099e 0x178430e827707a6 0x7dc05e807a80fb) (w 0x1bbc02c82bf050e 0x1d24098802b0282 0xac239814080b3 0xa44ab407b8e92)) (q (w 0x190c040c0c100c6 0x26ec20f836b0806 0x1c3428e8095817a 0x78c16e866700b2) (w 0x178403d85ff1026 0x1d242de802b0282 0x26f401e40c985be 0x132201ec1e30bc2)))) (q (q (q (w 0x156430f809d11b2 0x27dc11f88cc813b 0x25a40bd809d083e 0x156401e86a70522) (w 0x32430e82770ae6 0x204c28e81b30a72 0x5042f0807b0bfe 0x1c343a485bd0056)) (q (w 0x5a4039403d80b2 0x18cc16384cb09d2 0x2742998754813b 0x4c401581410662) (w 0x276298803d03ee 0x16f4015892f0281 0x31c03b40c98e92 0x27420c841f0806))) (q (q (w 0x78c06487490b7a 0x164386817d0eae 0x1f2c0a688e4813b 0xac0a0809d0196) (w 0x1c340bb86630e92 0x27606481e300b2 0x4dc2c980c710dd 0xac0a0809d0502)) (q (w 0x78c02c870d0e92 0x9fc2c988f0813b 0x2763a485bd013a 0x177c13f817d013d) (w 0x50404e85fb0b0e 0x1c343a485bd0056 0x11cc01e81f700b2 0x2763a4802b0282))))))) (q (q (q (q (q (q (w 0xac0a084cf0e91 0x14ec333409d813a 0x106c0bd81ff031a 0x16342c585e50506) (w 0x50403d85ff0c02 0x1c343a485bd0056 0x170a04fc09d00b2 0x15e446b80b5079a)) (q (w 0x78c0ef88270afe 0x25433340b58a3a 0x1474060807b016a 0x8e401b898f0746) (w 0x5ec0be81ff0eae 0x1c343a4802b0282 0xc8c10d828f00b2 0x274168809f0536))) (q (q (w 0xf40fb86330262 0xa0c2c989ba80f7 0x1d24015814100f6 0x684012883880f7) (w 0x164386851d00e6 0xc8c10d807b04fa 0x18cc098809d05a2 0x5043c7803d03ee)) (q (w 0x9ec12b87490056 0x96015809d00f6 0x9141418a130e79 0xf605f825e8057) (w 0x52440782dd0055 0x35c321402b829a 0xa3c49a84fa80b3 0xd9c574857901de)))) (q (q (q (w 0x16e40ea87b50f7e 0x114403340738bc2 0xada033c2db0c5e 0x11444ce407b87de) (w 0x1ec1de812a812b 0x286204ec49b0986 0x1441a8838d0b5e 0x1460af837b070a)) (q (w 0x148c335820f0c59 0x16ac2218a0f0ac6 0xd7c2ee84410b5e 0x2d62998072813f) (w 0x1144576887500f5 0x55c1d58336817f 0x14cc35988a912da 0x1dac319812a8183))) (q (q (w 0x19fc06087330396 0x54c0ae81ff0cce 0x2564299878d0506 0xbf406a82450ed2) (w 0x39c43a8a73069a 0x1d7c205841508a2 0xef424986f70d3e 0x10ac33a80a48183)) (q (w 0x1bdc06085970b42 0x102c22883bd0926 0x28c33a86bc814b 0xd6457685970856) (w 0x11241f783650ad2 0x1f62060c40b08a2 0x31e53387330262 0xfd406380d50209))))) (q (q (q (q (w 0x165c228833b059e 0x1cca063c40b0b36 0xc9431981e50566 0x2bc2cb80c70ed6) (w 0x6b42cd8769059e 0x102c228890f0676 0x3040528092818f 0x6a060c0c7014b)) (q (w 0x2fc051837d009a 0x165c060897506be 0xfd419d81ad0b36 0x2962058451014a) (w 0x2fe1b089b5088d 0x71c0f5828910d1 0xf143ec854b0262 0x28c00d803301ba))) (q (q (w 0x243c05284ed0d3e 0x165c05f82cf035a 0xfd419d840b0b36 0x2bf43b8403388a2) (w 0x2fe2768959023e 0x166c2cb80330209 0x94c00740338816 0x215c1bf811313fa)) (q (w 0xcc20584510ad2 0x5c01d80188183 0xdfc16a84490886 0x11442cb85a113fa) (w 0x1c3a00bc0330816 0x82c3cf84f902fa 0x21ec25482890aa2 0x14f4050403b89da)))) (q (q (q (w 0x77c4698619034e 0x1dfc3c687cb0d4e 0xbcc243824503ca 0x45c4ac803b0c6e) (w 0xdcc2cc846701f2 0x27f41d6800f005a 0x12f425f8381003a 0xd3c06a80a306fe)) (q (w 0x15a417788570182 0x1a7c2058451002e 0x2bc01980a509da 0x6a00ec675090e) (w 0x19d400e834901fa 0x5c539401d88a2 0x28c22480190926 0xcc228801101fa))) (q (q (w 0x165c4fe801a8023 0x4433a840b08a2 0x19d41a4801a802f 0x256401d80be8143) (w 0x16642338373022e 0xeb4007802d097a 0xb541c080c113fa 0x215c177834f0142)) (q (w 0x19d424e80170ad2 0x102c228801d0022 0xcc05284ed0d3e 0x1934357400f815e) (w 0xa7c21483431006 0x3c215859701ce 0x4622880330816 0x124c53980ab08cd)))))) (q (q (q (q (q (w 0x16642b480110032 0xcc007842b0b2e 0x62007c40b08a2 0x3c23e8477036a) (w 0xdf456180568023 0xd0c0cd4017884a 0x12641878017085a 0x34049807b02e2)) (q (w 0x11f423b840b08a2 0x28fa007c011001e 0xb64008c2f308b2 0x2a1c458843e802f) (w 0x5f40568ade8033 0xce2888084803b 0xe8401dc4751025 0x122c24480579112))) (q (q (w 0x117c00c82df05ba 0xcc3a680df0a12 0x2162dc87490bc2 0x37c22f86190031) (w 0x6428f810c8033 0x1784019874d0622 0xce3a480850b72 0x228c10882750f49)) (q (w 0x5cc02980a90ea6 0x7740ec40858e9a 0xc9c1b482368143 0xa1c37580530ea6) (w 0xa417b40a38e92 0x14cc46b8209125e 0x2ae3268736814b 0x2fe22686e504b5)))) (q (q (q (w 0x2ae05f839f0155 0x2fe23e84771229 0x28a405f80ab0275 0x102c2268365093a) (w 0x81c40740ab8bba 0x19cc17040bf8406 0x103400a40c1838a 0x145400e4015881e)) (q (w 0x1d84272401d81be 0x3262dc85fa818f 0x2adc1a480cd0035 0x17fc2f180688197) (w 0x1c54383822910c2 0xd2c234803f0b72 0x41c1e3801f025e 0x1c1a034c00f0e1a))) (q (q (w 0x1c34083803f12fa 0x1a603486c5001e 0x24cc1328341082d 0x3c386801f02da) (w 0x22a414f40dd8a12 0x54198870f0856 0x15840d68429146e 0x3741b4803f0e0e)) (q (w 0x3c386810700d2 0x5425184bc802b 0x1c4200ac0690ac2 0x12ec1568487115a) (w 0x5438b863706ce 0x1a417c8561003e 0x3c3868107007e 0x41c01f870705d2))))) (q (q (q (q (w 0x56229800f0e1a 0x182201fc07b0975 0x1c2c31a834711de 0x1a643685df002a) (w 0x154c30881670c41 0x1734034870701bb 0x85a034c8ad0e2a 0x173431785db0936)) (q (w 0x39e00a86dd0a52 0x543858229099d 0x58407380ed8e2a 0x14a2034c0690e2e) (w 0x132c07f40ef802a 0x3e61af85dd0a3e 0x1a6034871101de 0x3be30881670069))) (q (q (w 0x154c1898ab90221 0x54239870a81fb 0x16f4074841a81ff 0xf3c27c84f30b1e) (w 0x210403d8455091a 0x54385843309be 0xb7c0b3865f0d42 0x18442a98a49051e)) (q (w 0x204c2f085ff03c6 0x3fc00a870b0b7a 0x3fe07c871100d2 0x1144220834f01dd) (w 0x3be30685a10b56 0xd434189c50221 0xf2c082c65f0c3a 0x15dc45580a705ea)))) (q (q (q (w 0x2044077853113ca 0x154c14d8433090e 0x4164c0810481df 0xaf42778049108d) (w 0x1a0c337884506aa 0x414147865f038a 0x24d40fc81108093 0x23c13e88f2820f)) (q (w 0x13e432f866d0462 0x41c0828049051e 0x27942bb81db0796 0x154c00a870b0866) (w 0x14c431a860a8093 0xa6c07787070092 0x173407c871100d2 0x5e2024c0ff0e2a))) (q (q (w 0x19a42a08683075e 0x2102047c5bd0cbe 0x4361f380ef89be 0x154c081808f0aee) (w 0x59c21980150e16 0x154c3088433020a 0x15dc0818540811f 0x154c04783870796)) (q (w 0xf2c18581d0811f 0x21043fb80ee820b 0x154c0ee87af07ce 0x15dc053810c81df) (w 0x1872053c55301de 0xea4358845d05be 0x3f408383cb13ca 0x1242a980a7011e)))))))) (q (q (q (q (q (q (q (w 0x3e43888069099a 0x12607c818f01fe 0x39c024816101d9 0x1c2c27f80490e2e) (w 0x540c04049802a 0x203c023878c80d3 0x23e4108272808f 0x154c2c58abb0a79)) (q (w 0x18d426f8652814f 0xc04034870d05e6 0x39e024848108f2 0x5438582930399) (w 0x14e426d40ed8bea 0xf3c07387a30e2a 0x7242a9886d09e6 0x10042c7858b02c2))) (q (q (w 0x3e438885bd0836 0x12423480690e1a 0xc02073c0150e16 0x35424084790892) (w 0x1c1c0768aa30e2a 0x12423480bd01ce 0x1c3400a870b0b7a 0x149c4d5404980d2)) (q (w 0xe3c0248015013e 0x12449940e786b2 0x3be0f184a481db 0x1be42a983cf0269) (w 0x131c06e82a51386 0x3b403480490e1e 0xff43d9871081bb 0x2a8c20d80dd01aa)))) (q (q (q (w 0x1c3c2e380bd024e 0x114400a870b0092 0x1fd2076c0690e1a 0x12438787150526) (w 0x1c341ec80e681f3 0x4fc25d40e780d2 0x18bc07d80e700f6 0x1c5c24d80f90da2)) (q (w 0x1a4386845101da 0x18bc07d803e81cf 0x1c4201fc4510936 0x1b141de812901ba) (w 0xfc38b83fb00f6 0x5438584730e2a 0x1a438680e708d2 0x110c06a82cc81db))) (q (q (w 0x48c06e871106be 0xfc38b8451097a 0x5438584730e2a 0x1a438680e708d2) (w 0x1a4386849d01da 0x37623c813e802b 0x114436f807b1121 0x34c38a80e78c6a)) (q (w 0x1c3400a870702c2 0x56024870f00d2 0x1d7418c801f0ea5 0xc64012404981ce) (w 0xcf2076c41500d3 0x11fc3f680f9923a 0x3e43d240fb804a 0x7940ff82aa81f3))))) (q (q (q (q (w 0x3f605d878d108e 0x5f456f855115b9 0x3f40518015031e 0x37c31a8211093e) (w 0x3b400f808509da 0x216073804901f6 0x21407c859710f5 0x92042c0490bd6)) (q (w 0x216073808500a6 0x39c00f895d131d 0x2a3c19d83450bda 0x114c31a847f0152) (w 0x2a7c04240a3810a 0x6741b740a98c6a 0x4c426240e788a6 0x11fc31a82c500f6))) (q (q (w 0x2a407384530b9e 0x21605180850c6a 0x1e92051c99b09f1 0x18e2054c8a30422) (w 0x322073c0d701b6 0x962076c88f0b16 0xc6436740f986be 0x6f400a40fb8d9a)) (q (w 0x3fe0b2801481fb 0x2142083c1b90029 0x2a8c39b410d85be 0x11ac237807c8223) (w 0x44e2858b0480fb 0x1208bc4531061 0xa7c0674005858e 0x27e255809e819f)))) (q (q (q (w 0x14a04ec4510139 0x8ec00a4053803e 0x47e29080148237 0x52090c5250029) (w 0xa1c00a41298a46 0x1c603880148257 0x52035c06b0029 0x62400a4135830e)) (q (w 0x4fe0c580148277 0x52037c06f0029 0x64c0b74015836e 0x54e0c9828c8293) (w 0xdea052c5c10149 0x139a0abc45100f6 0x1d420aec2c701fe 0x4ac00440338066))) (q (q (w 0x5862de87fa82bf 0x5960c687fb0c85 0x189a0b3c49d0e91 0xc7a0b4c6290aca) (w 0xcba0b6c31d0972 0x5be06a84870b12 0x6a055c0ab0e65 0x84c1ec804f0062)) (q (w 0x177445c851f0996 0x2544498403186be 0x24ac48485510b22 0x36c0a2404f82fa) (w 0x5c60538594828b 0x5e63f7897b0069 0x60607e8191020d 0x1f2a0c3c3a71371)))))) (q (q (q (q (q (w 0x10ea013c029004e 0x99a0c4c43d079e 0x2b843a6418b80ca 0x63e0be8824831b) (w 0x64624084790125 0x120c9c0850e59 0x4cc12640058256 0x8e401b80928337)) (q (w 0x1b2c2508092806f 0x12fc23b807a834f 0x128c0d6c4530986 0x7ac0f880fc8363) (w 0x66607181988367 0x107a0dac191042d 0x340f341b7827a 0x6f62a889308373))) (q (q (w 0x26220cfc19f01e1 0x1ec42041c588d2 0x7260878140838f 0x23a0e5ca0703d1) (w 0x139427183310b62 0xff444f408f858e 0x36c06b87930c86 0x44407b8b0701aa)) (q (w 0x16f409380bd0d86 0x14c4047411188a2 0x73e2348012811f 0x44603384d90221) (w 0x24bc0fd80d10481 0x107c2c584010a7a 0x1ccc05e89bb08e6 0x16f403381110e6e)))) (q (q (q (w 0x346228849b0bb6 0x44629982950f85 0x3ec20f84690239 0x35c32180610046) (w 0x3dc2518b0701b6 0x49c05e86c31546 0x13640a040238c5e 0x3440f480238046)) (q (w 0x11cc15981cc81a3 0x19c06885bd0b8a 0x31a0e6c0d1161e 0x7f2063c7e90662) (w 0x34606881cd0a22 0xedc10c863b0909 0x4bc0098099012e 0xfec228849b0bb6))) (q (q (w 0x86c36682d100e2 0x49c430897d05fe 0x1cb4033875108b2 0x11d40e041d581a2) (w 0xa408985e303b3 0x21ac102872b0c02 0x1d2c29984c70a22 0x144406f819883b7)) (q (w 0x28341134199824e 0x3d415786490ede 0x2c405c88e70b02 0x37c1a981271546) (w 0x1d340ea87490e5a 0x20743c940d181a2 0x48c05e81150b56 0x19c24d8451013a))))) (q (q (q (q (w 0x18cc18c80250bb6 0x1c407e411581a2 0xa6c04740fd8236 0x46e3268750811f) (w 0x45406882f30326 0x41c09a808c83ab 0x48407f818104da 0x42c1ad408d8256)) (q (w 0x174046874b03b6 0x37c3c080f5015e 0x1b3409281b90e92 0x18cc0c9819b0ea2) (w 0x4ac3a6800d05e6 0x23608a80d103aa 0x93c20980550659 0xef41af80f91166))) (q (q (w 0x4a40e5805588a2 0x152068c08d001a 0x1a408ac00d0252 0x3b2068c08d01a2) (w 0x138c27385310662 0x3b626580ff058e 0x1ae035806f0035 0x234239811f01d9)) (q (w 0x944035406f81a2 0xeec2a780050366 0x3fc16384e309ce 0x16094812b0996) (w 0x18bc13a88a30369 0x232076c49b0bb2 0x26c3094115822a 0x23400682751146)))) (q (q (q (w 0x50208fc31901a2 0x1d52037c11f00de 0x47c0a0806f0222 0x1a2037c319022a) (w 0x344037812b0372 0x3463cd819280df 0x446037811b00de 0x9d445180dd0c25)) (q (w 0x376088808d001a 0x4409382d70551 0x1d2406e875101be 0x10c2008c06f022a) (w 0x196c1ad856b0216 0x2bc00288e70e96 0x37c07a80f100ea 0x1b3409281150e92))) (q (q (w 0x4ac31987510336 0x34008872d0326 0x444037808d09da 0x4612086ba800b) (w 0x110c2d5834f009d 0x582027c5db088a 0x1144027406f816e 0x145424d892101aa)) (q (w 0xb4453d408d800a 0x281c0dc8732816f 0x236002808d04de 0x2de31780b711bd) (w 0x2340348a070e5d 0x65c3e5408d8632 0x44628f805481bb 0x2344518191007d))))))) (q (q (q (q (q (q (w 0x230c0888762807f 0x234006803f0716 0x2da01fc10f000a 0x1a439785d90946) (w 0x2340e480050632 0xb440de403f807e 0x2360be828515c2 0x141a05bc89b07d9)) (q (w 0x16ac2ed89311086 0x16ac12c410f8b5e 0x126c381808d069e 0x13e24d804f01aa) (w 0x1cca046c2eb02d1 0x18cc027876909b2 0x1474228809d00ce 0xbc0594067800a))) (q (q (w 0xdf4026801b005a 0x24c0a984bd0772 0x18cc221841300f6 0xd7c07c83bd013e) (w 0x140338451013a 0x522016c49b007e 0x17405981ed067e 0x35407880f5015e)) (q (w 0x169c187851f0126 0x3e41de809f0886 0x54c0e6835f00aa 0x126c002803f001a) (w 0x4c4228802d0246 0x8c397402d805a 0x8e016831900d2 0x39c075864f09ed)))) (q (q (q (w 0x8c068402d8bf2 0x3540a7874a805f 0xd7c02a88b30a3e 0x34228804f0e9a) (w 0xbc3a880050a3a 0x63c3a6403f8046 0xb6c076855105a2 0x147400687510da2)) (q (w 0xfe01f80050046 0x43c299853711c1 0x3543a581bb00da 0x22cc28f85ab0126) (w 0x3e41de809f04b6 0x13c3a6835f00aa 0x126c28e800d08a2 0xfe0028023007e))) (q (q (w 0xa14141824b0181 0x2a40cc81fc809b 0xcac09388ed0536 0x64c01f8749005e) (w 0xbe00280230ea2 0x61c21d404f8c9a 0x178c351889b0c02 0xac4530853b0b16)) (q (w 0x187c4c340558456 0x7441ab406780c6 0x5ec03b89711296 0x1a1c169822b02fa) (w 0x1a606f80550ede 0x1a44f788c50341 0x16e406f80550ede 0x4dc28e822b00ce))))) (q (q (q (q (w 0x1474115805500ce 0xe4202ac0df0b72 0x132c0a1808d0772 0x1d2c1f385d9006e) (w 0x15441ff857d031a 0x147400684a31436 0x1cb431980df009e 0xfc3a4802f00aa)) (q (w 0xb440118611000a 0x5f435a899e806f 0x12c00381bf0a76 0x23dc09b8285079e) (w 0x19c01b83171532 0x14017851d0c22 0x8c01f874901be 0x474234892e806f))) (q (q (w 0x18cc2dc80c10946 0xdc4608225043e 0x1d2401780550e5a 0x8c3088005007e) (w 0x18c05c8986805f 0xdc112802f026e 0x8c01f874901be 0x22841f64005800a)) (q (w 0xbe47288468047 0x188201bc00f0009 0xa7201fc2df017e 0x16fc16c81ab008e) (w 0x129c049404f9426 0x80455c81a280ab 0x22140e9406985be 0x1de00681d680db)))) (q (q (q (w 0x184a046c00d0585 0x34028409d801a 0x1460388a10801b 0x70204fc0db06a9) (w 0x18cc0d840a98052 0x198c048802e8167 0x217c29a87a2805f 0xfc48b845d03a2)) (q (w 0x77c151802f021a 0x91405f8068805f 0x1a605d81b6807f 0x1cba05cc6b70ed1) (w 0x35c02740bf810a 0x64c3a8404f94ce 0x2fe05f875a81a3 0x10cc0fb801f0ee1))) (q (q (w 0x1dac01b875681cf 0x1dc401b875a81d7 0x1ce401b872e81db 0x43e2f3848c81f3) (w 0x4460f281df0f95 0x2de2a080b70afd 0x165430a8a550089 0x203c05b83890812)) (q (w 0x9c118841f0122 0x49409e80030002 0x2ec3e5819f02b6 0x1a4434d85bf048a) (w 0x194432f866d0cd2 0x100434640018cc6 0x1a4c34e8595091a 0x61432b865b0cb2)))))) (q (q (q (q (q (w 0xf4c47b880f008e 0x16fc32082dd0206 0x600085e9048e 0x15e40e883a90f45) (w 0x18842ad8917007e 0x156c08682df0bce 0xa8c12e40018002 0x211a001c5bf048e)) (q (w 0x79401780db0086 0x91405d80c50f96 0xdc02440018002 0x4017c0ed017e) (w 0xe0c209806a8003 0xef403d849d0882 0xd7c09485dd08a2 0x10e399872f007f))) (q (q (w 0xdc3aa40018002 0x1e6c00040458eca 0x11e24e89968003 0x1da405bc0850e65) (w 0x1cc2086c79b018b 0x3543d94115810a 0x107402e83fd06e2 0x1ec0618331012a)) (q (w 0x3c1de80d102ae 0xd7c2df850908a2 0x6000810d0f36 0x2884000879b017d) (w 0x405d81108003 0x53402780b68003 0x10cc07580bb0f96 0x16fc01e804e812b)))) (q (q (q (w 0x5d4015403d848a 0x1edc46181150d56 0x25402380d10186 0x11e000803d0002) (w 0x10cc01b802f0e71 0x1d8a023c0470f36 0x1edc461802b04aa 0x3b400787510186)) (q (w 0x11c00087690866 0x1d540a389f88057 0x11e05d88c30f96 0x5cc000803d017d) (w 0x1201ec02b0172 0xf40b9875d008e 0xf601580b90002 0x37c42380dd130d))) (q (q (w 0xac01e875b0176 0x1e740d840018002 0x140fb402b8c66 0x9c03789c8807b) (w 0x9140cf80690212 0x30c00186630ef6 0x30c1228111034a 0x9e00780d10007)) (q (w 0x2fc18c801f01a1 0x3e2013c027008f 0x10cc013802f805e 0x2ec0008a09008e) (w 0xdc0078752804f 0x1a600986d8809f 0x49401085050c91 0x1e044c380e30202))))) (q (q (q (q (w 0x1d6c05d87cb03ca 0x1be27685c5001e 0x114c0d68117034d 0x13b42e2805a812b) (w 0x9c000875100de 0x1cda000c0010006 0x1dc43cd80050056 0x152000c0270002)) (q (w 0x143a94003895a 0x63268000804f 0xae31981310129 0x15602780270eba) (w 0x3e2005c00b0061 0xcec049403180aa 0x96012872e80ab 0x16e24589e9060d))) (q (q (w 0x2a037c1330165 0x4fc083400b88a2 0x1fbc21b8034812b 0x2ce0c88012806b) (w 0x20a05bc00f0eb5 0xc5c47b82850096 0x19c06f82d90fc6 0x32041c51d0456)) (q (w 0xd04229851f0272 0x2ee00084cb058e 0x10cc0cc80c38172 0x7406140dd816e) (w 0x37439b843302be 0x1a061c001016e 0xb84112867100ce 0xa142ab824b009a)))) (q (q (q (w 0x5f457089ef0506 0x57c28e80df06a6 0x1e00087370866 0x4b4138840f0035) (w 0x1b5444583bf0dae 0x9a40b584e10272 0x132c4fc851f028e 0xd0406180070172)) (q (w 0x57c28e8009058e 0x2dc06e87370866 0x3540bc40078002 0x262a982d90fc6) (w 0x1fc42d784531501 0x1c07f83410242 0x28e413540b78002 0x1c34f80cb089e))) (q (q (w 0x216c05b40b98002 0x1c00f80b9017e 0x1d7427e87ec8187 0x7c05f81270186) (w 0x1e05b80b9000e 0x674229807b0019 0x3600083410242 0x14aa05bc5530621)) (q (w 0x2e6142828102ee 0x30e12880cd03e5 0x190c33385c90c91 0x8d42c080b100ea) (w 0x49c55180f515a6 0x2ae055872e8197 0x30a05bc511016d 0x52c00340c38002))))))))) (q (q (q (q (q (q (q (w 0x62435440dd801a 0x18fc20389ef1296 0x27a071c0df0d0a 0x164432f82830d06) (w 0x13e427a853b05e2 0x154c16e82df00e6 0x14743ab817d1492 0x13a04fc007001e)) (q (w 0x1bc3674101882a 0x5f41cd81010eba 0x27c07c80eb0a3a 0x1c2fa80ba813f) (w 0x27e00680dd013e 0x36606f80d9130d 0x1a3c01dc5390075 0x36402f806301c6))) (q (q (w 0x17e02d80df1402 0x18e04f800d000e 0x163430388170099 0x2b8414282830aae) (w 0x147406f85b902fa 0x1dac0158732809b 0x3742fa804d0176 0x340318007013e)) (q (w 0x1a2c3c380b8800f 0x31c0478812801b 0x264c03b40638002 0x23e000827280ef) (w 0x56204fc0010199 0x413a40b98002 0x31e000829e8177 0x232066c001058d)))) (q (q (q (w 0x4194408d8002 0x376000834881b3 0xd72044c0010111 0x406740f98002) (w 0x29600080a4819f 0x3fa080c00102b9 0x409540ff8002 0x426000815e820f)) (q (w 0xb2086c001035d 0x1f403140018002 0x5e16c8007002e 0x18a016c4d9004d) (w 0xb943d1406388e6 0x13d44fb83cf0b1e 0x16f42a9820d056a 0x5f428980010a3a))) (q (q (w 0x18740b78aca8003 0x364271407d8c42 0x3242ff85310536 0x144400440c9819a) (w 0x112405986d28013 0x3c418180d5045e 0x1da43a680bd024e 0x2622882d90012)) (q (w 0x10741a783310d2d 0x2ce2c4858b09e6 0x1b241f481050021 0x11a423880130d82) (w 0x29a008c9f70866 0x107c20d8331119e 0x2f4059886d0022 0x34422884cd0e6e))))) (q (q (q (q (w 0x4624e8553000e 0x60436b805d04cd 0x44042810701fa 0x40c03e82df0cea) (w 0x114407f85530a22 0x2406885bd0242 0x1c00480c5000e 0x1c031872c8023)) (q (w 0x1ac072821480bb 0x19d40988181038e 0x41c07e80c908d2 0x5c2dc85e100ba) (w 0x10cc07f81210022 0x22008c6110016 0x4062405d800e 0x133428e805d01a2))) (q (q (w 0x1760088433000e 0x18e112821f0ccd 0x176308800b00b9 0x24ac228899b15bd) (w 0x1d34453816702fa 0x28c56f407d8866 0x9dc2ac86c08147 0xce2053c5b90f7e)) (q (w 0x29c0b0841f0102 0x2f4239803b06d6 0x10cc00384cd00fa 0x2c008851d00ba) (w 0x51427c40118c22 0xee2a9811915be 0x1c3a480530065 0x3fc1ba80148067)))) (q (q (q (w 0x3ec038812105b2 0x1c18c80250de6 0xcc447c808e802b 0x132c09d8101011a) (w 0x16342c987830eae 0x540ba87f90486 0xb6409080170282 0xcc18c85bd004a)) (q (w 0x3fc0088007019a 0x5e0088032802b 0x1c012885b0029 0x4600880170632) (w 0x190c0c8806100d1 0x36c58180f70892 0x2a8c09380d501ae 0x5601780ed017a))) (q (q (w 0x11cc437858b0191 0x136439c8107017a 0x142de8121002a 0x9c07f8011000e) (w 0x1d7200bc011000e 0x440038017000a 0x1c00880270632 0x24bc2008888802f)) (q (w 0x155405e88270836 0x4c05184690aae 0x5f41cd86d9093a 0x54005845101d6) (w 0x9c002851d0b7a 0x10cc0038011002e 0x1e0088007007a 0x37422787c50035)))))) (q (q (q (q (q (w 0x7d4487809f0006 0xcd440a88008007 0x4600f87368017 0x4e00380390ec5) (w 0x38a00bc08d00ed 0x9606f883b15a6 0x1cb2019c3fd1375 0x3c06840398156)) (q (w 0x3c01f800880a7 0x24115831a8013 0x24a004ca4305b2 0x183400b85ed00f2) (w 0x25c04d81c300fe 0xa6c10d83f10132 0xfec05d82ff0606 0xb6411e86cf025e))) (q (q (w 0x1c409380070012 0x243ad823d0d9e 0xbec07b401785b2 0x15fc05c8021021a) (w 0x18f445089550c9e 0x156415082b10f9e 0x204c1b384570ab6 0xb6428b82770f7e)) (q (w 0x1d5400b85330b82 0x2642d80070012 0x5e00381150ec5 0x1fbc30e83cf021d) (w 0x3a404540218aa6 0x197c336823100a6 0x1ebc1e4806c80bb 0x1be42a980bf00ba)))) (q (q (q (w 0xa9428584c7110a 0x8413e8009002e 0x221408186670d3a 0x21f437c82a5098e) (w 0x154c00480170a16 0x10e00480428043 0x17631e864f0171 0x10c042803f0ed1)) (q (w 0x860048021017e 0x10e00480170dea 0x2f420d81cf0d91 0x114449f83fd0316) (w 0x10c3998039093a 0x2fc01080170b76 0x14c05f40218012 0x24fc0e288408073))) (q (q (w 0x127422883bd00f6 0x2143b480390f3a 0x5c2dd80bf0042 0x1cc200bc0430012) (w 0x1c2888553016a 0x59430180f28043 0x11cc05e818304fa 0x1a1c007874b0076)) (q (w 0x40c16f853b0cce 0x16e42888a4900e6 0xe600380170aa6 0x5b4044827902e1) (w 0x27d414d821b028e 0x131c493884b13ca 0x8408380390a66 0x24524851105a2))))) (q (q (q (q (w 0x2600b85b90bc2 0x1c004803f0ebd 0x28a004c01701a6 0x5f4243874b089a) (w 0x14742a9820d0002 0xcc49f4001800e 0x1144007874b05ce 0x1c000875f002e)) (q (w 0x34c00b40018012 0x34c3aa40018002 0x600380170002 0xd2004c02900b9) (w 0x145c00087e305b2 0x7408440178aa6 0x4c00b80470e6e 0x2b6200bc0010866))) (q (q (w 0x55200ec0010ab2 0x92c04889190b6e 0xa14025855b0b22 0xc5c50087e314ca) (w 0x74070801701be 0x10cc00985bb0a2e 0x404182d90002 0x12c2ad8314802f)) (q (w 0x2b2c1428281003a 0x1cdc08488f7062e 0x4c2dd85171402 0x10cc00b804701be) (w 0x163c0a8401d8002 0x5ec4b8843b087e 0x28042ac80ad0c32 0x8616e800101be)))) (q (q (q (w 0x134c49185910329 0x894245800d074a 0x28042bc87bb0aee 0x84084400d8002) (w 0x145c00b80470e6e 0x421980130b76 0x16da010c01d05be 0x843dd800d0916)) (q (w 0x280400e82df05ba 0x11c39b810901be 0x4c28b85bb002e 0x62006c0010866) (w 0x2dc3af83110252 0x4e003800d0002 0x117c16f82dd00ad 0x280402d80130a12))) (q (q (w 0x406f80b70ebe 0x340698007001a 0x4c02f800c8027 0x66402240018002) (w 0x3e2006c001000e 0x1d74251847f08a6 0x400380ed0006 0x5401e40038332)) (q (w 0xc00280270632 0xa419b40038002 0x11844fa80a50756 0x2843b7867f0a66) (w 0x49c4308a3f02fe 0xbcc20a800f052a 0xb428685c1098e 0x664000800d0006))))))) (q (q (q (q (q (w 0x401f875c8007 0x3600080030ed6 0x7c3b880df0195 0x3418c80270002) (w 0x24414400d8002 0xacc45d8221040a 0x49c43082350a66 0x3b423f809c8013)) (q (w 0x1406385170012 0x11400180eb001a 0x152004c0070002 0xae44fd400d8642) (w 0x1d448c82830b26 0x3d42c08ad30162 0xc06f81271546 0x2a44fa40038012))) (q (q (w 0x2629984610226 0x243b581290129 0x11b423a80cf0036 0x30c035876508d2) (w 0xc39c81070082 0x260038001018e 0x7ec3008587010d 0x1d7422980df0012)) (q (w 0x1dc429985bb009e 0xc39c87650092 0x401380070002 0x1d94024877103c2) (w 0x1c00080030e72 0x4e0fd80a48013 0xa4009846d03b1 0x44c23088850e02)))) (q (q (q (w 0x235a009c533098e 0xaec085864f0172 0x2c403a81630c72 0x1e0407a8ad3015e) (w 0x3200ac0df0a66 0x1c41fd805114e2 0x5409181250d92 0x1cc400987330252)) (q (w 0x1c00184530492 0x9c001872f0022 0xac0008009006e 0xe0008009004e) (w 0x21ac0778591010d 0x429985bb1052 0x4e153848e801b 0x2400184150009))) (q (q (w 0x3b2004c51d0007 0x94000875d0fda 0x1b0c14d828f0cc6 0x49c11183050606) (w 0xc1158003001e 0x3c0a58002801f 0x15da007c001004e 0x18c0d486990046)) (q (w 0x14cc004821f045a 0xa5a00ac0030002 0xc5a00bc00300ca 0x87c00a80c107a2) (w 0x14cc0078009044a 0x253a00ac0030002 0x19c45083ed10fe 0x3400a889b0afe))))) (q (q (q (w 0x1bc36b400d802e 0x4407380df002e 0x9c007802f003e 0x3c01840118002) (w 0xac3b240158002 0x1c013800f0e62 0x13400640178002 0x24009800f01be)) (q (w 0x5c29980150b72 0x2600080030022 0x16410e400d882a 0x2c551836b024e) (w 0x1d9428d85c7017a 0x1c00080090006 0x3400280010e72 0x143b2400385e6))) (q (w 0x160008007001a 0x1418c81e1005d 0x80090006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753780 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),(R u57 Z2070 57),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u112 Z2369 112),Z3641⟩,⟨(R u14 Z674 14),(R (R Z1630 u64 64) u160 160),Z2643,Z4015⟩,⟨(R u27 Z954 27),(R u100 Z1868 100),(R u57 Z2915 57),(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z38 1),(R u56 Z1191 56),Z2144,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),Z1504,(R u112 (R u79 Z2417 79) 112),Z3752⟩,⟨(R u79 Z775 79),Z1655,Z2677,Z4042⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1232 u120 120),Z2217,Z3322⟩,⟨(R u12 Z474 12),Z1530,(R u112 Z2485 112),Z3898⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1752 100),(R Z2778 u53 53),Z4090⟩,⟨(R u21 Z1049 21),(R u101 Z1940 101),(R u57 Z2951 57),(R u21 Z1049 21)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1314 u28 28) u154 154),(R Z2299 u173 173),Z3519⟩,⟨(R u27 Z528 27),(R Z1577 u15 15),Z2588,Z3984⟩,⟨Z922,(R u100 Z1800 100),(R Z2832 u53 53),Z4143⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z3106 57),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),(R Z2086 u33 33),Z3207⟩,⟨Z353,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2394,Z3651⟩,⟨(R u14 Z687 14),Z1637,Z2647,Z4021⟩,⟨Z969,(R u37 Z1875 37),(R u57 Z2923 57),Z969⟩⟩,⟨⟨(R u1 Z45 1),(R u56 Z1197 56),Z2165,Z3261⟩,⟨(R u65 Z441 65),Z1511,(R u79 Z2424 79),Z3757⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4049⟩,⟨Z1022,(R u37 Z1908 37),(R u121 Z2939 121),Z1022⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),Z2221,Z3351⟩,⟨(R u14 Z478 14),Z1541,(R (R Z2511 u33 33) u53 53),Z3903⟩,⟨Z894,Z1756,Z2799,Z4114⟩,⟨(R u85 Z1061 85),(R u37 Z1959 37),(R u57 Z2955 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1328,Z2329,Z3525⟩,⟨(R (R Z562 u76 76) u91 91),Z1588,Z2592,Z3992⟩,⟨Z927,Z1810,Z2852,Z4152⟩,⟨(R u85 Z1105 85),(R u56 Z2021 56),(R u57 Z3118 57),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R u121 Z2102 121),Z3211⟩,⟨Z389,(R u21 Z1452 21),(R (R Z2406 u15 15) u48 48),Z3668⟩,⟨(R (R u14 Z697 14) u142 142),Z1645,(R u60 (R u56 Z2652 56) 60),Z4027⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R u57 Z2927 57),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1203,Z2169,Z3294⟩,⟨(R u14 (R u12 Z460 12) 14),Z1515,(R u112 Z2462 112),Z3816⟩,⟨(R u112 (R u79 Z813 79) 112),Z1712,Z2753,Z4071⟩,⟨Z1033,(R u101 Z1932 101),(R u121 Z2943 121),Z1033⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),(R u112 (R u100 Z2254 100) 112),Z3491⟩,⟨(R (R Z506 u76 76) u78 78),Z1553,Z2560,Z3910⟩,⟨Z899,Z1782,Z2806,Z4122⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R u121 Z2979 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1337,(R u14 Z2347 14),Z3608⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1601 u91 91),Z2613,Z4001⟩,⟨Z933,(R u100 Z1846 100),(R u56 Z2862 56),Z4167⟩,⟨(R u85 Z1109 85),(R u100 Z2044 100),(R u121 Z3143 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),(R (R Z2138 u44 44) u170 170),Z3231⟩,⟨Z405,(R u85 Z1487 85),(R u112 Z2413 112),Z3694⟩,⟨(R u79 Z771 79),Z1651,(R u56 Z2660 56),Z4035⟩,⟨Z995,(R u101 Z1895 101),(R u121 Z2931 121),Z995⟩⟩,⟨⟨(R u65 Z69 65),Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1519 14),(R u112 Z2480 112),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1735 u33 33) u36 36),(R u56 Z2767 56),Z4078⟩,⟨Z1039,(R u101 Z1936 101),(R u60 (R u57 Z2947 57) 60),Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1309 u28 28) u154 154),(R u37 Z2284 37),Z3503⟩,⟨(R u12 Z516 12),(R u27 Z1560 27),(R Z2566 u178 178),Z3917⟩,⟨Z904,(R u100 Z1796 100),(R u56 Z2814 56),Z4128⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u121 Z3036 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z289,(R u27 Z1352 27),(R u112 Z2358 112),Z3632⟩,⟨Z618,Z1614,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨Z943,(R u100 Z1862 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z943⟩,⟨(R u21 Z1130 21),(R u112 Z2052 112),Z3178,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),(R u57 Z2074 57),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2372,Z3644⟩,⟨(R u14 Z677 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2644,Z4016⟩,⟨(R u27 Z956 27),(R u100 Z1869 100),(R u57 Z2916 57),(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z39 1),Z1193,Z2152,Z3258⟩,⟨(R u65 Z434 65),(R u14 Z1506 14),(R u112 (R u79 Z2418 79) 112),Z3754⟩,⟨Z777,Z1656,(R u100 Z2683 100),Z4043⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,(R u121 Z2936 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1235,Z2218,Z3325⟩,⟨(R u12 Z475 12),Z1533,(R u112 Z2486 112),Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1753 100),Z2796,Z4094⟩,⟨(R u21 Z1053 21),(R u101 Z1941 101),(R u57 Z2952 57),(R u21 Z1053 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1322,(R u101 Z2304 101),Z3521⟩,⟨(R u27 Z532 27),(R u79 Z1582 79),Z2589,Z3987⟩,⟨Z923,(R u100 Z1801 100),Z2849,Z4146⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),(R u57 Z3111 57),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u121 Z2093 121),Z3208⟩,⟨Z370,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2399,Z3661⟩,⟨(R u14 Z690 14),Z1640,(R u56 Z2648 56),Z4023⟩,⟨Z972,(R u37 Z1879 37),(R u57 Z2924 57),Z972⟩⟩,⟨⟨(R u65 Z62 65),(R u56 Z1200 56),Z2166,Z3262⟩,⟨(R u65 Z443 65),(R u14 Z1512 14),Z2425,Z3767⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4066⟩,⟨Z1026,(R u37 Z1910 37),(R u121 Z2940 121),Z1026⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),Z2222,Z3353⟩,⟨Z479,Z1544,(R u121 Z2516 121),Z3905⟩,⟨Z896,Z1758,(R Z2801 u120 120),Z4116⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),(R u57 Z2956 57),(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1331,Z2335,Z3545⟩,⟨(R u12 Z567 12),(R u79 Z1589 79),Z2593,Z3996⟩,⟨Z929,Z1811,(R Z2853 u120 120),Z4153⟩,⟨(R u85 Z1106 85),(R u56 Z2027 56),(R u121 Z3132 121),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1168 85),(R u121 Z2106 121),Z3225⟩,⟨Z401,(R u21 Z1462 21),(R u112 Z2409 112),Z3670⟩,⟨(R u79 Z751 79),Z1647,(R u56 Z2654 56),Z4029⟩,⟨Z989,(R u101 Z1891 101),(R u57 Z2928 57),Z989⟩⟩,⟨⟨(R u65 Z66 65),Z1213,Z2170,(R u112 Z3300 112)⟩,⟨(R u12 Z462 12),(R u14 Z1516 14),(R u112 Z2472 112),Z3817⟩,⟨(R u112 Z823 112),Z1729,(R u56 Z2764 56),Z4072⟩,⟨Z1036,(R u101 Z1933 101),(R u121 Z2944 121),Z1036⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),(R u112 (R u100 Z2260 100) 112),Z3495⟩,⟨(R (R Z507 u76 76) u78 78),(R u27 Z1554 27),(R Z2562 u178 178),Z3911⟩,⟨Z901,Z1785,(R u56 Z2811 56),Z4123⟩,⟨(R u85 Z1069 85),(R u37 Z1972 37),(R u121 Z2980 121),(R u85 Z1069 85)⟩⟩,⟨⟨Z247,Z1338,(R u14 Z2348 14),Z3610⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1606,(R (R Z2615 u59 59) u179 179),Z4002⟩,⟨Z934,(R u100 Z1850 100),(R u56 Z2863 56),Z934⟩,⟨(R u85 Z1111 85),(R u112 Z2046 112),(R u121 Z3144 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R (R Z2140 u44 44) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1500,(R u112 Z2414 112),Z3696⟩,⟨(R u79 Z772 79),Z1652,(R u60 Z2662 60),Z4037⟩,⟨Z1001,(R u101 Z1896 101),(R u121 Z2932 121),Z1001⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1520 14),(R u112 Z2482 112),Z3854⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),(R u56 Z2768 56),Z4082⟩,⟨Z1040,(R u101 Z1937 101),(R u60 (R u57 Z2948 57) 60),Z1040⟩⟩,⟨⟨Z139,(R (R Z1310 u28 28) u154 154),(R u37 Z2287 37),Z3505⟩,⟨(R u27 (R u12 Z520 12) 27),Z1562,(R Z2567 u178 178),Z3981⟩,⟨Z906,(R u100 Z1797 100),(R u56 Z2815 56),Z4131⟩,⟨(R u21 Z1078 21),(R u101 Z1988 101),(R u121 Z3037 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u27 Z1353 27),Z2361,Z3633⟩,⟨(R u79 Z657 79),Z1620,Z2640,Z4008⟩,⟨(R u27 Z944 27),(R u100 Z1865 100),(R (R u56 Z2882 56) u184 184),(R u27 Z944 27)⟩,⟨(R u21 Z1131 21),(R u112 (R u100 Z2055 100) 112),(R (R Z3179 u64 64) u190 190),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1143 21),(R u57 Z2076 57),Z3205⟩,⟨(R u79 Z344 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2380 u78 78),Z3645⟩,⟨(R u14 Z683 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2645,Z4017⟩,⟨Z959,(R u100 Z1870 100),(R u57 Z2917 57),Z959⟩⟩,⟨⟨(R u1 Z43 1),(R u56 Z1195 56),Z2161,Z3259⟩,⟨(R u65 Z437 65),Z1507,Z2420,Z3755⟩,⟨(R u14 (R u12 Z788 12) 14),Z1657,(R u100 Z2689 100),Z4045⟩,⟨Z1016,(R u37 Z1906 37),(R u121 Z2937 121),Z1016⟩⟩,⟨⟨(R u1 Z92 1),(R u57 (R u27 Z1239 27) 57),Z2219,Z3327⟩,⟨(R u14 Z476 14),Z1537,(R u112 Z2487 112),Z3900⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1754 100),Z2797,Z4100⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1957,(R u57 Z2953 57),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u12 Z158 12),Z1325,(R u101 Z2307 101),Z3522⟩,⟨(R u79 Z551 79),Z1583,Z2590,Z3988⟩,⟨Z924,Z1808,Z2850,Z4147⟩,⟨(R u85 Z1103 85),Z2009,(R u57 Z3112 57),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),(R u121 Z2096 121),Z3209⟩,⟨Z371,(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R Z2404 u15 15) u48 48),Z3663⟩,⟨(R (R u14 Z693 14) u142 142),Z1641,(R u60 Z2649 60),Z4024⟩,⟨Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57),Z981⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1201 56),Z2167,Z3263⟩,⟨(R u65 Z446 65),Z1513,(R u79 Z2426 79),Z3773⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4068⟩,⟨Z1028,(R u37 Z1911 37),(R u121 Z2941 121),Z1028⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1251 27) 57),(R u112 Z2250 112),Z3355⟩,⟨Z495,(R Z1547 u78 78),Z2541,Z3907⟩,⟨Z897,Z1763,(R Z2802 u120 120),Z4117⟩,⟨(R u85 Z1065 85),(R u37 Z1961 37),(R u121 Z2977 121),(R u85 Z1065 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1335,(R u14 Z2339 14),Z3546⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),Z2594,Z3997⟩,⟨Z930,Z1817,(R Z2855 u120 120),Z4159⟩,⟨(R u85 Z1107 85),(R (R Z2033 u36 36) u48 48),(R u121 Z3137 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),Z2117,Z3226⟩,⟨Z403,(R u85 Z1475 85),(R u112 Z2411 112),Z3689⟩,⟨(R u79 Z756 79),Z1649,(R u60 Z2656 60),Z4032⟩,⟨Z990,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z990⟩⟩,⟨⟨(R u65 Z67 65),Z1216,Z2181,(R u112 Z3306 112)⟩,⟨(R u12 Z463 12),(R u14 Z1517 14),(R u112 Z2473 112),Z3820⟩,⟨Z830,Z1732,(R u56 Z2765 56),Z4074⟩,⟨Z1037,(R u101 Z1934 101),(R u121 Z2945 121),Z1037⟩⟩,⟨⟨(R u65 Z128 65),(R Z1282 u91 91),Z2276,Z3496⟩,⟨Z512,Z1557,(R Z2563 u178 178),Z3913⟩,⟨Z902,(R (R Z1787 u33 33) u36 36),(R u56 Z2812 56),Z4125⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u121 Z2981 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u14 Z258 14),Z1339,(R u14 Z2349 14),Z3612⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1608,(R (R Z2616 u59 59) u179 179),Z4003⟩,⟨Z936,(R u100 Z1852 100),(R u56 Z2875 56),Z936⟩,⟨(R u85 Z1112 85),(R u112 (R u100 Z2048 100) 112),Z3158,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1187,(R (R Z2141 u44 44) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1501,(R u112 (R u79 Z2415 79) 112),Z3703⟩,⟨(R u79 Z773 79),Z1653,(R u60 (R u56 Z2665 56) 60),Z4039⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1898 101),(R u121 Z2933 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1230 u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u14 (R u12 Z472 12) 14),Z1522,(R u112 Z2483 112),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),Z2770,Z4084⟩,⟨Z1041,(R u101 Z1938 101),(R u60 (R u57 Z2949 57) 60),Z1041⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u154 154),(R u37 Z2290 37),Z3506⟩,⟨(R u12 Z521 12),(R u27 Z1566 27),Z2579,Z3982⟩,⟨Z908,(R u100 Z1798 100),(R u56 Z2816 56),Z4132⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z3039 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u27 Z1358 27),(R u112 Z2366 112),Z3635⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2641,Z4013⟩,⟨(R u27 Z945 27),(R u100 Z1866 100),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u27 Z945 27)⟩,⟨(R u21 Z1133 21),Z2064,(R (R Z3180 u64 64) u190 190),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1144 21),(R u57 Z2080 57),Z3206⟩,⟨(R Z349 u69 69),Z1431,Z2382,Z3649⟩,⟨(R u14 Z684 14),Z1634,Z2646,Z4019⟩,⟨Z968,(R u37 Z1873 37),(R u57 Z2918 57),Z968⟩⟩,⟨⟨(R u1 Z44 1),Z1196,Z2164,Z3260⟩,⟨(R u65 Z440 65),(R u14 Z1510 14),(R u79 Z2421 79),Z3756⟩,⟨(R u14 (R u12 Z789 12) 14),Z1658,(R (R Z2695 u120 120) u124 124),Z4048⟩,⟨Z1020,(R u37 Z1907 37),(R u121 Z2938 121),Z1020⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2220,Z3328⟩,⟨(R u14 Z477 14),Z1539,(R u57 Z2490 57),Z3901⟩,⟨Z883,Z1755,Z2798,Z4102⟩,⟨(R u85 Z1060 85),Z1958,(R u57 Z2954 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1326,Z2325,Z3524⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),Z2591,Z3990⟩,⟨Z925,Z1809,Z2851,Z4149⟩,⟨(R u85 Z1104 85),Z2011,(R u57 Z3117 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),(R u121 Z2100 121),Z3210⟩,⟨Z373,(R u21 Z1449 21),(R (R Z2405 u15 15) u48 48),Z3665⟩,⟨(R (R u14 Z694 14) u142 142),Z1643,Z2651,Z4026⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),(R u57 Z2926 57),(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1202 56),Z2168,(R u112 Z3293 112)⟩,⟨Z459,(R u14 Z1514 14),(R u79 Z2427 79),Z3774⟩,⟨(R u112 (R u79 Z812 79) 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z4069⟩,⟨Z1032,(R u37 Z1913 37),(R u121 Z2942 121),Z1032⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),(R u100 Z2251 100),Z3488⟩,⟨Z505,(R Z1550 u78 78),Z2553,Z3908⟩,⟨Z898,Z1765,(R Z2803 u120 120),Z4119⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u121 Z2978 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1336,Z2346,Z3602⟩,⟨(R u12 Z576 12),(R u79 Z1599 79),Z2610,Z3998⟩,⟨Z932,(R u100 Z1845 100),(R Z2856 u120 120),Z4161⟩,⟨(R u85 Z1108 85),(R u112 (R u100 Z2042 100) 112),(R u121 Z3138 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2135,Z3227⟩,⟨Z404,(R u85 Z1481 85),(R u112 (R u79 Z2412 79) 112),Z3690⟩,⟨(R u79 Z762 79),Z1650,(R u60 (R u56 Z2658 56) 60),Z4033⟩,⟨Z992,(R u101 Z1894 101),(R u121 Z2930 121),Z992⟩⟩,⟨⟨(R u65 Z68 65),Z1219,Z2188,(R (R Z3312 u120 120) u124 124)⟩,⟨Z469,Z1518,(R u112 Z2475 112),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1734 u33 33) u36 36),(R u56 Z2766 56),Z4077⟩,⟨Z1038,(R u101 Z1935 101),Z2946,Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R u37 Z2278 37),Z3500⟩,⟨(R u27 (R u12 Z515 12) 27),(R u27 Z1558 27),(R Z2565 u178 178),Z3916⟩,⟨Z903,(R (R Z1788 u33 33) u36 36),(R u56 Z2813 56),Z4126⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z2982 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u14 Z262 14),Z1340,(R u112 Z2356 112),Z3613⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1609,(R (R Z2618 u59 59) u179 179),Z4004⟩,⟨(R u27 Z941 27),(R u100 Z1861 100),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u27 Z941 27)⟩,⟨Z1129,(R u100 Z2050 100),Z3167,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1189 56),(R (R Z2143 u44 44) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),(R u14 Z1503 14),(R u112 Z2416 112),Z3706⟩,⟨(R u79 Z774 79),Z1654,(R u100 Z2676 100),Z4040⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1901 101),(R u121 Z2934 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R Z1231 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u12 Z473 12),Z1527,(R u112 Z2484 112),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1751 100),Z2771,Z4088⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R u60 (R u57 Z2950 57) 60),(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1312 u28 28) u154 154),(R u37 Z2291 37),Z3517⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1571 27),Z2583,Z3983⟩,⟨Z920,(R u100 Z1799 100),Z2824,Z4141⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),Z3105,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u112 Z2367 112),Z3639⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2642,Z4014⟩,⟨Z946,(R u100 Z1867 100),(R (R (R u56 Z2885 56) u64 64) u184 184),Z946⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R (R Z3181 u64 64) u190 190),(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
