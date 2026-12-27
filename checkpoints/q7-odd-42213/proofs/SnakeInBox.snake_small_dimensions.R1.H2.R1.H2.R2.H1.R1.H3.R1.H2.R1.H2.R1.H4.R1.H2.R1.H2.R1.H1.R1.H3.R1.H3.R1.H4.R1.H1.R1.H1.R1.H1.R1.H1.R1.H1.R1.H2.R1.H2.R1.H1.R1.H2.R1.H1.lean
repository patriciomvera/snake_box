import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2691743 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1482805) (lf 53332622835744) (lf 136351522422836)) (node (lf 7674638247921714299016) (lf 4026925088) (lf 62129722662957) (lf 7674638247921714299016)) (node (lf 121506572181645) (lf 15906480325) (lf 2056403) (lf 121506572181645)) (node (lf 22542538801160) (lf 51682885648454) (lf 3326251) (lf 22542538801160))) (node (node (lf 1105927) (lf 846776247694688404) (lf 59380406698020) (lf 123159664394326)) (node (lf 29138736029701) (lf 56629748359175) (lf 1135039063399170220) (lf 29138736029701)) (node (lf 18143888220177) (lf 16040714439) (lf 2056315) (lf 18143888220177)) (node (lf 12483674284) (lf 9224371956933029675162) (lf 3187075) (lf 12483674284))) (node (node (lf 22541666164743) (lf 8389107771) (lf 127008828350631) (lf 138553901154406)) (node (lf 1237015) (lf 43985364631620) (lf 131957436039342) (lf 1237015)) (node (lf 1351717) (lf 123709085573321) (lf 141304224653533) (lf 1351717)) (node (lf 7449485359) (lf 15101305037) (lf 1245208) (lf 7449485359))) (node (node (lf 92919001325701) (lf 139100906021021) (lf 136904835915945) (lf 92919001325701)) (node (lf 17593863929864) (lf 181425459019852) (lf 9445818464107210014896) (lf 17593863929864)) (node (lf 1368103) (lf 6107619411) (lf 141304157634800) (lf 1368103)) (node (lf 7583703057) (lf 6510338135) (lf 131951865233436) (lf 7583703057)))) (node (node (node (lf 9798992004) (lf 29140413874196) (lf 141302345474209) (lf 1867876)) (node (lf 1543675923) (lf 13758963909) (lf 68726792429613) (lf 1543675923)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 1728691) (lf 8117414155484147122316)) (node (lf 101716705222823) (lf 135804653068439) (lf 3195211) (lf 101716705222823))) (node (node (lf 4764917767) (lf 136901614280857) (lf 128108474179749) (lf 138552827412566)) (node (lf 10537312403) (lf 113812943986823) (lf 62129856897103) (lf 10537312403)) (node (lf 53328528777233) (lf 16040714383) (lf 16980599003) (lf 53328528777233)) (node (lf 11879686309) (lf 68725718605853) (lf 92368640737296) (lf 11879686309))) (node (node (lf 22541666230281) (lf 4094074925) (lf 8781695141208057757862) (lf 22541666230281)) (node (lf 5838675991) (lf 114912455614661) (lf 62129789829200) (lf 5838675991)) (node (lf 55528088969221) (lf 123709085573265) (lf 1153060609606910140) (lf 55528088969221)) (node (lf 11745419407) (lf 139103322218653) (lf 125354526933016) (lf 11745419407))) (node (node (lf 110512261243017) (lf 139100905906333) (lf 132506789388457) (lf 110512261243017)) (node (lf 720660063086346376) (lf 14631420108) (lf 9445818463007429755056) (lf 720660063086346376)) (node (lf 1324114368627269638) (lf 14698602707) (lf 3195139) (lf 1324114368627269638)) (node (lf 97318390276241) (lf 6376087639) (lf 1376296) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 101716973740181) (lf 1153045214564843680) (lf 2064508)) (node (lf 14161191059) (lf 125907571875973) (lf 132507057823917) (lf 14161191059)) (node (lf 270365) (lf 6376005711) (lf 16577781975) (lf 270365)) (node (lf 8560118009301034123428) (lf 1108003719927611542) (lf 3342667) (lf 8560118009301034123428))) (node (node (lf 13355786375) (lf 136351858458776) (lf 1044961022799544484) (lf 136354475212896)) (node (lf 10537345173) (lf 127008023109831) (lf 7449927759) (lf 10537345173)) (node (lf 6509830169) (lf 62128917192783) (lf 2072701) (lf 6509830169)) (node (lf 12684992677) (lf 68725718491165) (lf 123154966773776) (lf 12684992677))) (node (node (lf 84122371432583) (lf 8389107757) (lf 132506789404901) (lf 84122371432583)) (node (lf 83573018345606) (lf 114912455614601) (lf 132507192107241) (lf 83573018345606)) (node (lf 125906229469349) (lf 123709085556881) (lf 8188182622) (lf 125906229469349)) (node (lf 3288719401) (lf 139103053652125) (lf 138548666662936) (lf 3288719401))) (node (node (lf 918828891648401540) (lf 1135011022429847708) (lf 136905372803273) (lf 918828891648401540)) (node (lf 828750302635262088) (lf 6241755205) (lf 811091) (lf 828750302635262088)) (node (lf 127005338427527) (lf 14161584277) (lf 3326211) (lf 127005338427527)) (node (lf 797232803100295312) (lf 123710025195735) (lf 126455112319016) (lf 797232803100295312)))) (node (node (node (lf 11074183301) (lf 101716973625493) (lf 15436906723) (lf 126457259802696)) (node (lf 15944596496403) (lf 1026932878649892996) (lf 139104127590605) (lf 15944596496403)) (node (lf 6509830169) (lf 14027448519) (lf 1153058410315186360) (lf 6509830169)) (node (lf 163831125229612) (lf 14967087323) (lf 3211631) (lf 163831125229612))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 60480052543558) (lf 136354743648356)) (node (lf 10537312389) (lf 963883583378350214) (lf 132507192058031) (lf 10537312389)) (node (lf 123705863938193) (lf 62128917192777) (lf 68727664771132) (lf 123705863938193)) (node (lf 15906349229) (lf 123709890977949) (lf 138548129792016) (lf 15906349229))) (node (node (lf 110511187370119) (lf 68723570810909) (lf 136905372803303) (lf 110511187370119)) (node (lf 1253401) (lf 8560226109437932765320) (lf 141303419347153) (lf 1253401)) (node (lf 125906229436549) (lf 132506252353681) (lf 141304224751857) (lf 125906229436549)) (node (lf 7583703085) (lf 6510338139) (lf 109961632350236) (lf 7583703085))) (node (node (lf 97317584773257) (lf 4026925088) (lf 8855486620552901755048) (lf 97317584773257)) (node (lf 88521223397525) (lf 14832771277) (lf 2023651) (lf 88521223397525)) (node (lf 126455515504774) (lf 14094467220) (lf 3227943) (lf 126455515504774)) (node (lf 3557187603) (lf 1843297) (lf 1474612) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 33538661720085) (lf 53332488618016) (lf 1638472)) (node (lf 7674638256168252850316) (lf 1613893) (lf 68727060930637) (lf 7674638256168252850316)) (node (lf 121508719730829) (lf 13758931085) (lf 2056371) (lf 121508719730829)) (node (lf 26391030841352) (lf 51682885648406) (lf 3178821) (lf 26391030841352))) (node (node (lf 2617319431) (lf 846777897163456660) (lf 55531914428452) (lf 126458199326806)) (node (lf 10182836931262867980292) (lf 56630687948871) (lf 1135037413527748780) (lf 10182836931262867980292)) (node (lf 2214830105) (lf 13893165199) (lf 1024123) (lf 2214830105)) (node (lf 3288703013) (lf 1810525) (lf 3219847) (lf 3288703013))) (node (node (lf 40133852209159) (lf 33539064504349) (lf 131407143297191) (lf 136355548954736)) (node (lf 1677910035) (lf 40136872591368) (lf 131407076245678) (lf 1677910035)) (node (lf 29140078370853) (lf 132505178595529) (lf 141304224522429) (lf 29140078370853)) (node (lf 7449468967) (lf 16980386013) (lf 109961363914776) (lf 7449468967))) (node (node (lf 110511187370117) (lf 103915996946589) (lf 128108608430249) (lf 110511187370117)) (node (lf 101715094462613) (lf 1695949) (lf 8892402629997261095088) (lf 101715094462613)) (node (lf 56628003282983) (lf 1761491) (lf 141304157569248) (lf 56628003282983)) (node (lf 97318524493969) (lf 6510338127) (lf 136349911810076) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 32988905898004) (lf 1153045214564942032) (lf 1884262)) (node (lf 10134659219) (lf 125907840344261) (lf 13429788193594314162220) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 1126035161941164210) (lf 8117414157133615890572)) (node (lf 101716168319113) (lf 1108007568553951430) (lf 3244363) (lf 101716168319113))) (node (node (lf 4765048839) (lf 136901614182553) (lf 130307497435301) (lf 125359358771296)) (node (lf 12147925139) (lf 127008023060679) (lf 62129856897071) (lf 12147925139)) (node (lf 6509830173) (lf 8781650092566125265038) (lf 16980598971) (lf 6509830173)) (node (lf 12685025453) (lf 68725987057741) (lf 1179664) (lf 12685025453))) (node (node (lf 40133852274697) (lf 4094074909) (lf 9076843046387410583718) (lf 40133852274697)) (node (lf 47830433718279) (lf 128106595147973) (lf 62129789829168) (lf 47830433718279)) (node (lf 99517413531813) (lf 123709085556937) (lf 1153060609606779068) (lf 99517413531813)) (node (lf 16040452263) (lf 16980353229) (lf 126454038577176) (lf 16040452263))) (node (node (lf 6198790635083801870468) (lf 851282596235411612) (lf 136904835899593) (lf 6198790635083801870468)) (node (lf 828750302635278484) (lf 1679437) (lf 1007715) (lf 828750302635278484)) (node (lf 96218610196615) (lf 14430134419) (lf 3227907) (lf 96218610196615)) (node (lf 132503030833321) (lf 778331) (lf 109962437656616) (lf 132503030833321)))) (node (node (node (lf 10000375941) (lf 103915996995749) (lf 1153045214430625952) (lf 117661166649416)) (node (lf 10403111059) (lf 15369609413) (lf 139104396091597) (lf 10403111059)) (node (lf 6509830173) (lf 7449747535) (lf 2039929) (lf 6509830173)) (node (lf 8560081976655523119240) (lf 1108007568553853078) (lf 3277149) (lf 8560081976655523119240))) (node (node (lf 10134610055) (lf 136351858360472) (lf 1062975421309026468) (lf 138553498501216)) (node (lf 99516071190661) (lf 118211393151111) (lf 7449927727) (lf 99516071190661)) (node (lf 6509830161) (lf 53331750395977) (lf 68726792364093) (lf 6509830161)) (node (lf 11611185293) (lf 12839492372788972978204) (lf 126453501706256) (lf 11611185293))) (node (node (lf 92918464454791) (lf 8389107741) (lf 136904835916005) (lf 92918464454791)) (node (lf 117657945956498) (lf 128106595131529) (lf 141303419363565) (lf 117657945956498)) (node (lf 125905424130181) (lf 132506252353737) (lf 999534) (lf 125905424130181)) (node (lf 62125695688745) (lf 9298167940976811278492) (lf 92369446043676) (lf 62125695688745))) (node (node (lf 918828892453707908) (lf 1135011022027194524) (lf 136905372803241) (lf 918828892453707908)) (node (lf 102265051635858) (lf 7315497029) (lf 811059) (lf 102265051635858)) (node (lf 95668787273862) (lf 14832672917) (lf 3350935) (lf 95668787273862)) (node (lf 1080961229026328720) (lf 123710025162959) (lf 131952670539816) (lf 1080961229026328720)))) (node (node (node (lf 13221666949) (lf 846777897163571364) (lf 1876069) (lf 131954818023496)) (node (lf 29138736029715) (lf 1630279) (lf 139104127590573) (lf 29138736029715)) (node (lf 270353) (lf 14966989007) (lf 140754200477880) (lf 270353)) (node (lf 1433773) (lf 16846135515) (lf 3285391) (lf 1433773))) (node (node (lf 13356032135) (lf 1548349) (lf 60480052543526) (lf 138553766936676)) (node (lf 12147990677) (lf 1035941177416278150) (lf 132507191861423) (lf 12147990677)) (node (lf 123705863905425) (lf 53331750363153) (lf 68726725247036) (lf 123705863905425)) (node (lf 15906218125) (lf 16980353243) (lf 85772107743256) (lf 15906218125))) (node (node (lf 110512261111943) (lf 68723570745373) (lf 132506789404873) (lf 110512261111943)) (node (lf 144128933447761928) (lf 1044945627757707400) (lf 132507057660081) (lf 144128933447761928)) (node (lf 810742502202318980) (lf 8855378520966094717072) (lf 141304224751841) (lf 810742502202318980)) (node (lf 3288670225) (lf 6510338139) (lf 117658213859356) (lf 3288670225))) (node (node (lf 114910844690577) (lf 491568) (lf 9150666052578913616040) (lf 114910844690577)) (node (lf 103914654638229) (lf 15906513101) (lf 2023635) (lf 103914654638229)) (node (lf 1384489) (lf 120960373522580) (lf 3309863) (lf 1384489)) (node (lf 12550840499) (lf 53332622934096) (lf 109963242962996) (lf 12550840499))))) (node (node (node (node (lf 1204357) (lf 32988906012708) (lf 123710025113761) (lf 1753174)) (node (lf 7674638256168252850312) (lf 55530505183301) (lf 68727060930605) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 1859795) (lf 6936696433977169445004)) (node (lf 26391030824968) (lf 51682885550102) (lf 3293509) (lf 26391030824968))) (node (node (lf 4764803079) (lf 101716973658265) (lf 59380406452260) (lf 131955757547606)) (node (lf 99516071190675) (lf 118211393167559) (lf 1957999) (lf 99516071190675)) (node (lf 53328528777241) (lf 16040845519) (lf 1007707) (lf 53328528777241)) (node (lf 4094042157) (lf 68725987057755) (lf 83572547584016) (lf 4094042157))) (node (node (lf 22541666164741) (lf 68723570860085) (lf 9076870068535266394310) (lf 138554572243056)) (node (lf 47830433718291) (lf 43985364631560) (lf 1974385) (lf 47830433718291)) (node (lf 29139809902597) (lf 114912858284177) (lf 139104127525053) (lf 29139809902597)) (node (lf 11879702695) (lf 15101304989) (lf 117657945423896) (lf 11879702695))) (node (node (lf 110512261111941) (lf 139100905971885) (lf 136905372803301) (lf 110512261111941)) (node (lf 101715631349911) (lf 1794253) (lf 9445818464107209818288) (lf 101715631349911)) (node (lf 56627600613383) (lf 1794259) (lf 141303889133792) (lf 56627600613383)) (node (lf 132503030849705) (lf 6510338127) (lf 138548935098396) (lf 132503030849705)))) (node (node (node (lf 10000343173) (lf 103916265447603) (lf 1013431976714698912) (lf 1966192)) (node (lf 10403094675) (lf 15369576645) (lf 139104396091621) (lf 10403094675)) (node (lf 6375612443) (lf 1695823) (lf 16712130791) (lf 6375612443)) (node (lf 101716705222793) (lf 999917328870719638) (lf 3260747) (lf 101716705222793))) (node (node (lf 10134560903) (lf 101716906541208) (lf 1062977070778040516) (lf 126458870415456)) (node (lf 86321931657349) (lf 118210990497927) (lf 7584211023) (lf 86321931657349)) (node (lf 2214797329) (lf 1712209) (lf 16846119099) (lf 2214797329)) (node (lf 11879686285) (lf 53332555702301) (lf 109960827043856) (lf 11879686285))) (node (node (lf 40134926016521) (lf 8389107765) (lf 9076870068535266164902) (lf 40134926016521)) (node (lf 118207768879251) (lf 110514274869385) (lf 62129789599792) (lf 118207768879251)) (node (lf 125905692598437) (lf 132505178579145) (lf 1139548160517701820) (lf 125905692598437)) (node (lf 8781505959783715618958) (lf 14832738461) (lf 131951596797976) (lf 8781505959783715618958))) (node (node (lf 7379454317793297612932) (lf 1135011022429913260) (lf 136904835899561) (lf 7379454317793297612932)) (node (lf 828746454143238280) (lf 5436448837) (lf 1007699) (lf 828746454143238280)) (node (lf 127005338443943) (lf 14832787653) (lf 3252619) (lf 127005338443943)) (node (lf 132503030833297) (lf 778327) (lf 117659019165736) (lf 132503030833297)))) (node (node (node (lf 11074117765) (lf 103916265447589) (lf 6913040483) (lf 123158724870216)) (node (lf 12013723795) (lf 13758931077) (lf 139104396091565) (lf 12013723795)) (node (lf 2214797329) (lf 6375989319) (lf 141303956185273) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 1794139) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 13355835527) (lf 549472143847866394) (lf 1062977070777794724) (lf 126459138850916)) (node (lf 10268876933) (lf 127007486173319) (lf 13503521126143398363182) (lf 10268876933)) (node (lf 88521223381137) (lf 62127843418185) (lf 68727664902236) (lf 88521223381137)) (node (lf 15906218149) (lf 15101305051) (lf 131951059927056) (lf 15906218149))) (node (node (lf 110510650499207) (lf 33538661785629) (lf 128108608659657) (lf 110510650499207)) (node (lf 117657945956486) (lf 1044949476249747652) (lf 141303419363561) (lf 117657945956486)) (node (lf 125906229502117) (lf 123709085524113) (lf 999518) (lf 125906229502117)) (node (lf 7583703087) (lf 1826911) (lf 98966515908636) (lf 7583703087))) (node (node (lf 113809185431687) (lf 1564858) (lf 132506789159081) (lf 113809185431687)) (node (lf 119859250946194) (lf 7315628109) (lf 679987) (lf 119859250946194)) (node (lf 126455515512999) (lf 14765670596) (lf 3178773) (lf 126455515512999)) (node (lf 1466419) (lf 123160269373646) (lf 136350717116456) (lf 1466419)))) (node (node (node (lf 13221798021) (lf 846777897163571348) (lf 59930162274341) (lf 136352864600136)) (node (lf 15944596496389) (lf 47834058006599) (lf 130307497500845) (lf 15944596496389)) (node (lf 6509830161) (lf 16040730831) (lf 136905708339384) (lf 6509830161)) (node (lf 1532077) (lf 14832853147) (lf 3342703) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 4094124085) (lf 56631426072614) (lf 131956831289446)) (node (lf 12147925125) (lf 1035945575865442438) (lf 131407143362735) (lf 12147925125)) (node (lf 88521156264080) (lf 62127843385361) (lf 141304224768237) (lf 88521156264080)) (node (lf 1433647) (lf 14832853149) (lf 92369177608216) (lf 1433647))) (node (node (lf 84122371432581) (lf 103916399665309) (lf 132506789404841) (lf 84122371432581)) (node (lf 17593863946260) (lf 1044949476249747592) (lf 141303419314353) (lf 17593863946260)) (node (lf 1026915284316102788) (lf 8855446076609906966672) (lf 141304224686305) (lf 1026915284316102788)) (node (lf 7583703081) (lf 53332690001999) (lf 123155772080156) (lf 7583703081))) (node (node (lf 6493974569610265067656) (lf 491552) (lf 1941613) (lf 6493974569610265067656)) (node (lf 121506840682637) (lf 14027432077) (lf 2023603) (lf 121506840682637)) (node (lf 26940786647049) (lf 14765555860) (lf 3244331) (lf 26940786647049)) (node (lf 12148170899) (lf 53332622934048) (lf 123157382692916) (lf 12148170899))))) (node (node (node (node (lf 1204359) (lf 32988906012692) (lf 141302345490593) (lf 1835104)) (node (lf 7674638256168252833928) (lf 1459221259950268420) (lf 68726792429645) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 1859763) (lf 8117288054694580748428)) (node (lf 101716168335525) (lf 135804653068487) (lf 3162443) (lf 101716168335525))) (node (node (lf 2617434119) (lf 136901614280873) (lf 130307766132933) (lf 136353804124246)) (node (lf 10268876947) (lf 127007486189767) (lf 7584211047) (lf 10268876947)) (node (lf 2214830097) (lf 14966972559) (lf 1007675) (lf 2214830097)) (node (lf 7315267629) (lf 53332555816989) (lf 85771570872336) (lf 7315267629))) (node (node (lf 40133852209157) (lf 68723570860061) (lf 9076870068535266394278) (lf 138555109113976)) (node (lf 1677910023) (lf 43985364615176) (lf 62129856946225) (lf 1677910023)) (node (lf 55528894308389) (lf 132506252353743) (lf 1153060609606910172) (lf 55528894308389)) (node (lf 16040468655) (lf 139103322218701) (lf 123155503644696) (lf 16040468655))) (node (node (lf 110512261177481) (lf 139100905971869) (lf 132506789388489) (lf 110512261177481)) (node (lf 101715631349909) (lf 1794255) (lf 9445818464106941382832) (lf 101715631349909)) (node (lf 1324083581899038726) (lf 1728659) (lf 1157563659344281824) (lf 1324083581899038726)) (node (lf 132503030849681) (lf 794719) (lf 98967321215016) (lf 132503030849681)))) (node (node (node (lf 11074084997) (lf 101716973740197) (lf 1153045214564941984) (lf 2031736)) (node (lf 12013707411) (lf 13490495621) (lf 132507057823949) (lf 12013707411)) (node (lf 1318945) (lf 5436465223) (lf 16712130775) (lf 1318945)) (node (lf 6789194545579406164104) (lf 1108007568553951382) (lf 3293515) (lf 6789194545579406164104))) (node (node (lf 11208302727) (lf 136351858458792) (lf 1062977070778040484) (lf 131956428636256)) (node (lf 99516339658901) (lf 127007083520135) (lf 7584210991) (lf 99516339658901)) (node (lf 53328528744465) (lf 53331750412361) (lf 138555311210682) (lf 53328528744465)) (node (lf 15906250925) (lf 68725987057693) (lf 117657408552976) (lf 15906250925))) (node (node (lf 40134926082057) (lf 4094009373) (lf 9076870067985174806694) (lf 40134926082057)) (node (lf 118207768879239) (lf 128107132035271) (lf 62129655382064) (lf 118207768879239)) (node (lf 99517145063557) (lf 132506252353741) (lf 1153060608667254972) (lf 99517145063557)) (node (lf 1450033) (lf 16980353181) (lf 136349643374616) (lf 1450033))) (node (node (lf 112710479126669) (lf 1135011022429913244) (lf 128108474212521) (lf 112710479126669)) (node (lf 828750302635278472) (lf 6241787981) (lf 1007667) (lf 828750302635278472)) (node (lf 127004935774343) (lf 14832787605) (lf 3293443) (lf 127004935774343)) (node (lf 132503030800529) (lf 778319) (lf 123156577386536) (lf 132503030800529)))) (node (node (node (lf 13221601413) (lf 103916265447573) (lf 15504023779) (lf 125357748158536)) (node (lf 1220629) (lf 15369543813) (lf 132507057627309) (lf 1220629)) (node (lf 270361) (lf 7449862223) (lf 140754200477928) (lf 270361)) (node (lf 8560118009301034107016) (lf 6376104027) (lf 3178861) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 12685107355) (lf 1892455) (lf 131956697071716)) (node (lf 12147957909) (lf 127008023044231) (lf 132507192058063) (lf 12147957909)) (node (lf 123705863938201) (lf 62128917192781) (lf 68727664902204) (lf 123705863938201)) (node (lf 12684992653) (lf 139103322218715) (lf 136349106503696) (lf 12684992653))) (node (node (lf 92919001325703) (lf 68723570810925) (lf 128108608659625) (lf 92919001325703)) (node (lf 117657878806662) (lf 936859236700815496) (lf 132507057856689) (lf 117657878806662)) (node (lf 125905692565637) (lf 132505178546321) (lf 901214) (lf 125905692565637)) (node (lf 3288703017) (lf 53332690034775) (lf 1277980) (lf 3288703017))) (node (node (lf 1187857) (lf 1564846) (lf 136904835670185) (lf 1187857)) (node (lf 1286173) (lf 14027432133) (lf 2056439) (lf 1286173)) (node (lf 126455112851590) (lf 14765670548) (lf 3211559) (lf 126455112851590)) (node (lf 3959857203) (lf 122610177982670) (lf 138549740404776) (lf 3959857203)))) (node (node (node (lf 7231862348606289805445) (lf 828761849185206420) (lf 59380406698052) (lf 138551887888456)) (node (lf 29139004497941) (lf 56630687899719) (lf 1080994217999302828) (lf 29139004497941)) (node (lf 794657) (lf 14966972615) (lf 140754200363192) (lf 794657)) (node (lf 1532079) (lf 16846151899) (lf 3252619) (lf 1532079))) (node (node (lf 1122313) (lf 4094124061) (lf 128108608413863) (lf 136354877866086)) (node (lf 6641530511650192507012) (lf 1646665) (lf 131957436235950) (lf 6641530511650192507012)) (node (lf 123156108116112) (lf 62128917192721) (lf 141304224768221) (lf 123156108116112)) (node (lf 3288719399) (lf 139103053766813) (lf 98966247473176) (lf 3288719399))) (node (node (lf 92918464454789) (lf 139100906021045) (lf 136904835915977) (lf 92918464454789)) (node (lf 17593863946248) (lf 1044949476249731208) (lf 9445818464107210014928) (lf 17593863946248)) (node (lf 1026919682631049348) (lf 1728595) (lf 141303956250849) (lf 1026919682631049348)) (node (lf 62125695639569) (lf 6510338135) (lf 126454307012636) (lf 62125695639569))) (node (node (lf 7674566190327676371080) (lf 393248) (lf 68727060930661) (lf 7674566190327676371080)) (node (lf 121508719763613) (lf 14832738501) (lf 2056419) (lf 121508719763613)) (node (lf 216195324652584968) (lf 1761367) (lf 3309867) (lf 216195324652584968)) (node (lf 102266662445202) (lf 436900847076114464) (lf 131953475846196) (lf 102266662445202))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe02324c29f0701 0x178a325c2a307ba 0x8ec125854d079e 0x193e29185548c9b) (w 0x22328c4ed0aa9 0x1c2329c05900c6 0xf841c246558606 0x19661d583fc8caf)) (q (w 0x196e27e8507088d 0x20232ec4a70aa5 0x1d6174807300ea 0xddc246801b0531) (w 0xd94294854706ea 0x3e404680f28cbf 0x42c11b80f48cc3 0x12c06f4663820e))) (q (q (w 0x199605480088097 0x199e1ba83770036 0x151c334c50106ed 0x19b629185388cd7) (w 0xe361c684fb0725 0xde21c9c3f3054a 0x19c605e866f851e 0x13d4125809f040d)) (q (w 0x195e064865689eb 0xdda339c4f70a8d 0x168c2c44675816e 0x19e623b851e8cef) (w 0xe4233dc46f0859 0x13b42a8467d8556 0x1a0614483748cff 0x147a33cc2270cf1)))) (q (q (q (w 0x2dc2ea468388e2 0x1a1e27e821c8d0b 0x104a344c28906f9 0x2dc2fc468b86a6) (w 0x15fc2ca858e8d1b 0x146a347c19905c2 0x7f410e46918a1e 0x2ac00446938156)) (q (w 0x6642b985808d2b 0x1a5e1b183768b03 0x152a34cc4f30845 0x2c4342469b84ce) (w 0x1a761e783768d0b 0x1a7e1de83cd05d1 0x1a862fc82250bd1 0x1002351c22b0c1d))) (q (q (w 0x11f42a746a587be 0x1aa629285548d4f 0x6621e3c3c70815 0x129c2ab457f8afe) (w 0x118c0b781948d57 0x1abe18084de8d5b 0xe64358c2ff05d1 0x1ad632883828d67)) (q (w 0x1ade1d782590a71 0x82a333c69f0ccd 0x2f434a46b9828e 0x1aee1d785388d2b) (w 0x9c416f800f0441 0xa241be83cb05f2 0xd941b382e90012 0xe6c28546bd8a12))))) (q (q (q (q (w 0xa2400482e903fa 0x1af41bc8377051e 0x2e41be46bd8d2a 0xba400483cd0512) (w 0x1afe333836506ce 0xba4344c3cd0d11 0xbe41be46c186ca 0xba4329828905be)) (q (w 0x158a361c36506ce 0xeec362c4a309c6 0xa2414682c905d2 0xb26361837906ee) (w 0x2d4361c0a70011 0x9fa164c2c90d8f 0xfc16f46c983ba 0xd8c1c746cb865a))) (q (q (w 0xde435983768d9b 0xd8c1c786c70d67 0x1b4611485f88d9f 0x14fc28546d38b82) (w 0x38c066837703fe 0x5cc0cf83630d9e 0x14fe0a3820481c7 0x10fc01d82a70591)) (q (w 0xa3421842c98886 0x1b5604b820a8d9f 0x1af433380bb0d81 0x1af60b9819b033e) (w 0x1af2360c4ef0a71 0xe0235ec51d044e 0x1b661af86d787be 0xf7c36dc3390801)))) (q (q (q (w 0x166236fc12b0dbb 0x12d433bc2e10cee 0x1b8e08f827e8dc3 0x167c2b546e583ba) (w 0x1282373c0010afa 0x1ba62168431036a 0x1bae12f82650341 0x133a376c29b0581)) (q (w 0x126421646ef83ba 0x98413481a08de3 0x15c62b9857084d3 0x100a2b9c5290a15) (w 0x6bc26f46f38672 0x143428b46f589ce 0x128a37cc43f0def 0x5ca37ac4df0dea))) (q (q (w 0x60a0c4c1c50312 0x1bee027818383ba 0x37a37ec0c901bd 0x15ac00046ff8182) (w 0x8ec29c456b8ada 0x1c0617985348adb 0x662381c16d0341 0x4bc20146e78dce)) (q (w 0x16d40ed817e8e0b 0x5fa383c04f0306 0x186c2d681dd0092 0x15f40cc417f8e0e) (w 0x15f62c582e08333 0x162e131825d0341 0x1b22d6c5030441 0x6c410e406d801e)))))) (q (q (q (q (q (w 0x1c2624d842e8e0f 0x38237ec1190df9 0x11c070470b8142 0x1c3e1dd82e88e1b) (w 0x1c461bc837705fe 0x184a387c3cb0e1d 0x184e31285ed0df6 0x1bf237dc1310db5)) (q (w 0x13d436b46fd809e 0x181414d85d70bf2 0xec15582a70d7e 0x180c36d860c89eb) (w 0x15641f381310d7f 0x13d62e086f909ea 0xec28682a70d79 0x1c4235ec441087e))) (q (q (w 0xff2388c2b906c6 0x184c1ef83a30262 0x1b641bb471382f6 0x184c01d86950e26) (w 0xac414d816102f6 0x1a542ac86bd0e22 0x170437c84f50076 0xac435286128db3)) (q (w 0x1af42f587110672 0x1a540b085f30262 0x89c28e46138076 0x13d436c86130e23) (w 0x10fc28686f90ab2 0x143438844f58b82 0x1b662f48613887e 0xae417384f50a5d)))) (q (q (q (w 0xa5c21846f98076 0x138c2b185168e23 0xd9c00487110946 0x83410a86f90a16) (w 0x1104221843f0a1a 0x67c0cd83f909ea 0xae418c82e3038a 0x1b1210ac03b0d7a)) (q (w 0x1be60fe80090e22 0xb8c34a83f9043e 0x1c4e28c82b90632 0x24362c1590d89) (w 0xb8c28583670e2b 0x84c28c82b90632 0x71435e82150e26 0x110427a83f90336))) (q (q (w 0x143401d843f0886 0xb9c0cf84f50a5e 0x84e01d86bd0572 0xac41b1866704e1) (w 0x66c27a803b0426 0x7f40684213833e 0xbfc174839b0a16 0x1acc1bb8379071e)) (q (w 0x110428682b106c6 0x2210ac03b0d2a 0xd9c110852f803a 0x1a541bb837d0a12) (w 0x1c52359c2130076 0x146410e822303fa 0x83e10786f88a33 0x5fc04280fd0101))))) (q (q (q (q (w 0xd9c1bc842b09c6 0x1b4362800902ba 0x145c10782210282 0x143435983d30a32) (w 0x1104221843f02c2 0x13d430986950b82 0x7240cd86d907f2 0xb9c1718213038a)) (q (w 0x1af410a82b90632 0x13c06f406d8076 0x184c036817281fb 0x1aec2eb406d8076) (w 0xd8c308824d0cce 0x148c308417f8076 0x5fe27a82b102fe 0x1704302829b0cad))) (q (q (w 0x1b04103417f82fe 0x27c12682068393 0x9341d7820f8d82 0x8561ef83fa8427) (w 0x38227ac5230d6d 0xa5c1be4519813e 0x195e0ee82808c27 0x193a333c04f01c1)) (q (w 0xf7c2f646b387ce 0x1b40bf85f88d6f 0xebc129866c80db 0x1434369851c82ff) (w 0x1aee03680d9087e 0x38a35ec10f0801 0xac428e85170456 0x110421f803b0a1a)))) (q (q (q (w 0x38e35d820100da 0x1434220c22b0a39 0x9e2362c06d087e 0x4d42eb82798496) (w 0x1342d58085021e 0x7743018183007e 0x60e19183190c1a 0x7140c1855909cd)) (q (w 0x58436281730bd2 0x1aec0368443087e 0xec07182b90632 0x60e1b3869c81c7) (w 0x6240b9819b0591 0x38c28e85170456 0xfe421f803b0a1a 0x1b6359861100da))) (q (q (w 0xa02071c23704d9 0x8a428e418983b6 0x9bc0ce8272838b 0x9be141837c84db) (w 0x1552139c36306f1 0x13cc21042c987da 0x13c421c443f8412 0x1ace25385508887)) (q (w 0x143422984170895 0x1b161f9838a8d77 0x1b661b483f10715 0xe4237cc36b0721) (w 0x105421d471386c6 0x1c5e235851c8e2b 0x147238cc4f10879 0x129c38a471b88be))))))) (q (q (q (q (q (q (w 0x3c4007821e8e2b 0x13ac21c40b38166 0x1c7e05b821e8e3b 0x1042390c5230aa1) (w 0x103a208c34707e6 0x14da1dcc3f10772 0x441bc472388fe 0x1434229851c8e4b)) (q (w 0x1ca605b821c8e4f 0xcf6026833d058d 0x108a395c3c30a9d 0x1294222472d8506) (w 0x1cc6018844a8e5f 0x1c82399c0b706f1 0x141c10f4721894e 0x1cde1b187328e6b))) (q (q (w 0xe322b8c5710001 0x148c29a473987e2 0x6be0d784328e77 0x133239ec19f04e1) (w 0x1c1c10f473f894e 0x1400180d68e0f 0x1d0e25384ca8e83 0x10f23a2c40901e1)) (q (w 0xb223a3c29f082a 0x1c06947498a46 0xf0c1bb40d381aa 0x1cbe14d872e81ab) (w 0x154a3a5c4270a8d 0x94c2eb474d8a46 0x94c2ef474f8c22 0x6cc0ae47518c82)))) (q (q (q (w 0x5c32a4753802a 0x1d5628785168cab 0x1a0a3abc50f0a39 0x16c35647598abe) (w 0x1c6e286871a8d5b 0x22b7c56f0001 0x161c17040018ad2 0x161e2c482e08ad3)) (q (w 0xb822c4c58d05c1 0x1644170458d8b1e 0x15a62d0856885c3 0x161a000c5a30001) (w 0x167c2bc45878b46 0x16262cd85888af3 0x15ba2c2c5950b09 0x16542c6456f8b2a))) (q (q (w 0x163e172865e8b1b 0x10fa03ac00300e9 0x51c212443f828e 0x51c34c82048b23) (w 0xd9c14780088b2b 0xf0c1bb837d0b37 0x92c12685e48b3f 0x7e40fb86e68b43)) (q (w 0x82c10381450b47 0x119c14682de8cbf 0x6e42a5469986a6 0xc0428086e7893e) (w 0x19ac1bb837d0eb7 0x7f410f475d8786 0xd4c23a82dc8ebf 0x1d8e125827c8ec3))))) (q (q (q (q (w 0x87a3b2c1e104fd 0x94c2ea414f829e 0x1b9c2a34767849a 0x1da61a3840a8dcf) (w 0x19d43b5c3670011 0x1dbe141841e8edb 0x14fa3b8c28306f5 0x1bca3b9c72309de)) (q (w 0x13ac29a46f38262 0xce416345358842 0x1dd60da849e858f 0x87400c81b502b9) (w 0x153c2a585030436 0x21e01f80868eef 0xb82354c3d90d51 0xff219bc331066e))) (q (q (w 0x14ac2a543db87b6 0xf6e1d383da8ef3 0x9fa3bdc30300e5 0x7414c477d8232) (w 0x1e0605d83768eff 0xf542aa4783879e 0xaa416b47858a42 0x1e261e586808f0f)) (q (w 0x15ba3c5c0bd06ed 0x129c21c40998132 0x133a3c7c4150f1b 0x37a20ec185083a) (w 0x7743be4791818e 0x1e5623f841e8f27 0xdec18180170531 0x10ea3cbc0bb0216)))) (q (q (q (w 0x154a0b1c4ab02c6 0x7042ab47998382 0x1e7611982228f37 0x69c2b485970915) (w 0x1444155838a8917 0x1e7e15282e88b2f 0x1e8609883e707f9 0x10f23d1c4b50aa5)) (q (w 0x105421040298052 0x9e01380288f4b 0x15f2014c415083d 0xbd4212441f865e) (w 0x140c2a5442585e2 0xbd424545038442 0x1ea611d827c8f4f 0x5f407080970f3a))) (q (q (w 0x4c40bd80d90282 0x161c2cc87a28f3b 0x109421087a509d6 0xf8c3d3879d084b) (w 0x7443d08793072e 0x166635487a68b0f 0x166421084eb0aa9 0x166418985568b33)) (q (w 0x1e4c2c384010f3a 0x15522c3c1310f42 0x105401345998a4e 0x100418985508f3b) (w 0x15a42ba47a387c6 0x37c07080890146 0x9f2044c17d0292 0x1e8c04484250a66)))))) (q (q (q (q (q (w 0xe941d582010262 0x2262918799075e 0x9f2051c3630f01 0x2242c341498482) (w 0x9fc30487930f42 0x5f605185d68113 0x154a044c1310111 0x167425a44258a4e)) (q (w 0x7440eb857e8a4f 0x10022bac27f03af 0x8fc13e4587865e 0x1e062cc868e8b3b) (w 0xdd23d0c52b0a99 0x105421147a78a02 0x165e1b185968f57 0x1eb61a1834d05d1))) (q (q (w 0xa623d7c4590ead 0x1ec61bb837905fe 0x15223d9c0050156 0x1ecc06847b58a56) (w 0xd8c1c7838b0072 0x11323dbc0d90a1e 0x116428e47b98972 0x1bac24a85488f77)) (q (w 0x1edc04447bd8342 0xdd41d183fc8f6f 0x1f061d783fc8f7f 0xe423e1c6110bae) (w 0xa6418f800301a2 0xddc1cc82ff07ea 0xfe43df87c30176 0x1efe1b187b307aa)))) (q (q (q (w 0xc19381770399 0x13441cc829905d2 0x152c1bc849309ae 0x1a4410682110a92) (w 0x142c0fd82750f7a 0x1d5422c84190f0a 0x143c06c87bf0ab2 0x1ac41bc417786c6)) (q (w 0x5dc3db41cd86ee 0x16320bbc08902f6 0x155a106c3e307b2 0x13c3014211894a) (w 0xd8c37f838e89a3 0x134604484d10a1e 0x5dc26883d50d7d 0x134619d840082ef))) (q (q (w 0x128a0bbc13102ed 0x1e42718221036a 0x1d4c082407981fe 0x79c04141058442) (w 0x1e4082858b0206 0x15400481fd0126 0xb741fa8325064e 0xf343cf838b0722)) (q (w 0x175c0be80bb077a 0xfe41ab83630ce2 0x15642d5850f02f6 0x1e604481770a2a) (w 0x20e2eb869f02f9 0xd8c2b187830bad 0x1e603c809387f2 0x1842081c25304f9))))) (q (q (q (q (w 0x1832082c55902fe 0x416082817d8d92 0x19c203cc08900f2 0x72c0b9417f86c6) (w 0xb720b9c44b088a 0x1aa0e5c05506ae 0xd0c1c882dd005a 0x3640498083054a)) (q (w 0x5fc1b1850f02f6 0x22428a8177020a 0xb52035c07900ee 0x5f203bc2dd0022) (w 0x1ac28e807988e2 0x1ae0bb80890a1e 0x145a041c0ab06f1 0x224287806b00f2))) (q (q (w 0xdac004406b82ee 0x1ae098806a80f3 0x22605d858b0439 0x882035c06b0c09) (w 0x37a049c7530a12 0xc0414c41058086 0x5f61f2840082ef 0xff21f2c24d0a6d)) (q (w 0xa340ae454987c2 0x1ac62ad851a8d3f 0x9d613a819f04ed 0x4c183810100e5) (w 0x4e03f8085035a 0x132a080c31f0579 0x10241be427788fe 0x1bfe2ae85468d7f)))) (q (q (q (w 0x151a3c1c3c306f9 0x109c3734785891a 0x1ef61d1866c8f6f 0x146a398c02f0e61) (w 0x16400447bf8ab2 0xe3c18f82ba8f87 0x143c1b587c58722 0x1f1e1f386aa86d7)) (q (w 0x5723e4c0cf01dd 0x3c23e5c01d0852 0x1a7a3e6c0eb005a 0x1c1c0ae469f851e) (w 0x1c6638c86488f9f 0x10ba3e8c23b0cd9 0x1cea3e9c49102aa 0x1b422347d588fe))) (q (q (w 0x47c352406d888a 0x1a7e34f837c8faf 0x1f6606280cb0ae1 0xdd23cac4150f29) (w 0x1c1c3e547db86c6 0x1f7e14683748fbb 0x1dca3f0c35309d1 0x6c1bb4773849a)) (q (w 0x7f429747e386ea 0x372297c223043a 0xd4c20547e5813e 0x2e4147837c8fcf) (w 0xa9e15384448fd3 0x1fae1f983410819 0x35a3f6c1470f55 0x14441c840d786fe)))))))) (q (q (q (q (q (q (q (w 0x1fc60da815a8fdf 0xde233ec5110cf9 0xaac16d47f3851a 0x1fde1e7854c8feb) (w 0x1fe61c7831f0721 0x8723fdc50f071d 0xf3c34b47fd8452 0x200622f86f68fff)) (q (w 0x200e1bb82ff06f1 0x5840a081cf0325 0x20160ed827e82c3 0x145a403c55f0a35) (w 0x1bda404c50d08b2 0xf041be480b88a6 0xe2c01c838e901b 0x2046180849e901f))) (q (q (w 0x203a409c2b30719 0x130240ac50f06c6 0x112c2228171064a 0x20662af8516902f) (w 0xe3440b881b8a1e 0x143c15b844b006e 0x2076246842e902f 0x145a24ec49d02b5)) (q (w 0x19ac3c184fb084e 0x12342498298903f 0x208e1b187889043 0xd8c412c0b10d39) (w 0x20a61a182de904f 0xb6a415c5010a95 0x45c13e482d855e 0x20c6146837c905f)))) (q (q (q (w 0xd9c1bb4833816e 0x19f61b1867c906b 0x1ed2093c1270501 0x33c40947b5891a) (w 0x20de0dd84a09027 0x10c241cc3670fe5 0x14042a3483b882e 0x20f617b82fb06ea)) (q (w 0x203a41fc1b90941 0x118428e484186d2 0x20f617c883c9087 0x158a422c1dd0999) (w 0x2c434b48478a62 0x38436584029093 0x212e14682d48d97 0x2136152834308ce))) (q (q (w 0x9e225dc4bb09c1 0x4ac13e44e18256 0x16418d82d6909f 0xe2a428c0cf071a) (w 0x2dc34b42bb8576 0x215614687da90a7 0x10b242bc369071d 0x1fc421648598a0a)) (q (w 0xb7a3f8c5050862 0x29c41c485b86a6 0x217e1e1837490bb 0x2186008801b01d9) (w 0xa021fac2e507e9 0x4443b1486383c2 0x219e0d9815a90cb 0x1e2434c24d04f9))))) (q (q (q (q (w 0x14441c6838f056e 0x21ae0e384c080f3 0x21b60b681e50329 0x10e421e81c302cd) (w 0x68413487a08387 0xd041a582e88f43 0x168e2d1820690df 0xcee19d811d0801)) (q (w 0x1ad2340c3c10d01 0xf7c1c1487187da 0x21d608b827e90e7 0x3720a7c0bd029d) (w 0x4ac3e048778222 0x21ee064887090f3 0x1082396c72d06f5 0x19fc1c1487d88fa))) (q (q (w 0x21fe02480e08cff 0x87a440c3c310a5 0xd8c3f948838a12 0x1ee60b687b8910b) (w 0x1522090c12101c1 0xabc22541198232 0x14343dd488782de 0x1a9e11d86a68f77)) (q (w 0x222618481bb093d 0xdea445c3c90a95 0x25c137488d8a02 0xf0c41580d484df) (w 0x224618d8412911f 0x1b5a449c2ef0765 0xc3e3d1830f09da 0x20da44ac36301a9)))) (q (q (q (w 0xd8c3fd48378612 0x1b6286806c8ff7 0x1ee2436c45d10d9 0xeec2c7445d88ba) (w 0xdae003836a8b1f 0x112622484f90899 0x1be2226c3670f65 0x27404c46f98116)) (q (w 0x2ec334869a8133 0x2224085409d879e 0x59402081808f67 0x42400280f48f73) (w 0x1a6a002c75302ba 0x153a07ac529077e 0x1f7438f41098602 0x146c27d84fd0e66))) (q (q (w 0x104a0aec229016e 0x10a414c47dd86aa 0x9942a74429803a 0x1f3c38f4889892a) (w 0xa7c16047cf816e 0x22660948402912f 0x226e23f83af0a75 0xffa44ec47f0f49)) (q (w 0x4742d3489f821e 0x2244207411d8226 0x22861e4854c9123 0x228e01680310719) (w 0x1b6628882ab0db1 0xd461a8834905d1 0x2296064811701bd 0xbbe20082ef07f9)))))) (q (q (q (q (q (w 0x229e28785590a2d 0x164a3dfc50f0f7d 0x164e44985898b12 0x138a449c11f04f9) (w 0x59a454c1b50352 0x422455c1990af2 0x6e4085410985fe 0x1c0c22442ff8376)) (q (w 0x154418884c8915b 0x67c13544ad895a 0xadc225426b8336 0x12d2264c51102de) (w 0x2d41be44b58382 0x148c32e48af851e 0x22c60a381848cbb 0x9da15cc0310571))) (q (q (w 0xd8c15d4277894e 0x1a3a15dc50f102a 0xa6c3c74485890a 0x5760ae851e9167) (w 0x10ca45ac23b0e45 0x44413f48b7852e 0x22ee1e2840c9173 0x6e00d808d0011)) (q (w 0x1f8a046c36310bd 0x192245ec3c306c6 0xa7c38c46518ca2 0x80e10182808e33) (w 0x1e3a45fc5230a6d 0x4c414048c1853e 0x23160ee827a9187 0x1542463c3a507f5)))) (q (q (q (w 0xe022a8c3e30962 0xfa614f836107d2 0x1032464c0450add 0x76413d48cb86aa) (w 0x2336098886883b3 0xc4618883150581 0x184a18ac01101e1 0x13ac21d46138172)) (q (w 0xc4e189868e919f 0x234608b80c901b9 0x5a2244c4890a6d 0x5a60c08185037e) (w 0x219a0c0c2510911 0x12262198015802a 0x9560a182550415 0x10b2433c4ff0859))) (q (q (w 0x127a228c41708a2 0x42c2a6830905fe 0x534248842e91a7 0x9c0e1449188d2) (w 0x70e2778204804f 0x15fa41dc4571075 0x14e246ac23d0492 0x11d43f041c38386)) (q (w 0x20ee0a8883a91af 0x7ae0f281eb0341 0x9ea255c4ab0999 0x132a25ac553096a) (w 0x123443344af895e 0x222a265c78508d2 0x53438444cd8ab6 0x219e25c84468e13))))) (q (q (q (q (w 0x15741acc3590825 0x23662ae87849117 0x68238ec4a70e39 0x157c28f48db8936) (w 0x128246fc47311bb 0x88a470c42f0602 0x102a057c0af0b16 0xb8c17282fb07ee)) (q (w 0x12ba471c6e70a8e 0x156428f44af8f32 0x210e286884291cb 0x88c0fd814b0341) (w 0x23a62c588e7843a 0x12a241c4830909 0x1d04430404b825a 0x123c1458434890b))) (q (q (w 0x68438188668e83 0xb7c18c82bc90cf 0x13e421848eb85b6 0x23be236851c91db) (w 0x218a478c3df0c91 0x8ac46f4863825a 0x11cc230863c91e7 0x23de099876491eb)) (q (w 0x7a60f481e30341 0x145a47cc2690a95 0x119430648fb88be 0x11ac30448fd8c12) (w 0x51c21048ff8c06 0x4be097887e8843 0x10fe10586a7087d 0x16b2353c46b0a2d)))) (q (q (q (w 0x6c40ad45ad8ea6 0xa440ac84308ea7 0x240601b844a8523 0x1bc2024c0490241) (w 0x12540d046f18516 0xa9e25b82a69207 0x1532482c1230bb9 0x236a1dfc529077e)) (q (w 0xf442a348db8a56 0x10406f43d18932 0x24260988666920f 0x153a485c2fb0dcd) (w 0x236e134854b11b6 0x2352485c90b0a8d 0xf2446d490d83aa 0x244615a844a921f))) (q (q (w 0x1ac200bc0170ef5 0x119c3a046b18a1e 0xa9e22d82a68e83 0xf3c10e850906ed) (w 0x127a10ec2670176 0xa642a581b90d06 0xc0428f84270fc6 0xf0c2a384fb06ea)) (q (w 0x6e62ad851b09ee 0x240a22dc55b1001 0x9a42a5854f0a56 0x1a0e11585c084d3) (w 0x238a355c3ed0d55 0x155a3bdc529076e 0x4c42dd472f8e5e 0x17407449038256))))))) (q (q (q (q (q (q (w 0x14ac0da80049227 0x1a6c07a854f0a06 0x2282002c2670792 0xf243d9810b0b5a) (w 0x16002855d04ce 0x1e8207ac5591011 0x1bac473449f893e 0xfb439783808a07)) (q (w 0x16b615780088a9f 0x1a6e37587790341 0x12e443682b91159 0x51c21f42b9833e) (w 0x7e60fc8208887f 0x75e11e81d70ef9 0x3840eb80411191 0x4c40a381f90d72))) (q (q (w 0x75e486827e8083 0x1b9a104c55b0a2d 0x2a40c1472f8a52 0x1de625c84e68307) (w 0x1c443d0c01906f9 0xd8436b47b3852e 0xc3e187840090db 0x1b3a0ebc1d704f9)) (q (w 0xb22450c41708aa 0x54c38845218a42 0x93c2bf4153882e 0x15bc0eb48ad847e) (w 0x82c0d1828083af 0x23ec2f548c98492 0xf3c47c48e78a1a 0x111c19082e891f3)))) (q (q (q (w 0xdec38182930896 0x13dc280852b0a52 0x19aa225c457082e 0xf3c34e837d0eb6) (w 0x23ee0ed81848eb7 0xba2458c1dd1161 0x13c452490d8526 0x245630e85f5114b)) (q (w 0x5a248bc13104f9 0x160c1434169828e 0x241e06589068b07 0x1d72082c0cb0209) (w 0x61248cc55b1016 0xabc2cd41858406 0x117c16e82df06ee 0xd9c39880088407))) (q (q (w 0xddc1be80110a0a 0x80e286845f0406 0x61222fc0f51231 0x616027813103ba) (w 0x107a2cdc87b0b81 0x107e177840107b6 0x100248cc3ad0d1d 0xca401e491b8256)) (q (w 0x175a194c2b5089e 0x2476058886590ca 0x1d942d5491f8b36 0x3a4087813b0c1a) (w 0x1ea42a6476580c2 0x3a4174810f0602 0x240b780570652 0x13ec3c183c30eca))))) (q (q (q (q (w 0xd941b385050a02 0x8bc48f859b01aa 0x1d9609b88648653 0x166c194891d01d6) (w 0xd9c06b43298bf2 0x35e2cd891d01aa 0xbde17b831d05d1 0xe0c1ea87650819)) (q (w 0xe401b844f05ee 0xd7c282836501ae 0x247406a878309f6 0xca4060859b0786) (w 0x152a06bc6070bf2 0x43c13e823b0a42 0xc761a782e885ef 0x1a2c20988910b1e))) (q (q (w 0x1d94194c55d0786 0x1dc206bc59b01ae 0x1d9621f8595012e 0x51c2ca826f0415) (w 0x149e2c0852684df 0x35e2fc80d70c0d 0x14042cac29910bd 0x114c20988e3107a)) (q (w 0x156c22d80b501ce 0x117c0dc82090786 0x181c22fc0f50a1a 0x35e2cd837f01ae) (w 0x1fca3adc0b10eb5 0x1234146846710b2 0xeec1b283748ee3 0xd7c278872c90b3)))) (q (q (q (w 0x12540d584e48e5b 0x247612585d6892b 0xdd248fc49905d1 0x24862a387e302ee) (w 0x2482491c4710a2d 0x2432490c4f709f6 0x132e3c284cb0a52 0x16420aec22902b9)) (q (w 0x140423e837b0506 0x13cc43e86fe86f7 0xf0c3b2853f0a02 0xdec2a54591828e) (w 0x25c2c8823b0e56 0x16da1bdc3c3087e 0xca409d810f0312 0x17d405b888f0476))) (q (q (w 0x7ac25d81a08b23 0x123427f852b0e12 0x124c17441eb88d2 0xa6225dc58f0cd6) (w 0x8943c18509029e 0x163e1e18675016e 0x16561e187e30b29 0x113a0f5c1eb0995)) (q (w 0x5c625e8171056a 0x2fa15ac3410815 0xd2c20544bd8116 0x132e09187e48697) (w 0x165228cc1230a31 0x140442f47658a02 0x1cac2a581770fcb 0x21f610b80bd10bf)))))) (q (q (q (q (q (w 0x202492c37b0bd1 0x102c09e8011064e 0x224426b8177002e 0x12ec3358783068e) (w 0xf0c43e44bb8786 0x12ee44484ba89af 0xf0c485883d0ec9 0x242e27b820890fb)) (q (w 0x249e1e184650f0a 0x207e1e1881f01a9 0x1d2e294874b10b1 0x1cac2a584270fc9) (w 0xf0c2a5890b0786 0x1a6e444869a884f 0xeb619983ad0805 0x15d23f2c1d104fd))) (q (q (w 0x13447d45758b1a 0x151c04b888c809b 0x14941644889887e 0x8ec44945258b26) (w 0x79e0f381a08b27 0x16962dd81290b49 0x19223d3c7a70a95 0x23ee359888d89da)) (q (w 0xba2485c17105d1 0x17a2494c2d70552 0x24c085492b8dca 0x16241d940938f2e) (w 0x16261e788d28767 0x16223cbc0450e15 0xb7a469c0b1026a 0x2c41be492d88aa)))) (q (q (q (w 0x13c40138384925f 0x16f2013c649053e 0xe9c19b44f190f6 0x15f219bc40107fa) (w 0x13b41b085790aa2 0x22b2013c649004e 0x163413e827f0f36 0x1494177830f07b6)) (q (w 0xc3c20083fd05de 0xb7a187c531023e 0x13b6146806908de 0xc3a292c5050de1) (w 0x26c2b8430f87ce 0xa3416c45798142 0x16b416d464988de 0x54c034885d051a))) (q (q (w 0xba429287888b5b 0x13b442c82db0632 0x1de2292c28d00d2 0x166a34dc69b03ca) (w 0xf0c17b45ad8b5a 0x182217bc3290aba 0x181a3bcc5e906f6 0x1ea44474931861e)) (q (w 0x1ea62ae810f016e 0xb2616483ed1119 0x23ea446c12304f9 0x2dc3ae488f87da) (w 0x24d605a87f09267 0x24de16f803105a9 0x183217bc2f71261 0x232a17bc2f70d56))))) (q (q (q (q (w 0x7ac46c46ab8272 0x223c31741eb8786 0x7ae2ae81ea911f 0x182a0c5c18b05bd) (w 0xc3c06b42f785ee 0x118c443430f85ee 0xca2443c50509f6 0x1ea6498830f0f52)) (q (w 0x144c3d4847b0a9d 0x14141af84fb05ee 0x24c418783c30cea 0x1f9c15383f68f53) (w 0x882153c3c30aba 0x232e2a687758eea 0x232c2cf890b0dd5 0x1ea414482a71197))) (q (q (w 0x1404284850506ca 0x2dc33a878309f6 0xc3c1e182f706fe 0x8ec44642a79262) (w 0x170411985d70eee 0xa9c2ae809d0a26 0x1dde18789310786 0x15ba3d4c8b90b75)) (q (w 0x22e204cc0990e1a 0x16f42e685bb03ba 0xd7c282854e8e1b 0x11ec17b80d509f6) (w 0x11ee49887770a26 0xa9c23d80bb0e19 0x11ee43d8777061e 0x14141b282891195)))) (q (q (q (w 0x1e0c27d85010a12 0x1ea22a7c3c301aa 0x17340ee854f0176 0x25c468470d8b7a) (w 0xbdc3bb870d0a9e 0x24c423d82a7061e 0x15741a9869a854f 0xfb4108447b88c6)) (q (w 0x15c0768039089e 0x141414a800902da 0x11343c1850309f6 0xf0c11286750b1e) (w 0xc3c49882f70b82 0x2dc2e0416d854e 0x5b643d830f02da 0x75430180990afd))) (q (q (w 0x9fc06580c5049e 0x48c43b859d04fa 0x354443859e8133 0x1ab410c81928423) (w 0xb74224834110d6 0x11ec157816f00b6 0x84405580bd0012 0xa9c0b684630786)) (q (w 0x5b649882f7061e 0x1534108c42b0441 0xa5645285c6844b 0x89400481710dd5) (w 0xd9c1b28297121a 0x1e0c27d85010a12 0xf0c20b80b70cea 0xfb60ac88b6854f))))))))) (q (q (q (q (q (q (q (q (w 0xa9c27888a50b81 0xbdc0b68931061e 0x113c43d85c2889f 0x5b417b830f054e) (w 0x5bc48842a79262 0xd9c1b28009121a 0x105c06a878309f6 0x113e05b845702a6)) (q (w 0x1cc432d81c70325 0x175a231c7030342 0x8ec13385c1111a 0x7ec231800888f7) (w 0x892231c4fd03fa 0x113c1e1844b08f6 0x54441d84631262 0x115c0a98709061e))) (q (q (w 0xbdc0b68417054e 0x175c04c860c844b 0x89404b80bb0b82 0xa9c187844f03d6) (w 0x26617b816d1262 0x2443782af05a9 0xf0c34f88590156 0x126c18781591262)) (q (w 0xa3422a842d0b5a 0x5b420b80991142 0x23ec2f9409985ee 0xdfc2f785f10d6e) (w 0x7ae125889282db 0xf3c058872d0dad 0x51c14f81eb0bc6 0x18e42fa863f0c02)))) (q (q (q (w 0x89604c86310c3a 0xa9e48e884f0bad 0xa0c23e8889079e 0x183421187a50ab2) (w 0x10540a383df11f6 0x17e42f486030c12 0x89611286070c16 0xc3414083610915)) (q (w 0x23ea157c12b11e2 0xc3630682f787be 0x17f42fd86fd0bcd 0xccc013430f8b7e) (w 0x16f435b81310802 0xaba013c37f0be2 0xf2c2dd82e90496 0xa1444483cf0776))) (q (q (w 0x1e94211847d0506 0x14c42e48415028e 0xccc436857c850b 0x594200856b065e) (w 0x1d1c1ef809b0142 0x4c414f86091212 0x5a20b2c4c5050a 0x1ad4065856f0af6)) (q (w 0xf7c027809b0142 0x59431a85cb1212 0x6140204027804e 0xc3431a85cb0c7a) (w 0x17ba013c02702da 0x9e1128027052a 0x1942020c5590c1d 0x1b2431e40cb87be))))) (q (q (q (q (w 0x17c42e585590262 0x89404c80cb0c7e 0x224a013c607004e 0x2842b780cb91aa) (w 0x9a421f81bd0136 0x59628c85d9079e 0xf3c13481bd0195 0x27c04d85d90ade)) (q (w 0x235413e40cb8c2a 0x7e40e8856f02d3 0x59402280cb0efa 0x18542e18131028e) (w 0x18542e18131120e 0x32e3c9861a808b 0x170c30b85eb008a 0x1160138615044a))) (q (q (w 0x170c02285590195 0x9c30e86150bd6 0x89418782250132 0x15741bd8638804f) (w 0x32e2ae8778808b 0x14042ca82e307ed 0x21f43bd88e30816 0x230432141658786)) (q (w 0x5942ad863902db 0x9c065809906fe 0x249423c40cb8c16 0x185c2ad89210412) (w 0xf0c04c80cb0c3a 0x229436940cb804e 0x18042fd85e70372 0x9e04c80270196)))) (q (q (q (w 0x32e2fa815d0b79 0x17020c2c0990c1d 0x746013818502ba 0x744112c8a50bd1) (w 0xdda020c0990082 0x71427d86870a86 0x18ba0e8c0b70452 0x104186862b1182)) (q (w 0x173a020c6030c16 0x26402080270b22 0x26430e85f5114a 0x24cc45285ce850b) (w 0x26430e85f5050a 0x822142c0270082 0x135c490875d0976 0x27414281b902ba))) (q (q (w 0x9e02083c3004e 0x187431c816d0c7d 0x104013855b0aba 0xce448d40278132) (w 0x57609284008083 0x9f20b6c47d0ddd 0x16343f28285915a 0x1a94197833307b6)) (q (w 0x9a14ac5d70256 0xabe0c285591012 0xce40ee841d058d 0xc3e1d186f2858f) (w 0x175a1b0c75b0b35 0x17521bdc1dd09c2 0xdec2fd83f78dbe 0x1042e9437b8c1a)))))) (q (q (q (q (q (w 0xd841bd88e70be6 0xf7c0138185055e 0x17cc37d80ca8083 0x175a065c3df11ce) (w 0x186a1bdc6030dbe 0x104065837b052a 0x61415783610132 0x1dfa020c607004e)) (q (w 0x1ff428487331006 0x1c7a065c0b70446 0x19d41be85090f96 0x2dc06582650a86) (w 0x30435e80ea8197 0x99619c83df10e6 0x145403684a51089 0x14141af833904ca))) (q (q (w 0x16d42c988d284cb 0x209428082650676 0x742132c3df0162 0x1f5a065c2290196) (w 0x7ac2f041d18672 0x17fa0e8c1d10453 0x74613281d107ee 0x174c09a88f70b51)) (q (w 0x9942c9858884cb 0x174c05888250a02 0x7442f385f303d6 0x181c2cd80cb004e) (w 0x180c0c28041055e 0xdfc22f859a8083 0x592065c041004e 0x18020b2c04106fe)))) (q (q (q (w 0x2642fa8591008a 0x61648a85ce808b 0x10404c80cb008a 0x2640c2404582ca) (w 0x4442f141658196 0x9fc05b810f000a 0x1142ae864303ba 0x59404c80cb0bea)) (q (w 0x1041fc80d70082 0x45c4344005804e 0xd3426188a8804f 0x224a020c19b05c6) (w 0x7742f440458b42 0x35e23e83e48197 0x5961be893506e9 0x2d405388170011))) (q (q (w 0x182c1d18697082e 0x1d2432e866d0c0a 0x157c30687730c12 0x8ac2f486110c0e) (w 0x61636885a10a2a 0x1160c280450da1 0x18cc31d86990c3d 0x99627c86e883a3)) (q (w 0x3541d082370cc1 0x152c1db852906ca 0xa561db840f0a52 0xb8406180c70ae1) (w 0xcee1f982b4855f 0xa521b0c31905d1 0x9421e437b87e2 0x8e3ce80df0046))))) (q (q (q (q (w 0x224a012c4530861 0x35c21a40df849a 0x82c103814109de 0x128c27143b7849a) (w 0x10763b3866c87ef 0xb1a211c8030531 0xf141be42c7809e 0x104c07d885e887b)) (q (w 0xf0c3ae887d017e 0x28e1e280a2887f 0xdd2225c46b0dd1 0x77c267444f878a) (w 0x6a60d481ae88bf 0x83a0d7c2590cd9 0x12bc347420f84b2 0xec41d4824704b6))) (q (q (w 0x96e1eb83fa848f 0xfcc40743a98672 0x118e1f8880e8763 0xbec0ad800f05b1) (w 0xb66374842d036a 0x1c8a23dc0b506f1 0x148c39d84ad048e 0x144004424788fe)) (q (w 0x604d80008917 0x10a6401842906f1 0x62224dc6c10a7d 0x207c3ae41898266) (w 0xc043db8516895b 0xdf433584fb0a02 0x108c39944af86ee 0xccc1d584028847)))) (q (q (q (w 0x27c12c820a8977 0x138e00e87a089af 0x13be3f9828d0fe1 0x2d4007874509c5) (w 0xe161ee838489e3 0xd8c00e801906f1 0x13060cd84c08a07 0xe441cc831f1219)) (q (w 0x1e6288836300f2 0x144422283250715 0x15ac02187908717 0x5ce4808172888b) (w 0x145628882b10d89 0x5a041c3670105 0x38c08540178366 0xbb414340e3820e))) (q (q (w 0x49e1298126820f 0x11cc230836b087d 0x8c4116855b0eaa 0xfc442b4231917a) (w 0xd1c2af840a850f 0x9620b802485db 0xdda1b5c28f08f5 0x2c421e447b877a)) (q (w 0xd9c0558376887b 0x18c49682bc8a33 0x102418a40638006 0x184218ac7e306f2) (w 0x443b5453f8372 0x10f43e680f106ee 0x1c7a008c137078a 0x2416980950852))))))) (q (q (q (q (q (q (w 0x102407587cd01e2 0x1afa075c3770e66 0x1c1c38f87cd0f96 0x3ac28483670012) (w 0x13c4441831481d7 0x46c40240eb81d6 0xb8c17383d2862b 0x150e235884a89e3)) (q (w 0xe322a7c2931019 0x224420580e50632 0xa34225457b87e6 0x112e27d84f90d02) (w 0x15f606c86d30a35 0xd622c4c3c105d1 0x33400443598276 0x77443a458f819e))) (q (q (w 0x164e2ac89228b23 0xc722cec003017d 0x2a425e431d868e 0x22f411884ad087e) (w 0xc72118c6b10ab6 0xc76207841307e2 0xed418e84110b11 0x68c3d2431d863a)) (q (w 0x1a120d1c4810e86 0xe7c285441181ee 0xe3e045808f071e 0xe6c03c80950a15) (w 0xd8c1c7837706f2 0x114203cc4170a22 0x10c2b54095891e 0xcb410a4043808e)))) (q (q (q (w 0xb9c1f882ba887f 0xb9e1f385568577 0x114642a884d0e1d 0x1ca1fac2e307e9) (w 0xadc3f741b7836e 0x16c15486488903 0x16a605a87248ad7 0xdd414cc3f50531)) (q (w 0x2e433243f58fc6 0x1fec04580088b5b 0x1c2ce45b5902a 0xdd400d83a08b3b) (w 0x304376838c8037 0x16d434b45bd81ba 0x5f22dfc3630fc6 0x284000417d865e))) (q (q (w 0xc2e244830a8003 0xcbe2e2809f0bb5 0xae4171831907ed 0x141c04481e508ba) (w 0x1c6c239875700da 0x1912044c50d044e 0xf143ee42b983a2 0x2ac11043f78272)) (q (w 0x1226388800888bb 0x122624481590011 0x15322b9c3690ae5 0x46c2d845d58796) (w 0x243421645e7823a 0x4fe040813e8bd7 0xc2418182fd0615 0xef42ce42fd860e))))) (q (q (q (q (w 0xc0e1b2837906ea 0x24342f5849d0049 0x1b82183c453082e 0x7042638317072e) (w 0xbd413d85550aa6 0x934336852307ca 0x49e0ed81268613 0x76e144834d05bd)) (q (w 0x19da090c09f0241 0x19b429b84b505ea 0x148c29c83970a46 0xe5e3a6864f062e) (w 0x94413d81a70a6d 0x54e22b8152834f 0xd2a0e2c50f0389 0x156c40f427b8782))) (q (q (w 0x109e2ad84268697 0x12b21b4c36908c5 0xeec3a544638ab6 0xac6158838a893b) (w 0xe1205bc0b70845 0x26c0fc429d853a 0x24e05d809283f3 0x5407181b10215)) (q (w 0x20dc17f80e2802b 0x256145809481c7 0xcaa17fc6af0de9 0x66c39e4385868e) (w 0x108e2ae872a8717 0x206a256c0a91069 0x2c411644b588ca 0xee41a844c78372)))) (q (q (q (w 0xee609c83c90826 0x45c0e7808701c1 0xba41a8806f10ea 0xd8c1bb80970272) (w 0x188c41385cb0792 0x16f430c406f8132 0x10341968355022e 0x25c2e5806f07e2)) (q (w 0x2341bb88270506 0x4e404c862306c6 0xfcc206406f8792 0x156c31f806f0692) (w 0x1be09c83c90772 0x7a4029816b0325 0x151c13084c70856 0x24213890f093a))) (q (q (w 0x21f405c852910b2 0x222c25684af06a2 0x156c20983f7013a 0x1bc31180990c7e) (w 0x9f2037c3c90272 0x152c043c23b0236 0xf2444882e90a52 0x18fc2ad806f0b66)) (q (w 0x109a08dc6230132 0xd1c43e846301f6 0x101414a82e90682 0x18fc2ad883d0236) (w 0x133208dc6230132 0x46c20980fb0a42 0x26431f83c90ab6 0x23d428b411b8c46)))))) (q (q (q (q (q (w 0x13ec2628593000a 0x46c1bb84630696 0x188c04c863f0ab6 0x424046411b8792) (w 0x1bc2d980870236 0x172c060804a810f 0x18641b08137071a 0xfcc19d88910816)) (q (w 0xf241bd808705d2 0x12e08d806f0b66 0x21d42e588270235 0x12c2ae863d03c2) (w 0x17da025c06f0b66 0x41c161406f8132 0x66c2614087858a 0x1bd446b83250946))) (q (q (w 0x20243b08543031a 0x145c27d868106a6 0xf143f4410788e6 0x73e14187ec8237) (w 0x7861b283b50fbd 0x53e0a785090ce1 0x105c450828d05b1 0x2dc28487ce84c3)) (q (w 0x19d205bc71b0e4e 0x1fda16cc365076a 0x1a2428085090eea 0x2ec1e7826706ee) (w 0x79e0f681e6864b 0x1b3a0f6c06505bd 0xcee28287f1001e 0x15c2129c2531135)))) (q (q (q (w 0x1d9c3de4347820a 0x2b605689128693 0xd2645d83490819 0xfea130c45504c1) (w 0x219a198c33107ba 0xee620b852d0922 0xbbc20081a50625 0xb9c3cd86a90b32)) (q (w 0x69608f827f04fa 0xba2173c2f10e01 0xf1a178c3690762 0xd8c2ca43138aba) (w 0xec638e86b286d3 0xd8c06a88bd0d85 0xfde0678480878f 0xb521fdc3a30935))) (q (q (w 0xf1425644058552 0xa941f9832a8923 0x126e12c88be8657 0x1f9a24ec3630d01) (w 0x11f424d44af87e2 0x131e00680088937 0x188a177c2ef0765 0x26431043b38132)) (q (w 0x18440138682899b 0x17e422984170e12 0x92290c727044e 0x96229841711c2) (w 0xed41b286d506ed 0x93440585630282 0x184439382270bf2 0x14a406b85ea8a53))))) (q (q (q (q (w 0x89c2fc86110a46 0x61c22386bb0642 0x105c28684530e4e 0x1e448f85ea81af) (w 0x166c30284c90012 0x1aec223832101ae 0x114c20b850d030e 0x35e0a987270456)) (q (w 0x1a5c004808f0a15 0x166c30284c906c6 0x10bc012853d0a82 0x105c286815301ae) (w 0x1c9c115880b08a6 0x7d410240258a42 0x5041dc83650a16 0x134c25b842f0bd6))) (q (q (w 0x1844303824d00da 0x17e401285590abe 0x114c20b850d044e 0x181a012c7271016) (w 0x23e30885f901be 0x2c40718015085d 0x8b40c28137078a 0x105c04783f90abe)) (q (w 0x94393880b08a6 0x80443a86d2802b 0x942f4872703ba 0x17aa047c0150c1a) (w 0xe8c10c837706ca 0x134c25b83fd085e 0x181c1ef806d0262 0x804369808f0abe)))) (q (q (q (w 0x114c20b8605002a 0x120200ac80b0e4e 0xc1a036c2b702e6 0x1e4174890d0106) (w 0xd8c03682b10012 0x143420b8453004a 0x1b4281871080db 0x5600a8453082e)) (q (w 0x156430680251255 0x54405855b0c0e 0x15bc3f28168802b 0x1b62ad837a804b) (w 0x1e631785910b8d 0x374050809b068d 0x1702047c29d05c2 0x1b7430640d78882))) (q (q (w 0x16fa071c5c10262 0xd8c00a82bf07ea 0x18340718605061e 0x143423084410b82) (w 0x1a742eb40e38c0e 0x20420a9c097013e 0x5bc1df84490982 0x1be444980090476)) (q (w 0xba41dd8697097a 0x1fd416e828f0636 0x3040a980db007e 0xaac1b188230b2e) (w 0x542cd86050cfa 0x118422085c10262 0x89c2fc86070a1a 0x158c07186031086)))))))) (q (q (q (q (q (q (q (w 0x184206dc4610dee 0x1a0c2ad85f9004e 0x118442186f7044e 0x10842fc40db81b6) (w 0x20ba071c5e908fe 0x181405181538e9e 0x181c0b4c531044a 0x17a430480e3058e)) (q (w 0x4e445a809281c7 0xdf4141833d0b56 0x18242f480bb078a 0x1d3c3914093857e) (w 0xb1c30380930273 0x14c42f480150c12 0x36c07184eb045a 0x24e00a860d01b2))) (q (q (w 0x24c30188471001 0xd9443740e387f2 0x2ec1e283770406 0x181c11685230272) (w 0x14c4049860301c6 0x36c30680150c12 0x160419b409381b2 0x230c11f824f0fca)) (q (w 0xc9403585d707be 0x181c11681dd0262 0x183406d85e908b6 0x24c30880d9002a) (w 0x23410b810881c7 0x181c2ad846306d2 0x14116860500d6 0x5406d85e901c6)))) (q (q (q (w 0x24e049861101b2 0x1422d86e30c0d 0x18343b9861103ba 0x5430480db0bd2) (w 0xf1c270860681c7 0x175c1b181dd0902 0x18343b98611104e 0x224c30341398c12)) (q (w 0x247409c80cf078e 0x18440718605104e 0x24c2e086d30ee6 0x17a430680150c12) (w 0xe8c44f409381b6 0x16a405a87e301e2 0xce406780cd0012 0x1c6c301860d0c0e))) (q (q (w 0x1ec2071c3630126 0x9ca078c3630d86 0x12040788861016a 0x3c61b1871b002a) (w 0x181c07883e701c5 0x12143d840e38126 0xebc29a40f186f2 0x1a3405881470bae)) (q (w 0x3fc271413988fe 0x2dc38f87290166 0x1dcc12985f90bae 0x184409c80f10a12) (w 0x18240718605000a 0x181c06d85e9002a 0x16049871b0c1a 0x180c2f482c70c11))))) (q (q (q (q (w 0x1c6c30380050b82 0x5406d860d0126 0x1c6c0b48602800b 0x17a430687730bf2) (w 0x140dc861101b6 0x2ce00a86090126 0x2cc2e0868d01d5 0x147430887730bf2)) (q (w 0x24c00281b90a36 0x1434304860d0bd2 0x9ba002c0db002a 0x4ac32b409387f6) (w 0x2de2c5810a8167 0x116428688190c0d 0x1ac2e040db800a 0x36a035c605038a))) (q (q (w 0x1ac2fc40e381be 0xe943d1878080d7 0x4643f281810cb2 0x3ae098852307be) (w 0x1ac07586d30f75 0x36c002845901c6 0x35a035c0150c12 0x17a400284590a1a)) (q (w 0x1ebc00240d780d6 0x66c25c808881c7 0x21e42eb80bb11d2 0x17e4071860507be) (w 0x542988005119a 0x36c06b806b0bd2 0x89c06f85f8802b 0x36c03585e9002a)))) (q (q (q (w 0x5407a8610802b 0x7f422e4005800a 0x3a4056848a802b 0x60c05c800880d7) (w 0x209c2ee40898ffe 0x2e60738462815b 0x35e1e1887d0825 0xd9423d40b98172)) (q (w 0x38e1e785da81b7 0x3ae28483710421 0x1e2c05e84e31105 0x1fc0d6807281e3) (w 0x1f54308407f810a 0x3d61eb88c6810b 0x1c2a07fc0bb0bf1 0x304240410b808e))) (q (q (w 0x4e62b485828233 0x182a0b4c2270bf1 0x18341ea80050e42 0x1e24373416f8c22) (w 0x13ec1e181738fbe 0x180c23b851709ee 0x4f20b7c16f0ab6 0x1674080876100ce)) (q (w 0xddc2a5868b01f6 0x145c27b84fb0786 0x11cc4798005114e 0x1f82033c55f0cf2) (w 0x6160e3819b0946 0x139c17f818d10b5 0x614261418786a6 0x1a0402d8699030e)))))) (q (q (q (q (q (w 0x41c27d8101063e 0x1d6403385170eaa 0x5bc2af8473000a 0x1dbc16d40678c06) (w 0x1e3c14d85c100d2 0x182423b841508fe 0x40630180050c16 0x40422586830e2d)) (q (w 0x40626286030a62 0xa5413d82b505d1 0x41e308855b0786 0x40630180670202) (w 0x237a0b7c8f30c19 0x4040b785cd0d06 0x89c055875e8203 0xba41a0834882df))) (q (q (w 0x180c03383c1076a 0x5e40f98194830b 0xb341c581b100fe 0x241bc852f02de) (w 0x614113814f0d2a 0xf142988477000a 0xc8c30182a90682 0x1fe1e083b505d2)) (q (w 0x17e40a7c24d0cd9 0x180c03f84090cf2 0x218c2d5407f8746 0x1f44349416f8c1a) (w 0x240a785f9044e 0x11dc16e807700b6 0x7b400440778746 0xaa403f836706da)))) (q (q (q (w 0xed4174834100ee 0x1de30184770782 0xa340f0886f05bd 0x54e298815280ff) (w 0x1c5413b81611139 0x1fc304860d0c16 0x46c256800900b6 0x404002807702a6)) (q (w 0x107203bc60308ee 0x1f9c33c83a3078a 0x19c30180770abe 0x19e3018067020e) (w 0xd34145818b0e81 0x1fe1e787e880ef 0x4061dd82e50e5d 0x2142083c90d0fb5))) (q (q (w 0xf9c0d2411b854a 0x596146816482c3 0xbb2051c0a30bf1 0xd3c189417987e6) (w 0x61e1ee8586830b 0x62e12683af0391 0xff20c6c1fd0bf1 0x2ec05b41a5874a)) (q (w 0x2ee2498422816f 0x6b60c982190329 0x17e20d8c2630bf1 0x8040ff414b8296) (w 0x77610d85f8838b 0x17e20f6c21f0bf1 0x88c2fc41f38442 0x2fe10080be83eb))))) (q (q (q (q (w 0x17e2052c0a50bf1 0x85c2fc40ab8156 0x2f605e85f883fb 0x17e20fdc1fb0bf1) (w 0x97c2fc41ff84ba 0x5460a885f88407 0x17e20aac1550bf1 0x804116415982b2)) (q (w 0x85e100822e8423 0x57a0adc20102b5 0x804136415f8402 0x86e13385f88433) (w 0x17e210fc6750bf1 0x1cdc2fc42218e66 0x89639a85f88447 0x17e2113c76d0bf1))) (q (q (w 0x19c42fc422d889a 0x8fe34a85f8845f 0x17e2127c8330bf1 0x1c7c2fc42539102) (w 0x97e10087f084bb 0x17e20bfc17f0bf1 0x2742fc426390a6 0x99e100826a813b)) (q (w 0x17e2057c0af0bf1 0xa442fc421d843a 0x9b61f685f884d7 0x17e2139c2010979) (w 0x8043a942778a32 0x20e04185f884f7 0x17e2118c2010461 0x80417e428f8912)))) (q (q (q (w 0xa563e985f88523 0xc0a14ec2010615 0x8042ce42b18402 0xade16c85f8856b) (w 0xcea130c20104c1 0x220c2fc42c78402 0x5600a85f8859b 0x17e216cc20109dd)) (q (w 0x3c42fc40eb81d6 0x596100816481e3 0x17e205bc0b70bf1 0x7fc0f941ad835a) (w 0x14143f941ff83f6 0xb7c018823f051e 0x10ca100c08305aa 0xdf428280b504f6))) (q (q (w 0x1b6430540b586ea 0xd8c28a860a847f 0x9ec11f82e884f7 0xba211fc3630d02) (w 0x1f8c13983930036 0x6e24e836309ee 0x2040db801703b9 0x72c019823309ba)) (q (w 0x228c27e838d0ec2 0x5e1a982f1055a 0x344143879f0721 0x1ce417441b785e2) (w 0x4f20eec2ad0726 0xd4c3f3840d002e 0xd8c1ba87e3093a 0x103c1aa813c802f))))))) (q (q (q (q (q (q (w 0x20442a685610816 0x3ce079819d046e 0x66c0e380750279 0x21bc3f5832b097e) (w 0x5c07983a105d2 0x7741c4802d0066 0x1f8c1ba80bf0012 0xd8c0db84f70a1e)) (q (w 0x127411f843710aa 0xfc400d8856802f 0x9dc045839305d2 0x1e00b849d000e) (w 0x29c00480cf03b9 0x5ba00bc49d115e 0x11f4308854d0476 0x182430680290f2a))) (q (q (w 0x17041c486ab09ee 0xdd4141849d03ba 0x8fc00b800706c6 0xe14174401b90aa) (w 0xb7407c84d50742 0x6c1a987e7081a 0x7741c4802d0066 0x1c24e8363055a)) (q (w 0x1fa400484f7002e 0x6dc00b80070152 0xd8c00b80070152 0x1e1b18377093a) (w 0x184200bc2590391 0x6e2eb85c1041e 0xa0c00a81410f55 0x182430885230ada)))) (q (q (q (w 0xf141e183a30036 0x22c1bc8885019a 0xf041da82e90726 0x19b200ac363000e) (w 0xe8c00a86410ea2 0xba428a83c50786 0xd8c00383c1076a 0x18d43ea863c802b)) (q (w 0x1e54308401b8c82 0x131a03ac6090c1a 0x1fcc054c2d71146 0x2a2066c363051a) (w 0x33403a40a986e6 0x6c1b183790506 0xfcc28a80cd0152 0xd8c174886f0f3e))) (q (q (w 0xf041da83c30746 0x184200dc015000e 0x1d600383c30e9a 0xd8c054866f0011) (w 0xcc06840a9854a 0x5403a84a5070a 0x6c15283f30726 0xcc40980a88067)) (q (w 0xd4c00a800707e6 0xed41e082e90036 0x20840464007800e 0x560038423117a) (w 0x10b200dc4fd03d9 0xce145848f08ce 0xde400c81b502b5 0x13e427d88ed085a))))) (q (q (q (q (w 0x92c071862880eb 0x54421a40a9849a 0x1eb416f40cd88de 0x6c2be40d188ce) (w 0x13ec21440e38da2 0x151425040e381c6 0x3e605887f281e7 0x55c21981bb003d)) (q (w 0x17b40a7806e803f 0x1904279878c80df 0x5040e182050572 0x26436b84a10866) (w 0x2314312413d8836 0xf14319413d827a 0x26436b824d0b42 0x1bc1d1813d0152))) (q (q (w 0x53c323406f8746 0x7ac2f1413d8746 0x167c1e7863102af 0xd7c15f806f027a) (w 0x20c4171829b08ce 0x1b1c0048505003e 0xb7c23584550552 0x194c276828d05ae)) (q (w 0x7ca037c36310ba 0x1bc0ac826d01e6 0x1b1c0048831003e 0x141428482e30552) (w 0x194c16f846705ae 0x195a00fc28d10ba 0x40c2e9406f8e9e 0x3cc037860c81e7)))) (q (q (q (w 0xf2c0748611021e 0x13b4127868d079a 0xe41b282e908ce 0x11541b1801f057a) (w 0x194c14682d705be 0x6a409f406f90ba 0xc14074843302b6 0x18c1b783cd0782)) (q (w 0xd8c15e80350072 0xa3416b82df08aa 0xba403782910ca6 0x141442e8365003e) (w 0x32c306406389da 0x85c077810f0502 0x126415e80390b42 0x1bc031829d125e))) (q (q (w 0x119c22a801f05d2 0x13b416f82d708d6 0xd8c1b28505051a 0xf4a00fc85d0ca6) (w 0xf841ff406385f2 0x964059406f8226 0x32e09984028167 0x32e06582150b5d)) (q (w 0x18bc2d881df0e7d 0x32c079c5ef0c5a 0xd0c1a2831904c2 0xd8c1d182f905d2) (w 0xd9400f886f065a 0x197c27981628197 0x177412c8255040e 0x40e2f7862d0c5e)))))) (q (q (q (q (q (w 0x51427981630b45 0x4ce10582070286 0x120a09ec1d30955 0xba209fc53304b6) (w 0x1a3c2d382eb068a 0x4fc26780f503be 0x95c2ed864b027a 0xd7c0998259048a)) (q (w 0x177c2e985e1065a 0x100a07ac1030316 0xe9c48c41138226 0x4cc09e82430226) (w 0x179431982550c96 0x18a432285f70c82 0x119c22a802101ea 0x5944978009012e))) (q (q (w 0xa3406588af1062 0x21bc196836306be 0x32e42e8365003e 0x19ec16d82fb06c1) (w 0xd94282828d08de 0x3d600f885d0ca6 0x141416d86f106c1 0xbec05a85d48227)) (q (w 0xd9428082e90e1e 0x2d605a854c8287 0x16bc09481df04f1 0x13342f686250bb6) (w 0x19340c441298132 0x17d431885b70a02 0x2d41e783630252 0x117c2d740b58a02)))) (q (q (q (w 0x4a604c85ed0c4a 0x17d4321845f0b6d 0xd1405a847d0252 0x44c23584670286) (w 0x194c1b1828d0196 0xd9400f886f065a 0x3ca05ac0f510ba 0x18141d1832d042a)) (q (w 0xd1418c82db08aa 0x93c17c82e90686 0x7c43780f5016a 0xa341b283630ca6) (w 0x2a4099401f90ba 0x2641d985ed0c4a 0x2a617c835d09e2 0x18842ed818b0c51))) (q (q (w 0x4f409f84ce816b 0x169c198833f03be 0x9142ef85d30bc2 0x2262065c1c90316) (w 0x19142dc85e5067e 0x40c31940cb8196 0x1c3c05a80cb01e7 0xe8c05482d70552)) (q (w 0x21bc49440a98042 0x1f7c14681e10782 0xdac42e800900b2 0xd143c340cb803e) (w 0x40e087854881eb 0x10fc16b80350025 0x1c3c05a80f30206 0xe8c04b80a901ea))))) (q (q (q (q (w 0x20b2009c0590042 0xe64031402188aa 0x46c1c682d70e1e 0x2a602c80cf055a) (w 0x1ec0ca40138026 0x534039407b81de 0x8e40f4819300fa 0x86403d80e704ea)) (q (w 0x1ba41ce839b0a0e 0xe401d803506ba 0xb6c27882f900c6 0x4c237852509da) (w 0x16401087f30442 0xdac42e80090196 0xa3400f80f90fbe 0xd74351807a8027))) (q (q (w 0x13c417c80390076 0x11bc29284ed05b6 0x217400480cb00b2 0x7c07c87df06d6) (w 0x191a010c013051a 0xe631885e309ea 0x1bc2f140738d4e 0x1cc022806f8c62)) (q (w 0x159c039407b8c0a 0x1c3c132807b0e2e 0xe8c11082cf0632 0x217400480cb0152) (w 0x4c14680f906d6 0x7c3ef82f9065a 0xcb41d1806e80e7 0x16403982db08d6)))) (q (q (q (w 0x32c05480130c0a 0x1f7c1b5885d0012 0x1be146801f01f2 0x17d438780b30c8d) (w 0xaa431886430bc6 0x1bc16f82d708d6 0x16406580130042 0xa34110885d0012)) (q (w 0x7c3ef836b01f2 0x863e182de8027 0x1772037c11d0805 0xeec03781d1002e) (w 0xafc20d805905d2 0xe8c3f9809701f2 0xd4c3ef82f9065a 0x119c010834306ae))) (q (q (w 0x884009885d06d6 0xdac004828d003e 0x169a009c85d003e 0x174200bc5bb0e0a) (w 0x171a00fc5b90242 0x862ee85b10242 0x84c02cc5a50805 0xfc009801f0026)) (q (w 0xba41dd8021002e 0xbe41a983570686 0xb6c16a803f065a 0xe8c2338013051a) (w 0x18440c585d6802f 0xf4c1b287f3012e 0x26427882bd012a 0x7e1fc801706fe))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769943792292634630),(2,2040039),(3,15101255881),(8,1013411081765462164),(9,15369576601),(10,1139543211977138364),(11,72846230235973198606991413),(13,1112490274037334068),(15,40047638592050078546315688107343274037),(17,3800484196624749502471),(18,1955539536991328714756),(19,8389042201),(20,59380540940356),(25,1085493419445952713),(28,9298276029012974174261),(32,72846340956972236735357093),(33,1787969185918369801),(34,9482761497894420971673),(36,184663529318678545),(37,1139537164662710374),(38,40134926172177),(44,47153715423740624347201560),(49,9298167940976811319452),(51,136904298537032),(53,48362825751357528080531601),(54,1139547610023682263),(55,702640713217310800),(58,9113736533433304547381),(59,72846340952468637108084905),(60,1080987066072563753),(63,139101711081605),(65,13154541620),(66,138546049228892),(67,11953940559863398596612),(68,139102650605702),(70,139103322169540),(71,1967616587058224210081665622679574),(73,563005482785480745),(76,16979533911),(78,140754468184116),(81,123709487816756),(82,84122639949876),(85,10000425012),(86,9335061425821332537372),(87,6789185535630768283700),(91,8117351106738832638004),(92,5192923331459193766060065518198937),(93,1139543211977056444),(94,10000310324),(95,5756068780064155664437),(102,8707894637619649519668),(104,8892362087702929637512),(105,14362542231),(106,139103322128532),(107,77380587588826834209931424),(109,14698127508),(111,8389402677),(113,633900564860126732501604532276),(117,8744788131264694026292),(120,120958628175924),(122,7637857377802727260295),(126,328785314934104086),(127,10537312308),(128,1153060608935755995),(130,391853301903335431),(131,1031445275578392782),(132,1153060606586691772),(133,328791912003870725),(140,1040449725516537879),(142,85771571437601),(147,68722228437009),(151,436871705521192977),(156,3689754181594427990020),(164,8389091360),(165,95119098552372),(167,8389361717),(168,125905424130100),(169,10470006809),(170,125905692565556),(171,1116978477548707893),(173,774711505958502453),(174,436900846270390297),(175,1026915284114505781),(176,97),(180,136901614182452),(182,130299711848489),(184,9076838540037728886919),(185,77380587633869427217940681),(187,1067478469435760772),(188,9187564039927376830671),(190,53331616145440),(191,118210989957172),(192,68727664844845),(193,16979828883),(194,1139543211977195725),(195,436896997912944672),(197,563003283292266516),(198,12013690932),(204,217707194990636),(209,62129320009773),(210,563003286044237856),(211,8389607469),(214,70124191552762044386181172),(215,68725651185693),(216,103915459944500),(220,139104932864184),(226,102266595065909),(229,8892375589155761168519),(230,119860861976724),(231,887265758219247657),(235,4169202869032003354628),(236,7583793197),(237,1085495067304075400),(240,125909182669001),(243,132503634845841),(245,6509994013),(246,828760198978109492),(249,846774597487591476),(250,846777896022474804),(252,29139474259987),(253,12550823988),(254,103916265185332),(255,842263300809064500),(256,8560320688878599569460),(257,139100906020916),(260,1139547611433074913),(262,222657614962764),(264,101716101103669),(269,139100905775156),(270,139100570230836),(271,120960373170228),(272,115461875507252),(273,118210654576692),(274,1022418281489924148),(275,990876039654703156),(276,1080949679992873013),(278,125357748543540),(279,115462210887732),(280,5132066196407398642239043458498613),(291,68727060865053),(297,1139534415212519476),(302,828760198978150452),(303,70126147096801535897665589),(305,120960708714548),(307,103915594154037),(308,9445872508950931685533),(309,8560320698774203703348),(311,990847447385677865),(313,5756068781163868618805),(315,14765154356),(322,222104436080669),(330,8892375604550803234868),(332,8412724226537056411780),(339,10469777461),(343,3320765255821773955076),(344,986396080735313973),(346,702645114753835061),(347,123709756219444),(349,9187514500331408646344),(355,574473397017020715467392753717),(356,6912925769),(358,950360687451996212),(364,70126147051750145118994485),(368,224306412503116),(371,68727664648261),(375,307038449662306733038468595740),(376,9076811512392852275335),(379,508963389251969097),(388,8389443637),(390,1080920541928022089),(392,52232104517700),(394,335889),(398,1153054010859249824),(404,139104395993248),(407,7895909108658213396501),(421,1139547610292166804),(424,123709689569425),(428,9445818456959310045329),(445,1153060607929049303),(454,122060220711062),(455,74357276821027540949966995),(459,68726993764412),(468,4169401060405856100425),(470,436891499951816733),(472,62129319952454),(475,8560320682276428357652),(488,9445872513899338244253),(493,53332421115933),(498,68727664902197),(500,56630956449865),(507,1040449725516685447),(514,8560226112736668975239),(520,86321931657268),(527,14610258207223765532701),(530,901179),(531,1139547610292166844),(542,123708212748441),(545,60480052420678),(546,14647043574892045942788),(551,123709152592029),(552,1139543212245573833),(561,1139547611030364308),(584,15100780691),(586,77380587593335930254500013),(589,130300516933661),(591,626470203840285498540880658589),(598,14765236371),(599,77380144799410672321093833),(602,1121528813736173783),(605,563003284903239712),(613,29139004497942),(614,1139533865389334624),(616,436900845800652817),(619,562979092895604761),(632,1135030266232430748),(659,33854018585804027250196524),(671,136904298659964),(676,53332488675360),(679,125909182554260),(680,67077122302031),(693,8449545648294411444359),(695,222652312633348),(697,9335160511064878801074),(698,3320765255823988695072),(700,1842001386330562566),(701,77379554481079565893968025),(702,1153058410314539060),(703,222105241501740),(704,224854020571180),(706,3318085),(707,436900846203641888),(708,123709890969806),(710,222657145061452),(711,118207768879236),(712,7583637529),(716,770107),(720,138548934582325),(721,18135842856281024290144260),(726,10537312390),(730,1121518367435563140),(735,136904097628375),(755,123155772473377),(777,125908846616709),(807,1024094),(810,108313439240333),(811,62126433837088),(814,8389533799),(817,66498963579883003948712076),(818,86321663099012),(819,328785314934104084),(820,16846127252),(821,1153060608667254932),(822,8389361724),(825,1153060609405583580),(831,60479448473622),(836,112713432014996),(838,10268876852),(839,3320765255823988736044),(840,140754200223928),(843,14765711508),(844,1085493419378811016),(846,139102315061396),(848,101715093651496),(852,794715),(856,1139547610023649464),(860,454896551270359060),(867,10268876934),(869,574464933982412659306904363028),(870,135254830145686),(872,136901614051380),(873,136901613223960),(877,508960090515644448),(882,7584096297),(889,508960090381426713),(894,436896997510029337),(895,9335178533710866424028),(903,16980353230),(905,135254360244374),(908,463922444504735782),(912,68727060881502),(917,1153060608667295932),(928,1085493418036633764),(932,1024087),(934,1024110),(935,16912711741),(938,140754200363223),(939,136904768676024),(940,1121528813467541688),(945,3557031965),(946,9335183030162929844424),(948,9445818456959444811983),(952,1139543212245459092),(953,563012082606710825),(961,139103322013844),(962,9445872513900143747292),(971,238713322386694149),(972,8187682863),(979,1153060607593316540),(985,1044961022799741061),(986,9445872508951535780027),(988,463893304023654407),(990,14832083004),(991,1139547611097391288),(992,563003286043754525),(994,74357424376962982666748038),(995,7584145505),(996,7932928701997742358663),(1004,1842020078028251140),(1005,14765711556),(1009,14765670533),(1010,3154452512),(1012,120959769223301),(1014,463926291520200745),(1017,125908175888532),(1019,1139548160517439645),(1020,1108003719927685270),(1025,14094540948),(1027,1121531563320549560),(1032,1080994217999245484),(1037,1121528813937500375),(1038,9335137996365948010660),(1041,139102650998985),(1042,139102315061401),(1043,139102650605721),(1044,8892375592454497796232),(1045,1153060607593439420),(1047,491545),(1052,125907571474579),(1054,140754468610253),(1055,1135039063399170237),(1056,1108007568822427783),(1060,120960708747417),(1062,1085493418707771593),(1063,6510051357),(1066,125908847091913),(1068,16980336836),(1074,1278005),(1079,123709689569481),(1080,712726),(1082,393241),(1083,15944596504596),(1085,712729),(1087,184665178586120209),(1090,125908511432852),(1095,8855446018328407760969),(1096,1153045214430617760),(1097,794684),(1098,139103322169492),(1099,463918595744276548),(1104,127008962584740),(1106,47833655091225),(1107,1139547611097530583),(1109,2140029502325107515398),(1110,222105442828317),(1111,120959769190533),(1112,508962286787174408),(1113,109408991109221),(1118,139103322169477),(1124,29140078297108),(1127,67627347927078),(1130,222105442885678),(1133,9445872502353861918877),(1134,1121528813937500344),(1138,1139547611097530552),(1141,70126184003803232857030790),(1142,1112516666678870180),(1143,1121531562514907305),(1148,1153060609606402205),(1150,136904834941028),(1151,136904834842696),(1153,85772108308513),(1154,1008892084880678937),(1158,125908712800453),(1159,9445872502354197463197),(1163,6510051353),(1165,53332622835741),(1169,1153058410315260105),(1171,9445872513350387933409),(1179,1044949476249731207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691743,get4 s2691743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa3438783b70bc9 0x221404b884d08ce 0x1ce04b818a8043 0x174403dc1250d95) (w 0x25c010807308a2 0x119c009828d110a 0x1ec2e240218746 0x7c010832f0bb6)) (q (w 0xe8c2338013051a 0x861e184cc803f 0x2284039c14109ad 0x17742e384f1057a) (w 0x8400b80130c66 0x45c070407b803e 0x2441c8097007e 0x1fca03ec07b0d32))) (q (q (w 0xa34032800d058e 0x174404b83b6812b 0x254004807d1072 0xa34010807b0d32) (w 0x8600f84670026 0x1b3427c849b0859 0x1cc3a0407b851a 0x1ec039c39907a6)) (q (w 0x2214233809504e6 0x171c2ee84510c66 0x7c01080070026 0x2214045807a80fb) (w 0x6424d843480f7 0x18c1cc807b0012 0x18cc2ee807d05be 0x84442800708a2)))) (q (q (q (w 0x7e233828d003e 0x10d426c87550071 0xa34006801905be 0x36003888508ce) (w 0x221400685b50071 0x1144039400d800e 0x1dc0ad4019800e 0x1d04233851d0082)) (q (w 0x191c00c85e28043 0xb7c00780210b9e 0xe1c1e980630e82 0xaac228800d0732) (w 0x119c009828d000e 0x173a006c01f002e 0x7c313801310f6 0x1d4491400f801a))) (q (q (w 0xa3415f80670abe 0x156426f401988ce 0xc8400c84f1091a 0x1447582bd05a2) (w 0xa3400b800d001e 0x1a641e9400d88ce 0xb64282805b0066 0xad415887f30ee2)) (q (w 0x4c146800d0006 0x1ecc05f400d88ce 0xdd41be850506ce 0x119c009828d001a) (w 0x16c41482e8801b 0xd9412f80090066 0xdd430984ad0a0a 0x3e0068467051a))))) (q (q (q (q (w 0x97c00483430ad5 0x119c146836705d2 0xba41a18404802f 0x5c33287f28033) (w 0x3c1e683bd0032 0x5e1468467001a 0xef400b809501a1 0x119c146800d001e)) (q (w 0x641358008801b 0x1a243f980db0a0a 0x34041846701fe 0x20c004400f851a) (w 0x24da00bc28d001a 0x8ba00cc019069a 0x5a00fc26b0a0a 0x3400f828d0032))) (q (q (w 0x1642e3401788ce 0x16c402485ee8033 0xcb400c806f0bba 0x25c0f0800f0026) (w 0x24dc1ab83a30fe6 0x20c233801f0012 0xd94146800d06ea 0x3243024021802e)) (q (w 0x33426d81ac8067 0x24dc018803b0042 0x1fcc041801f0012 0x119c006801706ca) (w 0x4742d84021851a 0xcb400c80e1022a 0x4c01082db007e 0x1fcc04b81e1001e)))) (q (q (q (w 0xd5c1b283750746 0x7c00b8009126e 0xa34233800d0106 0x3e1b282e8801b) (w 0x2200bc05501e9 0x66442817f0156 0x12a415184430701 0x129c33f401f87ba)) (q (w 0x5540f9402187be 0x1061ec81a48073 0x12619480e701a9 0xb82015c02b1155) (w 0x233a02ac3eb07de 0xaea02cc799037e 0xcc06e4063800a 0x152c084876480cf))) (q (q (w 0x92037c3c30f4e 0x17a2012c7b90f2e 0x5442f44073832e 0x2940c681ec80eb) (w 0x1ee47785e880ef 0x182a02bc0570bd1 0x4c301407d85ee 0x2c400840838c12)) (q (w 0x22e18b85268023 0x25648189050b8d 0xa624382e70051 0x17a204cc0990c09) (w 0x1430540a588ea 0x246048838e8153 0x1aa02cc1c100b1 0x2e40dc406b826a)))))) (q (q (q (q (q (w 0x2d600382308167 0x17a2011c4150045 0x32e28f80b98456 0x17a2066c4730bd1) (w 0x11b42f440d18296 0x3be23b85e881b7 0x17a2079c4690bd1 0x11bc2f440f588ae)) (q (w 0x40e0f785e881f3 0x17a2084c1e50bd1 0x1a42f4411383c6 0x18603085e880d3) (w 0x17a202fc05f0bd1 0x16c2f4405380a6 0x4560b585e880b7 0x17a2032c0650bd1))) (q (q (w 0x6442f4411b82d2 0x4860c785e8823b 0x5d2094c1930bd1 0x5ec0ad413382f6) (w 0x4f60bd81f0826b 0x11e209fc17b0465 0x5ec108414182f6 0x143c05c851c8287)) (q (w 0x2e406688dc828b 0x4b6096827c8297 0x960a381f90049 0x53603480a505b9) (w 0x2640a8c7490c21 0x7620acc37f02ab 0x36c0a2415b8492 0x58e077851c828b)))) (q (q (q (w 0xb438941658172 0xa5c1114169855a 0x2b6056863282d7 0x15f434680e30a3d) (w 0x22cc38940e38da2 0x6cc0af416f8a1e 0xd401d81290102 0xc1ab81cb0206)) (q (w 0x1efc0a180cc8007 0xd8c3e24035914e 0xb401887128077 0x63403a81ec805b) (w 0x18b2018c6a1045a 0x12cc3a64081911e 0x68406880728207 0x1da2017c115005e))) (q (q (w 0x4f427240d187e6 0x4d209ec4c3092a 0xbc08e401d803a 0xd3c24b84e4805f) (w 0x1860308008823b 0x4c42e0413580ae 0xbc030807282eb 0x104405781ff0212)) (q (w 0x1d4350807701e6 0x186180883e805f 0x2201cc1b10071 0x168a029c05300be) (w 0x30c023856f11aa 0x232406e80e1018e 0x37406181d680bf 0x37407080c7008e))))) (q (q (q (q (w 0x2be3b185d680e7 0x15d2061c5d70246 0x12ec020814902fa 0xd8c34688028083) (w 0x93412580ac818f 0x29403481da815b 0x180c0b285c080d3 0xf8c2588556814b)) (q (w 0x596066875481bb 0x180a0bdc60f0ab2 0x170409883d50db6 0x67c24f417d904e) (w 0xba42b981c5033a 0xab420c82dd0636 0x5f4411885501de 0x224256802d0c1a))) (q (q (w 0x5ec28780050b7e 0x55c016c3a30c1e 0xba420c80908113 0x1fe441188550123) (w 0x9cc15a80bf0076 0x58c14c415786c6 0x1f8c0ab81450172 0xd8c2df87db0d2e)) (q (w 0xb404480050a1e 0x10ba016c3f90746 0x37c308408981ea 0xbba016c02d02f7) (w 0xf9c09880dd0d52 0x5f6054860e81bb 0x209c37280dd0b99 0x8a20bfc61101ee)))) (q (q (q (w 0x37c016817f0dca 0x74216417f82fa 0x763c284ff103a 0x17420c4c1cf0fb5) (w 0x5fc07b803501ba 0x37606f860f02fa 0x3720c5c465114d 0x55a06ec3a31092)) (q (w 0x141b186970fc6 0x9cc01d41578a1e 0x1a5c3f1800d056a 0x140ab863b06c6) (w 0x23f445341578a1e 0x1143aa418d898a 0x18ec23280458eae 0xe8c0c48157031a))) (q (q (w 0x183c06f802d01ba 0x72016c17f02fa 0x762ac8465091a 0x225418e80fb0029) (w 0x66c00e81890c56 0x18b200ec55904d2 0x740b2404b8096 0x76002804b0ab2)) (q (w 0x1e2025c1430d21 0x12e424804b0ab6 0x143c06d82090c0d 0x1e405a860680f3) (w 0x74025884900f3 0x171a00ec02d0746 0x1722025c24d105e 0x93402584b5105e))))))) (q (q (q (q (q (q (w 0x93434b80970d72 0x157c25780628097 0x33440d860681bb 0x1732025c8490096) (w 0x20bc2e54157905e 0xf5412681570e42 0x12c30880050b7e 0xe8c00e88490c22)) (q (w 0xa24048401d805a 0x2fc01d87f910aa 0x1a5c3f182b504e6 0x143c00283630fb6) (w 0x130c0f3811c8077 0x99c09e852b0342 0x124c1a780bb0dfe 0x156c002817905d2))) (q (q (w 0xe8c01d404b80da 0x229c022403b803a 0x44432b862f08ca 0x1431687ed0c56) (w 0x11614180ad0bba 0x18ac002816f0c59 0x1474066862f028a 0x163c022850f0172)) (q (w 0x1161b187db0fc6 0x1f6c003890d0165 0x1ac42ad857b00da 0x9f2025c04b00db) (w 0xba41a78413021e 0x2460bc855f01ba 0xa0c48687ed0c6d 0x16fc3ed83f307e2)))) (q (q (q (w 0x18d2056c0910cba 0x1dcc1f983f1121a 0x2b431e85bf0fb6 0x12c30885a10122) (w 0x1f22025c045000a 0x29c0048407026a 0x16fc34b87e30a36 0x12c05c850f06c6)) (q (w 0xe8c00e803b008a 0x3ec18e401d805a 0xb644a80150aba 0xba200ec01d0c1d) (w 0x15740c2837b01a2 0xfc41f981068077 0xee1e1803b008b 0x12e126801d0cd9))) (q (q (w 0x1bca048c0db0a2d 0x180c2e0860d003a 0x2b6372861a814f 0x1e605380790c1d) (w 0x1e4059c14f0c21 0x16443174079803a 0xf0c02285b48177 0x2ec06a80bf917a)) (q (w 0x162402240bb86c6 0x12c30840d187e6 0x1e430780a70176 0x18bc458862a8097) (w 0x82405940bb809e 0x7402581410176 0x1403c80a70a1e 0x6bc308404b8c1e))))) (q (q (q (q (w 0x16fc1e283c30b76 0x21205dc5c701a2 0x18c05d85c9016a 0x7402585cd0b8e) (w 0x170a025c60f014e 0x1e4025861b0b22 0x1e60f585de8097 0x21600480cf0ff1)) (q (w 0x181c00287c70c15 0x2cc1e1806c814f 0x74307804b014e 0x29c307404b8c1a) (w 0x12e306804b000e 0x12a036c0070c0d 0x74059860f006a 0xd63fc81cc803b))) (q (q (w 0x5ec1b18825054d 0x3940738034814f 0x18c2af831d100e 0x29c30383630a1e) (w 0xd4053806c806b 0x76307804b003a 0x107a01ac4170111 0x4c41ef80e10086)) (q (w 0x12e26580c5013e 0xb84047810b0fb1 0x148c2a485510756 0x15e433340638262) (w 0x10041f4833305c2 0x4c40c383df020a 0x226126812c80db 0x17842ef82f70bb1)))) (q (q (q (w 0x13dc27d8172811f 0x3bc065409f8a2e 0x2ce1538606814f 0xce00e80330995) (w 0x2d60dc80b90b81 0xba41cf816d0a8d 0x103c448832d107a 0x118c0a180e70826)) (q (w 0x2d42ad83c30372 0x2cc3a4860f0c22 0x183400e80330c0a 0x2ce077809e8067) (w 0xba2019c0330bad 0x209200bc859002e 0x44c09440b589f6 0x8205cc0db11b6))) (q (q (w 0x7430286070192 0x292010c60f0152 0x2a417b85c1016a 0x181c30780330c0a) (w 0x29a052c01d0042 0x187a053c5d10ac6 0x47c1f080a70db6 0x18140108607014a)) (q (w 0x181a010c01d0c1e 0x8630680210dca 0x29603780fb01ad 0xd6c21580530171) (w 0x224420983d1089e 0x45427b84fb0ce6 0x109c487809101f6 0x156c1e480b3014a)))))) (q (q (q (q (q (w 0x14e23185ad0306 0x118c02980b10285 0x183c01086110372 0x16c00440218066) (w 0x74302403380ca 0x19604185c080a7 0x86010874900a5 0x19a048c65d0c15)) (q (w 0x19e3038131003a 0x42bb81670e31 0xf3c13481bd00ce 0x84082804b0bae) (w 0x183c09880050c16 0x6029860707be 0x42408a815f0251 0x23e401980090336))) (q (q (w 0x2bc006807f0306 0x4301892309ee 0x181c0988021019a 0x16aa000c6110c1e) (w 0xcc00480030112 0x180c00687e9095a 0x6942eb83a300c6 0xe1ef87c10a92)) (q (w 0x182c0298021019a 0x43078131000a 0x8ec41740018c0e 0x145c27b83c30a96) (w 0x544010860f019a 0x181a000c0530002 0x157c30880cd0006 0x14c01080010ab2)))) (q (q (q (w 0x181a001c17d0c1e 0x42af80030262 0x182a000c60f0042 0x14fc303400380da) (w 0x50c00280030e92 0x183c02980d90002 0x3401286088007 0x5f401081310c06)) (q (w 0x180a012c0010006 0xc01286070eb2 0x8406c80010286 0x32c2e040018c1e) (w 0x183c01080cd0002 0xc2ac817a8007 0x20aa001c60f0042 0x8ec34e8559079e))) (q (q (w 0x37c44980b10c82 0x183c00285cb00f2 0x1812012c0010042 0x96012801d0592) (w 0x8ec1e7882b1049 0x15640f588930bae 0x147a019c60f0042 0x174423885590286)) (q (w 0x183c01080010b86 0x184401280030066 0x93404980648067 0xc00080250066) (w 0x840a585c08007 0x9630780010c0e 0x1722019c55f124d 0x1bc11d800104de))))) (q (q (q (q (w 0x842af83c30066 0x132025c60f057e 0xd642d58609028e 0x18441e180330096) (w 0x181c30780210abe 0xc01286050e92 0x1240a84025803a 0x180c3ac892309f6)) (q (w 0x157c30280250b82 0x7400080030c0e 0x662000c0210c1e 0x754050809b088a) (w 0x9fc039815b047a 0x5842e3400384fa 0x861d283a8803b 0x1842012c5110c15))) (q (q (w 0x45c0014033912a 0x166408682348007 0x126291824503ee 0xae21c802b0875) (w 0x17a001c0030c19 0x12e08b887500b2 0x181a001c0030b81 0xb4061404d82c2)) (q (w 0xc02686050c22 0x12c001c30910f6 0xa840118086805b 0x6642c2856f0086) (w 0x16413f40238afe 0x45c417823d0046 0x20ba011c09b0142 0xc01680230492)))) (q (q (q (w 0x8e04c86108007 0xf6c10685870b19 0x1702016c12b075a 0xbcc29d40038006) (w 0x10e19983ab0582 0x180a025c7f90e1d 0x40118607000e 0x1d24029c00302c2)) (q (w 0x9e013805280b3 0xc01380070b85 0x9c2e28027003a 0x1b1c019400380b2) (w 0xc24001836307ee 0x76303860b0c0a 0x630281550001 0x15402481a70b01))) (q (q (w 0x193c126852304fa 0x9341f2866d05ea 0xdfc00e85230206 0x209c432401d8002) (w 0xc0b0801d0c22 0x22b442740018002 0x4ac04187e5005a 0xe30888270bae)) (q (w 0x1a84018801b0109 0xd8c009868d00ea 0x181a00ec00102d6 0x74129841b0006) (w 0x430882630e1e 0x410d87f68007 0xc60018022804f 0x183c000855901c5)))))))) (q (q (q (q (q (q (w 0x246c2f140338026 0x190c2b28339013a 0xf7c1fc80130c3a 0x1832009c0010066) (w 0x4c002808300fa 0x4e302841b0066 0x4c303834b0c1d 0xc01880010d1a)) (q (w 0x16c16d40038c22 0xa3400c80f9055a 0xc2e040138002 0x159404e85dc8063) (w 0xec02640338002 0x75401682848093 0x159404e827f0bae 0x430683f902ea))) (q (q (w 0xcd41ca82ae80a7 0xec4160890d0622 0x94023829b0566 0x30417880e1071a) (w 0xa4c43b80090246 0x2ac02285d70506 0xf0c051808d012e 0x14c3038895117a)) (q (w 0x430683630a26 0x4c0248603004b 0x8c01886110006 0x16c42f3887e8027) (w 0x6404b80ff002e 0x1c4428823051a 0x106c03240458002 0x11409785aa808f)))) (q (q (q (w 0xa3400c8097002e 0x180c00088851046 0x5e3088013008e 0x1f9401688ad122d) (w 0x8742eb402d8262 0x144c0168001027e 0x184400980170062 0xec30340138006)) (q (w 0xca009c6110026 0xb600080f70146 0x5c01880030049 0x4e01180130c22) (w 0x5e000811b00f5 0xab4235816905b5 0x4287828d0032 0x183c28780168033))) (q (q (w 0x2fc44a40178026 0x173437285c70047 0x4c00185cf0316 0x183a012c0170c22) (w 0x6405640138026 0x12c34b40198316 0x38407e80970182 0x143c0988019009e)) (q (w 0x8c303401986c6 0x184401280130032 0x3ac1be4017802e 0x3fc10d869d004e) (w 0x3fc3348001079e 0x239200cc001079e 0x8e00080db0236 0xd2c0dc81fd084d))))) (q (q (q (q (w 0x23b40b140258002 0x36c08d8075051a 0x1b6c31e40278002 0xf7c0478125061a) (w 0x87401386030c0e 0xc4002811b0046 0x4c01280170c0a 0x1ed2011c0010c22)) (q (w 0x13a2013c0010406 0x10042d5832d03ce 0x9c30383df09a2 0x119404e80950c06) (w 0x94246800d0ab2 0x5742eb400d8002 0xa341008019065a 0x23fc1ef80010c06))) (q (q (w 0x6601286070836 0x3400c86fd0101 0xc400280030046 0x4c01280170c0a) (w 0xe6442040038c22 0x6c03b82e90012 0x1a8400e826302d6 0x31c00080750d1a)) (q (w 0xa54138400d8002 0x4e00080f3005e 0x15c090803701d9 0x9c414b81ab0012) (w 0x4403b822103f6 0x1a840fa82cd03da 0x1d400185310d1a 0x18421840118002)))) (q (q (q (w 0xc29880f5006a 0x170200bc00100ea 0x2c09c400d801a 0xa7c16288970086) (w 0x182c19c801f0042 0x8ec00980170c1a 0x7d4112860703f6 0x1a34350801104ba)) (q (w 0x1d400185310836 0x181402385c10002 0x1d3c3de400b801a 0x429885c1043e) (w 0xc02680a3001b 0x46000860506c6 0x2c303811f0081 0x4e001841b00ca))) (q (q (w 0x2dc14f81710c15 0x1ac01f86550586 0x13ec141868d01d2 0x103200bc0010a0a) (w 0x198c1ea807106a2 0xe400b80c10706 0x87c113850906be 0x10f41e28491052e)) (q (w 0x1a342a782e9026e 0x89a00bc001056e 0xc028805d0f7a 0x30443840198002) (w 0x16ac09d801901d2 0x5c2eb874f024e 0x1704032868d0026 0x2c00185310836)))))) (q (q (q (q (q (w 0x54a005c0010022 0x2c02686050146 0x2c43d80010006 0x2e45286028007) (w 0x7f2008c0010155 0x405e40138002 0x66000821e802f 0x1b4a00dc0010d19)) (q (w 0x4051401d8002 0x860008276803f 0x3c2011c00104a5 0x408d40258002) (w 0xbe00086a0804f 0x22a000c00101c5 0x193c3a6824104a2 0x9c3584031872e))) (q (q (w 0x4400b80088067 0x3c15480088023 0x22bc0a680190042 0xc304400980d2) (w 0x9c066851e801f 0x181401185c0802f 0xd8c00640198c22 0x64302801f0c0a)) (q (w 0xa4347400d809a 0x1e6418b83eb0062 0x52413f874d0c9e 0x6600785230302) (w 0x1842003c0070281 0x134417823b002a 0x45c00c4015801a 0x1834302800d002a)))) (q (q (q (w 0x6600f804c802b 0x6600c874f04f9 0x5200bc55f002d 0xd4c004402182b2) (w 0x1e0c335802502ee 0x6c017855d0786 0x173c02681510006 0x52004c0150042)) (q (w 0x26004801b90f6 0xf0c1ac83150b6d 0x173c0a8804d0aba 0x6c0108009002a) (w 0x5e02680170013 0x134004801d0eb1 0x6c00085c08037 0x602680090abe))) (q (q (w 0x3541e180130a95 0x248c27b84fb02a2 0x242af80150eb2 0x5c00a800b009a) (w 0x21d2000c60d0002 0x68c212802b03aa 0x400684a7082a 0x4408c88768013)) (q (w 0x22541b185d7012e 0x131402683f9005a 0x1844004860b0002 0x42c8800d001e) (w 0x7c2eb4009801a 0x40268609048e 0x822004c0090006 0x13143088033000e))))) (q (q (q (w 0x13428780050002 0x14c400c40078006 0x240068007022e 0x260ac80078c0a) (w 0x183a005c1b90c1d 0x1340058009004e 0x1d24003400d8012 0x183a006c00d0c22)) (q (w 0x244308400f8012 0x3c002801d0372 0xf2007c001009a 0x66c193813301a6) (w 0x102c17482cb05a6 0x21bc144809f1022 0x404037872b0f4e 0x118c2ad80130022))) (q (w 0x4262813f000a 0x1341e1800706fe 0x134004800b0006 0x54400780d9001a) (w 0xe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h122 h127 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2691743 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1288,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4047⟩,⟨Z402,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2766,Z402⟩,⟨Z715,(R u101 Z1937 101),(R u121 Z2940 121),Z715⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R Z1339 u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4124⟩,⟨Z473,Z1775,(R Z2803 u117 117),Z473⟩,⟨Z788,(R u101 Z1996 101),Z3105,Z788⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2325,Z3866,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z149,(R u32 Z1504 32),Z2636,Z4152⟩,⟨Z512,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127),Z512⟩,⟨Z883,Z2042,Z3198,Z883⟩,⟨(R u21 Z1133 21),(R u106 Z2366 106),(R (R Z3924 u27 27) u91 91),(R u21 Z1133 21)⟩⟩,⟨⟨Z181,Z1536,Z2682,Z181⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2907,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u57 Z2076 57),(R (R Z3312 u96 96) u127 127),Z936⟩,⟨(R u32 Z1202 32),(R u15 Z2389 15),Z3957,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2477,(R (R Z4057 u27 27) u91 91)⟩,⟨(R u1 Z408 1),(R u106 Z1749 106),Z2771,(R u1 Z408 1)⟩,⟨Z722,(R u101 Z1941 101),(R u121 Z2944 121),Z722⟩,⟨Z1020,Z2215,Z3663,Z1020⟩⟩,⟨⟨(R u1 Z103 1),Z1436,Z2583,Z4131⟩,⟨(R u106 Z492 106),Z1798,Z2812,(R u106 Z492 106)⟩,⟨Z792,(R u101 Z2000 101),(R u121 Z3137 121),Z792⟩,⟨(R u85 Z1103 85),Z2339,Z3900,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,(R u32 Z1511 32),Z2643,Z158⟩,⟨(R u15 Z519 15),Z1845,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u15 Z519 15)⟩,⟨Z899,Z2046,(R Z3206 u122 122),Z899⟩,⟨(R u85 Z1167 85),Z2371,Z3932,(R u85 Z1167 85)⟩⟩,⟨⟨Z187,Z1546,Z2686,Z187⟩,⟨(R Z613 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2911,(R Z613 u108 108)⟩,⟨(R (R Z962 u17 17) u27 27),(R u121 Z2102 121),Z3319,(R (R Z962 u17 17) u27 27)⟩,⟨Z1220,(R u63 Z2394 63),(R (R Z4018 u27 27) u91 91),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1317,(R Z2486 u108 108),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u65 Z441 65),Z1754,Z2792,(R u65 Z441 65)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u37 Z1960 37),(R u121 Z3039 121),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1037,(R Z2220 u108 108),Z3670,Z1037⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1443 u91 91) u96 96),(R Z2591 u122 122),Z4138⟩,⟨(R u106 Z498 106),Z1808,(R u63 Z2823 63),(R u106 Z498 106)⟩,⟨(R u32 Z796 32),Z2019,Z3158,(R u32 Z796 32)⟩,⟨(R u85 Z1107 85),Z2349,Z3909,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,(R u32 Z1515 32),Z2674,Z172⟩,⟨(R (R Z559 u79 79) u91 91),Z1851,Z2886,(R (R Z559 u79 79) u91 91)⟩,⟨Z924,Z2052,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z924⟩,⟨(R u32 Z1187 32),Z2375,Z3938,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1550 u96 96),Z2690,(R Z296 u69 69)⟩,⟨(R Z617 u108 108),(R u37 Z1910 37),(R u57 Z2926 57),(R Z617 u108 108)⟩,⟨Z981,(R u106 Z2152 106),Z3327,Z981⟩,⟨(R Z1229 u96 96),Z2409,Z4027,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1328,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4107⟩,⟨Z460,(R Z1761 u97 97),Z2796,Z460⟩,⟨(R u15 Z784 15),(R u101 Z1985 101),(R Z3100 u122 122),(R u15 Z784 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2304 101),Z3820,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z129 65),Z1496,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4145⟩,⟨(R u106 Z503 106),(R Z1813 u97 97),Z2839,(R u106 Z503 106)⟩,⟨Z818,Z2028,(R (R (R Z3181 u58 58) u64 64) u190 190),Z818⟩,⟨(R u85 Z1111 85),Z2359,Z3916,(R u85 Z1111 85)⟩⟩,⟨⟨Z176,Z1519,Z2678,Z176⟩,⟨Z565,Z1867,Z2899,Z565⟩,⟨Z929,Z2057,Z3301,Z929⟩,⟨(R u32 Z1197 32),(R u63 Z2385 63),Z3949,(R u32 Z1197 32)⟩⟩,⟨⟨Z396,(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),Z2696,Z396⟩,⟨Z698,(R u101 Z1933 101),(R u121 Z2936 121),Z698⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3501,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 Z1245 57),Z2435,(R (R Z4034 u27 27) u91 91),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1305,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4053 u27 27) u91 91)⟩,⟨Z403,Z1712,Z2767,Z403⟩,⟨Z717,(R u101 Z1938 101),(R u121 Z2941 121),Z717⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3632,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1340 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4126⟩,⟨(R Z484 u42 42),Z1782,(R Z2804 u117 117),(R Z484 u42 42)⟩,⟨(R u32 Z789 32),(R u101 Z1997 101),(R u63 (R u57 Z3106 57) 63),(R u32 Z789 32)⟩,⟨(R u21 Z1077 21),Z2329,Z3868,(R u21 Z1077 21)⟩⟩,⟨⟨Z150,Z1506,Z2639,Z4162⟩,⟨(R u15 Z513 15),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2858 u117 117) u127 127),(R u15 Z513 15)⟩,⟨Z894,Z2043,Z3200,Z894⟩,⟨(R u21 Z1142 21),(R u106 Z2367 106),Z3928,(R u21 Z1142 21)⟩⟩,⟨⟨Z182,Z1543,Z2683,Z182⟩,⟨Z594,(R u101 Z1889 101),Z2908,Z594⟩,⟨Z943,(R u121 (R u106 Z2093 106) 121),(R (R Z3314 u96 96) u127 127),Z943⟩,⟨Z1214,(R u63 Z2390 63),Z3958,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2482 u108 108),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u65 Z434 65),Z1750,(R Z2777 u53 53),(R u65 Z434 65)⟩,⟨Z723,Z1957,(R (R u121 Z2945 121) u122 122),Z723⟩,⟨Z1029,(R Z2217 u108 108),Z3665,Z1029⟩⟩,⟨⟨(R u1 Z104 1),Z1440,Z2586,Z4133⟩,⟨(R u106 Z495 106),Z1799,Z2813,(R u106 Z495 106)⟩,⟨(R u32 Z793 32),Z2009,(R u121 Z3138 121),(R u32 Z793 32)⟩,⟨(R u85 Z1104 85),Z2343,(R (R Z3902 u27 27) u91 91),(R u85 Z1104 85)⟩⟩,⟨⟨Z159,(R u32 Z1512 32),Z2644,Z159⟩,⟨Z521,Z1847,(R (R (R Z2881 u52 52) u64 64) u184 184),Z521⟩,⟨Z920,Z2048,(R Z3207 u122 122),Z920⟩,⟨(R u85 Z1168 85),(R u106 Z2372 106),Z3933,(R u85 Z1168 85)⟩⟩,⟨⟨Z188,(R Z1547 u96 96),Z2687,Z188⟩,⟨(R Z614 u108 108),Z1905,(R u57 Z2923 57),(R Z614 u108 108)⟩,⟨Z968,(R u121 Z2106 121),Z3321,Z968⟩,⟨Z1221,(R u63 (R u15 Z2398 15) 63),Z4022,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1319,(R Z2487 u108 108),Z4104⟩,⟨(R u65 Z443 65),(R u106 Z1755 106),Z2793,(R u65 Z443 65)⟩,⟨(R u15 Z781 15),(R u37 Z1961 37),Z3052,(R u15 Z781 15)⟩,⟨Z1038,(R Z2221 u108 108),Z3746,Z1038⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1445 u91 91) u96 96),(R Z2592 u122 122),Z4139⟩,⟨Z499,Z1809,(R u63 Z2824 63),Z499⟩,⟨(R u32 Z797 32),Z2022,Z3178,(R u32 Z797 32)⟩,⟨(R u85 Z1108 85),(R Z2354 u42 42),Z3911,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R u32 Z1516 32),Z2675,Z173⟩,⟨(R (R Z561 u79 79) u91 91),Z1860,Z2887,(R (R Z561 u79 79) u91 91)⟩,⟨Z925,Z2054,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z925⟩,⟨Z1189,Z2379,Z3943,Z1189⟩⟩,⟨⟨(R Z298 u69 69),(R Z1552 u96 96),Z2691,(R Z298 u69 69)⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1911 37),(R u57 Z2927 57),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R Z983 u81 81) u91 91),(R u106 Z2161 106),Z3328,(R (R Z983 u81 81) u91 91)⟩,⟨(R Z1232 u96 96),Z2413,Z4030,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1336 u122 122),Z2541,Z4110⟩,⟨Z462,Z1765,Z2797,Z462⟩,⟨(R u32 (R u15 Z785 15) 32),(R u101 Z1986 101),(R (R Z3101 u108 108) u122 122),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u85 Z1060 85),(R u101 Z2310 101),Z3823,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4146⟩,⟨(R u106 Z504 106),(R Z1814 u97 97),Z2842,(R u106 Z504 106)⟩,⟨Z821,Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190),Z821⟩,⟨(R u85 Z1112 85),(R u106 Z2361 106),Z3918,(R u85 Z1112 85)⟩⟩,⟨⟨Z177,Z1520,Z2679,Z177⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1868 u108 108),Z2901,(R (R Z586 u28 28) u140 140)⟩,⟨(R Z930 u81 81),Z2060,Z3302,(R Z930 u81 81)⟩,⟨(R u32 Z1199 32),(R u15 Z2386 15),Z3951,(R u32 Z1199 32)⟩⟩,⟨⟨Z399,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2699,Z399⟩,⟨Z709,(R u101 Z1934 101),(R u121 Z2937 121),Z709⟩,⟨Z989,(R (R u106 Z2168 106) u122 122),Z3505,Z989⟩,⟨(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4038,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2470,(R (R Z4055 u27 27) u91 91)⟩,⟨Z404,Z1724,Z2768,Z404⟩,⟨Z718,(R u101 Z1939 101),(R u121 Z2942 121),Z718⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1434,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4129⟩,⟨Z488,Z1796,Z2806,Z488⟩,⟨Z790,(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63),Z790⟩,⟨(R u21 Z1078 21),Z2332,Z3895,(R u21 Z1078 21)⟩⟩,⟨⟨Z155,Z1507,Z2641,Z4163⟩,⟨Z516,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2859,Z516⟩,⟨Z897,Z2044,Z3204,Z897⟩,⟨(R u85 Z1156 85),(R u106 Z2368 106),Z3930,(R u85 Z1156 85)⟩⟩,⟨⟨Z183,Z1544,Z2684,Z183⟩,⟨Z597,(R u101 Z1891 101),Z2909,Z597⟩,⟨Z946,(R u121 (R u106 Z2096 106) 121),(R (R Z3315 u96 96) u127 127),Z946⟩,⟨Z1215,(R u15 Z2391 15),Z3959,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1315,(R Z2483 u108 108),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u65 Z437 65),(R u106 Z1752 106),Z2790,(R u65 Z437 65)⟩,⟨(R u15 Z728 15),Z1958,(R u121 Z3027 121),(R u15 Z728 15)⟩,⟨Z1032,(R Z2218 u108 108),Z3666,Z1032⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1441 u91 91) u96 96),(R Z2588 u122 122),Z4134⟩,⟨Z496,Z1800,(R u63 Z2814 63),Z496⟩,⟨(R u32 Z794 32),Z2011,(R u121 Z3150 121),(R u32 Z794 32)⟩,⟨(R u85 Z1105 85),Z2344,Z3906,(R u85 Z1105 85)⟩⟩,⟨⟨Z160,(R u32 Z1513 32),Z2645,Z160⟩,⟨Z542,Z1848,(R (R (R Z2884 u52 52) u64 64) u184 184),Z542⟩,⟨Z922,Z2049,(R Z3209 u122 122),Z922⟩,⟨Z1180,(R u106 Z2373 106),Z3936,Z1180⟩⟩,⟨⟨Z191,(R Z1548 u96 96),Z2688,Z191⟩,⟨(R Z615 u108 108),(R u37 Z1906 37),(R u57 Z2924 57),(R Z615 u108 108)⟩,⟨Z969,(R u106 Z2148 106),Z3322,Z969⟩,⟨Z1224,(R u63 (R u15 Z2401 15) 63),Z4024,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1325,(R u57 Z2490 57),Z4105⟩,⟨(R u65 Z446 65),(R u106 Z1756 106),Z2794,(R u65 Z446 65)⟩,⟨(R u15 Z782 15),(R u37 Z1969 37),Z3096,(R u15 Z782 15)⟩,⟨Z1040,Z2276,Z3756,Z1040⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1470 u31 31) u157 157),(R Z2593 u122 122),Z4141⟩,⟨(R u106 Z500 106),Z1810,(R Z2829 u53 53),(R u106 Z500 106)⟩,⟨Z814,Z2023,(R (R (R Z3179 u58 58) u64 64) u190 190),Z814⟩,⟨(R u85 Z1109 85),(R u106 Z2356 106),Z3914,(R u85 Z1109 85)⟩⟩,⟨⟨Z174,Z1517,Z2676,Z174⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1865 u108 108),Z2890,(R (R Z563 u79 79) u91 91)⟩,⟨Z927,Z2055,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z927⟩,⟨(R u32 Z1191 32),Z2382,Z3944,(R u32 Z1191 32)⟩⟩,⟨⟨Z333,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2692,Z333⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1913 37),(R u57 Z2928 57),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z984 u81 81) u91 91),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3412,(R (R Z984 u81 81) u91 91)⟩,⟨Z1235,(R (R Z2432 u79 79) u127 127),Z4031,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1337 u122 122),Z2560,Z4111⟩,⟨Z470,Z1770,Z2798,Z470⟩,⟨(R u15 Z786 15),(R u101 Z1987 101),(R (R Z3102 u108 108) u122 122),(R u15 Z786 15)⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3825,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u32 Z1501 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4150⟩,⟨(R u106 Z505 106),(R Z1817 u97 97),Z2851,(R u106 Z505 106)⟩,⟨(R (R Z824 u79 79) u96 96),Z2030,Z3186,(R (R Z824 u79 79) u96 96)⟩,⟨Z1129,(R u106 Z2362 106),Z3922,Z1129⟩⟩,⟨⟨Z178,Z1532,Z2680,Z178⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1869 u108 108),Z2903,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),Z2061,Z3304,(R Z932 u81 81)⟩,⟨(R u32 Z1200 32),Z2387,Z3952,(R u32 Z1200 32)⟩⟩,⟨⟨Z400,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2753,Z400⟩,⟨Z712,(R u101 Z1935 101),(R u121 Z2938 121),Z712⟩,⟨Z1001,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3521,Z1001⟩,⟨(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4041,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2471,(R (R Z4056 u27 27) u91 91)⟩,⟨Z405,(R (R Z1737 u33 33) u42 42),Z2770,Z405⟩,⟨Z719,(R u101 Z1940 101),(R u121 Z2943 121),Z719⟩,⟨Z1017,Z2213,Z3661,Z1017⟩⟩,⟨⟨(R u1 Z102 1),Z1435,Z2579,Z4130⟩,⟨(R u106 Z489 106),Z1797,(R u63 Z2811 63),(R u106 Z489 106)⟩,⟨(R u32 Z791 32),(R u101 Z1999 101),(R u63 (R u57 Z3118 57) 63),(R u32 Z791 32)⟩,⟨(R u21 Z1080 21),Z2333,Z3896,(R u21 Z1080 21)⟩⟩,⟨⟨Z156,Z1510,Z2642,Z4165⟩,⟨(R u15 Z517 15),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2863,(R u15 Z517 15)⟩,⟨Z898,Z2045,(R Z3205 u122 122),Z898⟩,⟨(R u85 Z1159 85),Z2369,Z3931,(R u85 Z1159 85)⟩⟩,⟨⟨Z186,Z1545,Z2685,Z186⟩,⟨Z603,(R u101 Z1895 101),Z2910,Z603⟩,⟨(R (R Z957 u17 17) u27 27),(R u121 (R u106 Z2100 106) 121),(R Z3316 u96 96),(R (R Z957 u17 17) u27 27)⟩,⟨Z1218,(R u63 (R u15 Z2392 15) 63),Z4017,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1316,(R Z2484 u108 108),(R (R Z4062 u27 27) u91 91)⟩,⟨(R u65 Z440 65),(R u106 Z1753 106),Z2791,(R u65 Z440 65)⟩,⟨Z777,(R u37 Z1959 37),(R u121 Z3028 121),Z777⟩,⟨Z1036,(R Z2219 u108 108),Z3668,Z1036⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1442 u91 91) u96 96),(R Z2589 u122 122),Z4137⟩,⟨Z497,Z1801,(R u63 Z2815 63),Z497⟩,⟨Z795,Z2016,(R (R Z3155 u117 117) u127 127),Z795⟩,⟨(R u85 Z1106 85),Z2345,Z3908,(R u85 Z1106 85)⟩⟩,⟨⟨Z161,(R u32 Z1514 32),Z2646,Z161⟩,⟨Z547,Z1850,(R (R (R Z2885 u52 52) u64 64) u184 184),Z547⟩,⟨Z923,Z2051,(R Z3210 u122 122),Z923⟩,⟨Z1182,(R u106 Z2374 106),Z3937,Z1182⟩⟩,⟨⟨Z288,(R Z1549 u96 96),Z2689,Z288⟩,⟨(R Z616 u108 108),(R u37 Z1907 37),(R u57 Z2925 57),(R Z616 u108 108)⟩,⟨Z972,(R u106 Z2150 106),Z3325,Z972⟩,⟨Z1227,(R u63 (R u15 Z2402 15) 63),Z4025,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1326,(R u121 Z2516 121),Z4106⟩,⟨Z459,(R u106 Z1758 106),Z2795,Z459⟩,⟨(R u32 (R u15 Z783 15) 32),(R u37 Z1972 37),(R (R Z3099 u108 108) u122 122),(R u32 (R u15 Z783 15) 32)⟩,⟨Z1041,(R u37 Z2278 37),Z3810,Z1041⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),Z2594,Z4144⟩,⟨(R u106 Z501 106),Z1811,Z2838,(R u106 Z501 106)⟩,⟨Z816,Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),Z816⟩,⟨(R u85 Z1110 85),Z2358,Z3915,(R u85 Z1110 85)⟩⟩,⟨⟨Z175,Z1518,Z2677,Z175⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1866 u108 108),Z2898,(R (R Z564 u79 79) u91 91)⟩,⟨Z928,Z2056,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z928⟩,⟨(R u32 Z1193 32),Z2383,(R (R Z3945 u27 27) u91 91),(R u32 Z1193 32)⟩⟩,⟨⟨Z353,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z2693,Z353⟩,⟨Z671,(R u101 Z1932 101),(R u121 Z2935 121),Z671⟩,⟨(R (R Z986 u81 81) u91 91),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3500,(R (R Z986 u81 81) u91 91)⟩,⟨(R u57 Z1242 57),(R (R Z2434 u79 79) u127 127),Z4032,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z87,(R Z1338 u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4112⟩,⟨Z471,Z1773,(R Z2802 u117 117),Z471⟩,⟨(R u32 (R u15 Z787 15) 32),(R u101 Z1995 101),(R (R Z3104 u108 108) u122 122),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3854,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u32 Z1503 32),Z2630,Z4151⟩,⟨Z506,Z1818,(R (R Z2854 u117 117) u127 127),Z506⟩,⟨(R (R Z827 u79 79) u96 96),Z2031,Z3187,(R (R Z827 u79 79) u96 96)⟩,⟨(R u21 Z1130 21),Z2365,Z3923,(R u21 Z1130 21)⟩⟩,⟨⟨Z179,Z1533,Z2681,Z179⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1870 u108 108),Z2906,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z934 u81 81),Z2064,Z3307,(R Z934 u81 81)⟩,⟨Z1201,(R u63 Z2388 63),Z3954,Z1201⟩⟩,⟨⟨Z401,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2764,Z401⟩,⟨Z713,(R u101 Z1936 101),(R u121 Z2939 121),Z713⟩,⟨(R (R Z1010 u28 28) u148 148),Z2170,Z3524,(R (R Z1010 u28 28) u148 148)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z2459 u64 64) u176 176),Z4046,(R (R Z1282 u81 81) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
