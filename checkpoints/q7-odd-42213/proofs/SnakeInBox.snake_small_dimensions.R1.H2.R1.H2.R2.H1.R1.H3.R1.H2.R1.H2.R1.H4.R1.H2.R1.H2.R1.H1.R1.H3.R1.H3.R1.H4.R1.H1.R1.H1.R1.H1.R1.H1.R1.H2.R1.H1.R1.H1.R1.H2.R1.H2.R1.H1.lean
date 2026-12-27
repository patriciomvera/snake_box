import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2733717 : Store4 := (node (node (node (node (node (lf 57349) (lf 101167217918100) (lf 130307766132901) (lf 123157516910646)) (node (lf 7674638256168252850316) (lf 15369576645) (lf 137454121795762) (lf 7674638256168252850316)) (node (lf 720660063086346376) (lf 14966989007) (lf 3309861) (lf 720660063086346376)) (node (lf 127005875364007) (lf 53332555816989) (lf 3539303) (lf 127005875364007))) (node (node (lf 1105927) (lf 855784546461073558) (lf 131407143526567) (lf 138553498501216)) (node (lf 99516071190675) (lf 113812943986823) (lf 1144052860663316666) (lf 99516071190675)) (node (lf 990878240020267148) (lf 114912858284177) (lf 3359031) (lf 990878240020267148)) (node (lf 401453) (lf 139103322218653) (lf 3359103) (lf 401453))) (node (node (lf 40133852209157) (lf 1126004372998078618) (lf 1049465172316979368) (lf 40133852209157)) (node (lf 1237015) (lf 114912455614661) (lf 141304358985967) (lf 1237015)) (node (lf 15100813457) (lf 14698569875) (lf 3490121) (lf 15100813457)) (node (lf 11745419407) (lf 123710025162959) (lf 109961363914776) (lf 11745419407))) (node (node (lf 7379454317793297612932) (lf 8523341871) (lf 131407143362735) (lf 7379454317793297612932)) (node (lf 12282159239) (lf 6241755205) (lf 3252619) (lf 12282159239)) (node (lf 99517413499013) (lf 122060220809414) (lf 3277149) (lf 99517413499013)) (node (lf 3557187603) (lf 193520556818512) (lf 139648446742556) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 1499191) (lf 1062977070778040484) (lf 138550679928886)) (node (lf 12013707411) (lf 15369543813) (lf 2097336) (lf 12013707411)) (node (lf 828750302635262088) (lf 16040714439) (lf 3424553) (lf 828750302635262088)) (node (lf 1384489) (lf 12839492372788972978204) (lf 3211631) (lf 1384489))) (node (node (lf 11208302727) (lf 12416639145) (lf 1071984270166999206) (lf 138553766936676)) (node (lf 12147925139) (lf 127008023109831) (lf 141304224768221) (lf 12147925139)) (node (lf 12819112087) (lf 123709085556881) (lf 3375425) (lf 12819112087)) (node (lf 15906218149) (lf 9298167940976811278492) (lf 3539327) (lf 15906218149))) (node (node (lf 40134926082057) (lf 434221) (lf 139104127590605) (lf 40134926082057)) (node (lf 47830433718279) (lf 936859236700815496) (lf 1153061709118554334) (lf 47830433718279)) (node (lf 1008894837687255184) (lf 14832672917) (lf 3244363) (lf 1008894837687255184)) (node (lf 1450033) (lf 15101321423) (lf 138548666662936) (lf 1450033))) (node (node (lf 112711552966797) (lf 12819292335) (lf 1007715) (lf 112711552966797)) (node (lf 7896026202252887867526) (lf 14027432077) (lf 3449251) (lf 7896026202252887867526)) (node (lf 1026915284316102788) (lf 6376087635) (lf 3440993) (lf 1026915284316102788)) (node (lf 12550840499) (lf 1013431976714698912) (lf 117659019165736) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 1612349146651181126) (lf 138551887888456)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 8523833435) (lf 7748434236364146507923)) (node (lf 14698127515) (lf 8781650092566125265038) (lf 3162411) (lf 14698127515)) (node (lf 1333091880732491784) (lf 16980353243) (lf 3342703) (lf 1333091880732491784))) (node (node (lf 11208417415) (lf 12416524441) (lf 15638257893) (lf 139653412798566)) (node (lf 99516071190661) (lf 963883583378350214) (lf 140754468946140) (lf 99516071190661)) (node (lf 999903581619568782) (lf 1728595) (lf 3522881) (lf 999903581619568782)) (node (lf 4228259887) (lf 53332690001999) (lf 100065222246416) (lf 4228259887))) (node (node (lf 92919001325703) (lf 1024045) (lf 138554371571884) (lf 92919001325703)) (node (lf 10268893319) (lf 181425459019852) (lf 17249067261) (lf 10268893319)) (node (lf 55528088969221) (lf 14765555860) (lf 3178833) (lf 55528088969221)) (node (lf 3288670225) (lf 17114587355) (lf 100066027552796) (lf 3288670225))) (node (node (lf 11745239183) (lf 1144019321196298414) (lf 811059) (lf 11745239183)) (node (lf 153933305790484) (lf 15906611405) (lf 3375385) (lf 153933305790484)) (node (lf 56628540153895) (lf 16846135515) (lf 3539297) (lf 56628540153895)) (node (lf 837769598330101906) (lf 6913040483) (lf 139649252048936) (lf 837769598330101906)))) (node (node (node (lf 11074183301) (lf 855785096552530086) (lf 128108608643271) (lf 1753174)) (node (lf 15944596496389) (lf 12027736546106405347334) (lf 16980598971) (lf 15944596496389)) (node (lf 121506840682637) (lf 53331750395921) (lf 3178801) (lf 121506840682637)) (node (lf 1532079) (lf 16980386013) (lf 3187075) (lf 1532079))) (node (node (lf 1122313) (lf 12819325083) (lf 15638241481) (lf 1122313)) (node (lf 10537312389) (lf 44535120453641) (lf 1720444884832075870) (lf 10537312389)) (node (lf 10805813393) (lf 1794259) (lf 3342663) (lf 10805813393)) (node (lf 11879702695) (lf 69825364418639) (lf 138548129792016) (lf 11879702695))) (node (node (lf 110510650499205) (lf 4228341815) (lf 1648378493358686254) (lf 110510650499205)) (node (lf 118207768879239) (lf 14631420108) (lf 3162371) (lf 118207768879239)) (node (lf 125905692598437) (lf 1540278906820018198) (lf 3490135) (lf 125905692598437)) (node (lf 97318457376912) (lf 17114587343) (lf 125354795368476) (lf 97318457376912))) (node (node (lf 44533509398537) (lf 1459208065542299652) (lf 2056371) (lf 44533509398537)) (node (lf 101715094462613) (lf 6376005711) (lf 3490073) (lf 101715094462613)) (node (lf 10847144912193109417990) (lf 14698569883) (lf 3539301) (lf 10847144912193109417990)) (node (lf 101716973740197) (lf 1603340847750594628) (lf 1474612) (lf 101716973740197))))) (node (node (node (node (lf 141838207991812) (lf 828761849185206420) (lf 128108474179749) (lf 125356540198966)) (node (lf 7674638256168252850312) (lf 13490495621) (lf 17248886969) (lf 7674638256168252850312)) (node (lf 828750302635278484) (lf 16040730831) (lf 3211559) (lf 828750302635278484)) (node (lf 127005338427527) (lf 68725987057741) (lf 3178861) (lf 127005338427527))) (node (node (lf 2617319431) (lf 101717107974313) (lf 127008828350631) (lf 139653010145376)) (node (lf 10268876947) (lf 127008023060679) (lf 2072701) (lf 10268876947)) (node (lf 990879889489035404) (lf 123709085573265) (lf 3424567) (lf 990879889489035404)) (node (lf 7315267629) (lf 16980353229) (lf 3383707) (lf 7315267629))) (node (node (lf 22541666230281) (lf 483381) (lf 1941613) (lf 22541666230281)) (node (lf 30238247673875) (lf 110514274869385) (lf 141304358887647) (lf 30238247673875)) (node (lf 88521223381137) (lf 14832787653) (lf 3539273) (lf 88521223381137)) (node (lf 16040452263) (lf 140202833862871) (lf 125354526933016) (lf 16040452263))) (node (node (lf 86321394720901) (lf 12819325111) (lf 140203773255855) (lf 86321394720901)) (node (lf 14429642887) (lf 14027432133) (lf 3293443) (lf 14429642887)) (node (lf 125906229502117) (lf 122060220809366) (lf 3318163) (lf 125906229502117)) (node (lf 3959873587) (lf 193520556802128) (lf 98967321215016) (lf 3959873587)))) (node (node (node (lf 9798992004) (lf 1396149973036711974) (lf 1044961022799544484) (lf 123158724870216)) (node (lf 14161191059) (lf 1026932878649892996) (lf 1900728) (lf 14161191059)) (node (lf 1270046982634954770) (lf 13893165199) (lf 3457321) (lf 1270046982634954770)) (node (lf 10920688686960707141640) (lf 15101305051) (lf 3244399) (lf 10920688686960707141640))) (node (node (lf 13355786375) (lf 12416639129) (lf 1044962122311188646) (lf 139653278580836)) (node (lf 86321931657349) (lf 118211393151111) (lf 141304224653533) (lf 86321931657349)) (node (lf 12819030159) (lf 123709085524113) (lf 3408193) (lf 12819030159)) (node (lf 15906218125) (lf 1826911) (lf 83572547584016) (lf 15906218125))) (node (node (lf 84122371432583) (lf 434205) (lf 139104127590573) (lf 84122371432583)) (node (lf 47832447000599) (lf 1044945627757707400) (lf 1153061709118554302) (lf 47832447000599)) (node (lf 1351717) (lf 14765670596) (lf 3260747) (lf 1351717)) (node (lf 3288719401) (lf 17114603743) (lf 139648178307096) (lf 3288719401))) (node (node (lf 918828892453707908) (lf 140200551833775) (lf 1007699) (lf 918828892453707908)) (node (lf 1253401) (lf 14832738501) (lf 3514795) (lf 1253401)) (node (lf 1368103) (lf 104576584825608357357961242) (lf 3473761) (lf 1368103)) (node (lf 12148170899) (lf 1153045214564941984) (lf 123156577386536) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 101717107957927) (lf 1612349146651181094) (lf 139651399532616)) (node (lf 1220629) (lf 47833655336967) (lf 8523833403) (lf 1220629)) (node (lf 981886983818403986) (lf 1712209) (lf 3244331) (lf 981886983818403986)) (node (lf 163831125229612) (lf 14832853149) (lf 3482023) (lf 163831125229612))) (node (node (lf 13355901063) (lf 833265998702641304) (lf 128108608659657) (lf 2064508)) (node (lf 10268876933) (lf 1035941177416278150) (lf 139105000063196) (lf 10268876933)) (node (lf 999903581619536014) (lf 6107619411) (lf 3547567) (lf 999903581619536014)) (node (lf 7449485359) (lf 69825498701911) (lf 109960827043856) (lf 7449485359))) (node (node (lf 110511187370119) (lf 1024029) (lf 1957999) (lf 110511187370119)) (node (lf 12282175639) (lf 1695949) (lf 17249067233) (lf 12282175639)) (node (lf 10773132750418941878276) (lf 1761367) (lf 3359063) (lf 10773132750418941878276)) (node (lf 11215841098488869093392) (lf 140202699579599) (lf 109961632350236) (lf 11215841098488869093392))) (node (node (lf 13892722831) (lf 21475344432) (lf 679987) (lf 13892722831)) (node (lf 1261021641035644936) (lf 15906480269) (lf 3408153) (lf 1261021641035644936)) (node (lf 56627600613383) (lf 14832853147) (lf 3391845) (lf 56627600613383)) (node (lf 1482805) (lf 15504023779) (lf 100067638165556) (lf 1482805)))) (node (node (node (lf 13221666949) (lf 855785096552530070) (lf 131407277777095) (lf 138552827412566)) (node (lf 29139004497941) (lf 12027736550504854511622) (lf 17114816731) (lf 29139004497941)) (node (lf 720662262378037388) (lf 53331750363153) (lf 3211569) (lf 720662262378037388)) (node (lf 12483674284) (lf 15101304989) (lf 3219847) (lf 12483674284))) (node (node (lf 22541666164743) (lf 16845889723) (lf 15638241449) (lf 22541666164743)) (node (lf 12147990677) (lf 1477220814650114056) (lf 1720444884832075838) (lf 12147990677)) (node (lf 15100813469) (lf 1728659) (lf 3375433) (lf 15100813469)) (node (lf 12819243183) (lf 123710025195735) (lf 85772107743256) (lf 12819243183))) (node (node (lf 92919001325701) (lf 8523341883) (lf 1648386740299874350) (lf 92919001325701)) (node (lf 12282159251) (lf 1679437) (lf 3187075) (lf 12282159251)) (node (lf 99517145063557) (lf 1540282755446259734) (lf 3539287) (lf 99517145063557)) (node (lf 97318323159184) (lf 9371954918371161194702) (lf 126454307012636) (lf 97318323159184))) (node (node (lf 6493974569610265067656) (lf 13758963909) (lf 1859795) (lf 6493974569610265067656)) (node (lf 88520954929289) (lf 7449747535) (lf 3522841) (lf 88520954929289)) (node (lf 100617059377319) (lf 9224371956933029675162) (lf 3359079) (lf 100617059377319)) (node (lf 101716973740181) (lf 1603340847750594596) (lf 138550545711156) (lf 101716973740181))))) (node (node (node (node (lf 1106053) (lf 99517749035156) (lf 130307497435301) (lf 126456051843126)) (node (lf 7674638256168252833928) (lf 15369609413) (lf 2097384) (lf 7674638256168252833928)) (node (lf 828746454143238280) (lf 14027448463) (lf 3309863) (lf 828746454143238280)) (node (lf 127005875298439) (lf 53332555702301) (lf 3309933) (lf 127005875298439))) (node (node (lf 9597689991) (lf 101717107974297) (lf 131407143297191) (lf 126459138850916)) (node (lf 99516339626131) (lf 118210990497927) (lf 1711436586065690716) (lf 99516339626131)) (node (lf 12819112091) (lf 123709085556937) (lf 3506487) (lf 12819112091)) (node (lf 11879686309) (lf 14832738461) (lf 3441023) (lf 11879686309))) (node (node (lf 40133852274697) (lf 483357) (lf 68726792429645) (lf 40133852274697)) (node (lf 47830433718291) (lf 128106595131529) (lf 141304358887615) (lf 47830433718291)) (node (lf 123705863938201) (lf 14832787605) (lf 3162443) (lf 123705863938201)) (node (lf 16040583343) (lf 15101321431) (lf 126454038577176) (lf 16040583343))) (node (node (lf 95118293082253) (lf 140200551866551) (lf 131407076245678) (lf 95118293082253)) (node (lf 14429905047) (lf 14832771277) (lf 3326211) (lf 14429905047)) (node (lf 125906229436549) (lf 118211594469526) (lf 3375457) (lf 125906229436549)) (node (lf 3691405331) (lf 141302345474209) (lf 100066832859176) (lf 3691405331)))) (node (node (node (lf 1409359877) (lf 1396149973036711958) (lf 1892455) (lf 126457259802696)) (node (lf 12013723795) (lf 1630279) (lf 8523849851) (lf 12013723795)) (node (lf 10537361555) (lf 16040845519) (lf 3506473) (lf 10537361555)) (node (lf 1333088032240467976) (lf 139103322218715) (lf 3285391) (lf 1333088032240467976))) (node (node (lf 11208351879) (lf 12416622761) (lf 1071984270166769830) (lf 1884262)) (node (lf 99516339658901) (lf 127007486173319) (lf 1153060609606910172) (lf 99516339658901)) (node (lf 855771900466610318) (lf 1008921229322191048) (lf 3440961) (lf 855771900466610318)) (node (lf 1062946280693858444) (lf 53332690034775) (lf 85771570872336) (lf 1062946280693858444))) (node (node (lf 92918464454791) (lf 1024053) (lf 130307497500845) (lf 92918464454791)) (node (lf 10268893331) (lf 1044949476249747592) (lf 1153061709118423230) (lf 10268893331)) (node (lf 55528357437477) (lf 14765670548) (lf 3293515) (lf 55528357437477)) (node (lf 3288719377) (lf 140202699612375) (lf 92369446043676) (lf 3288719377))) (node (node (lf 9731956871) (lf 17114325175) (lf 1007667) (lf 9731956871)) (node (lf 13745439023113) (lf 15906480325) (lf 3547567) (lf 13745439023113)) (node (lf 30239724216359) (lf 14967087323) (lf 3490145) (lf 30239724216359)) (node (lf 12550856883) (lf 1153045214564843680) (lf 1376296) (lf 12550856883)))) (node (node (node (lf 11074084997) (lf 105015777091751) (lf 1612345298024710182) (lf 123159664394326)) (node (lf 15944596496403) (lf 56630687948871) (lf 17114833147) (lf 15944596496403)) (node (lf 1286173) (lf 53331750412361) (lf 3309867) (lf 1286173)) (node (lf 1433773) (lf 139103053766813) (lf 3252619) (lf 1433773))) (node (node (lf 13356032135) (lf 483379) (lf 15638257865) (lf 2080894)) (node (lf 12147957909) (lf 1035945575865442438) (lf 140754468831452) (lf 12147957909)) (node (lf 999903581216882830) (lf 5839151123) (lf 3342661) (lf 999903581216882830)) (node (lf 7449468967) (lf 69825498701903) (lf 126453501706256) (lf 7449468967))) (node (node (lf 84122371432581) (lf 8389042205) (lf 69826438291535) (lf 84122371432581)) (node (lf 14429659287) (lf 1794253) (lf 17249050849) (lf 14429659287)) (node (lf 10773348927599370608644) (lf 1540282755446358086) (lf 3424599) (lf 10773348927599370608644)) (node (lf 97318390276241) (lf 14967038159) (lf 117658213859356) (lf 97318390276241))) (node (node (lf 13892706439) (lf 1613893) (lf 2056419) (lf 13892706439)) (node (lf 153933305790472) (lf 1695823) (lf 3424537) (lf 153933305790472)) (node (lf 56628540137479) (lf 16846151899) (lf 3457381) (lf 56628540137479)) (node (lf 3557072917) (lf 15436906723) (lf 109963242962996) (lf 3557072917)))) (node (node (node (lf 13221798021) (lf 828762948696850582) (lf 128108608413863) (lf 126458870415456)) (node (lf 29138736029701) (lf 118211393167559) (lf 17114816699) (lf 29138736029701)) (node (lf 990879889489084564) (lf 12396576851988690042896) (lf 3391797) (lf 990879889489084564)) (node (lf 1417261) (lf 139103322218701) (lf 3391869) (lf 1417261))) (node (node (lf 40133852209159) (lf 12550824091) (lf 128108474212521) (lf 40133852209159)) (node (lf 12147925125) (lf 1477224663142154248) (lf 1720444884831944766) (lf 12147925125)) (node (lf 10805780625) (lf 14698602707) (lf 3424585) (lf 10805780625)) (node (lf 16040468655) (lf 140202833862875) (lf 98966247473176) (lf 16040468655))) (node (node (lf 110511187370117) (lf 4228309039) (lf 140203773452495) (lf 110511187370117)) (node (lf 14429642899) (lf 5436448837) (lf 3195139) (lf 14429642899)) (node (lf 125906229469349) (lf 122609976631495) (lf 3359067) (lf 125906229469349)) (node (lf 1466419) (lf 1843297) (lf 1277980) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 125907840344261) (lf 1859763) (lf 7674566190327676371080)) (node (lf 101715094462601) (lf 7449731143) (lf 3293467) (lf 101715094462601)) (node (lf 100616656707719) (lf 1810525) (lf 3424615) (lf 100616656707719)) (node (lf 101716973625493) (lf 1603336999258325028) (lf 139650057355316) (lf 101716973625493))))) (node (node (node (node (lf 1204357) (lf 101167217803412) (lf 1062977070778040516) (lf 1490998)) (node (lf 10134659219) (lf 13758931077) (lf 17181769912) (lf 10134659219)) (node (lf 828750302635278472) (lf 14966972615) (lf 3375401) (lf 828750302635278472)) (node (lf 819750800968704134) (lf 68725987057693) (lf 3342701) (lf 819750800968704134))) (node (node (lf 10134560903) (lf 12416639157) (lf 1071984270166999238) (lf 1867876)) (node (lf 10537312403) (lf 127007083520135) (lf 141304224768237) (lf 10537312403)) (node (lf 14966595739) (lf 114912724066449) (lf 3522871) (lf 14966595739)) (node (lf 11611185293) (lf 16980353181) (lf 3506559) (lf 11611185293))) (node (node (lf 40134926016521) (lf 1024059) (lf 1639378441399271468) (lf 40134926016521)) (node (lf 30238247673863) (lf 1044949476249747652) (lf 140204578824383) (lf 30238247673863)) (node (lf 123705863938193) (lf 14161584277) (lf 3195211) (lf 123705863938193)) (node (lf 16040452239) (lf 140202833862863) (lf 1245208) (lf 16040452239))) (node (node (lf 112710479126669) (lf 17114325179) (lf 139654017433774) (lf 112710479126669)) (node (lf 118209782145159) (lf 15906513101) (lf 3350935) (lf 118209782145159)) (node (lf 810742502202318980) (lf 122060220711062) (lf 3408225) (lf 810742502202318980)) (node (lf 12282405043) (lf 1153045214564942032) (lf 109962437656616) (lf 12282405043)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 61029808136231) (lf 1638472)) (node (lf 14161207443) (lf 47834058006599) (lf 8389615707) (lf 14161207443)) (node (lf 12550643867) (lf 16040714383) (lf 3522857) (lf 12550643867)) (node (lf 1333091880732508168) (lf 123709890977949) (lf 3309935) (lf 1333091880732508168))) (node (node (lf 13355835527) (lf 12416622745) (lf 1071983720075411622) (lf 138553901154406)) (node (lf 10537345173) (lf 127008023044231) (lf 140754468946156) (lf 10537345173)) (node (lf 999887088542466190) (lf 1008921229322190992) (lf 3506497) (lf 999887088542466190)) (node (lf 3288719399) (lf 69825498701915) (lf 92368640737296) (lf 3288719399))) (node (node (lf 110510650499207) (lf 368669) (lf 130307430383788) (lf 110510650499207)) (node (lf 118207768879251) (lf 1044949476249731208) (lf 1148555359906676926) (lf 118207768879251)) (node (lf 55528894308389) (lf 14094467220) (lf 3342667) (lf 55528894308389)) (node (lf 3288703017) (lf 14967070935) (lf 98966515908636) (lf 3288703017))) (node (node (lf 113809185431687) (lf 17114325167) (lf 811091) (lf 113809185431687)) (node (lf 1261021641035644936) (lf 13758931085) (lf 3383707) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 14832853203) (lf 3514795) (lf 56628003282983)) (node (lf 12282388627) (lf 1153045214430625952) (lf 138549740404776) (lf 12282388627)))) (node (node (node (lf 13221568645) (lf 101717107859607) (lf 1612349146650951718) (lf 125358687682646)) (node (lf 29138736029715) (lf 56630687883271) (lf 16980599003) (lf 29138736029715)) (node (lf 6241361941) (lf 53331750395977) (lf 3326251) (lf 6241361941)) (node (lf 1532077) (lf 15101305037) (lf 3449251) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 12819325107) (lf 15638257833) (lf 139654889193596)) (node (lf 99516339626117) (lf 1646665) (lf 2089087) (lf 99516339626117)) (node (lf 10805813401) (lf 1761491) (lf 3227975) (lf 10805813401)) (node (lf 7449600047) (lf 69825364451415) (lf 1179664) (lf 7449600047))) (node (node (lf 92918464454789) (lf 1564735) (lf 69826438291503) (lf 92918464454789)) (node (lf 100615582834823) (lf 1794255) (lf 141304291885280) (lf 100615582834823)) (node (lf 99517413531813) (lf 1540282755446358038) (lf 3473751) (lf 99517413531813)) (node (lf 97318457409704) (lf 17114587351) (lf 123155772080156) (lf 97318457409704))) (node (node (lf 927837190414786694) (lf 55530505183301) (lf 2056403) (lf 927837190414786694)) (node (lf 153933305774088) (lf 5436465223) (lf 3473689) (lf 153933305774088)) (node (lf 10846928735012546469894) (lf 14967070875) (lf 3506533) (lf 10846928735012546469894)) (node (lf 1387137825643986964) (lf 1876069) (lf 117659824472116) (lf 1387137825643986964)))) (node (node (node (lf 7231862348606289805445) (lf 855785096552431766) (lf 131407143526599) (lf 1835104)) (node (lf 86321931657363) (lf 127007486189767) (lf 16846119099) (lf 86321931657363)) (node (lf 990879889489084556) (lf 123709085573321) (lf 3473717) (lf 990879889489084556)) (node (lf 3288703013) (lf 123709890863261) (lf 3416479) (lf 3288703013))) (node (node (lf 22541666164741) (lf 16845856923) (lf 15638012073) (lf 22541666164741)) (node (lf 6641530511650192507012) (lf 1477224663142137864) (lf 1720444884026638398) (lf 6641530511650192507012)) (node (lf 15100813465) (lf 14430134419) (lf 3457353) (lf 15100813465)) (node (lf 12819226791) (lf 15101321435) (lf 100065759117336) (lf 12819226791))) (node (node (lf 110512261243017) (lf 8523341879) (lf 140203773452463) (lf 110512261243017)) (node (lf 118209782145171) (lf 6241787981) (lf 3227907) (lf 118209782145171)) (node (lf 125905424130181) (lf 122609976533143) (lf 3178845) (lf 125905424130181)) (node (lf 3691421747) (lf 193520556818524) (lf 138548935098396) (lf 3691421747))) (node (node (lf 7674638247921714299016) (lf 112713432342661) (lf 1728691) (lf 7674638247921714299016)) (node (lf 101715631349909) (lf 14027448519) (lf 3178789) (lf 101715631349909)) (node (lf 127005875314855) (lf 68725987057755) (lf 3457383) (lf 127005875314855)) (node (lf 101167217918116) (lf 130307766132933) (lf 109963377180726) (lf 101167217918116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a31cc29106a9 0x15a231dc04b00aa 0x18fe27a863d8b2e 0x584103464187be) (w 0x79c10d4161816e 0x191624684bc8c87 0x2a323c46b0979 0x15ca324c05300ba)) (q (w 0x154c1ad45738b3e 0x3d4325c4f109de 0x193e1e983608c9b 0x14ec328c5a30aa5) (w 0x19562d185208ca7 0x167c2ce465789e2 0xf7c25285670b3b 0x1da2b3c4450706))) (q (q (w 0x11f42144077838e 0x1ac037807e838f 0x11dc264465985b2 0x197632884f08cb7) (w 0x11b4106465f86ae 0x16942928661897a 0x15542ac84e909d6 0x199623983568cc7)) (q (w 0x6c333c0a70015 0xd32334c34b069a 0x168c2d0466b88ee 0x334068800a8cdb) (w 0x19c633183568cdf 0x19ce1e0829d06cd 0x19d605e8283069d 0xd3233bc22d0915)))) (q (q (q (w 0x166c2a34679816a 0x19f624a84b08cf7 0x168433fc5a30ac9 0x1212341c3e10d03) (w 0x164c2ab468589a2 0x9b410d46878afe 0x1a2e21e84068d13 0xd54346c67f0aa5)) (q (w 0x15b62b7856c8d1f 0x12e2348c2a306c9 0x9ec1a5469388d6 0x1a5e24a84ae8d2b) (w 0x12f234cc2a506cd 0x168c294469b84be 0x1a7e32a85288d3b 0xd42350c0b50b9d))) (q (q (w 0x2d42fc46a384f6 0x14542b1854c8d4b 0x802353c19305a2 0x2a354c0a903d6) (w 0x139c28b46ab8152 0xcdc1a645178326 0x1abe32383548d5b 0xd32350c0af0d41)) (q (w 0xe9416c46b1874e 0x79c10046b38726 0xb2c17182cc8d6b 0x1ae62cf851c8d6f) (w 0x66a35dc2a506c9 0x1a742d0426584ca 0x1af626884868d3b 0x15ea221c4430969))))) (q (q (q (q (w 0x124425e46bf8b46 0x145628a81928d83 0xb62361c0bb0401 0x1b1e1b686c585d6) (w 0x1842364c64706ad 0xe44365c5d304a6 0xd3c17582d90726 0x92c2fa46cd869a)) (q (w 0x2e405e85d30d9f 0xd8c36680870016 0x1acc33446cd866e 0x1aae05e86aa8da3) (w 0x18441a782550bea 0xdb416c83a305d6 0x95619b86d10ba6 0x6c00580a90d9d))) (q (q (w 0x174c12a834d0696 0xac419b86cd0da2 0x541024255806a 0x9ec1a882e5059e) (w 0xce419d82d90016 0xdc424046cd88fe 0x2c16c81eb0d9f 0xd3c1a6828304f6)) (q (w 0xd42366c6ab0d9a 0x2c1d2827b0172 0x1b4419c833b05b2 0x1b561d286a28da7) (w 0x2a36bc4cf09ad 0xea236cc0b30146 0xd34368828706e2 0xcdc1b146db869e)))) (q (q (q (w 0xd3c363834c8dbb 0x18ea36fc6d90d8f 0x1b6c36b463b821a 0xd7c06e800b017a) (w 0x94c2dd435f866e 0xcdc36f83628db7 0x16f411385be8dbf 0x8ac11785f28b7b)) (q (w 0x12a424045bd8b7a 0x33c1a681f10be7 0x3e619b86df01f2 0x82a36fc1870332) (w 0x27c00546e184be 0x165c29640ab8156 0xddc1ed46e38a12 0x1204254834c8dcb))) (q (q (w 0x1ba6140840a8dcf 0x2a375c33905b1 0xd8c00d86ed810e 0xdc41ba834b069a) (w 0x19ec2c446ef866e 0x19ee130845905a2 0xd415883370da1 0x16942ac86ae8de3)) (q (w 0x148c29284e909d6 0x13a612f83b30416 0x1694275c5970aa9 0x11b4239869b06aa) (w 0x14f2274c3b309d2 0xaf429ec5690b2e 0x13222b4c3e10aab 0x165c29146af892a)))))) (q (q (q (q (q (w 0x12f410585238b4a 0x16ae02385aa8de7 0x101c20581a908a1 0x1bde2cb85088deb) (w 0x148237cc23f0941 0xa2437a467f8cfe 0x1bf60f382028df7 0xdea37fc3b306a9)) (q (w 0x101a1cac111072a 0x97c13944498892 0x1c0e0ef820a8e03 0x12f2382c14f07f9) (w 0x8e413847078d02 0x1392138c133025e 0x7ac04844e589ce 0x15662b7855889cf))) (q (q (w 0x97c38147098a4a 0x1c2e24b84808e07 0xf7a347c68f07bd 0x1074242470d8d1a) (w 0x127624e819a8e1f 0xd6c384c709041d 0x1c461d980cb03be 0x150237cc6f90901)) (q (w 0xaf428685418ade 0x13b427d4713831e 0x3d238ac0f709f7 0x137c00147178182) (w 0x13cc07b44df89c2 0x190632080f689c3 0x164238cc0490575 0x79c0ff45918a2e)))) (q (q (q (w 0x142631e85088e37 0x13b4287463d87c6 0x13b627685268a1f 0x89c37e45278416) (w 0xc6c31e818a8dfb 0x183c02485b703a2 0x144e28981928317 0x133a31ec4710415)) (q (w 0x11a41fc471d84ae 0x15262a482d08e3f 0x18aa390c0490bd9 0x18ca315c62909a2) (w 0x1c9631a872389a2 0x126c1e8811106f5 0x14742cf84f28e4f 0x167e00c82008a3b))) (q (q (w 0x14fa030c01500c1 0x1ca627b853f8b26 0x120411e82370269 0x1ca407b42378932) (w 0x1b84236869a8933 0x1cae27785210b42 0x9ca396c2270e35 0x89c321472f8a5a)) (q (w 0x1cce22584088e63 0x1b8439ac46d0979 0x1ce632b80f48e6f 0x136626d84d90005) (w 0x13dc26dc5930a15 0x1c2638483588a17 0x13d239dc0c106b5 0x1cf629684f58b2e))))) (q (q (q (q (w 0x1cfe1d9870d0dfd 0x16423a0c2570421 0x12f40db845904b6 0x14740fb45918972) (w 0x10407b474381ee 0x1d1e1d986188e8b 0xbac3a4c39105b1 0x1d223a5c34f069a)) (q (w 0x6c1a5874d8746 0xd8c3a580870016 0x1d1c01a82a9066e 0x1b7430c47478756) (w 0x1d3e20e848b042e 0x16dc03281390245 0x26c18d837d0bba 0x3dc1f083df0126))) (q (q (w 0x16423a8c4f10aca 0x154c2d086ff08d6 0x16860ce875109de 0x1bfc04d87150ab5) (w 0x8dc08783310bba 0x12409a85a10336 0xc1c2f6860f0bf2 0xd4c15882f50616)) (q (w 0x1c6211bc40d051a 0x9d42f680490932 0x1b9c25480930696 0xc1c1ae82550902) (w 0xa3411b874f0c32 0x1c3c3a38423006a 0x85c0c0817f0b8e 0x10742458213042a)))) (q (q (q (w 0x12a434a82d8846f 0xb3a12ac481092e 0x159400983e10626 0xdf413d84ef06a2) (w 0x1cfc16c800b0aa6 0xcc419c833b0dfe 0xa7c30c828d04aa 0x122c10982370546)) (q (w 0x1d1c211841d006a 0x92c2fc42378e1e 0xcdc30c42558bba 0xd412a83a70cd2) (w 0x1266274860686bb 0x8dc0b5828d06ba 0x8de38784a30e4a 0x1c921aec29f0d99))) (q (q (w 0xd41ae45a18946 0x1d2a1aec423083a 0x181a334c2b1066e 0x159427785210dc2) (w 0xdf439f83df08e6 0x1b3614686190766 0x13bc29d87190c1d 0xcc413a86ff0aa6)) (q (w 0x89c366834d06a2 0x186401a86ab0916 0x61a366c28d02d6 0xaa436646e78d6a) (w 0x1aac20e835d0cd2 0x1c3c11b85a1006a 0x89c24545a18b8e 0x17b2366c1870cd3))))))) (q (q (q (q (q (q (w 0x107411b85a10cee 0x168620e8676846f 0x17323a3c56507bd 0x16842f6474b84a6) (w 0x1d46144840a8e9f 0xd8a3a9c47306b1 0x121419b86c706be 0x109420e83dd0552)) (q (w 0x6fc01a86ab046e 0x1b1e00e800a86bf 0xd4423f833b040a 0xd43aac6ab069a) (w 0x1b5e23c86d68eaf 0x62c041811900fd 0x1b5c102814b00c2 0x1d5c1be83a9090a))) (q (q (w 0x171c212841d02d6 0xf7411b85a10d56 0x6e40df81c10e9e 0xc1c17f82d705a6) (w 0xd41ae835f0562 0x46602480f480c3 0xd42d080610d99 0x27407b4061883a)) (q (w 0x62e0a7818c8297 0x93412586d10bbd 0x177a0dcc337006a 0xaa40dc435d8496) (w 0x1c4430441b9846e 0x1b4c158435f8c36 0x9341af4425806a 0x5ac2e382370372)))) (q (q (q (w 0xa8c37841b9851a 0xaa41aec35d084a 0x6e4126872486bf 0xd6c34683e08373) (w 0x168639480f4884b 0x18a4366c28906a1 0x141c07b818b0126 0x154c1be84ef09e2)) (q (w 0xcec37f873f0016 0x1be4024828d0662 0x122c10a8213026a 0x1c941d9864d0182) (w 0xc1c30880490e46 0xa3416b830b053e 0x108c20e803502d6 0x6e40bf85ef0b8e))) (q (q (w 0x8dc1ae82370c36 0x5fe126823706be 0x6e62f483b30be1 0x85619d81ef0901) (w 0x8de053810d0121 0x1c3c030817f0bf1 0x24c38a857080c3 0x94c2e7417f87be)) (q (w 0x17dc15480f88617 0x13440cc85fd09d2 0x8bc11885fb030e 0x122c242822b0b7a) (w 0x107401a828d02d6 0x3e603080eb0846 0x10741aec22b0915 0x168c283435f80c2))))) (q (q (q (q (w 0x121411886de89df 0x107401a82a90916 0x3e40f980610846 0x126430c442386be) (w 0x108c1af816b051a 0x126619d86b08847 0x108c2a9c7250909 0x18ec0804423883a)) (q (w 0x7442dc80d5025a 0x97c01a80ab04e6 0x14a414684e90c36 0x5ac38185210b46) (w 0x9cc0e885b88157 0x92c2ef80ab0286 0x61c2f781c1037e 0x168c24585290462))) (q (q (w 0x5ac12f87030a42 0x1843928609006a 0x3e41af8423083a 0x2ae126841d090a) (w 0x3e611f823d0901 0x17e20e0c22f0915 0x2ac030823d845e 0x842030c41d0916)) (q (w 0x121a055c2730d3e 0x93431b423f844e 0x1c3c030862309aa 0x108e1e286dc86bf) (w 0x94c2f0839b0ea9 0x17f426a8637006a 0x1c3c030862306be 0x1486126862086bf)))) (q (q (q (w 0x187a2dcc337069d 0x184387835f09a6 0x7dc23883fa86bf 0x177e2cb85a48b9f) (w 0x17de21883f30855 0x1cb22fdc3c106c1 0xd922cfc1e70b3e 0x10c2d945fd866e)) (q (w 0xd410e461b8092 0xc2423346218066 0x115422b86a68c47 0x18ee1f984288c6f) (w 0x80a34fc4350915 0x1b460588109002a 0x15da369c0b50405 0x177c2be46d78ade))) (q (q (w 0x15fe2c9857e8bbf 0x15ea36fc39f07dd 0x107410e44ef89de 0x30410e441d86ca) (w 0x164c2ba457b82d6 0x164e00b834e8aeb 0x802378c4310915 0x2b410346f9816a)) (q (w 0x9060878240815b 0x183a381c3990969 0x10aa387c6190522 0x2d41a747118056) (w 0x1ca617383ee8e2b 0xd9a272c4e50005 0xf0c1b3473f8776 0x1d3e0c2821c8787)))))) (q (q (q (q (q (w 0x80a132c26b04c9 0x6fc10e426b82ca 0x12fa0dfc1e70c86 0xa9c16646438d3a) (w 0x1d660e885b68eaf 0x14c23adc3e50211 0xfc420a45318a66 0x1cc18845338522)) (q (w 0x1b5e36b84f88623 0x15f23aec0310431 0xe641a6457d8b2e 0x1d7e24684ba8b2f) (w 0x176a3b0c2530ba1 0x1d96317876384a6 0x1a223b3c2530ba5 0x1332069c1e701a6))) (q (q (w 0x1da624e819b04ce 0x34a03bc30f00ed 0x89c2cf40d3844a 0x1dae26a84888b3f) (w 0xa271c4e30005 0x14440c9400389ba 0x13762a282d08327 0xb42288c54705a1)) (q (w 0x153416845458a96 0xb462a782d08a8f 0xdae2d1855d06d5 0x64a27cc56f09f1) (w 0x166426e41938b32 0xe2cd800289bb 0x14da288c59b0a21 0x16342a245378b2a)))) (q (q (q (w 0x13f62b184fc8a8b 0x151a271c56309c5 0x1432c45478ac6 0x15360a785ce8a97) (w 0x8322a7c2830015 0x12c22aec5a909da 0x15be1a6856388ee 0xa4c26f458d8732)) (q (w 0x16561ab835b066a 0x2a185c24d0615 0x166e33c85998676 0x7fa2d1c0c106c9) (w 0x6a422741ff8032 0x196624a84cc8b9f 0x1b023b6c0c309bd 0x11dc1b246c1875e))) (q (q (w 0x1dc604c80f68edf 0xe523b9c1e90481 0xe5624b83cf067a 0x7ac19f80dd0121) (w 0xf7a3bac0a5021a 0x79410647778d02 0xebc1ef41e58186 0x1dee239820c8ef3)) (q (w 0xa2a3bcc3810ef1 0x2ec1a6477d803a 0xb223c0c3a70eff 0xbc425847838542) (w 0x1e1e05e834c8f0b 0x82a3c4c09509c5 0x164042478b88da 0x31c3b6478d80c6))))) (q (q (q (q (w 0x1a6607186988edb 0x1dfa330c66d0cc1 0x38c35d478f866e 0x1e461ea83668d77) (w 0x1e4e0d881b30975 0x160e26e8583088d 0x6c40d7878b0f25 0xc7426e85508363)) (q (w 0x15461518360863b 0x14d23c5c1a3088d 0x46008827909ca 0x129213cc26d0cb1) (w 0x129622282dd0e3e 0x161a29ac3150a91 0x12f22c3c78b0a2e 0xaf238fc25b0926))) (q (q (w 0xbec25c478b8092 0x6323cac3b507c2 0x2f40054797801e 0x13dc26d818e8f33) (w 0x3dc28581908f37 0xd3c17583a88f3b 0x1e8618982cc8f3f 0x1e8e0e581cf0a29)) (q (w 0x14f61f0853d057d 0x1b8e13986e3031d 0xd920b6c16d04ba 0xf8a3d2c2a501ce) (w 0x9141c445558aaa 0x137626e86a70abe 0x3da2afc71f0d4d 0x190c139471f8e7a)))) (q (q (q (w 0x198632a86608c87 0x8423d3c4770695 0xcdc2a847398e72 0xd3c175828a8aa3) (w 0x1c05487a9869a 0x1dde3bb8644800f 0x5a236bc6d701ed 0x1eae113871b0b3e)) (q (w 0xaea38fc71f04e5 0x2f429f834f04ea 0xa3407a800b09ee 0xd8c1b080c101c6) (w 0x5fa3d6c337000e 0x5fe1a5834f06fa 0x1b161a686c5069d 0x151a3d7c4ed0b01))) (q (q (w 0x5b23d8c3b5075e 0x195c108416d8396 0xed41d785488caf 0x124c0f186f28f67) (w 0x5fe19b817e83c7 0x124e32a866d0e6d 0x1cde049837d0d59 0x1b122d1c28d0b45)) (q (w 0x73c26e47b5817a 0x9cc360864507be 0x14fc298866d0ad6 0x12fa26ec5430a76) (w 0x3d427d84590b52 0xd9429b80c10b16 0x1c6214dc28d0536 0xc5418b829b09ba)))))))) (q (q (q (q (q (q (q (w 0x1bbc3da429b8a7a 0x39c15484810016 0xd8c1b084410832 0x79c19b848b000e) (w 0x134434b4419844e 0x106620c85fe89bb 0x3d229bc1890092 0x1062285c18f0a16)) (q (w 0x87220cc1890f5a 0x14b40b584f50e2e 0x106229dc2730dc6 0x1b1c1a744198a6e) (w 0x39c00580bd0dfa 0x122c0038441083a 0x17fc11381e7066e 0x1bf229bc1890092))) (q (q (w 0x39c00586c7017a 0x122c220817f083a 0x1c30381e7044e 0xeac29b8189066e) (w 0x12430744198832 0x14de30787ad083b 0x13c414d81710925 0x24c00580f70042)) (q (w 0xf5416c86c5050e 0xf5c31a825f079e 0xeac0b6817f04ea 0x183c20e8337000e) (w 0xf8a0b6c5370832 0xe1c1ef417f8632 0xc6623c82028537 0x3dc20cc63f07c1)))) (q (q (q (w 0x124e23f8200883b 0x38c29bc2af06c9 0x15ae14e82d88a87 0xa8c2a884c30859) (w 0x1bbe19b86748d2f 0x9fe193827f059d 0xd941bb827b0ad5 0x374048834f0dba)) (q (w 0x24619b81eb0152 0x1bbc04886bb0015 0x13c1664091866e 0x198612f866086ef) (w 0x10ac21381c3030d 0x1c5e27a872e8dfb 0xcba13fc05904fd 0x5b238cc2cd0d6e))) (q (q (w 0x2a41a740918122 0x1cbe0b886e282db 0x12c20ffc1ff0401 0x71423247498e92) (w 0x1e163c284dc88cb 0x2a3d6c3710941 0x1a0425c47b5867e 0x123425c468187be)) (q (w 0x24604886188f6f 0x1cb23dcc06d00f5 0x12543d584af0352 0x11fc10244af89a2) (w 0x1eee18184668f57 0xfe613b844507f1 0x1042222c2ed0515 0x116a17dc2fb05ee))))) (q (q (q (q (w 0xf341b045898b12 0x109c1af84288f7b 0xc24159435f896e 0xa040b4441b8836) (w 0x1f0618d83e08f7f 0x1f0e02e80b30211 0x40a3e2c4d30911 0xe641a847c78146)) (q (w 0x1f2e23f87148f93 0x1322368c6d1002e 0xa4388441b8836 0x1f3614885688e23) (w 0x1f3e10e80290209 0xd5a3e8c3870bdd 0x1a341ab47d388d6 0x154084468d87be))) (q (q (w 0x1f5e029800a8fab 0xd941b183070565 0x34408347d9867e 0x12e025813d0fb7) (w 0x5a23eec37d0d19 0x4223efc01d0806 0x1efa3f0c103004e 0x18421447bf8506)) (q (w 0xfcc2034061884e 0x38400547e38862 0xd423f3c0db0fcb 0x6142fb47e98f7e) (w 0x79c3ae87308fd7 0x1c1e38383de8ebb 0x1fb621883f300c1 0x1fbe06280c909c9)))) (q (q (q (w 0x16562a482d10b2a 0x1fc61ad86870821 0xd2a3f9c6870829 0xa041a547f5866e) (w 0x1fe61f883fa8fef 0xeb43fdc3330d19 0x32c1ac47fd86fe 0x20061f984808fff)) (q (w 0x6e1a5801b0699 0x81c10081eb0d8d 0xecc12f86629007 0x2e41418350900b) (w 0x117414f8426900f 0x202e0d481669013 0xb2a406c281069d 0xe9c259480f8546))) (q (q (w 0xd8c18383649023 0x204e1178200860f 0x1ab240ac3a30d59 0x134432c4817874e) (w 0x206e21a84849033 0x20761a682eb069d 0xff23cfc79f0699 0x9ca1fec51f0aea)) (q (w 0x123434d451f83a2 0x1a6e29f82ba8aeb 0x12ea2efc5df0821 0x10c4242481f84be) (w 0x208e26984849043 0xd820a0c14107d9 0xcc1b143ed866e 0xaac1b3482586c2)))))) (q (q (q (q (q (w 0xcdc41242ab81c6 0x60c1868466904f 0xb62414c42b084e 0xd941b38301067a) (w 0xa401882cd0d6e 0xf0c41483668d6f 0xf0e157842b0062 0x59a415c03106c9)) (q (w 0x1eec166482d889a 0xaec32987fe8f77 0x4ec1f546538092 0x20c61e483e6905f) (w 0x119626484650999 0x16062c084ed0dc1 0x1ac2370c3b30ae9 0x20d619b8833815e))) (q (q (w 0xde61bc83730699 0x1a62394c7290969 0xa041a84699878a 0x20e619d880c906f) (w 0x17ea41dc3c907d1 0x11dc25645fb866e 0x12b617182e70696 0xe7e1cf813b07d1)) (q (w 0x20f60ef825f0419 0x20920a0c3cb0281 0x10dc245483f867a 0x12b617284ac9083) (w 0x10aa421c22f0911 0x10d415186fd0d6e 0x211634184be8d6f 0x13a233bc43f0ced)))) (q (q (q (w 0xa0416344e982e2 0x21261598360908f 0xd8a425c2810fe9 0x2cc082484d867a) (w 0x102c4058406909f 0x28c41c480b88f6 0x1f3e06b87ce9073 0xd2a428c4d10911)) (q (w 0x2bc18548538732 0x164164430b816a 0x215e332820e90ab 0x99e24e82670ee5) (w 0xd9c1b182af0f69 0x1ed600e81668ee7 0x104420a81b502ed 0xc46190831082ef))) (q (q (w 0x216619d80a909cd 0xb62089c2390225 0x83211cc31f064a 0x194432a80cb0cca) (w 0x26c1d385dc864b 0x1ef619e87bc90b7 0x1a52089c113025d 0x1a1c1ad4695872e)) (q (w 0x1ad242ec2910a66 0x1b0a42fc0f70126 0x1222430c22703ce 0x74438f4863844e) (w 0x60431d471f8086 0x1a4e34983568c77 0x1cca432c47f0405 0xcdc406486782c6))))) (q (q (q (q (w 0x21ae21d848a90d3 0x21b624683b30971 0x101a437c3090561 0x8a4245487185ce) (w 0x21d6115876a90e7 0xfba43bc4d50909 0xb7c1c448798602 0xbdc23586fe90f7)) (q (w 0x7b4120487d8f2a 0xe761ce87288483 0x1f62394c2270eb9 0x12543c2475d8012) (w 0x7640ca81da8f0b 0x1e19d800683b3 0x12920edc4d10f09 0xfc438244a585be))) (q (q (w 0x1e1604c87888e0b 0x1e261d380bb0add 0x16ae30d85ab0b81 0x1f660b9803b0319) (w 0x215a25ac2ed0969 0x1ffa42bc6550ca2 0x3141ac465d8cba 0x7da43fc291066a)) (q (w 0x8d410543fd87fa 0x18f631e84128417 0x100e00e84030515 0xfc4208c2910821) (w 0x220e06580f29103 0x2a442c0c506ad 0xd62443c0d9019e 0x1aac1a643598522)))) (q (q (q (w 0x5560cf81549113 0x21720cfc0b10fa9 0x130424047d58182 0x222e22f84ce90bb) (w 0xfaa446c31b0c1d 0x1344357487990f2 0x9c0158366911f 0x215614188549123)) (q (w 0x224e24883b70971 0xf7a14cc5390531 0x21ca29cc3e105be 0x15142b048958876) (w 0x162a2b0c87b0a8b 0xbf4149845909be 0x21ca22cc6390dfe 0x13941684437886e))) (q (q (w 0x83c23884128b17 0x49c09148738d7e 0xbac25a41278242 0x6ae0d5812285d7) (w 0x9aa25ac2230e35 0xd4243dc0b1044a 0x83244bc2830166 0x1f2a44cc1df0196)) (q (w 0x1f2e3f082011006 0x212641383371091 0xa6244dc0cb06b5 0xa3439d429989ca) (w 0x1ed4203473b8442 0xa2400f47b58812 0xc40c3401f80c6 0xecc402835a80c7))))))) (q (q (q (q (q (q (w 0x79c11286d2913b 0x1dee3bd87fe844b 0x227e1cc83370035 0x54a450c25d0d4d) (w 0x92428b400f801e 0x191c31c41538486 0x1a9a451c6510cda 0x229e12388a584a2)) (q (w 0x1222415c0351055 0x157425f48a98456 0x32c12f88050cca 0x138c28248ab8766) (w 0x103c379450582ee 0xecc402889d0cca 0x103e065825f1156 0xd32379c37f0c6d))) (q (q (w 0xa2c1a548ad88fe 0x11bc20848af8036 0x1694275857d0c72 0xea2208c3b310da) (w 0x13ae1a5834f015e 0x15d433186650ab9 0x97c31cc0cb0abb 0x199612f872e8cc7)) (q (w 0x12e2397c3b31135 0xd52436c3b508aa 0xede1488333076e 0x5360a681cf0321) (w 0xcec0f780db046d 0xafc17083e2846f 0xc28d42bf862e 0xb860e98041007a)))) (q (q (q (w 0x1452072c0e50845 0x422211c26104b6 0x11a4209451b802e 0x5fe1c1817e8827) (w 0x3ce01d80c901e5 0x6340c881af02f1 0x6340aa818e82f3 0x34e069860682ab)) (q (w 0x1e5a0c6c1850855 0x1b401b4797801a 0x116e0db845a806f 0x2a44dc44b02cd) (w 0x97428a48b1819a 0xbcc0d5844e9167 0x40a0d5c1230966 0x44c09942f38182))) (q (q (w 0x145203ac0d100ea 0x222a068c2430492 0x4f42d6411384de 0x4dc2e6444f826e) (w 0x194087819a8b5b 0x12d2087c123023a 0x98c0cd411d82ba 0xfc40bb415d84d2)) (q (w 0x12d6311842882ef 0x1ffa133c2670335 0x32c07847f38fe6 0x102417684509117) (w 0x1c5e38b80f4916b 0xad2231c463099d 0x22de16582cf05fe 0x1fc245cc4530859))))) (q (q (q (q (w 0x3c21dcc3b9052a 0x9a4110451d8a3a 0x1e8601c87a08fe3 0x22e2417c3cb105d) (w 0x96445948b9851a 0x1426284819084b3 0x1184186830f04e1 0x132c186865884e3)) (q (w 0x21bc37e44cb892a 0x1d0627687408cb3 0x102a221c4430a99 0x10aa437c4071136) (w 0x12d4215489b8062 0x9f613e8448896b 0x66a224c73503ed 0x160c3fc42418482))) (q (q (w 0x1cd600281668b07 0x13a23fcc16b1171 0x22a430344e98522 0xeac13c48a98b8e) (w 0x20c618f883084f3 0x342459c0430f39 0x57412048b989c6 0x108a120c4b30896)) (q (w 0xec07a48bb8a8e 0x22fe024841c917b 0x18ea3f8c1810fe1 0x117432d48c188be) (w 0x21ee0f3887a9187 0x1d20d1c1a30b0d 0x117413840758012 0xe9c456820084e3)))) (q (q (q (w 0xb5c03a45878176 0x12be257863480eb 0x1a7a456c4d51035 0x12444148c5845e) (w 0x231e274862c9107 0x1ebc20a48c98c3e 0x19b435c8448882b 0x1c22224c5290a56)) (q (w 0x11c606587f308e2 0x118a295c0430e2d 0xd7a231c3d904de 0x1c5e1f9843108ba) (w 0xfaa33fc67f07c5 0x20ea1c6c38d077e 0x11f410d43eb863e 0x1fce153800a8f5f))) (q (q (w 0x114c1108257097d 0x304215842d08fa 0x19b437f8357051a 0x68a37fc3b30ca2) (w 0x15c42a682bf0486 0x72c35c85730a7e 0x1e7427984f709f6 0x68e024814f01ee)) (q (w 0x191c25c87950cf5 0x11ac2b885a90a72 0x1240a787428a9b 0x1ae42b984428cf7) (w 0x197e32f80f08887 0x7da224c44904e5 0x7860f080c50a3a 0x7dc23687950b21)))))) (q (q (q (q (q (w 0x1ae433685710492 0x53c27984f109f6 0x1e8c211844883ef 0x138c0a782430492) (w 0x7dc07b80f3007e 0x3ce0a781e10766 0x7de19a80c50cbd 0x103431a80f30c4d)) (q (w 0x112632580f081e7 0x17e426880f30bd9 0x68c30740f3890a 0x21dc30f41a38c4e) (w 0x68a079c0f30a3b 0x17e42f684a3086a 0xe6422184e08c97 0x183c30f804909aa))) (q (q (w 0xe7416c44438c4e 0xe3609d838d10f2 0x17b432584350885 0x12c2079c0f30bf2) (w 0x3cc2e3439d892e 0x12ac00c87e881e7 0x1214203886f0352 0xfcc221c2810dd2)) (q (w 0xc5445d44e18862 0x224c45f84bf0a72 0x15c4278866d0766 0x192e02480f709f6) (w 0x9e41ef837d0961 0x192c3928635092a 0x3dc27d85710492 0x128c30786070092)))) (q (q (q (w 0x147427087ed08a6 0x17e42f680f30862 0x29c24c40f38b8e 0x126631f80f084f3) (w 0x1d44270c01906a1 0x21f41f0463f8512 0xa6617e82988c97 0xbf61f984330dd1)) (q (w 0x1cc09983010105 0x3ce21b80f280e7 0xecc1ab83330a99 0x3ce07986068cbf) (w 0x114c21681c70e75 0x11ac32384b904ae 0x19b432883b30dfe 0x91412785148973))) (q (q (w 0x191e171828a8a2b 0x1cbc42b87f90d25 0x1bfe0ed82d88d73 0x134440c84cb07a2) (w 0x154e25185528e77 0x32c328866d0d71 0x1cec31a46b98766 0x195444c883d04ae)) (q (w 0x3cc06580f109e2 0x1ac2079c5c70bf2 0xb623a1c3a70ac6 0xa4c3264795850a) (w 0x98422c4293807a 0x165419988930d82 0xa6222cc3b3062a 0xd6c34980490076))))) (q (q (q (q (w 0x32445e429981ea 0xa4e06482928b2b 0xd4221bc4370c0d 0x1d1a2a7c2790a9e) (w 0x13542c646938766 0x3cc049861f0e8f 0xa6427d854c8fd3 0xccc3368097013a)) (q (w 0x173432883b306ae 0x10341ab83310d62 0x19441d9809b0126 0xafc22c83e08533) (w 0x11661d985410ada 0x116428681f502f1 0x27404b80030a06 0x19b4328840d0c1e))) (q (q (w 0xa642f680ed0192 0x177442d854e82f3 0x12e40c2809b0126 0x16620bcc179086a) (w 0xb3c1a682a70506 0x183c0fac435059a 0xe4390837d0626 0x24c07a83df07c2)) (q (w 0x5e41d9856509e2 0xcec388800a8533 0xd341a8801708f6 0x1ac20fac43503ea) (w 0x4e408787f108fe 0x7d444685dd0b6e 0xf7c1f0837d0626 0x5e42b282990182)))) (q (q (q (w 0x181c1d9809b0126 0x26e3f4843701e6 0x20f440285230d91 0x32c3f483b304be) (w 0x1e5204dc5f90136 0x26c31a40f38672 0x5e620c80f48137 0xa6622e83d9111d)) (q (w 0xa64268874d0cf9 0xccc1ab409b8136 0x43e09c810e8833 0x14e41f087790a69) (w 0x148e04d85c68973 0x17b229ac3850d4d 0x1b403e45418eb2 0xb8c18182d880fb))) (q (q (w 0x153e14588528a9b 0xfbc25884ad08ee 0x22b405980ff0862 0x1dac43b839909aa) (w 0xce41a543ef8e8e 0xd52358c391095b 0x1b94099435588de 0x1ce0388073025a)) (q (w 0x1f52096c3390901 0x1b2610c821b02d6 0x62e29984ef0315 0x105215ec5a10579) (w 0x11cc384820f08de 0x15ec299441588e2 0xa4432886bf06b6 0xe6400d854e88df))))))))) (q (q (q (q (q (q (q (q (w 0x1056065841488e3 0xa4420a447382e2 0xab421744ef82e2 0xf9a0c1c4610306) (w 0x11dc2384461863e 0x153e23b885288e3 0x111638184b1088a 0x16861cc857b817a)) (q (w 0x1c0c25883ff0a9d 0x1dea1ffc8770732 0x10b432a8651051a 0x1ce407a816b09e2) (w 0xe141f1454f8196 0x72c13946e5862e 0x97628a825d0e07 0xd34080833b0fad))) (q (q (w 0xe9c44b866f112e 0x9843814101815e 0x1c263d384b08e07 0x6aa1c4c5450711) (w 0xfc3b841ab874e 0x52e01f814a8a8b 0x192e33686510c95 0x6aa069c0d30bf1)) (q (w 0xb3a3b8c0af0286 0xc8416c44338866 0x4dc080477b864e 0x183c3d3c5dd0203) (w 0x1f5e01184de8fab 0x14cc28881b50b11 0x25c27241b59102 0x10f437444e5813a)))) (q (q (q (w 0x14ce19c87268a23 0xd6a2c4c83105b1 0x2212374c0c9052e 0x21fc2824335866a) (w 0x173c10245058522 0x1d1427147278966 0x101410247458f0a 0x17b44648724880b)) (q (w 0x1fa625184850c1e 0x11043f4835d0c0d 0x194435f85048fd3 0xf8401e80410aca) (w 0x1462282c2910ad2 0x14720c9c1d30326 0x27445c41d38882 0x5bc0b981a3012e))) (q (q (w 0x17b431380490316 0x18b43f484a30b8e 0xa5c326417383a6 0x183a01dc0c90076) (w 0xe0434740c982e6 0x2643f782d10666 0x32606485f882e7 0x326064844110ed)) (q (w 0x13c42ee817301ed 0x19342378315062e 0x12ba0b9c2910ad2 0xa4423986070766) (w 0x62c0b986268317 0x181c11381e70b0e 0x187c14884730092 0x11042f681c10b8e))))) (q (q (q (q (w 0xc542af41738192 0x5ce0b9862c8317 0x32c20788050fa5 0x5cc30741a38766) (w 0x3242d0858c82e7 0x3260b984d502e6 0x5ce023850907c1 0x13c427d86510cbd)) (q (w 0xc6c0b941d381ea 0x12442af417383a2 0x14c433687030b22 0x159413b828f081f) (w 0xf8429e85690ae2 0x103c2b2446f8766 0x1c0c28a440f8ae2 0x1de40e5818a895f))) (q (q (w 0x6440a686e507c2 0x14bc33686f70ada 0x12ba0a6c5290a5a 0xc5c20787790a8e) (w 0x62e1d9846f062a 0x54422c4191849e 0x14bc0a686510cda 0x53602483b30a52)) (q (w 0x32c30185d10322 0x1d220a8c049018a 0x18d424a829903b6 0x2bc3a141918192) (w 0x17620e5c7890a46 0x92c2ee42998496 0x3240e58254881f 0x1240a881d288b3)))) (q (q (q (w 0x17b40a8c5c70c1e 0x11644218489044e 0x3240e58191081a 0x20743be41918c3e) (w 0x81c409847f0e2a 0x1aac37341cb816a 0x79c39482190302 0x18d222cc523044e)) (q (w 0x97c2f2446f82a2 0xbb439344af8be2 0xd4423b847f1022 0x14261d380bb0f02) (w 0x95c22c846f095d 0x74a22cc0c9081a 0x11bc2f885e50196 0x184a237c5c70e42))) (q (q (w 0x54623785e702a2 0x189c2ee814d0315 0x14ec0e981cf018a 0x17b439285c70092) (w 0x5440f382270c1e 0x128c291850908b2 0x53626880c9081a 0x53c0b987710b6d)) (q (w 0x11dc28486270bf2 0x128c39283b31066 0x5ce11781ca82a3 0x40c02ac0551161) (w 0x4f402586d90212 0x5460a882548317 0x20cc23b85ad0355 0x178c12585cd015e)))))) (q (q (q (q (q (w 0x187c0a6817302a2 0x148a0a6c60f0322 0x13543a385a107de 0x121a064c14d0192) (w 0x5360e3821f098a 0x213a0a8c0bd04d5 0x10042e7417380ba 0x8fc39684dd03b6)) (q (w 0xbec17c83548323 0x71e1c985328357 0x3607a800d01e1 0x5d60ba82970829) (w 0x159407a807907c1 0x72e065832509e2 0x84400687d701e9 0x15c427684fb03ca))) (q (q (w 0x72c1d882d102fe 0x91c0e685130a2e 0x32c3fe827304a2 0x5fc011858a8397) (w 0x8441d8800d01ea 0xc9427a856d03ca 0x14a4296852f0caa 0x3606587fd0396)) (q (w 0x8e1f98431084d 0x16ca0bfc05d1161 0x40c3f0817f00aa 0x11fc40e40558212) (w 0x72e1bf82d082ff 0x6d20e6c4310815 0x1afc1fc835906d2 0x13c417c85730ca2)))) (q (q (q (w 0x193407a82bd09e6 0x3040e9c29107e2 0x95604885e8847f 0x188a135c39b06a1) (w 0x10c42fb84291046 0x134c1cd882e852f 0xbee1cc844485f3 0x119a192c39b0f1d)) (q (w 0xd5621584270386 0x46a1acc4350df9 0x17cc431411b80ca 0x8b4420436983ce) (w 0xf2409f80748803 0xf261e0882480eb 0x4b2206c3bb1049 0x1a6c27b412d8936))) (q (q (w 0x21c437a44158092 0xd3a22cc2c7088b 0x25c001446f8166 0x121e027807c8007) (w 0xd3a26ec2530bc1 0x81c201c81d0806 0x147624987a88a33 0x14ce18b838307c5)) (q (w 0x2a0bcc04902f1 0x184a29dc3d5104e 0x138229ec63109de 0xa0440544e1803a) (w 0x214182807a8abf 0xc162af880c80f7 0x13822afc3cf1099 0x162e05980150eb6))))) (q (q (q (q (w 0x10921fec3f107f9 0xd3a2c6c3b1062a 0x164619b801d0032 0xd822d0c3d50f29) (w 0xd9a2d6c427061a 0x1bf2186c309061a 0xcec0b643679136 0x16ce3c2825c82db)) (q (w 0x21321fec14f07f9 0xfcc0e645cf8776 0x17661e78794839b 0xd32237c28308dd) (w 0x2bc13545e18726 0xcec054834c84d7 0x17421982b48bc7 0xf9428d405d800a))) (q (q (w 0x166215ac01b069e 0x1f84084834d002e 0x5e0a2839b04d6 0xb1404684030da5) (w 0x40c3f081090016 0x124c1a6871507ca 0x162c43282b4811b 0x236421848b011a)) (q (w 0x51616982d70751 0x1b8a135c439108d 0x134c46142b5808e 0x10ce21f8484858b) (w 0x15da249c81b0191 0xa3415e451b8ada 0xcdc36e83610182 0x5e42d18568857b)))) (q (q (q (w 0x2fa0bcc2bd0756 0x15f431e42bd800a 0x227c17d436189da 0xd842d242fb89aa) (w 0x18e21b0c4bb0b52 0x45435044bb8766 0xd8c1ba84808aef 0xf8a044c0870112)) (q (w 0x20fc15943638932 0xf426f42b38f7a 0x354426403d8082 0x126632d864e86eb) (w 0x162e16b83bb1091 0x164a0a0c32b0281 0x1bb436e432b8166 0xcdc2a14593904e))) (q (q (w 0xaf600482bc8b47 0x2022f2c7b30971 0x126c232406d80da 0x6c2c986ac8103) (w 0x51c1f44465866e 0x147e12f851e828f 0x1fc041814300d5 0x17c60e2846680d7)) (q (w 0x6aa001c09d0005 0xecc32541ab85ee 0xc9e193848685ef 0x139a1a0c3410d9d) (w 0x85e0f38201042e 0x60431d81c50441 0x120424e84b4838b 0x6641f981e70676))))))) (q (q (q (q (q (q (w 0x2a410b4487832e 0xfcc19d80f9090e 0x121e0548204842f 0x79c0c0819b02c6) (w 0x131c2f84181842e 0x21c04582210902 0x10a4215830903ce 0x812045c3f30302)) (q (w 0x125c16c449d82c6 0x1eb444445f184fa 0x23c15884810be2 0x66c46081c501be) (w 0x10a4184808b093a 0x2410b81810856 0x2a045c1e707e6 0x23e00581650ea2))) (q (q (w 0x22c1f98429030a 0x12741a3840a82cb 0x131c132848102c6 0xcc0e282210c46) (w 0xfcc04781850856 0x22e0b2808b03ce 0x1c2a0b2c2af0319 0x10c40454181867a)) (q (w 0x128416b84668117 0x117409682d8831b 0x35e06b874e825b 0x7162d58759031d) (w 0x188210bc795080d 0x6141158431029a 0xaf20a6c00b0066 0x11fc0bf834b074a)))) (q (q (q (w 0x99422687e282ff 0x22c3ca817f0442 0x2c01982d9030a 0x20b40e6414d829a) (w 0x10c41f98795042e 0x886269886282ff 0xf6a02ec05d02cd 0x137a132c2d305aa)) (q (w 0x1a9a1edc5450b2a 0x6dc3db44c78a66 0xf3c1ba41b78c8a 0xf3e26a83fe86eb) (w 0xb1219ec33d0819 0x13440c842c5878e 0x7e05c801e8323 0x12621ffc2a90b59))) (q (q (w 0x11541dc440d87a6 0xa5e1f982968773 0x22ca24cc28f0b19 0x744295454583a2) (w 0x78604b81e08a57 0x1bd216fc2df0ac1 0x15861f9835105e2 0xb62193c067064d)) (q (w 0x1b2a191c3230652 0x8bc26a80b5002e 0x16362fa88430bea 0xe361d084d50719) (w 0xb621d0c8430bf1 0xbfc16c4595872e 0x142e021850a8b57 0x5022d6c0e10e9d))))) (q (q (q (q (w 0xe3c1bd414189a6 0xe2c3fb41118222 0x15c417b437b8672 0x1bf21c7c4f109f6) (w 0xf4426645f18562 0x2d404643d18936 0xcac00a8864811b 0x79c10e40b5816a)) (q (w 0xcae0248640843b 0x198a1bbc2a706ed 0x1d4c106449b8766 0xd42106c6550ca2) (w 0x4ec36f4287850e 0x106e241841a8be7 0x147e2d485310a3d 0x1c0a2fac2510a2d))) (q (q (w 0x15b417b46138d3a 0x17217bc5290a5e 0x1bd422c81a905ce 0x1b8202ec1cd0fc6) (w 0xa3c2b444598a3e 0xccc347428f862a 0xc541f0451f875a 0x6bc0d9841687c3)) (q (w 0x51e1cd8146882f 0xb62040c2d70101 0x1ea219ec33d0792 0x14dc00543c98b32) (w 0x18861cb82868b33 0x1f6a07dc0fb0da1 0x284005463180a6 0x2e433340a18402)))) (q (q (q (w 0x1a3423587068c73 0xefc088446b8766 0xefe06e86dc8223 0x19ca31dc3970d45) (w 0x200c2dc463d81ba 0x39c06f800a8c83 0x36e06d800a81bf 0x2a14ec29d0bf5)) (q (w 0x14e41c440138026 0x17ee1c186f28713 0x10c41f988b50399 0x17e2325c1670c8b) (w 0x15843f1465f849a 0x10c417e828103fa 0xd9c29b45618de2 0x6543da4367855e))) (q (q (w 0x1c0c068453788ce 0xa2417887e281a3 0x10c41f9863f0df6 0xde2346c00b0ccf) (w 0x5340e38135057a 0x2c3f5802f0066 0x22c1ae8667042a 0x18426084c50986)) (q (w 0x135c38b843107e6 0x1a320a6c3dd1042 0x1ed20e3c3f3042a 0x18fc00542bd88a2) (w 0x1ed425384ab042a 0xcdc1ff8467032a 0x22c44a848502ca 0x186210ac3f30862)))))) (q (q (q (q (q (w 0x1a36045814d0a46 0xd7434686850429 0x53421883f300c2 0xcfc40040618c0e) (w 0xfcc0b286c703de 0x16440b3414d8862 0x22c3f181cd0352 0x59414480de82cb)) (q (w 0x6042e784d683df 0x208437882130f2a 0xd7c21481ef02ca 0xfcc21884270552) (w 0x1dbc26086228303 0x10243da814d032a 0x2084045843107e6 0xbb42af82d8829b))) (q (q (w 0x7bc0c0830d029a 0x71a0a6c60702ca 0x65c311818d0fd6 0x135415e8165832a) (w 0x2084045843107e6 0x185429184d68303 0x6061768180831b 0x13540c081650f69)) (q (w 0xd7441083f3031a 0x14820b2c08b0862 0x10c40b2868509a6 0x596410808b0bf2) (w 0x1f8c0d4866702cd 0x18520c0c1cd0116 0x71a0c6c52309aa 0xb5c15e81970942)))) (q (q (q (w 0x22c1f982b105a6 0x6140c082810862 0x594214842706be 0xd74410818d0302) (w 0x22e045843107e6 0x59640081970941 0x181c030814d0115 0x127c1b7880080c3)) (q (w 0x53612686328117 0x186303889500c1 0x10320c0c70d06b5 0x17e20c2c45d0552) (w 0x71e126818d8df2 0x17e200bc0af002d 0x89c2d641ef90c2 0x22b417d421383ce))) (q (q (w 0x53443a85230c32 0x167c00542158bf2 0x89c34f80070426 0x84e3038061042a) (w 0x35c05080b10d69 0x2860f382270b8e 0x79c12986c30bb9 0x187a06bc2270c66)) (q (w 0x28605085ed0122 0x35c10ac69f0191 0x17e2050c2270142 0x181c10980a1029a) (w 0x35e0308437042a 0x197a10ac0df0b31 0x10dc30382130142 0x852158c63300c2))))) (q (q (q (q (w 0x17741d382790036 0x17e415883370496 0x10dc30382130142 0x35e06b861900c2) (w 0x92c2ee83a70299 0x103a158c3370036 0x85434887a9014e 0x37e19b82b101be)) (q (w 0x37c30c809b0299 0x17e406b822b0b8e 0x181c21b80610142 0x1240bc40618426) (w 0x35e04885f88143 0x6a06fc47b0d21 0xa43dd41798d66 0x8242fb83590386))) (q (q (w 0x121a0e1c3f300c2 0x13c005421383d6 0x2f4119405980b2 0x106210ac89706a2) (w 0xf541f642b1875a 0x221c2cc42bd8552 0xc3605180b305db 0x1ea219fc22f0cbd)) (q (w 0x1acc143417982f2 0x494090428785b2 0x1a61d280690246 0xb32090c8b10205) (w 0x8c42e341238a9a 0x19b440f41259082 0xfb606c800a86df 0x1dac410857b0465)))) (q (q (q (w 0x135445683990e8e 0x1b6a206c0610412 0xfbc0a644198736 0x1dca1f7c5c70c3e) (w 0x8bc04643ed87da 0x171c30f83ef0bf2 0x6c05182ec811b 0x17e2117c3370d5a)) (q (w 0x70402e42ed8c82 0x1c5c14083f3086a 0x65e0cb81f080bb 0x17c40e0844d0e69) (w 0x1c5c3f181cd0dea 0x18410483f30862 0xfb4067877287df 0x20021f6c4c30cce))) (q (q (w 0x3543c841f183e2 0xb62154c2a901ab 0x2240054437857a 0x18fc1b383ff0f2a) (w 0x82419b87f50d5a 0x10c41f9812500c2 0xd9e19c85e08113 0x11fc1af845d02f1)) (q (w 0x65c096417988fa 0xffe3888756832f 0x184104865906bd 0x94c09b85dc889b) (w 0x171c12685f90f96 0x12c0cf812088fb 0xc2c23e4121827a 0x4f62e3833f0b8e)))))))) (q (q (q (q (q (q (q (w 0x18410480df0d6d 0xf3441f841a81bf 0x61437f430b8f7a 0x1a1424a881b0616) (w 0x4f4314862b10a2 0x1a141f64185896e 0x61421887ed1042 0x240cb4185811a)) (q (w 0xfbc226864b050a 0x704342805d0cce 0xfcc09280610412 0x17604687ed0862) (w 0x18a430b862b0925 0x4f4092818500ba 0x22c16c405d896e 0x12c40cd81db03d2))) (q (q (w 0x1af422f823310ce 0x1fb438b849509a2 0x170c2e483f30862 0x494030820900ba) (w 0x1cca02ec13d011a 0x1d6403f806b034e 0x35430c406b8392 0x1403586430766)) (q (w 0x10c42fb86fd0052 0x18cc2f6862707e6 0x114c18783090606 0x97c09e81250412) (w 0x23402e863500c2 0x185a035c2d30b8e 0x1fb431480c90552 0x23409e812500d6)))) (q (q (q (w 0xe8c117406b8b8e 0x18a416c80c90c2e 0x1ac2e3813d024a 0x12ac17884ea8117) (w 0x2243ca8217066e 0x10c41f9808d07ba 0x22c03585c71042 0xb640e0817e8113)) (q (w 0x82404485f1000a 0x1ac2e3812500c2 0x1ae045843107e6 0x10c41f981c10a6d) (w 0xb6413e84d68113 0x1fb441081c30612 0x2341ee812507e6 0x40414c408b886a))) (q (q (w 0x4f431480d58bf2 0x171c21a81c10116 0xdd4035c05d00d6 0x231406a408b8b8e) (w 0x18a404586170192 0x22e2e3813d024a 0xb5414084430de9 0x1ac2e381250382)) (q (w 0x356045843107e6 0x119c19c819903e1 0xb5c0308209092e 0xf7441081c109ae) (w 0x2343f685c700ba 0x10c406a85f10012 0x1ac16b808b07e6 0x3560308209024a))))) (q (q (q (q (w 0x17404484ab045d 0x2343f6806b05ae 0x171c06a8821024a 0x22c41084d70116) (w 0x17604683dd00ba 0xb62035c13d0c65 0x8bc40a83910552 0xcdc186408980d6)) (q (w 0x32430c40898112 0xfdc092806b0112 0x1e9a02ec5c700ba 0x171c0e085f90496) (w 0x4f4319805d086a 0x1c4137813080bb 0x1ac08d826680d7 0x8a035c0a5021a))) (q (q (w 0x1542038c4350386 0x15040554089878a 0x94c2ee408b84be 0x12341b784f0811b) (w 0x35605d808c814b 0x1a5416c838b069a 0x4062fc88ad0c66 0x2c2f1839b0119)) (q (w 0x9c208dc8ad0c66 0x1752092c20907ca 0x3bc065813184a6 0x4941a680930176) (w 0xa42168453014a 0xb3401c811b004e 0x19d4080831f053e 0x22b4319881b00ba)))) (q (q (q (w 0x18421a88230c6a 0x7d2044c5f90112 0x11ec21a83ff0f32 0xa7c16c40a58676) (w 0xffc0528359072e 0x22423d83390472 0x17e420080610412 0x1dc0994089886a)) (q (w 0x5241af84c50986 0xb641d1827f09ae 0xd64074829f050e 0x3ac03082090016) (w 0x10d440d840100ba 0xcec19b833908f6 0x1c441654077868a 0x94c2eb40a5854e))) (q (q (w 0x29403b40e98c66 0x1de21a847b0686 0x16ba052c6ab069d 0x72403c80830eb2) (w 0x14a42b2827307c6 0x4a4095820d0a9e 0x227431a84cf04ae 0x954060805d00c2)) (q (w 0x3a402e84350802 0xdc41b9841f10b2 0xd041c8839306da 0xb0c00581eb05b2) (w 0x29413d82810582 0xa3414f82a3054e 0x1e603b867506fa 0x2961c8839301d1)))))) (q (q (q (q (q (w 0x2442f480dd01bd 0x5b4140840100ba 0x40612f846a81bb 0xf6408980630859) (w 0x1d2c2f7406388ba 0x46e04686328227 0x15b407a87a107c5 0x496296852f09ea)) (q (w 0x18c16c83930235 0x206c080863509a2 0x5b413d837d086a 0x1004004835908ea) (w 0x184104805d0196 0x4a635c869280c7 0x61c10981950f7d 0x4a431a845d085a))) (q (q (w 0x18c273837905b2 0x2a413d861f01ba 0x184104800902da 0xdf421a840100ba) (w 0x15c2004c07900ee 0xc041f184cf0e82 0x5ac01482cd0626 0x202422e8475085a)) (q (w 0x844189867e80c7 0x5ac0148257059a 0x83a06ec42d099e 0xffc0ee83130cfe) (w 0x4ae0b5842110ba 0x3d401c80370e31 0x4ba01bc57109f6 0xddc1668149004a)))) (q (q (q (w 0x4ac01b83e30626 0xdb41b8837301ba 0x3ac40e82d90726 0x32c094863500c6) (w 0x10d440d837d00ba 0x13c197403780c2 0x37616382cb05ca 0x3c42f685b30bb9)) (q (w 0xc4c1f1857109f6 0xdc1c98027059a 0x37413d834905b2 0x18d4005802100c6) (w 0x1840658129024a 0x19d41be840100ba 0x2421a807900ee 0x1a5a010c5f90112))) (q (q (w 0x158404885e91056 0x100402e84d10016 0xde33a84351036 0xdb42168123101d) (w 0x37c2a8882b004e 0x1c404885e90016 0x19d4200805d006e 0x1e403b8021086a)) (q (w 0x862fc80890012 0x22c055871d0c69 0x185423a816b0196 0x15443ac8427085a) (w 0xb6418083210606 0x10d402e806105ca 0x52413840378bd6 0x10b422e84d7074e))))) (q (q (q (q (w 0x9ec013802905b2 0xdc1638377059a 0x17407580610412 0x8400580a5086a) (w 0x1dc33a80790012 0x2242fc881b0802 0x8614182148013 0xf8c2ee83870e49)) (q (w 0x13c427d86b90ae2 0x32c04980bb01e2 0x109a01bc05d00c2 0xd4423d83390a9a) (w 0xdc0484063869a 0x13443e8403780ba 0x1ae42b8863507c6 0x18444584f109f6))) (q (q (w 0xcdc35d407180ba 0xdc2e680710bd2 0x24c0fe80bb05fa 0x206c200831300c6) (w 0x4ca01bc4350916 0x22ac31a84c3098a 0x17403085ed0122 0x10b40a484530802)) (q (w 0x9c01280290176 0x9ac1bb82cd03ea 0x206c02e80eb006e 0x178c005861f086a) (w 0x100421a848b0042 0x843f980610412 0x122c04480090bc6 0x10040308209086a)))) (q (q (q (w 0x194c30a40098bf2 0xd5a010c5eb0c16 0x24406583b3100a 0x2f427087aa804b) (w 0x19c2014c00b0f0e 0x17a425781b90196 0xcc419b861f004a 0x10c4200805d0412)) (q (w 0x4d2012c0610c6a 0x20ac018802d04ca 0x3e411d8467085e 0xb5417584a10332) (w 0x7ec145848105a6 0x1401287a90696 0x9624484310eaa 0x2ec14581db0235))) (q (q (w 0x1d5400287a90696 0x1332018c0250862 0x8143ef8069024e 0x2ec1a8828b05de) (w 0x32412a4037800a 0x187c01b80698236 0xc423b847f066e 0x1d54200805d004a)) (q (w 0x1a402e40258862 0xde21880318802 0x324034c2530c65 0x10c401b86150bae) (w 0x147405d80378802 0x1401284830b46 0xda012c4310eaa 0x11ec3d480bb0a86))))))) (q (q (q (q (q (q (w 0x10c43aa8005004a 0x1ff4450800c804b 0x17bc2d782470932 0x712006c0cb0bce) (w 0x186c07a84f709b6 0x6940ce807f001a 0x5ac016820502d2 0xbbc215871105b6)) (q (w 0x18c23f847b0516 0xc405d87a906a2 0x187c12a80c90196 0x100402e80eb00c2) (w 0x168c0128755000a 0x129c26b402d8eaa 0x7f442e88010812 0x122c242834d03f6))) (q (q (w 0xd1c202403787e6 0x7f40e6406388fe 0x18c259407186a2 0x1c4142812d09ae) (w 0x8c01b847708fe 0x122c242802d07e6 0x1e540384025804a 0x186c006402d8de2)) (q (w 0x6940ce807f01ea 0xbc065820502d2 0xbbc17182db0056 0x1423f834705b2) (w 0x1ffc2ad84fb0192 0xb413a802104aa 0x1d5415782ad0672 0x10041988025051a)))) (q (q (q (w 0x220a006c05d00c2 0x17ac30586150cba 0xd4404980bb0062 0xcc419c802d001a) (w 0xa34200805d00c2 0x1d5401282af055a 0x185420a8882801b 0x18401885eb0c16)) (q (w 0xabc146840100ba 0xd2c13a8755004a 0x341a680bb0126 0x10c401b84288043) (w 0xd4006802107e6 0x1912006c755004a 0xce40ca834d03fa 0xab401a8795052e))) (q (q (w 0x1c42f183f3011e 0x8621888770de2 0x7f40fd81650c89 0x22a012c6f1069a) (w 0x4ec2a581310196 0x11fc1a3849d03ae 0xc0c0b583e9004a 0x17dc41482d70306)) (q (w 0x18d401083550046 0x1c4443b88230c66 0x1bc403882850786 0x1841f98431011e) (w 0x3420085e300ba 0x6540b482048043 0x120c1aa8035096a 0xb4c17185f3000a))))) (q (q (q (q (w 0xd4423f847b0516 0x100401080bb0f52 0x46a011c005001a 0x100402e80eb081a) (w 0x17e40048023001a 0x8e2fc85e30052 0x3416982c5115d 0x6b43b440258042)) (q (w 0xca417482e703b2 0x196c16c81fd08be 0x191c1a584ad06a2 0x134c010840107ce) (w 0x341e5800d004a 0xce431082d88053 0x940148787017a 0x17e4004800d0046))) (q (q (w 0x2f427088648047 0x35428e40258f0e 0x8c012876b0c66 0x242fc800d0042) (w 0xd0c1a48518801b 0xe641cd811a8043 0x100c23c82048047 0xb612a86148053)) (q (w 0x146405e83d50b25 0xe441d1802d05b2 0x8c25b84d70192 0x1224378840100ba) (w 0x214408d40318916 0x32419b802c806b 0xd431a84d70062 0x34011840100ba)))) (q (q (q (w 0x17e424486f10012 0x9743fe85468063 0x15c431985dd057e 0x13e427d853f0a5e) (w 0x32c07a849909ee 0x18407480490122 0xd6089805d0c1e 0xb201bc66109e1)) (q (w 0x3241c883a3086e 0x100402e8023006a 0xd0c0fc8800806b 0x12a425587e30812) (w 0x208408d843107e6 0x240068031006a 0x741a740318bf2 0x7623d82050f52))) (q (q (w 0x1bd426b87170f29 0xd61f984311042 0x5e422e801d06bd 0x7605d848509ae) (w 0xb6400e84830041 0xe9c1c983a5006a 0x11fc36140218046 0x742418021069e)) (q (w 0xe4c1d2803505b2 0x8601183a70176 0xf64264865b0051 0xb64010845d003a) (w 0xe4c1d280bb006a 0x40200ec023074e 0xb430f80218196 0x18d415e805d00c2)))))) (q (q (q (q (q (w 0xe9401a82d9003a 0x8c01883a70726 0x17e4200800d06fa 0x22342db40098012) (w 0x7605d85f8801b 0x8e1d683810ff5 0xa6278811701e1 0xcdc00d85430015)) (q (w 0x240f9809b0c32 0xe9c13c805d01d6 0x9343198009081e 0x8b42fc40098012) (w 0x93433b85f8805b 0x183a018c6330c1e 0xc601884d50866 0x70445b80050609))) (q (q (w 0xa0421c80090c92 0xe9c40340059072 0x241de8080806b 0x1861c8839c80bb) (w 0x1d34038c7950fe9 0x193c18486ae80ef 0x7fc2fc407987a6 0x20619285f880ff)) (q (w 0x147a044c2010bf1 0x1cc42fc408b86fe 0xb5c1e682b28123 0x29611587ce8137) (w 0x17e2055c1570bf1 0x5842fc40bb8406 0x35611385f88193 0x2fa06fc2070bf1)))) (q (q (q (w 0x2dc2fc40bf83e6 0x2a605485f8816f 0x17e2058c0b10bf1 0x56c2fc40bd817a) (w 0x3e611185f881d3 0x17e2080c1e70bf1 0x7cc119411382c6 0x46e0f98166822f)) (q (w 0x17e2091c6790bf1 0x1cb42fc41258e36 0x4a635a85f8824f 0x17e2095c7150bf1) (w 0x1e042fc412d837e 0x4ce3ba85f88263 0x17e209ac59b0bf1 0x19d42fc4007800e))) (q (q (w 0x52636185f8827b 0x202a0abc7290bf1 0x1bbc2fc415b83e6 0x58e0cf85f882c3) (w 0x17e20b2c6ab0bf1 0x99c2fc416790f6 0x47608e85f882d3 0x17e2056c0ad0bf1)) (q (w 0x217c2fc416b8b0e 0x5fe0c885f882f3 0x17e20c1c8630bf1 0x14642fc41858a12) (w 0x5b60b685f8830f 0x17e20c8c6a90bf1 0x8842fc419786d2 0x23e04785f88333))))) (q (q (q (q (w 0x17e20a8c1510bf1 0xc642fc419f843a 0x2d605a85f8834b 0x17e20d3c2250bf1) (w 0x3ec2fc41b98cd2 0x48609085f881f7 0x17e2035c06b0bf1 0x942fc406380c6)) (q (w 0x6fe3bf85f8804b 0x17241e3841908c1 0x17431d874705b2 0x1d1c31941c189a6) (w 0x7440b8850a8387 0x18b430385b70196 0x240a086190bda 0xb6414e82b70062))) (q (q (w 0xc631d84d300ba 0x134c018824d0305 0x2032018c1c30382 0xac0b2808f08f6) (w 0x1760b682c7059e 0x17f2047c2470be9 0x2cc3664027804e 0x25604a81f682cb)) (q (w 0xb620e0c3370d29 0x70e15286730e7e 0x21c33985cf05b1 0x58400540878382) (w 0x6c05f41c58d32 0x21e19b8087038a 0x28c00580d90385 0x2a051c1c1112e)))) (q (q (q (w 0x29c40380bf8d32 0xcdc1a680a3010e 0xe2c31e82d8810f 0x4a051c087072e) (w 0x4e1a482c91122 0x4c1a78283017d 0xb6411c856b0782 0x21c1cb838b066e)) (q (w 0x160420940138146 0x21e12f836108da 0xa04051c439059d 0x56a053c8390c92) (w 0x2ce14080b30872 0x20da05fc2e50751 0x29c11c80bf0166 0xb9c22840b38672))) (q (q (w 0xa04288868b02b2 0x1205fc0a708f6 0x2fc19b80b3015e 0x2fe1c085348167) (w 0x1a2c16582e70b55 0xce423d8281087a 0x56e05388390c92 0x11ec165827d0b55)) (q (w 0x192414080b30872 0x29e41c8339014e 0x56c05386a50009 0x1e0c16c4005866e) (w 0xa041bd83970472 0x20e400580530fee 0x1e0a053c00508de 0x3fc09740b38642)))))))))) (q (q (q (w 0xb641b683730096 0xbfc019802f065e 0x20e400580a7101a 0x143fb82e508de) (w 0xbc21c82ca805f 0x11bc41c800b00a6 0x14c0518281000a 0x11bc14088390016)) (q (w 0x13c0594005800a 0x5c43cd80ee805f 0x2a400540338196 0x1da025c86902c2) (w 0x44c093405380f2 0x1de06a812d0336 0x1e63c981af0825 0x11c2051c0090b15))) (q (q (w 0xe6438484b105d6 0x52c27180d0814f 0x34608e85ec8167 0x30e06180c709b1) (w 0x13ec28787d90165 0x1db42f240c78a62 0x3dc07886e50082 0x242020c4f90ada)) (w 0x22206dc15701b6 0x414015836508fe 0x2b81b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769943792292634630),(2,15369576601),(3,125357748543540),(4,231),(6,109960827248721),(7,10773132750418941878293),(8,2804229396311583113222),(9,15101255881),(11,123707407442073),(13,14765670533),(14,10537312308),(15,8449347462419258081413),(16,4685909894469454848025),(17,436899197472710678),(18,120958628175924),(19,118210788663431),(20,1855534175713697814),(21,7932928698149116108852),(22,12416524340),(23,932355636938809479),(24,1148541613527728276),(25,255041944258722998245600165896),(26,139101711081605),(27,1265581320588156950),(29,3800452665380647936007),(30,1787969185918369801),(32,1062190940680626183650712690708),(37,1031442525657808948),(41,77380661434350473490129106),(42,6789122479188066500624),(44,110510717673609),(46,8560320688878599569460),(48,17181941979),(49,1067479019929772084),(52,2064413),(53,77077212075463598836686900),(54,7674638256168252833927),(56,1031445275578392782),(57,42207532655818064223487422742362464392),(58,1013423726082072711),(59,1031426581531377716),(60,115465624213971494951591983),(61,7637744768020833730696),(62,7674566190327542120583),(63,101167016222772),(64,123709487816756),(67,572017632728244262),(68,101167016345652),(69,563003285842878534),(70,1278077),(71,27448549422),(72,104465886789684),(74,423386195674996755),(77,1148544363515273416),(80,64987510873690425371467801),(81,123709756727496),(82,824256598612541575),(83,1153060608130425032),(84,10000425012),(85,95119098552372),(86,828752501926993972),(88,84122639835188),(89,792366254635728108021811920902),(90,828746453270700084),(91,86321663090740),(93,828760198978109492),(94,10000310324),(95,29319882571365127322697757),(97,1751930493294796804),(99,1072094461216180075045761261586),(100,828757449729155124),(104,125906362728488),(105,140198000640052),(106,12416639028),(107,8412152194057900466201),(109,104465886642228),(110,574471886228703599404045074567),(111,101166076821556),(114,15101255863),(116,92919806599220),(121,125908243038405),(124,101717107875892),(125,6789090952890425581620),(128,12282388532),(135,990887586070429841),(136,1126023616599310493),(139,833265997897203765),(140,1261048030589820950),(141,774711505958502453),(144,828746454008995892),(145,120960373170228),(146,101167352021044),(148,101167351889972),(149,115461875507252),(152,139102315061300),(153,118208037281844),(154,990876039654703156),(158,115462210887732),(160,140202833682577),(162,1135030266232430748),(163,1013431975908974737),(164,101167016419380),(166,2064437),(168,1031425481684066356),(169,27447959598),(170,732948758531360015135107252228),(171,104465886666804),(174,12819292332),(177,6789122479187865673780),(178,125908846583941),(179,1031424930250530868),(180,1148513574035103796),(181,139100570230836),(182,13154541620),(185,905324690440110213),(186,463918594066161671),(187,886453927976558133305177079814),(188,10331005444217588883464),(191,140204712583220),(192,3579091739247999762454),(193,17181368372),(194,139103523020852),(195,8597128604233910878260),(197,12349284497),(198,101167016386612),(200,12349235252),(201,2140043014223769698320),(203,9335070436322948079668),(204,140202833535028),(207,828762947891413044),(209,4685936918815998140441),(210,1130504672546816052),(211,100616321048628),(213,13209409044479287631951),(216,14094708658021262041135),(218,7261414630130764430353781572075593),(219,1720444885033271343),(220,15570755636),(223,120960373202996),(227,101167016386685),(229,15053106167432971141196),(233,2555893126203498307718970454753288),(240,391842307055493139),(241,4685896367176019271718),(242,1396149973036507155),(247,12282208308),(261,1396149973305188390),(283,12282208403),(284,123709689569481),(286,12416393268),(287,3062955848824034496993051420073992),(288,76473782494107423305220253),(300,222105577119788),(302,1819630175009447965),(316,16979828883),(327,3579091736498683846664),(329,423386198627786759),(333,1585335794821480477),(341,122060220784775),(344,1540284404982276118),(346,2693503884329522348049),(360,224306412503116),(367,4575211414528773963804),(368,1480737233094692327419541605974025),(373,140754468577477),(374,968375084887621684),(377,828750302635261975),(379,1445725305884565583),(380,17114603677),(381,1139536065151557832),(387,118211594543254),(392,8781650092015966797969),(398,3320778767723590647824),(401,123709689569425),(403,7564070381717485133959),(405,29319919527911915526496276),(410,1540282755445891091),(414,1013428127752880263),(430,15570755737),(433,3579082725447514112020),(435,14698127508),(437,124826092304153396034289690),(445,125909182669001),(452,871547267936407506831356313628),(454,16980385949),(455,1265581320789745743),(458,139102919516317),(463,1013431975909367965),(464,17181122612),(475,12618144960200965808201),(476,4685936919365754150934),(479,14899929235),(484,1026930676136460420),(487,16980418785),(488,140754602909886),(493,119996218165268932454457362),(496,1585320401457242185),(501,1013430876330598560),(508,13134644785966536564809),(510,31133566403653505653219348),(513,1049454175321366676),(519,1278005),(520,38388006954235494054682697),(523,1612345296145489967),(526,3579091732646768836616),(529,222109872152620),(530,3579091736498750930966),(546,9298203974172413665476),(548,3468379737509561810964),(551,88520953921552),(556,38388006895679899986894865),(557,1648386740299874367),(561,140204511453359),(562,14899970263),(565,4685909894469454905366),(567,115462211051653),(569,3800421130838347161625),(588,436896997912944662),(589,4686035998007800291353),(594,14021128846212858519629),(604,119696643221686665119080477),(605,38388006895679900456771609),(611,7139717694814981225207089441652780),(613,1153061709319626942),(621,3481897),(622,139648446742653),(623,218254266122244),(625,222652312633348),(626,1842001386330562566),(628,38387195238940657974698025),(630,3547447),(631,3800421132487614603289),(634,3449113),(637,3547417),(638,3318043),(642,17115798362060730315556576779221401625),(645,1771072099553237975057),(649,217707194990636),(650,27112357917),(651,224854020571180),(653,2924897),(659,1950092727203282982),(661,279245718563242001),(664,3547457),(665,1585335794821341257),(668,193520556818509),(669,118211392716932),(670,628943060570866151695617171481),(671,3481929),(674,184667377609375761),(675,222657145061452),(676,217709342736460),(681,16980443262),(682,3579082725450735730696),(684,3514711),(686,38388006882169101574660118),(687,14698602646),(689,140754468700371),(691,4612235513113774637133),(692,3579091732649990471688),(694,3514721),(695,140754468700308),(697,3416421),(698,1720444885033271351),(699,86321931657268),(702,3449191),(703,3481959),(705,7220844859163303947979839536201764),(708,9445746396616359248073),(710,1013419877589385268),(713,122060220309636),(714,123709890969806),(715,139103322128532),(718,3416445),(720,1031446924845834437),(732,14430011540),(734,101708449873944),(748,1031446924644434117),(751,1724939137335443526),(754,119696643221686663911120925),(765,314474553005990655443782287404),(777,210564999929897),(792,905324690909896839),(795,38387490413869084560539692),(796,10537312390),(797,123708817088660),(801,572017632124321840),(803,1026935627428962436),(806,3468379737509561810952),(808,3383639),(810,3383607),(811,1265545583842869270),(816,1860056471401062422),(817,4686035996358532849689),(818,4685936895723636596744),(821,16846127252),(822,3383679),(823,10268893316),(829,30528070408622419048865812),(830,140754603188444),(832,4686022494356415168604),(833,210562987049040),(835,2941271),(836,1148519072331612310),(850,10268876852),(851,3320765255823988736044),(854,14765711508),(856,16980336836),(857,14832746653),(861,118211594494087),(862,140204712984760),(863,3383655),(864,1720444883154198590),(866,119860861976724),(867,108312969494662),(868,3854113441943198152676959230550089),(869,138551888150600),(874,112713432014996),(875,196264503443464),(877,85772108537880),(882,1585320400316342301),(884,12618036868861837647879),(885,14161658060),(896,175930383720496),(897,175930383654953),(898,13134545706772720951337),(899,4686022487209388245054),(903,117661166788679),(905,24181209932205710035435528),(911,279245718563225617),(913,17249067132),(914,17248010364),(917,1860056471401062438),(919,103367843486942513972305945),(921,9335097462319832473764),(923,14429167637),(924,2287643984011888607240),(925,17114833086),(926,2629913),(930,122414069741441198682423302),(934,16980353230),(940,9664077865),(942,1035946125218201747),(943,1720444885033402430),(944,100066028134454),(945,126454307201126),(946,138553901416550),(947,109961632784456),(950,1787959290313760772),(955,4686035998008270356542),(956,1585336894333083677),(957,119860794826897),(962,1823973793681547270),(965,12101424440460527869977),(966,62871559003799854209179781),(969,1720444884831576111),(971,1333088032240345093),(974,1771072098453726330888),(975,9298167939327006572692),(977,222105241526313),(978,968389382095954055),(980,1026936177184374916),(983,1022421581367271574),(984,1824027674583752780),(988,6493974569610130817159),(992,1585320401457192977),(993,905324690909896837),(994,17114603704),(995,828750302635278483),(996,139103322013844),(998,31133418946813199999639560),(1002,139098489159708),(1006,8153897781426362400790),(1008,828750302635262087),(1010,100615448576132),(1011,12282159236),(1018,14765711556),(1027,120959769223301),(1030,125908175888532),(1032,139105000063133),(1035,139102650605716),(1038,14094540948),(1043,14899929223),(1045,118211594215559),(1049,139102315061401),(1050,139102650605721),(1058,4685968444013859700798),(1061,125908847091913),(1064,17114833080),(1066,936859236700397701),(1069,1139532205316579349),(1077,15369437353),(1078,14093884496543895789647),(1081,124833028351988749761298454),(1083,16980443361),(1087,12618036865012607426579),(1099,120959769190533),(1103,139103322169477),(1105,124826276812127629019258942),(1106,4612091385279905480750),(1107,562999436679675950),(1108,17180311576),(1123,69517920537732897281859625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733717,get4 s2733717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2a06cc86b0bd9 0x563f08109002a 0x1c4a028c0510bd9 0x33c3ae40ef82e2) (w 0x1c0c0a940cf8012 0xf341e982d881ff 0x4761ea82aa8227 0x3ea093c139064d)) (q (w 0xec414740fb81fa 0x1e60d9807881fb 0x17b2096c01305f5 0x7542f6412f8462) (w 0x2ae05585ec8297 0x17b20a9c43b0bd9 0x8a42f6415b887e 0x17e02f85ec82c3))) (q (q (w 0x17b202dc05b0bd9 0x1342f6405780ae 0x3a607485ec809b 0x17b207cc0f90bd9) (w 0x5642f6417b82f6 0x57e0af85ec82b3 0x17b20bec17d0bd9 0x62408d402d805a)) (q (w 0x6be0c484408237 0x46a08bc189022d 0x46e203840b0352 0x122a0c4c12f0915) (w 0x118c0b441a9805a 0x2de05b80c9034a 0x3260bd81bb043d 0x122a0c4c1530311)))) (q (q (q (w 0x11fc0c341a582b6 0xa141a84187838e 0x29400541b3874a 0x14a0ddc47f0676) (w 0xa940134053866e 0x6a60ad81a8804f 0x122a0e0c2890b71 0x3a406f41c3835e)) (q (w 0x6ec20140b18162 0x7160dc86a5034e 0x5840d2416782ce 0x46e23d811a838f) (w 0x205c13c80b90015 0x7260bd819a8173 0x82a07fc0ff05a1 0x7360e787a304b2))) (q (q (w 0x1d7a0e7c04d0f71 0xf20eac26108ae 0x46c1a541d790fe 0x1ba208dc4390502) (w 0x56420441d98766 0x16c00541db8896 0x2ac092405180a2 0x5f4073819e80b7)) (q (w 0x3e402d40ab81f2 0x19c03782d880b7 0xcb2033c06d0106 0x21403d81ad05ce) (w 0x334028406d80ca 0x13fc0aa406f8212 0x1ee3cb80c301da 0xae352802b05d9))))) (q (q (q (q (w 0x2a022c04505c1 0x7a026c04d00ae 0x1a9440e401f82be 0xc5c07f4057866e) (w 0x7b40e44083875e 0x21610d821f033a 0x15f407b82b9082d 0x16a42d286a709f6)) (q (w 0x211432184bf062a 0x30e12182490c6e 0x64a073c65701e1 0x9cc3e082490486) (w 0x16a42d385310ada 0x19f2076c3af0d82 0x128c07cc6350e4a 0x1b0422b85de81ff))) (q (q (w 0x87a061c0c301da 0x95c12f860702c2 0xd941f8828d0186 0xb6c14280e30c4e) (w 0x18b419b882b0756 0xe542d040c38012 0x171c30780c30516 0x6c07f86bb106a)) (q (w 0x24c3fa8465066e 0xdf405c801b8d5a 0x108a061c14d081e 0x86a042c257010a) (w 0x38e0ae819b03da 0x2ca076c3d50bb1 0x18b2059c53109f6 0x77c1fe41258012)))) (q (q (q (w 0x3b4382862682ab 0x12407b84f30ae6 0x554303415f84ea 0x183c42587a50c4e) (w 0x18e413a85c702be 0x11943fa86ad106a 0x103c1be8633066e 0x49412680c30e6e)) (q (w 0x3b4096861e8187 0x30c1be84650fea 0x6403640c3829a 0x73c086804d0016) (w 0x65409c810f023e 0x38a00cc0650296 0x1ebc10f81db02f6 0x1c1402486d680db))) (q (q (w 0xc54341886c81db 0xf43b680f4821b 0xeec1e08070821f 0x21dc0a9812c80e3) (w 0x44608882d8823f 0x41c081809f00a1 0x5bc03c818e80a3 0xc5439e808280f3)) (q (w 0x1212041c32b01ee 0xe9c00d409f82a6 0x1ab200dc40f0172 0x532083c09310b6) (w 0x1344029401b8036 0x20c05040538136 0x41c31a83370092 0x1e8a041c00900a6)))))) (q (q (q (q (q (w 0x1e7413b87b1046a 0x41c076832b0cf6 0x189c242814f0e4a 0x128c3168083035e) (w 0x171c0a680490012 0x6e30780c30036 0x53400d811f0c3d 0xe6403885928107)) (q (w 0xcdc30f8597113e 0x1c2061c14d0143 0x30a038c3c10b2a 0x39408b40c38036) (w 0x30c0d7848b0c3e 0x6e00480830036 0x18cc19b8833081d 0x2e200dc01b049a))) (q (q (w 0xcdc12585dd0d76 0x6e00d824d0c66 0xcaa041c323028d 0xc5c16f82d109ca) (w 0xedc059855a8173 0x19342b480c50172 0x3f414883b30526 0x4438240b38092)) (q (w 0x15c42bc81d90a72 0x25c0a780c70ab6 0x11c18d87cc8023 0x30e14880ee8173) (w 0x1892072c15b0909 0xb62076c5c5000a 0x9d409386b1005e 0x4dc0378050805f)))) (q (q (q (w 0x1be403811a80a3 0x6ea077c26d0e75 0x3f6057834d100e 0x3fa083c38907bd) (w 0x18cc004862d0346 0x38400f800a822f 0x5dc0428627046e 0x15fc2d38503097a)) (q (w 0x156400184e30922 0xb7c01c800d0aae 0xd6c149809d012e 0x11240c0864d084a) (w 0x126430381150766 0x2431680ff0c1e 0x45c30381c702c2 0x902001c633074e))) (q (q (w 0x9a40ac873308ea 0x5840a9806d02ba 0x5740648072803f 0x13409c801901c6) (w 0x12dc1d98505001a 0x7c31383f101f2 0x183c00180c1046e 0x18b40b081c70e1e)) (q (w 0xe9c08b86070012 0x186430f8633081e 0x14e42c140038036 0x15c42bc82490562) (w 0x7841dc80c70ab6 0x1bc31383f1029e 0x45405983b30c1e 0x18cc1d380090c5a))))) (q (q (q (q (w 0x103c31983a701fe 0xc30f801b0c32 0x16dc0178704801b 0x4406385450af2) (w 0x1bc0058627029e 0x2cc1d9860f006a 0x8dc004862d022a 0x18cc1d381170c0e)) (q (w 0xc00680c501fe 0x186431983a70c3e 0x142001c40f0036 0x6ba006c0af025e) (w 0xd7407e81bb02ca 0x1f52008c0af0012 0x34008860709d2 0x2bc419856f0e4a))) (q (q (w 0x18cc1d380030b8e 0x454004862d0c3e 0xe00d8619081e 0x1354072809f014d) (w 0xc1c68632801b 0x1552001c24d081e 0x432008c383062e 0xf425c4019876a)) (q (w 0x1ec41f085468037 0x2a00fc6e50ef2 0x4c307402f867a 0xd6183874c8027) (w 0x1e34005804f00cd 0xf61c181ca8073 0x123c1b583350215 0x13632883ad0666)))) (q (q (q (w 0xfac33586eb0221 0x13e09d839b0c76 0x165a01cc77b0071 0x1452028c7c901e6) (w 0x8f40154067803e 0x18c408402b8006 0x183a031c0750006 0x140b3406d918e)) (q (w 0x2403686070006 0x18d2037c189000a 0x1864037823d10a2 0x18c09a406f8006) (w 0x1f242cb866b02ca 0x1bc30f839900a2 0x18cc01580030d4a 0xc01680d880a3))) (q (q (w 0x10e401382ca80c7 0xc140804b054a 0x12e05e81c0804f 0x14e013800900a5) (w 0x19a028c0510b8d 0x19b426d857100f2 0x13c427b84fb0d7e 0x1be013860e80cf)) (q (w 0x24c06080350d59 0x18b403380f70232 0x1bc02485dd0c6a 0x2402983370262) (w 0x18cc02880a10006 0xc0d4403580c6 0x1be00180d080a7 0x183430581a30bfd))))))) (q (q (q (q (q (q (w 0x6a03ac00900e7 0x32c328864d0aca 0x25414886070e5e 0x187c2ee862d0766) (w 0x5ac029806f00ea 0x18640288009005a 0xc31983cf006a 0xde01b81188037)) (q (w 0xc0d181b90c0d 0x14c21c860e80a7 0xf3c30f80090c5a 0x1774033817880a7) (w 0x13bc30380d502d6 0x2431680030092 0x244131807680df 0x40406a81510fce))) (q (q (w 0x1bc30e84ef0c02 0x144004801b00a6 0x18cc1e780350c32 0x10e42a9401b8006) (w 0x1af431a40538c1e 0xc277802d02a6 0x18d40bf860680eb 0x14400d805300ea)) (q (w 0xc01a86190c66 0x2b200dc0090c5a 0x23c01e40358006 0x11c0e880c280a3) (w 0x4c30c40478636 0x12e001804a8027 0x1b041238251098d 0x13ec336857103aa)))) (q (q (q (w 0x14e246801909e2 0x15b40e685330f61 0x141c28686550e56 0x14c39c80f700f6) (w 0x97c02481710cca 0x135c1d040538006 0x209a03ac0030b96 0x33c02b800b0226)) (q (w 0x4cc00540778006 0x740d98113104e 0x135a03cc0030096 0xe840678057005e) (w 0x6c25184b70b8e 0xc01383370096 0x1dc03c86da805f 0x12c00d84a300ea))) (q (q (w 0x2a017c02f004e 0x28c0388827077e 0x12c013802f00af 0x14ec359402f8c32) (w 0xc19b81bf0266 0x1d625186cb00e3 0x14e02980710ec5 0x14c12980710bad)) (q (w 0x157c3cf405380ea 0x46407b80c10126 0x12403885d100ce 0x14c30285ff0c02) (w 0xcdc00484a307ee 0x6c0258063004e 0x14e025802700ae 0xf5c03885930f3d))))) (q (q (q (q (w 0xcdc00486350136 0x12c02980570946 0xbc30c801b004e 0xbe2278054804f) (w 0xc27485c1047a 0x50c179855c8097 0x12c2e285b5047a 0x97c0048115003a)) (q (w 0x12e00183b308b2 0x12c3b284e90ecd 0x1b2a025c0090946 0x142e3405389de) (w 0x15600d804b000b 0x10e402e837b0471 0xad202bc0030502 0x8f40c585b70eb2))) (q (q (w 0x187c02b85c70b1a 0x18c013817100aa 0x19ba02ac00304be 0x4fc081810901f6) (w 0x12c352861f047a 0xfdc02a80ed0b8a 0x18c01380090036 0x15c30f40558006)) (q (w 0x6c25d84ef0c1e 0x741b3808280cf 0x14ac1d585db0b6a 0x19c30e866304a6) (w 0x6c25d80cb0012 0x9c02a800304be 0x61c245405580c6 0xc2e086a5047a)))) (q (q (q (w 0xc09085b680cf 0xc0238071847a 0x6c033801d0b8e 0xc0138063000a) (w 0x11c352807080eb 0x19c03a86db0006 0x18c013801b000a 0x1f1400b84dc800b)) (q (w 0x5e001801b047a 0x5c2e582f90db5 0x15400d80050c3e 0x40c0668014800b) (w 0x94c2ed8137006a 0x142e286a5047a 0x1600180090036 0xd2c049837d06c5))) (q (q (w 0xc4c222847b101a 0x128c140843900ba 0x32c30780030036 0x9c031800509de) (w 0x51414680dc802b 0xd2c239801d0016 0x111423d880d027a 0x10e402e805702da)) (q (w 0xc00d84a30502 0xd632a8872802f 0x14f430582f900a5 0x6c2518015002e) (w 0x1427780550012 0x243168063004e 0x5622b88a6800b 0x104400c808b0022)))))) (q (q (q (q (q (w 0x4624682910092 0x7ba002c0050c0d 0x6c12985dd0006 0xb744524005800a) (w 0x1e2c15d82470356 0x19b429f83b703aa 0x13c427b86510d7e 0x1240cc863502f2)) (q (w 0x18b4307861f0e1e 0xc00480d50b8e 0x1f840b1800a802f 0x6600185770286) (w 0x13441e884cb05b1 0xc440de81688037 0x1f416c80650542 0x4e40358059024e))) (q (q (w 0xc05d40278006 0x14e0018088808f 0x7202ac00301bd 0xc054401d8006) (w 0x16600180bc80af 0x48a02ec0030201 0xc35240638006 0x19e001812880cb)) (q (w 0x4aa038c0030b79 0xc00340758006 0x1de00180d6800f 0x55a03cc0030291) (w 0xc03f407b8006 0x1fe00183a080fb 0x5e2041c00301a5 0xc04040858006)))) (q (q (q (w 0x22600181828103 0x632047c0030309 0xc0c840918006 0x2760018196812f) (w 0x2d204fc0030331 0xc0d340a18006 0x2a600181b88147 0x5aa056c00301f5)) (q (w 0xc06a40af8006 0x2d6001823c8167 0x1aa012c0030049 0xc016406b8006) (w 0x2ee00180da805b 0x71205ec00301d1 0xc05840c38006 0x16e001805a8163))) (q (q (w 0x2da007c003001d 0xc05540b78006 0x19bc3e3800a8007 0x1db2055c6310f86) (w 0x144c3a280f50002 0x7940d88515008a 0x1c040d084ed09f6 0xfea000c25f048a)) (q (w 0x11a42928041001e 0x145422387930362 0x7c37285010b0a 0x68400085710af2) (w 0x43c2f240018e02 0x15b402086e50132 0x25c03e800a801f 0x15c02c800a803f))))) (q (q (q (q (w 0x16405e8046808b 0x2c02b8066808f 0xe0b08003008e 0x57410f817d003d) (w 0xa00fc05d00b6 0x794007400380ba 0x14b4297865509ea 0x2f402a400f8a52)) (q (w 0x15604b800b00b2 0x15e1fc851b0a65 0x12dc26b802d0911 0x25e002862680fb) (w 0x26601681a50c1d 0x2f63a6811d00a9 0x2062c02b0b8d 0x177400780410b4e))) (q (q (w 0x612f86ad0126 0x314000802d0179 0x181c01680af0946 0xc04b86190132) (w 0x23a000c07d0c32 0x430f4003800a 0xac03b85c68003 0x630f80050002)) (q (w 0x1862007c171010d 0x5f402a40018002 0x57410c402b82c2 0x18c23f80908083) (w 0x17c3074055805a 0x159406088a3020a 0x1541be83df08d6 0x18b42e3806504be)))) (q (q (q (w 0x401680090766 0x17e0d1862e80ab 0x8433080290bb5 0x32c00483b30346) (w 0x15402f80af0002 0x8601680090002 0x174015805b0081 0x86010802d0c0e)) (q (w 0x12dc2e384d700fd 0x424d80210946 0x22c00a40298042 0x1c3c2088057021a) (w 0x181c1f881c70c1e 0xecc1a986270c5a 0x8424680090002 0x2aa00ac0050052))) (q (q (w 0x149c2b84021826e 0x2fc38383df08da 0x78c22b8455049e 0x3e12f8171001e) (w 0xa619880c10fb9 0xae2378173112e 0xd4403a80290209 0x41c1ed85488053)) (q (w 0x13d42b686c10a72 0x14b429782f70cda 0x91428987030a52 0x10612783b3012a) (w 0x17ec1ef804d0ac9 0x6da026c3b30c6e 0x11fc02940558c26 0x1942e34053869a)))))))) (q (q (q (q (q (q (w 0x181c0dd809c80b7 0x14c015862d001e 0x241fa83b3016a 0xc2ee85c7000a) (w 0x2a4303400380b6 0x1400481af00da 0x5400086330006 0x3e05980668007)) (q (w 0x107436085390639 0xe3c01f866d0ae2 0xf6c26f84f109f6 0x2ec12b80410e3e) (w 0x181c007809300b2 0x17740d1803b012a 0xadc3168633011e 0xae00280090766))) (q (q (w 0x824065803700e5 0x13c201bc0010766 0x1b2404282571146 0x184402e80b30092) (w 0xecc314862f0c12 0x183a01dc0050012 0xac01b803b00de 0x2400a80010006)) (q (w 0xae26b88a88007 0x171c05a8065005d 0x15d42d3856d0536 0x12dc15b802b08b2) (w 0x128c00a80010766 0x12c000402b8006 0x6405c85b0805f 0x663b085ff0c0a)))) (q (q (q (w 0x30c36380a10051 0x6402e80a3014a 0x140048065000e 0x94c03c85ba8033) (w 0x1c400c85bf00ba 0x41d9802b005e 0x1dda00cc003002a 0x134340402980a2)) (q (w 0x108c28b84fd007a 0xb6417a802904b6 0x1b541b3856704a2 0x180c3028115003a) (w 0x15424d848d0ec2 0x222014c0050766 0x2425b802909ae 0x1812014c0010946))) (q (q (w 0xae24d85ff0022 0x94c2e980110bb5 0xac02e80b300f2 0x5400080190052) (w 0x1ea2000c0030012 0x1ec022400388fe 0x430f400f801e 0x4600e804e8003)) (q (w 0x200ac2b70025 0x6ba00cc6190102 0x140048877002a 0x40068068802b) (w 0x1a2006c0190bba 0x642ee800d002a 0x2b41e4400d8002 0x4243f080ab0206))))) (q (q (q (q (w 0x2d40028065027e 0x162405340158002 0x1842b1834b05d6 0x1400084d50732) (w 0xa6008808c8033 0x2431684ef0c1e 0x171c00080190c66 0x1572015c00d002a)) (q (w 0xa2c323839f0756 0x740088351004a 0xb412985dd0736 0x34065825f0056) (w 0x6431980150b8e 0x1f92008c0050002 0x71c023801f000e 0x181c003c0b300ba))) (q (q (w 0x5a00fc0050022 0x341a983dd0052 0x400c8633002a 0x600f80110c0e) (w 0x4bc04880b10005 0x431a4003800a 0x1940d28002801b 0x2dc3624003805a)) (q (w 0x26c20187a90f3e 0x171a008c3370916 0x1c8c24440038006 0x140048010802b) (w 0x3401680148023 0x1641eb8592802b 0x461ee84a30022 0x15240da868703ad)))) (q (q (q (w 0x32c045849903a6 0x15c00886190e1e 0x24313862d07e2 0xc0028001056e) (w 0x26400a802d001a 0x1f1430f40038c0e 0x1c016800d0006 0x1fc2e34003800a)) (q (w 0x232003c00d0e46 0x183c2e380b50042 0x7442854007800e 0x1403b40118006) (w 0x9c00540158006 0x4e41ec806b0072 0x1b543bd82d910aa 0x842005c01d06ce))) (q (q (w 0x14a432a803508b6 0x40b8858f04ba 0x129431940178006 0xd8c2b9859d0036) (w 0xb6c1c284f304ae 0x1e142a380f101ce 0x2c2ee8023002e 0xa54008828d0b6e)) (q (w 0x18b40b8847302ea 0x189c30380090196 0xc0068007002a 0x3a005c61f000a) (w 0x183c006800b04da 0x16dc02180328017 0x18b40a080030eb2 0x4c01880090126)))))) (q (q (q (w 0x3400380eb0c0e 0x2c006809f0016 0x13bc03b40078c1e 0x70a005c0050006) (w 0xadc2e38009016a 0x360018005000e 0x1c006800b0249 0x20c2e3400b8c3e)) (q (w 0x1a22006c0010c6a 0x3bc3168633047e 0x18d403b80090166 0x124303805d0c4e) (w 0x1c30f800b001a 0x2e00280030002 0x2426981af0909 0x2c31a8003000a))) (w 0x8007056e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h96 h106 h108 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2733717 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1337 u94 94) u122 122),Z2580,Z4056⟩,⟨Z403,(R u106 Z1752 106),(R (R (R u121 Z2945 121) u122 122) u123 123),Z403⟩,⟨(R Z613 u108 108),(R u101 Z1986 101),Z3495,(R Z613 u108 108)⟩,⟨Z980,Z2333,Z3792,Z980⟩⟩,⟨⟨Z88,(R Z1393 u123 123),Z2633,Z4139⟩,⟨Z488,Z1798,(R Z3155 u117 117),Z488⟩,⟨(R Z722 u94 94),Z2044,Z3572,(R Z722 u94 94)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2371,Z3880,(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨Z156,(R Z1496 u94 94),(R Z2696 u120 120),Z156⟩,⟨Z512,Z1845,Z3239,Z512⟩,⟨(R u79 Z812 79),(R u121 Z2109 121),Z3658,(R u79 Z812 79)⟩,⟨(R u85 Z1167 85),Z2413,Z3928,(R u85 Z1167 85)⟩⟩,⟨⟨Z191,(R u32 Z1562 32),Z2851,Z191⟩,⟨(R u79 Z555 79),(R u37 Z1910 37),Z3322,(R u79 Z555 79)⟩,⟨Z926,(R (R Z2217 u108 108) u123 123),Z3746,Z926⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3960,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,(R Z2589 u122 122),Z4063⟩,⟨(R u65 Z440 65),(R u106 Z1758 106),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u65 Z440 65)⟩,⟨(R Z617 u108 108),(R u101 Z1996 101),Z3510,(R Z617 u108 108)⟩,⟨Z989,(R Z2354 u42 42),Z3820,Z989⟩⟩,⟨⟨(R u65 Z117 65),(R u124 Z1429 124),(R Z2642 u123 123),Z4146⟩,⟨(R u106 Z495 106),Z1808,Z3187,(R u106 Z495 106)⟩,⟨(R u79 Z756 79),Z2052,Z3614,(R u79 Z756 79)⟩,⟨(R u85 Z1109 85),Z2379,Z3886,(R u85 Z1109 85)⟩⟩,⟨⟨Z161,(R u32 (R u30 Z1511 30) 32),Z2796,Z161⟩,⟨Z521,(R Z1866 u108 108),(R Z3258 u123 123),Z521⟩,⟨(R Z829 u96 96),(R u106 Z2161 106),Z3665,(R Z829 u96 96)⟩,⟨Z1182,(R u79 Z2417 79),Z3938,Z1182⟩⟩,⟨⟨Z293,(R u79 Z1596 79),(R u57 Z2923 57),Z293⟩,⟨Z562,(R u101 Z1935 101),Z3333,Z562⟩,⟨(R Z932 u81 81),(R u37 Z2287 37),Z3760,(R Z932 u81 81)⟩,⟨(R u121 Z1268 121),(R Z2483 u108 108),Z4024,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z4112⟩,⟨Z455,Z1773,(R u57 Z3117 57),Z455⟩,⟨(R u79 Z648 79),Z2009,Z3517,(R u79 Z648 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u106 Z2361 106),Z3825,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z1440 124),(R u124 Z2675 124),Z4153⟩,⟨Z499,(R Z1813 u97 97),(R (R Z3207 u94 94) u122 122),Z499⟩,⟨(R u79 Z774 79),Z2064,Z3619,(R u79 Z774 79)⟩,⟨(R u21 Z1131 21),Z2387,Z3902,(R u21 Z1131 21)⟩⟩,⟨⟨Z175,(R u32 (R u30 Z1515 30) 32),(R (R Z2803 u117 117) u120 120),Z175⟩,⟨(R u79 Z543 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3291 124),(R u79 Z543 79)⟩,⟨Z899,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3689,Z899⟩,⟨(R u32 Z1199 32),(R u79 Z2424 79),Z3945,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1601 u96 96),(R u57 Z2927 57),(R u79 Z334 79)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1939 101),Z3432,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z945,(R u101 Z2310 101),Z3764,Z945⟩,⟨(R Z1282 u81 81),(R u57 Z2490 57),Z4033,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1389 u123 123),Z2623,(R (R Z4129 u56 56) u120 120)⟩,⟨Z470,(R Z1788 u33 33),(R u121 Z3138 121),Z470⟩,⟨Z712,Z2026,Z3545,Z712⟩,⟨(R u85 Z1066 85),(R u106 Z2367 106),Z3866,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R u124 Z2687 124),Z141⟩,⟨(R u106 Z503 106),Z1825,(R (R Z3232 u59 59) u64 64),(R u106 Z503 106)⟩,⟨(R u79 Z805 79),(R u121 (R u106 Z2096 106) 121),Z3651,(R u79 Z805 79)⟩,⟨(R u85 Z1156 85),Z2399,Z3916,(R u85 Z1156 85)⟩⟩,⟨⟨Z180,(R u32 Z1554 32),(R (R Z2829 u53 53) u56 56),Z180⟩,⟨Z547,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,Z547⟩,⟨Z922,(R (R Z2194 u44 44) u59 59),Z3722,Z922⟩,⟨(R (R Z1233 u96 96) u120 120),(R u79 Z2428 79),Z3953,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z372,(R (R Z1734 u33 33) u42 42),(R u121 Z2941 121),Z372⟩,⟨Z594,(R u37 Z1960 37),Z3437,Z594⟩,⟨(R Z962 u17 17),(R u101 Z2320 101),Z3783,(R Z962 u17 17)⟩,⟨Z1316,(R (R Z2562 u52 52) u58 58),(R (R Z4046 u56 56) u120 120),Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1338 u122 122),Z2583,Z4057⟩,⟨Z404,(R u106 Z1753 106),(R u124 Z3096 124),Z404⟩,⟨(R Z614 u108 108),(R u101 Z1987 101),Z3500,(R Z614 u108 108)⟩,⟨Z981,Z2343,Z3810,Z981⟩⟩,⟨⟨(R u1 Z91 1),Z1422,Z2636,Z4140⟩,⟨(R u106 Z489 106),Z1799,Z3158,(R u106 Z489 106)⟩,⟨(R Z723 u94 94),Z2046,Z3575,(R Z723 u94 94)⟩,⟨(R u21 Z1080 21),(R u106 Z2372 106),Z3881,(R u21 Z1080 21)⟩⟩,⟨⟨Z158,(R u32 (R u30 Z1501 30) 32),Z2753,Z158⟩,⟨Z515,Z1848,Z3245,Z515⟩,⟨Z814,(R u106 Z2148 106),Z3660,Z814⟩,⟨(R u85 Z1168 85),Z2414,Z3932,(R u85 Z1168 85)⟩⟩,⟨⟨Z284,(R u79 Z1591 79),Z2852,Z284⟩,⟨(R u79 Z556 79),(R u101 Z1932 101),Z3325,(R u79 Z556 79)⟩,⟨Z927,(R (R Z2219 u108 108) u123 123),Z3756,Z927⟩,⟨(R u57 Z1248 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4017,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1363 u28 28) u59 59),(R Z2591 u122 122),Z4105⟩,⟨(R u65 Z441 65),(R Z1761 u97 97),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u65 Z441 65)⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1997 101),Z3512,(R (R Z639 u5 5) u15 15)⟩,⟨(R Z1010 u28 28),(R u106 Z2356 106),Z3821,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u124 Z1430 124),(R Z2644 u123 123),Z4147⟩,⟨Z496,Z1809,Z3198,Z496⟩,⟨(R u79 Z767 79),Z2055,Z3615,(R u79 Z767 79)⟩,⟨(R u85 Z1112 85),Z2382,Z3895,(R u85 Z1112 85)⟩⟩,⟨⟨Z172,(R u32 (R u30 Z1512 30) 32),Z2797,Z172⟩,⟨Z522,(R Z1868 u108 108),(R Z3259 u123 123),Z522⟩,⟨Z883,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3666,Z883⟩,⟨(R u32 Z1187 32),(R u79 Z2418 79),Z3939,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1597,(R u57 Z2924 57),(R Z298 u69 69)⟩,⟨Z565,(R u101 Z1936 101),Z3337,Z565⟩,⟨Z936,Z2299,Z3761,Z936⟩,⟨(R u121 Z1271 121),(R Z2484 u108 108),Z4025,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1369,(R (R Z2616 u52 52) u59 59),Z4113⟩,⟨Z459,Z1774,(R u57 Z3118 57),Z459⟩,⟨(R Z669 u69 69),Z2011,Z3521,(R Z669 u69 69)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2362 106),Z3830,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u96 96),Z2676,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u106 Z500 106),(R Z1814 u97 97),(R (R Z3209 u94 94) u122 122),(R u106 Z500 106)⟩,⟨(R u79 Z775 79),(R u57 Z2076 57),Z3620,(R u79 Z775 79)⟩,⟨(R u21 Z1133 21),Z2388,Z3906,(R u21 Z1133 21)⟩⟩,⟨⟨Z176,(R u32 (R u30 Z1516 30) 32),Z2806,Z176⟩,⟨(R u79 Z544 79),(R u101 Z1889 101),(R u124 Z3296 124),(R u79 Z544 79)⟩,⟨(R Z904 u17 17),Z2170,Z3716,(R Z904 u17 17)⟩,⟨(R Z1205 u56 56),Z2425,Z3949,(R Z1205 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2928 57),(R u79 Z335 79)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1941 101),Z3433,(R (R Z589 u28 28) u44 44)⟩,⟨Z946,(R u101 Z2311 101),Z3776,Z946⟩,⟨Z1288,(R u121 Z2516 121),Z4034,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1390 u123 123),Z2626,Z4131⟩,⟨Z471,(R Z1791 u33 33),(R u121 Z3143 121),Z471⟩,⟨(R Z718 u94 94),Z2029,Z3546,(R Z718 u94 94)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2368 106),Z3868,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z149,(R u85 Z1488 85),(R u124 Z2688 124),Z149⟩,⟨(R u106 Z504 106),(R (R Z1842 u44 44) u52 52),(R (R Z3233 u59 59) u64 64),(R u106 Z504 106)⟩,⟨(R u79 Z807 79),(R u121 (R u106 Z2100 106) 121),Z3652,(R u79 Z807 79)⟩,⟨(R u85 Z1157 85),Z2409,Z3918,(R u85 Z1157 85)⟩⟩,⟨⟨Z181,(R u32 Z1557 32),(R (R Z2830 u53 53) u56 56),Z181⟩,⟨(R u79 Z550 79),Z1905,Z3318,(R u79 Z550 79)⟩,⟨Z923,(R (R Z2195 u44 44) u59 59),Z3724,Z923⟩,⟨(R (R Z1234 u96 96) u120 120),Z2429,Z3954,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z400,(R u106 Z1749 106),(R u121 Z2942 121),Z400⟩,⟨Z596,(R u37 Z1961 37),Z3439,Z596⟩,⟨Z967,Z2325,Z3784,Z967⟩,⟨Z1317,(R (R Z2563 u52 52) u58 58),Z4048,Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1339 u94 94) u122 122),Z2586,Z4058⟩,⟨Z405,(R u106 Z1755 106),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z405⟩,⟨(R Z615 u108 108),(R u101 Z1988 101),Z3505,(R Z615 u108 108)⟩,⟨Z982,Z2344,Z3816,Z982⟩⟩,⟨⟨(R u65 Z115 65),Z1423,Z2639,Z4141⟩,⟨Z491,Z1800,(R (R Z3179 u58 58) u64 64),Z491⟩,⟨(R u79 Z753 79),Z2048,Z3578,(R u79 Z753 79)⟩,⟨(R u85 Z1103 85),(R u106 Z2373 106),Z3883,(R u85 Z1103 85)⟩⟩,⟨⟨Z159,(R u32 (R u30 Z1503 30) 32),Z2770,Z159⟩,⟨Z516,Z1860,Z3246,Z516⟩,⟨Z816,(R u106 Z2150 106),Z3661,Z816⟩,⟨(R u85 Z1170 85),(R u79 Z2415 79),Z3933,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,Z1592,(R (R Z2855 u117 117) u120 120),Z287⟩,⟨(R u79 Z557 79),(R u101 Z1933 101),Z3327,(R u79 Z557 79)⟩,⟨Z929,(R (R Z2220 u108 108) u123 123),Z3758,Z929⟩,⟨(R u57 Z1251 57),Z2477,Z4018,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1364 u28 28) u59 59),Z2594,Z4107⟩,⟨(R u65 Z446 65),Z1765,(R u57 Z3106 57),(R u65 Z446 65)⟩,⟨(R u79 Z645 79),(R u101 Z1998 101),Z3514,(R u79 Z645 79)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2358,Z3823,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),(R u124 Z1435 124),(R Z2645 u123 123),(R (R Z4150 u56 56) u120 120)⟩,⟨Z497,Z1810,(R Z3205 u122 122),Z497⟩,⟨(R u79 Z771 79),(R Z2058 u120 120),Z3616,(R u79 Z771 79)⟩,⟨(R Z1128 u94 94),Z2383,Z3896,(R Z1128 u94 94)⟩⟩,⟨⟨Z173,(R u32 (R u30 Z1513 30) 32),Z2798,Z173⟩,⟨(R u79 Z539 79),(R Z1869 u108 108),(R Z3260 u123 123),(R u79 Z539 79)⟩,⟨Z896,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3668,Z896⟩,⟨(R u32 Z1190 32),Z2420,Z3943,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1598 79),(R u57 Z2925 57),(R u79 Z331 79)⟩,⟨Z567,(R u101 Z1937 101),Z3339,Z567⟩,⟨Z941,(R u101 Z2304 101),Z3762,Z941⟩,⟨(R u121 Z1274 121),(R Z2486 u108 108),(R (R Z4030 u56 56) u120 120),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1372,(R (R Z2618 u52 52) u59 59),Z4124⟩,⟨Z460,Z1782,(R u121 Z3132 121),Z460⟩,⟨Z671,Z2016,Z3524,Z671⟩,⟨(R u85 Z1060 85),Z2365,Z3854,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u30 (R u21 Z1452 21) 30),(R u124 Z2681 124),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u106 Z501 106),(R Z1817 u97 97),(R (R Z3210 u94 94) u122 122),(R u106 Z501 106)⟩,⟨(R u79 Z776 79),(R u57 Z2080 57),Z3641,(R u79 Z776 79)⟩,⟨(R u21 Z1142 21),Z2390,Z3911,(R u21 Z1142 21)⟩⟩,⟨⟨Z178,(R u30 Z1519 30),Z2823,Z178⟩,⟨(R u79 Z545 79),(R u101 Z1891 101),(R u124 Z3302 124),(R u79 Z545 79)⟩,⟨(R Z908 u17 17),(R (R Z2191 u44 44) u59 59),Z3719,(R Z908 u17 17)⟩,⟨Z1220,(R u79 Z2426 79),Z3951,Z1220⟩⟩,⟨⟨(R u79 Z344 79),Z1712,(R u121 Z2939 121),(R u79 Z344 79)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1958,Z3434,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z956,(R u101 Z2316 101),Z3780,Z956⟩,⟨(R u30 Z1305 30),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4038,(R u30 Z1305 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1391 u123 123),Z2630,Z4134⟩,⟨Z473,Z1796,(R u121 Z3144 121),Z473⟩,⟨(R Z720 u94 94),(R Z2034 u56 56),Z3564,(R Z720 u94 94)⟩,⟨Z1076,Z2369,Z3874,Z1076⟩⟩,⟨⟨Z150,(R u85 Z1490 85),Z2689,Z150⟩,⟨(R u106 Z505 106),(R (R Z1843 u44 44) u52 52),(R (R Z3234 u59 59) u64 64),(R u106 Z505 106)⟩,⟨(R u79 Z808 79),(R u121 Z2102 121),Z3654,(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),Z2411,Z3923,(R u85 Z1159 85)⟩⟩,⟨⟨Z182,(R u32 Z1558 32),Z2849,Z182⟩,⟨(R u79 Z551 79),(R u37 Z1906 37),Z3319,(R u79 Z551 79)⟩,⟨Z924,Z2207,Z3733,Z924⟩,⟨Z1235,Z2435,(R (R Z3957 u56 56) u120 120),Z1235⟩⟩,⟨⟨Z401,Z1750,(R u121 Z2943 121),Z401⟩,⟨Z599,(R u37 Z1970 37),Z3447,Z599⟩,⟨Z970,Z2329,Z3787,Z970⟩,⟨Z1328,(R (R Z2565 u52 52) u58 58),Z4049,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1340 u94 94) u122 122),(R Z2588 u122 122),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u65 Z434 65),(R u106 Z1756 106),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u65 Z434 65)⟩,⟨(R Z616 u108 108),(R u101 Z1995 101),Z3508,(R Z616 u108 108)⟩,⟨(R Z983 u81 81),Z2345,Z3817,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u124 Z1424 124),(R Z2641 u123 123),(R (R Z4144 u56 56) u120 120)⟩,⟨(R u106 Z492 106),Z1801,Z3186,(R u106 Z492 106)⟩,⟨(R u79 Z754 79),Z2050,Z3579,(R u79 Z754 79)⟩,⟨(R u85 Z1108 85),(R u106 Z2374 106),Z3885,(R u85 Z1108 85)⟩⟩,⟨⟨Z160,(R u32 (R u30 Z1504 30) 32),(R (R Z2777 u53 53) u56 56),Z160⟩,⟨Z520,(R Z1865 u108 108),Z3252,Z520⟩,⟨Z818,(R u106 Z2152 106),Z3663,Z818⟩,⟨(R u85 Z1171 85),Z2416,(R (R Z3936 u56 56) u120 120),(R u85 Z1171 85)⟩⟩,⟨⟨Z288,(R u79 Z1595 79),(R (R Z2856 u117 117) u120 120),Z288⟩,⟨Z558,(R u101 Z1934 101),Z3328,Z558⟩,⟨(R Z930 u81 81),(R (R Z2221 u108 108) u123 123),Z3759,(R Z930 u81 81)⟩,⟨(R u121 Z1265 121),(R Z2482 u108 108),Z4022,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),Z2613,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z447 65),Z1770,(R u57 Z3111 57),(R u65 Z447 65)⟩,⟨(R u79 Z647 79),(R u101 Z2000 101),Z3515,(R u79 Z647 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2359,Z3824,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),(R u124 Z1436 124),(R Z2646 u123 123),Z4152⟩,⟨(R u106 Z498 106),Z1811,(R (R Z3206 u94 94) u122 122),(R u106 Z498 106)⟩,⟨(R u79 Z772 79),(R Z2061 u120 120),Z3618,(R u79 Z772 79)⟩,⟨(R u21 Z1130 21),Z2385,Z3900,(R u21 Z1130 21)⟩⟩,⟨⟨Z174,(R u32 (R u30 Z1514 30) 32),(R (R Z2802 u117 117) u120 120),Z174⟩,⟨Z542,(R Z1870 u108 108),(R Z3263 u123 123),Z542⟩,⟨Z898,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3670,Z898⟩,⟨(R u32 Z1193 32),(R u79 Z2421 79),Z3944,(R u32 Z1193 32)⟩⟩,⟨⟨Z333,(R u79 Z1599 79),(R u57 Z2926 57),Z333⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1938 101),Z3341,(R (R Z586 u16 16) u28 28)⟩,⟨Z943,(R u101 Z2307 101),Z3763,Z943⟩,⟨(R u121 Z1277 121),(R Z2487 u108 108),Z4032,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1375,(R (R Z2619 u52 52) u59 59),Z4125⟩,⟨Z462,Z1785,(R u121 Z3137 121),Z462⟩,⟨(R u30 Z690 30),Z2022,Z3525,(R u30 Z690 30)⟩,⟨(R u85 Z1062 85),(R u106 Z2366 106),Z3861,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u85 Z1484 85),(R u124 Z2682 124),Z4167⟩,⟨Z502,Z1818,Z3211,Z502⟩,⟨(R u79 Z804 79),(R u121 (R u106 Z2093 106) 121),Z3645,(R u79 Z804 79)⟩,⟨(R u21 Z1144 21),Z2394,(R (R Z3914 u56 56) u120 120),(R u21 Z1144 21)⟩⟩,⟨⟨Z179,Z1553,Z2824,Z179⟩,⟨Z546,(R u101 Z1895 101),(R (R Z3314 u96 96) u120 120),Z546⟩,⟨Z920,(R (R Z2193 u44 44) u59 59),Z3721,Z920⟩,⟨(R (R Z1230 u96 96) u120 120),(R u79 Z2427 79),Z3952,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z349 u69 69),Z1724,(R u121 Z2940 121),(R Z349 u69 69)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1959 37),Z3436,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R Z957 u17 17),(R u101 Z2317 101),Z3782,(R Z957 u17 17)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2541,Z4040,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z87,(R Z1392 u123 123),Z2632,(R (R Z4137 u56 56) u120 120)⟩,⟨Z486,Z1797,(R u121 Z3150 121),Z486⟩,⟨(R Z721 u94 94),Z2042,Z3568,(R Z721 u94 94)⟩,⟨(R u21 Z1077 21),Z2370,Z3875,(R u21 Z1077 21)⟩⟩,⟨⟨Z155,(R u85 Z1493 85),(R u124 Z2693 124),Z155⟩,⟨Z506,(R (R Z1844 u44 44) u52 52),(R (R Z3236 u59 59) u64 64),Z506⟩,⟨(R u79 Z810 79),(R u121 Z2106 121),Z3656,(R u79 Z810 79)⟩,⟨(R u85 Z1166 85),(R u79 Z2412 79),Z3924,(R u85 Z1166 85)⟩⟩,⟨⟨Z187,(R u32 Z1560 32),Z2850,Z187⟩,⟨Z554,(R u37 Z1907 37),Z3321,Z554⟩,⟨Z925,Z2214,Z3742,Z925⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3959,(R u57 Z1239 57)⟩⟩,⟨⟨Z402,Z1751,(R u121 Z2944 121),Z402⟩,⟨Z603,(R u101 Z1985 101),Z3488,Z603⟩,⟨Z971,Z2332,Z3789,Z971⟩,⟨(R (R Z1336 u94 94) u122 122),Z2579,Z4053,(R (R Z1336 u94 94) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
