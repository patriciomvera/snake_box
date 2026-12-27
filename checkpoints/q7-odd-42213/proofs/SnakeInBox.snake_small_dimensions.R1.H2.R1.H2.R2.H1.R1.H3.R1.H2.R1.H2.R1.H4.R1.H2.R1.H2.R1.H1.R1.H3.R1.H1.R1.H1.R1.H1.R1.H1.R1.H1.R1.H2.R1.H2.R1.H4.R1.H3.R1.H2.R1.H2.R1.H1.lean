import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (lf 155653) (lf 29140413874196) (lf 2039929) (lf 139654620758136)) (node (lf 7674638256168252850312) (lf 4228358193) (lf 3227927) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 1712273) (lf 3219847) (lf 53328528777241)) (node (lf 6789194545579406164104) (lf 495453140528414758) (lf 17046986878) (lf 6789194545579406164104))) (node (node (lf 2617319431) (lf 12416622745) (lf 68727664902204) (lf 2617319431)) (node (lf 47830433718291) (lf 12027736546106338197510) (lf 3260715) (lf 47830433718291)) (node (lf 123705863905425) (lf 68725987057755) (lf 10939990040) (lf 123705863905425)) (node (lf 4094042157) (lf 15638257833) (lf 126455917625396) (lf 4094042157))) (node (node (lf 22541129293831) (lf 8389107771) (lf 140754603065566) (lf 22541129293831)) (node (lf 396334361072533512) (lf 1925327) (lf 3342663) (lf 396334361072533512)) (node (lf 88253503491431971867082756) (lf 69825364418639) (lf 10469531676) (lf 88253503491431971867082756)) (node (lf 7449468967) (lf 68726792429613) (lf 819286) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 139100905971885) (lf 3195139) (lf 9887797121270329483268)) (node (lf 103364630364300) (lf 14027448463) (lf 3162463) (lf 103364630364300)) (node (lf 15503515783) (lf 123709957996704) (lf 704547) (lf 15503515783)) (node (lf 97318524493969) (lf 140203773452463) (lf 1925220) (lf 97318524493969)))) (node (node (node (lf 286739) (lf 12349513892) (lf 16712007864) (lf 286739)) (node (lf 3422740499) (lf 34088887386144) (lf 3178789) (lf 3422740499)) (node (lf 53328528744465) (lf 51682952798278) (lf 92368640737296) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 128108608413863) (lf 123156577386536) (lf 8560118009301034123400))) (node (node (lf 4764917767) (lf 16711622809) (lf 17181941996) (lf 4764917767)) (node (lf 10268893319) (lf 1712327) (lf 3326257) (lf 10268893319)) (node (lf 417827) (lf 53332555702301) (lf 10201251864) (lf 417827)) (node (lf 7315365933) (lf 2040041) (lf 138550545711156) (lf 7315365933))) (node (node (lf 22541666230281) (lf 4094074909) (lf 140203706269886) (lf 22541666230281)) (node (lf 101165338640520) (lf 7315628109) (lf 3260747) (lf 101165338640520)) (node (lf 98967322140834) (lf 140202833862863) (lf 126454307012636) (lf 98967322140834)) (node (lf 12819226791) (lf 138554371817644) (lf 16643981398) (lf 12819226791))) (node (node (lf 9731956871) (lf 1135011022429847708) (lf 3293443) (lf 9731956871)) (node (lf 12819112091) (lf 1712209) (lf 3178861) (lf 12819112091)) (node (lf 22542605918217) (lf 140752589553824) (lf 819235) (lf 22542605918217)) (node (lf 11879686289) (lf 17248886961) (lf 15435915366) (lf 11879686289)))) (node (node (node (lf 1327238) (lf 12416508055) (lf 8389615675) (lf 1327238)) (node (lf 29139004465171) (lf 4161142816) (lf 3211559) (lf 29139004465171)) (node (lf 10805813393) (lf 51682885550102) (lf 123154966773776) (lf 10805813393)) (node (lf 1417379) (lf 1071984270166769830) (lf 15771959336) (lf 1417379))) (node (node (lf 13355786375) (lf 4228358203) (lf 140754468831420) (lf 13355786375)) (node (lf 1253401) (lf 127557309087880) (lf 3277117) (lf 1253401)) (node (lf 1351717) (lf 12839492372788972978204) (lf 10201423896) (lf 1351717)) (node (lf 12684992677) (lf 893035) (lf 819267) (lf 12684992677))) (node (node (lf 10268778631) (lf 8389107741) (lf 17249067233) (lf 10268778631)) (node (lf 12550643867) (lf 6376005711) (lf 3211601) (lf 12550643867)) (node (lf 56627600613383) (lf 139653010940110) (lf 138548935098396) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 13503516619794991923246) (lf 126458870415456) (lf 8781505959783715618958))) (node (node (lf 1187857) (lf 1432213954964701230) (lf 3211529) (lf 1187857)) (node (lf 855771900466610318) (lf 15101206735) (lf 3342701) (lf 855771900466610318)) (node (lf 468396903785332744) (lf 486445941139456036) (lf 1925155) (lf 468396903785332744)) (node (lf 3557187603) (lf 1071986469257216176) (lf 139653412798566) (lf 3557187603)))) (node (node (node (lf 1409392645) (lf 12752191638) (lf 68727732019293) (lf 1409392645)) (node (lf 29139004465157) (lf 1630279) (lf 3326247) (lf 29139004465157)) (node (lf 15100813457) (lf 66526963769369) (lf 136349106503696) (lf 15100813457)) (node (lf 1925307) (lf 66527500754985) (lf 12080144436) (lf 1925307))) (node (node (lf 13356032135) (lf 104466222637210) (lf 69827176546398) (lf 13356032135)) (node (lf 144128933447761928) (lf 647235) (lf 3350935) (lf 144128933447761928)) (node (lf 55528894308389) (lf 53332690001999) (lf 139648178307096) (lf 55528894308389)) (node (lf 3288719399) (lf 1941739) (lf 16643981379) (lf 3288719399))) (node (node (lf 11342585993) (lf 103916399665309) (lf 17249018081) (lf 11342585993)) (node (lf 2213753419977885646860) (lf 5302181903) (lf 3178845) (lf 2213753419977885646860)) (node (lf 11342766215) (lf 436900847076180000) (lf 12080021539) (lf 11342766215)) (node (lf 3288703017) (lf 16040911023) (lf 138553498501216) (lf 3288703017))) (node (node (lf 2951695242168969035784) (lf 1564847) (lf 3227925) (lf 2951695242168969035784)) (node (lf 999903581619536014) (lf 123709085573265) (lf 3309935) (lf 999903581619536014)) (node (lf 97318121824393) (lf 61029942616135) (lf 16644333688) (lf 97318121824393)) (node (lf 29140480991253) (lf 1007715) (lf 16913358972) (lf 29140480991253))))) (node (node (node (node (lf 286725) (lf 32988905898004) (lf 17181909224) (lf 139654889193596)) (node (lf 7674638256168252833928) (lf 4228358177) (lf 3277079) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 15101206673) (lf 83572547584016) (lf 2214830097)) (node (lf 8560118009301034123428) (lf 468430992672604198) (lf 98967321215016) (lf 8560118009301034123428))) (node (node (lf 4764803079) (lf 16711622837) (lf 68727664771132) (lf 4764803079)) (node (lf 47830433718279) (lf 15503843527) (lf 3309867) (lf 47830433718279)) (node (lf 1335331) (lf 53332555816989) (lf 92369177608216) (lf 1335331)) (node (lf 7315267629) (lf 16712016103) (lf 12080472116) (lf 7315267629))) (node (node (lf 22541666164743) (lf 68723570860085) (lf 140754603065534) (lf 22541666164743)) (node (lf 828750302635278472) (lf 1917134) (lf 3162443) (lf 828750302635278472)) (node (lf 88255274378863047984037892) (lf 12913153249393756520526) (lf 10469687324) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 13429720636300764741676) (lf 15435874390) (lf 7449600047))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 3227907) (lf 95118293082253)) (node (lf 103364831715468) (lf 14966972615) (lf 3211615) (lf 103364831715468)) (node (lf 8486285992611741450374) (lf 140752589668512) (lf 1335382) (lf 8486285992611741450374)) (node (lf 11879702697) (lf 17248936173) (lf 16643981412) (lf 11879702697)))) (node (node (node (lf 548883) (lf 12617949348) (lf 140754200363192) (lf 548883)) (node (lf 225194276496244755) (lf 4161241136) (lf 3195173) (lf 225194276496244755)) (node (lf 6509830169) (lf 51682952798230) (lf 98965710602256) (lf 6509830169)) (node (lf 483373) (lf 130857454854342) (lf 11275108392) (lf 483373))) (node (node (lf 4765048839) (lf 136901614280873) (lf 140754468831420) (lf 4765048839)) (node (lf 1253527) (lf 1908935) (lf 3227955) (lf 1253527)) (node (lf 811043) (lf 68725987057693) (lf 123155503644696) (lf 811043)) (node (lf 11879686309) (lf 1908905) (lf 139650057355316) (lf 11879686309))) (node (node (lf 9740061023700435124228) (lf 8389107765) (lf 17249067261) (lf 9740061023700435124228)) (node (lf 828750302635278472) (lf 6241755149) (lf 3293515) (lf 828750302635278472)) (node (lf 98967590576290) (lf 15101321423) (lf 10469859356) (lf 98967590576290)) (node (lf 11745419407) (lf 1957999) (lf 16912449622) (lf 11745419407))) (node (node (lf 11745239183) (lf 1564735) (lf 3318163) (lf 11745239183)) (node (lf 14966595739) (lf 53331750412305) (lf 3244397) (lf 14966595739)) (node (lf 26940786647049) (lf 6913040483) (lf 1335396) (lf 26940786647049)) (node (lf 11879653521) (lf 15638077617) (lf 15772467302) (lf 11879653521)))) (node (node (node (lf 872488965) (lf 12819161239) (lf 8523833435) (lf 872488965)) (node (lf 15944596496389) (lf 4026925088) (lf 3227943) (lf 15944596496389)) (node (lf 15100813469) (lf 66526963769431) (lf 9664495632) (lf 15100813469)) (node (lf 1925293) (lf 1908841) (lf 136350717116456) (lf 1925293))) (node (node (lf 10134610055) (lf 4228341811) (lf 2089087) (lf 10134610055)) (node (lf 18143619768341) (lf 647245) (lf 3211583) (lf 18143619768341)) (node (lf 29140078370853) (lf 1826911) (lf 15771828248) (lf 29140078370853)) (node (lf 11611185293) (lf 909419) (lf 15435874371) (lf 11611185293))) (node (node (lf 11342520455) (lf 68723570810925) (lf 17249050873) (lf 11342520455)) (node (lf 1286173) (lf 7449747535) (lf 3244369) (lf 1286173)) (node (lf 10846892702916925472774) (lf 1843297) (lf 139648446742556) (lf 10846892702916925472774)) (node (lf 1450033) (lf 13503584176538449985582) (lf 15033262176) (lf 1450033))) (node (node (lf 26939175837705) (lf 1564859) (lf 3293449) (lf 26939175837705)) (node (lf 999887088542466190) (lf 1712335) (lf 3211631) (lf 999887088542466190)) (node (lf 468400752277372936) (lf 57181383442468) (lf 1335403) (lf 468400752277372936)) (node (lf 11289668610479358230546) (lf 1153052362329948336) (lf 16643981419) (lf 11289668610479358230546)))) (node (node (node (lf 2483200005) (lf 12349390998) (lf 68727731888189) (lf 2483200005)) (node (lf 10182728842672787832836) (lf 56630687948871) (lf 3162411) (lf 10182728842672787832836)) (node (lf 88521223381137) (lf 6376104027) (lf 138548129792016) (lf 88521223381137)) (node (lf 1053944579064430754) (lf 66527500738601) (lf 12080300084) (lf 1053944579064430754))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 69827176546366) (lf 7305658333200028598407)) (node (lf 396334361072549908) (lf 745551) (lf 3211591) (lf 396334361072549908)) (node (lf 55528088969221) (lf 69825498701911) (lf 10940022812) (lf 55528088969221)) (node (lf 4228259887) (lf 1958123) (lf 16912449603) (lf 4228259887))) (node (node (lf 11342651529) (lf 139100906021045) (lf 1157564759124410592) (lf 11342651529)) (node (lf 3394471143134332092428) (lf 7449862223) (lf 3277149) (lf 3394471143134332092428)) (node (lf 15503532199) (lf 436900846807679008) (lf 12080930868) (lf 15503532199)) (node (lf 3288702993) (lf 17114718415) (lf 139653010145376) (lf 3288702993))) (node (node (lf 97316511015049) (lf 17114325167) (lf 3277077) (lf 97316511015049)) (node (lf 1318945) (lf 14027448465) (lf 3342703) (lf 1318945)) (node (lf 128104984289447) (lf 61029808365639) (lf 16912449571) (lf 128104984289447)) (node (lf 33538661720085) (lf 1007667) (lf 17046683755) (lf 33538661720085))))) (node (node (node (node (lf 286727) (lf 103366442524836) (lf 140754200363192) (lf 286727)) (node (lf 1543675923) (lf 4228259873) (lf 3293463) (lf 1543675923)) (node (lf 6509830173) (lf 52232775720983) (lf 85771570872336) (lf 6509830173)) (node (lf 8560081976655523119240) (lf 495453140528185382) (lf 11274838056) (lf 8560081976655523119240))) (node (node (lf 2617368583) (lf 12416524441) (lf 68726725247036) (lf 2617368583)) (node (lf 1252013892092182534) (lf 13893165191) (lf 3326251) (lf 1252013892092182534)) (node (lf 303139) (lf 68725718605853) (lf 98966247473176) (lf 303139)) (node (lf 4094009381) (lf 136904835915945) (lf 15772057652) (lf 4094009381))) (node (node (lf 13745036271621) (lf 68723570860061) (lf 140754602934462) (lf 13745036271621)) (node (lf 87971199107208) (lf 6241787981) (lf 3195211) (lf 87971199107208)) (node (lf 99517413531813) (lf 12913288357932669026382) (lf 123155772080156) (lf 99517413531813)) (node (lf 11879702695) (lf 13429788191944845393964) (lf 876630) (lf 11879702695))) (node (node (lf 11543904397) (lf 139100905906333) (lf 3252619) (lf 11543904397)) (node (lf 10805797015) (lf 16040845519) (lf 3244383) (lf 10805797015)) (node (lf 1384489) (lf 1153045214564843680) (lf 15033172003) (lf 1384489)) (node (lf 11879702673) (lf 17248936169) (lf 16912449636) (lf 11879702673)))) (node (node (node (lf 9518817198302440767492) (lf 103366442524836) (lf 8523849851) (lf 9518817198302440767492)) (node (lf 15944596496403) (lf 4161241120) (lf 3227941) (lf 15944596496403)) (node (lf 6509830161) (lf 48384350666774) (lf 9664225296) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 130857454854310) (lf 126455112319016) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 136901614280857) (lf 17181941948) (lf 10134560903)) (node (lf 10268893319) (lf 1630345) (lf 3309875) (lf 10268893319)) (node (lf 1351843) (lf 68725718491165) (lf 10201366552) (lf 1351843)) (node (lf 12685025453) (lf 16712016041) (lf 704579) (lf 12685025453))) (node (node (lf 84122371432583) (lf 4094009373) (lf 141304359002337) (lf 84122371432583)) (node (lf 101165808427144) (lf 1695823) (lf 3342667) (lf 101165808427144)) (node (lf 1368103) (lf 17114603743) (lf 15771861020) (lf 1368103)) (node (lf 16040452263) (lf 69826438291535) (lf 17046683734) (lf 16040452263))) (node (node (lf 13892722831) (lf 8523341883) (lf 3326211) (lf 13892722831)) (node (lf 14966595735) (lf 53331750395921) (lf 3260781) (lf 14966595735)) (node (lf 216195324652584968) (lf 59930162520101) (lf 15436374118) (lf 216195324652584968)) (node (lf 797232803100295312) (lf 1153052362330144976) (lf 136354877866086) (lf 797232803100295312)))) (node (node (node (lf 1409359877) (lf 104465954029718) (lf 8523833403) (lf 1409359877)) (node (lf 29139004497941) (lf 581699) (lf 3260711) (lf 29139004497941)) (node (lf 10805780625) (lf 53332287348761) (lf 126453501706256) (lf 10805780625)) (node (lf 1925295) (lf 66527500755045) (lf 138549740404776) (lf 1925295))) (node (node (lf 11208351879) (lf 4228341787) (lf 69827243532351) (lf 11208351879)) (node (lf 13745439023113) (lf 745549) (lf 3277119) (lf 13745439023113)) (node (lf 55528357437477) (lf 53332690034775) (lf 136349643374616) (lf 55528357437477)) (node (lf 15906349229) (lf 876643) (lf 876611) (lf 15906349229))) (node (node (lf 92919001391241) (lf 68723570810909) (lf 141304224751841) (lf 92919001391241)) (node (lf 51129505521685) (lf 6375989319) (lf 3260753) (lf 51129505521685)) (node (lf 10847144907794593103878) (lf 53332690051105) (lf 11274616867) (lf 10847144907794593103878)) (node (lf 3288719401) (lf 17114718439) (lf 15772418144) (lf 3288719401))) (node (node (lf 44533509398537) (lf 17114325179) (lf 3244301) (lf 44533509398537)) (node (lf 999903581619568790) (lf 14027448465) (lf 3244399) (lf 999903581619568790)) (node (lf 468400752277356552) (lf 59380608049188) (lf 1925283) (lf 468400752277356552)) (node (lf 1482805) (lf 1153052362061512880) (lf 16644923512) (lf 1482805)))) (node (node (node (lf 1105927) (lf 12752044182) (lf 68726792364093) (lf 1105927)) (node (lf 10182836931262867980292) (lf 56630687883271) (lf 3195179) (lf 10182836931262867980292)) (node (lf 123705863938201) (lf 8255152219) (lf 139647641436176) (lf 123705863938201)) (node (lf 1417261) (lf 16712016103) (lf 123157382692916) (lf 1417261))) (node (node (lf 1122313) (lf 4094124085) (lf 69827176415294) (lf 1122313)) (node (lf 396330512580509704) (lf 745539) (lf 3227975) (lf 396330512580509704)) (node (lf 55528894341157) (lf 69825498701903) (lf 92369446043676) (lf 55528894341157)) (node (lf 7449485359) (lf 1941613) (lf 17046683715) (lf 7449485359))) (node (node (lf 15944059559941) (lf 139100906021021) (lf 3162371) (lf 15944059559941)) (node (lf 103914386186381) (lf 4058707078566841466894) (lf 3293533) (lf 103914386186381)) (node (lf 127004935774343) (lf 436899747296051232) (lf 548899) (lf 127004935774343)) (node (lf 3288670225) (lf 17114718383) (lf 15435874404) (lf 3288670225))) (node (node (lf 7674566190327676371080) (lf 2089151) (lf 3162391) (lf 7674566190327676371080)) (node (lf 18143888220177) (lf 1843409) (lf 3252619) (lf 18143888220177)) (node (lf 101716168319113) (lf 61029808136231) (lf 16912769148) (lf 101716168319113)) (node (lf 32988906012708) (lf 811059) (lf 17047576702) (lf 32988906012708))))) (node (node (node (node (lf 548871) (lf 12617973941) (lf 17181909176) (lf 548871)) (node (lf 3422724115) (lf 4094042145) (lf 3293467) (lf 3422724115)) (node (lf 2214797329) (lf 52232641372183) (lf 10939924496) (lf 2214797329)) (node (lf 8560118005452542083208) (lf 131407277777063) (lf 11274993704) (lf 8560118005452542083208))) (node (node (lf 2617434119) (lf 16711622825) (lf 141304224653501) (lf 2617434119)) (node (lf 1252047976952643590) (lf 15503777927) (lf 3211569) (lf 1252047976952643590)) (node (lf 319523) (lf 68725987057741) (lf 10201096216) (lf 319523)) (node (lf 7315234853) (lf 15638257833) (lf 136351522422836) (lf 7315234853))) (node (node (lf 22541666164741) (lf 4094074925) (lf 1153061708313116862) (lf 22541666164741)) (node (lf 101165808427158) (lf 7315529805) (lf 3244363) (lf 101165808427158)) (node (lf 94569275629730) (lf 12913288357382577635406) (lf 10469802012) (lf 94569275629730)) (node (lf 12819243183) (lf 16980484269) (lf 1925206) (lf 12819243183))) (node (node (lf 11544002701) (lf 1135011022429913260) (lf 3260675) (lf 11544002701)) (node (lf 10805797007) (lf 8781650092566125265038) (lf 3318163) (lf 10805797007)) (node (lf 26940786663461) (lf 1153045214564843680) (lf 15033720928) (lf 26940786663461)) (node (lf 11879686313) (lf 17248919785) (lf 17046683748) (lf 11879686313)))) (node (node (node (lf 1335431) (lf 12819308695) (lf 8389615707) (lf 1335431)) (node (lf 29138736029715) (lf 34088887386144) (lf 3309861) (lf 29138736029715)) (node (lf 10805813401) (lf 423386749323493398) (lf 9664380944) (lf 10805813401)) (node (lf 1433773) (lf 127558852591782) (lf 11275165736) (lf 1433773))) (node (node (lf 11208302727) (lf 1116994424494424216) (lf 16980476092) (lf 11208302727)) (node (lf 1237127) (lf 1712265) (lf 3178813) (lf 1237127)) (node (lf 1368227) (lf 12839366271999406604316) (lf 126454038577176) (lf 1368227)) (node (lf 15906250925) (lf 1925227) (lf 15033172035) (lf 15906250925))) (node (node (lf 9731907719) (lf 8389107757) (lf 17249067257) (lf 9731907719)) (node (lf 1270064576834265106) (lf 5436465223) (lf 3178833) (lf 1270064576834265106)) (node (lf 56628003282983) (lf 17114587343) (lf 136349911810076) (lf 56628003282983)) (node (lf 16040583343) (lf 69826438291503) (lf 15033204832) (lf 16040583343))) (node (node (lf 13892706439) (lf 8523341871) (lf 3350935) (lf 13892706439)) (node (lf 14966841505) (lf 1513254010252525584) (lf 3309933) (lf 14966841505)) (node (lf 468400752277372964) (lf 59380608049250) (lf 876579) (lf 468400752277372964)) (node (lf 3959857203) (lf 1153052362330144944) (lf 138553901154406) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 12752191654) (lf 2072701) (lf 2483101701)) (node (lf 29138736029701) (lf 811075) (lf 3309863) (lf 29138736029701)) (node (lf 15100813465) (lf 66526426882073) (lf 15771762704) (lf 15100813465)) (node (lf 1532067) (lf 57731273498665) (lf 139649252048936) (lf 1532067))) (node (node (lf 11208417415) (lf 12819341499) (lf 69826438225983) (lf 11208417415)) (node (lf 18143619768329) (lf 876621) (lf 3309887) (lf 18143619768329)) (node (lf 29139809902597) (lf 69825498701915) (lf 138548666662936) (lf 29139809902597)) (node (lf 1433647) (lf 1007723) (lf 1925187) (lf 1433647))) (node (node (lf 10268844169) (lf 95509714816837451367415836) (lf 17249050849) (lf 10268844169)) (node (lf 51131384569877) (lf 7449731143) (lf 3293521) (lf 51131384569877)) (node (lf 11745435815) (lf 436900847076180048) (lf 11275624488) (lf 11745435815)) (node (lf 3288719377) (lf 16040911055) (lf 136354475212896) (lf 3288719377))) (node (node (lf 2951695242168969052168) (lf 17114325179) (lf 3178773) (lf 2951695242168969052168)) (node (lf 999903581619568782) (lf 15101206735) (lf 3285391) (lf 999903581619568782)) (node (lf 101716705222823) (lf 1892455) (lf 16643981347) (lf 101716705222823)) (node (lf 33538661834789) (lf 1153051262549885104) (lf 16912449643) (lf 33538661834789)))) (node (node (node (lf 1543577607) (lf 12416622761) (lf 68727664902236) (lf 1543577607)) (node (lf 1237015) (lf 12027664488512300269574) (lf 3244331) (lf 1237015)) (node (lf 123705863938193) (lf 6241869851) (lf 85772107743256) (lf 123705863938193)) (node (lf 3288703013) (lf 1908967) (lf 12080414772) (lf 3288703013))) (node (node (lf 13745036271623) (lf 4094124061) (lf 69826371108926) (lf 13745036271623)) (node (lf 396334361072549896) (lf 12175328519692063703106) (lf 3293511) (lf 396334361072549896)) (node (lf 55528894275589) (lf 69825364451415) (lf 98966515908636) (lf 55528894275589)) (node (lf 4228243495) (lf 68726792429645) (lf 15033172054) (lf 4228243495))) (node (node (lf 42333143965709) (lf 103915996946589) (lf 3187075) (lf 42333143965709)) (node (lf 103364831715482) (lf 14966989007) (lf 3342685) (lf 103364831715482)) (node (lf 15503581351) (lf 140752589668560) (lf 1335363) (lf 15503581351)) (node (lf 11215841098488869093392) (lf 140203773452495) (lf 876644) (lf 11215841098488869093392))) (node (node (lf 7674638256168252850316) (lf 17114325167) (lf 3211543) (lf 7674638256168252850316)) (node (lf 2214830105) (lf 15101206673) (lf 3187075) (lf 2214830105)) (node (lf 128105521225897) (lf 495453140528414790) (lf 17046683683) (lf 128105521225897)) (node (lf 32988906012692) (lf 8188084274) (lf 138555109113976) (lf 32988906012692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa302c40d0879 0xc9c1ac4607862a 0x182e1a582c28c13 0x42306c40d0845) (w 0x13dc24a460f8152 0x18461b5837e892b 0x1312309c3a90815 0x13dc27646158a02)) (q (w 0x185e17e835e89db 0xd6a30cc3a30811 0xeb4205461b8626 0x187e13e82188c3b) (w 0x292310c3950b9d 0xbf41b4462388fe 0xeb61d684088c4b 0x132a235c46b0909))) (q (q (w 0x63415f84a309ce 0xb6616c8308890b 0x1292313c26b0431 0x852252c18d08de) (w 0xff41b9462982b2 0x18b6131842c8c57 0x1202317c10f0189 0x8942c1448189fa)) (q (w 0x15e400846318442 0x18d619d861a8c67 0x85231bc263040d 0x9d40cd463982ae) (w 0x4b4097818684eb 0x18f608e80c48c77 0x63231fc4130879 0xd341b344a38946)))) (q (q (q (w 0x5740c44641822e 0x56c10d4643874e 0xf1c0f383f68c8b 0x191e2b1860e83cf) (w 0xb0a324c313061d 0x1936151864b8b8e 0x1022327c0570189 0x194e1c486518452)) (q (w 0x195611482230a49 0xb0a32bc1390a59 0x194c15186598a66 0x108a326c64d062a) (w 0x88c204465387f6 0x197615182c28cb7 0x197e15f861509e5 0x4c40b7466187a2))) (q (q (w 0x127c27e84628cc7 0x9840cd4665801a 0xcec184425b84b6 0x974132819a8ccf) (w 0x11b6237846c84bb 0x81c13981b10335 0x5ba237c2190412 0x6bc1f646698272)) (q (w 0x6be1f683c907ea 0x1502335c24b0525 0x2fa336c50d0222 0x118c006466f813e) (w 0x34407a446388ca 0x119602480be81eb 0x2ea338c4a509f5 0x19940c64673813e))))) (q (q (q (q (w 0x127e24f818c8ccb 0xafa33ac3f906dd 0x9640cd44c7898e 0x113c2fe425984be) (w 0x113c22986028cef 0x19ee0d882068cf3 0x3233ec3fb0879 0x19c222ec45f08ba)) (q (w 0x10f40e183d104da 0x9f4224445f8872 0x19fe04b80c08ce3 0x165a340c1e900fd) (w 0x19da341c5870676 0xa6432e85c70cce 0xe261c484030c9a 0xbba326c4530805))) (q (q (w 0x138a32ec4e709ae 0xa4a30ac2bf0c2a 0x8b4204467783ba 0x19560588654845b) (w 0xa4a342c1b104d1 0xdc2343c25101fe 0x1a2e100868987fa 0x38a346c06b0101)) (q (w 0xe1c1fb468f80c6 0xf3c242438787e6 0x169430543f7879a 0x1a4617b83668c17) (w 0x102e22c839d0815 0x82410382370d09 0x74603581d08d0b 0x8e2349c15f042d)))) (q (q (q (w 0x10ac2fc423981a2 0xc6018838e8d2b 0x202236c46d0019 0x9ec13a469780d2) (w 0x7360e6821684eb 0x72610c81c90435 0x82234cc36b0701 0xf2c224467b8cf6)) (q (w 0x1a761b583828d37 0xb9a0e4c1c908dd 0xe7c158446f80da 0x103421d469f85fa) (w 0x1a7e153869e8d43 0x1a8e2f782510a91 0x51a352c0ab0c3d 0x58a353c12d0366))) (q (q (w 0xee41e44163825e 0x51e09681468793 0x52a0a4c12d0291 0x884352414b825a) (w 0x184e22c86128d4b 0xf0a1e2c3b10789 0x49c0a943c38762 0x556093815482a7)) (q (w 0xa7a0f9c12903e5 0xa54150429f852a 0x50609281408543 0xf421e9c3b307a5) (w 0x4940a143d18766 0x190e02986428287 0xeb2354c5810c1d 0xd0416c46ab844e)))))) (q (q (q (q (q (w 0xfde1d983f685b3 0x32234c4690019 0x119c006446188c2 0x119e24d818c801b) (w 0x63224dc49d0319 0x12ac0f9418d8942 0x7ce25681f2893b 0xafa250c4c3057d)) (q (w 0x132415f44ab898a 0x130e26582be895b 0x11f215fc4cd057d 0x13fc270447d89fe) (w 0x119e27f8466898b 0x122a250c4ff0941 0x1404230448b8a02 0x126e280849a88c3))) (q (q (w 0x11e2255c5010955 0x13f4246447989fa 0x124e27e8492891b 0x127225ec4fd0979) (w 0x13dc26a449d89fa 0x3627b800c8993 0x12b20c6c4f70319 0x139c23944ad89ee)) (q (w 0x121e273848688e7 0x135a25fc4e7097d 0x139c26e44cb89ce 0x11a62738468899b) (w 0x1262261c4e70985 0x12e425444998972 0x12e62ba82c28953 0x4226ac5750021)))) (q (q (q (w 0x15cc00844d78246 0x13862af801089bb 0x42273c5570021 0x15f400844f78ad6) (w 0x13fe2c0801089fb 0x42280c5630021 0x148400845758ada 0x1abe2b380108d5b)) (q (w 0x42358c55b0021 0x14ec00845078a0e 0x1ad61fe82008d67 0xb0a345c1390d15) (w 0xdd235bc44107b6 0x18ac0fe46b98272 0xd2416146bb8272 0x10a41dc86b70d7b))) (q (q (w 0x7c40f786648d6f 0x80c0ff81370d7f 0x82433d8146826f 0x1b0e2fa82c28d83) (w 0x52a362c1b50859 0xe9c32181870356 0x924149414b82ba 0xbf41d582b082bb)) (q (w 0x92c128853e830f 0x190e0ac80108357 0xbdc1af46c78436 0x2b427346c98692) (w 0x1b3605686b08d97 0xf54367c15b0719 0x1b4e35380e28da3 0x19960a781510cc9))))) (q (q (q (q (w 0x30231fc3370c7d 0x4940b746d58126 0x342414127824e 0xcdc1ac46d7814e) (w 0x95c0c684b08db3 0x36006847a8db7 0x1b6a36cc3230db1 0x23423446dd8352)) (q (w 0x1b862fe82c28dbf 0x17da34bc04f0d2d 0x1b8e1d883b70842 0x108a372c3b7083d) (w 0x91612286e78822 0x10ea374c6970c65 0x10fa375c1bb037a 0xfca376c1bb037a))) (q (q (w 0x9c0b846ef8796 0xf12378c043017e 0xb1c379c4a109d2 0x1bca37ac3b10346) (w 0x1bde0d186f38762 0x1be617784a1099d 0x74237dc1a30789 0x9f422241d184f2)) (q (w 0x1bfe1da83708dfb 0x1c06119849d093d 0x1b92381c13b02e1 0x1bbc21d46e58762) (w 0x105c0e9828108b6 0x107c1de840d0866 0xba41a9840d0c1a 0x1092377c31906ba)))) (q (q (q (w 0x90437347058342 0xf541cf83f08e0f 0xefc33a841e8e13 0x1b9432e84a28e17) (w 0x1c1c1ae870b05a2 0xdb41ff470d8632 0x36006809c86db 0xd62387c1310415)) (q (w 0xa41c147118216 0x6f40dc86988e27 0x1c5e1b583708e2b 0x1c6616a82db06fd) (w 0xdca389c0270e25 0xf541fa471b8276 0x1c7e1b5836e8e3b 0xbba390c13b06e9))) (q (q (w 0xdd215ac2bb056a 0x23419847238592 0x131c256846309b6 0x1c9e16486f68e4b) (w 0xec437d84a509e1 0xedc1d984388df7 0x276191809c8e53 0xb4c1b783f90871)) (q (w 0x63423d809d090a 0x8ec146826d0df6 0x2fc06080850416 0x4c4092816b0276) (w 0xb140ec81d503ea 0xc64394810b06b6 0x1c9c136863e813b 0xfe422f447b8df6))))))) (q (q (q (q (q (q (w 0x1ca423d83710e2e 0xfe437d837088f7 0xb4c21f843904da 0xf4223dc2c508f6) (w 0x9b420a843b0e3e 0x1c9e255848509e6 0x1cae13684150879 0x2761ad809d08f5)) (q (w 0x55223dc36b0e25 0x8ec146472d8e2e 0xd6c16984388e5f 0xec437f4731867a) (w 0x1cce136828c8dff 0x10821b6c41906d9 0x57c12c44198cea 0x1cde042800c8e6b))) (q (q (w 0x1c1239cc01b02e1 0xf5422447058346 0x6fc387816e8e77 0x5bc378872c8e7b) (w 0x126c24a81350352 0x125609384b3096a 0x130c1e286750e61 0x13a412b83230652)) (q (w 0x49c23384a3095e 0xa4c118849504e2 0xdd224ac3190522 0xa4c24a81350352) (w 0x4ec0238174892b 0x1bc638781748ceb 0x42396c6d30415 0x8ec149473f825a)))) (q (q (q (w 0x127c24080a68e83 0x49c1488707037e 0x2140b980270dca 0x5d409a80bf0182) (w 0x6fc36e44818632 0x49c0b786ff06ea 0x9bc36d46dd8462 0xad41778347056e)) (q (w 0x12bc25884c50992 0x49c36e813504ae 0x55212bc23105a2 0x127c1b582b78926) (w 0x5bc37f8373037e 0x9343878291024e 0x1bc4021804904ae 0xa4c148823b0462))) (q (q (w 0xc641ae835903ea 0x95e1e3842a824f 0x112c216434784c2 0x130c27783c2895f) (w 0x131627d83d08963 0x444180869709ed 0x1bc60b583748dbb 0x5c409887350415)) (q (w 0xef41c6814d0de2 0x171c1cf83d507e2 0xc040e985430ac6 0x1cda378c1dd0a1e) (w 0x2fc06087130e36 0x5ac1b946ff86d6 0x1bc42e1836b0dfe 0xe6c2d6856103ea))))) (q (q (q (q (w 0x1bfe1ea838c8de3 0x5bc2e1814d073e 0x107410581310e2e 0xcac37882930476) (w 0x110a378c3190736 0x8ec1ee828d04d6 0x172c257844b04b6 0x1bc62b185c70de2)) (q (w 0x112c22083dd04b5 0x764386470f895e 0xe6c1ac81dd03aa 0x1cf438647358632) (w 0x120411d824f0092 0x172c39a82930522 0x1bc41ac83330e1e 0xe6c2b085630b8e))) (q (q (w 0x90439944818632 0x7540ec84a28de3 0x93c13784848e1b 0x1c34149870f8522) (w 0xc8439884c30de2 0x272399c40d064e 0x7640ea83190736 0xe6c37b8726813b)) (q (w 0x82a393c1d903aa 0x150c098873584c6 0x1c9a39ec3290e46 0x1ccc04e831b067a) (w 0x9bc24a409d8632 0x172c39e809d0522 0x16b42b081f50e66 0x27618c839b0b8a)))) (q (q (q (w 0x1c3a24ac26f0521 0x1834383870b0dde 0xb442e285ad0ac2 0xe6c1ac833706ba) (w 0xe32377c3190b82 0x96c387c3d902be 0xdac2e1839f0416 0x1bd41ba836f0262)) (q (w 0xcdc37785cb024e 0x2741ac835d05a2 0x158c2e384810b9a 0xc642e0839b0b5a) (w 0x49e2258346813b 0x1ba204ec10b0139 0x12d413843478222 0x27604e85c88903))) (q (q (w 0xdca25ac72b0909 0x13e41e846e986d6 0x1bd617986c28ddf 0x1c9e19183290df1) (w 0x1cce19e8337098d 0xe461eb82a30721 0xd6239ec2ed06b9 0x94414647438656)) (q (w 0x1d1e02782b08e8b 0x13c3a4c3010561 0x1d361d484088e97 0x10e23a7c3a90805) (w 0xf6c0d74751881a 0x794035807e8ea7 0x1d5613f844280ff 0x964103475787ba)))))) (q (q (q (q (q (w 0xea432d809c8eb3 0x113c201409d813a 0x1d7638a82908eb7 0xa7a38cc71906b5) (w 0xf40c2475f8056 0xb4c167837e8ec3 0xa4a38cc7190ec7 0x55c10b476583b6)) (q (w 0x5060d381408ecf 0x1082368c3a10da1 0x115c21447698496 0xc601780308ed7) (w 0x423b6c453080d 0x18c041476f80a2 0xe2c1c4838c8ee3 0x7360e781cc8713))) (q (q (w 0x58a0e7c0af09cd 0xb6416e4037806e 0xc8419a835885b3 0x93c382829285bb) (w 0x1dce04a80ba8e0b 0x111a3bac10b0175 0x115c30b477787ba 0x1dee18183648ef3)) (q (w 0x10341ff477d88ae 0x1e06151838a8eff 0xe6c1b9478387be 0x1e1e14a86668f0b) (w 0x111a3c4c2f106c1 0x19023c5c3db0692 0xb8407c464188a2 0x1e3609c86e885c3)))) (q (q (q (w 0x1e3e14b81390f09 0x16c06447918b62 0x1e5634e85b28f27 0x1e5e1ed834f088d) (w 0x1e6604a825503fd 0x1d6a327c1150c9d 0xe8c201479b8752 0x1e7e1ec83f08f3b)) (q (w 0xd9a3d0c1dd0521 0x116420143678232 0x1e9608983628f47 0xa323d3c2fd06c1) (w 0x16dc16147a981fe 0x1eb61a583608f57 0xa5419983090b59 0x1ec614b877e8f5f))) (q (q (w 0x7f23d9c34d06cd 0x16c36047b58496 0x1ee6082828c8f6f 0x5723ddc0510189) (w 0x45c06347bd820a 0x1f060e083d28f7f 0x1e560a6815b0f29 0x1aea3e1c74d0b71)) (q (w 0x1f1e12587c58736 0x183c0e447c98b0a 0x5723e5c5b70abe 0x16142a087cd83ba) (w 0x16c07d811d0a1a 0x183c06480c700ae 0x4762af87cb0b32 0x166411287910b09))))) (q (q (q (q (w 0x16b208ec11d0442 0x47608e85af0626 0x16e43e7c2290e99 0x1f242dc411d823a) (w 0x88411482250b32 0x1f243c787c28f93 0x1e5614a87948f87 0x1f4613581d30515)) (q (w 0x4c43ca82150306 0x16ca0c1c29706e6 0xeac0c183950c8a 0x1f0c2c283ad0b72) (w 0x7242cc41838f92 0x1f242db855f0306 0x92c10385988307 0x60e3e481830476))) (q (q (w 0x16c23cac33306c1 0x4743d741838306 0x1e3c11285848f5f 0xd8415785b10196) (w 0x1f2a065c7af022e 0x32c2cc42af8442 0xb943d540cb855e 0x16ec22584450886)) (q (w 0x16b2157c27d0306 0xa5415785bd0cce 0x32e08e80cb0b5e 0x16e408ec2290ed9) (w 0x183c0c185bb0196 0x1edc06440cb8abe 0xabe13e821c8307 0xa32172c21f040d)))) (q (q (q (w 0xbdc3a9478f8496 0x9dc11c42f788a2 0x7940cd82590473 0xc6c15f475383d2) (w 0x7040a947ab8592 0x18723d7c37f0706 0xbd4237461d844e 0x1ede17882c288df)) (q (w 0x66a3e1c2750885 0x10b421481b5046e 0x1f2e18983588f93 0x7fa3e9c0ab0429) (w 0x2a431746bf8d7e 0x1f5616782a08153 0x156409281290f69 0x1f66111874c8faf))) (q (q (w 0x4ac09283730ad1 0x135e05784d68fb7 0x55c3eec2790429 0x96c3bf857a8fbf) (w 0x4ac2b881230252 0x9e426b82148247 0x87c103812302ae 0x15fc26b861e8247)) (q (w 0xfc2091c21f0246 0xe6c2b444d785fa 0x1f642bb81230aaa 0x12406041238fb6) (w 0x15a61ea84428aab 0x1d3a2b8c23b085d 0xcec21c477f88b2 0x3f406047d9881a)))))))) (q (q (q (q (q (q (q (w 0x1f5e09187d681fb 0x8023edc2270811 0x48c2ac81250252 0x1f8e11d842c8fc3) (w 0xea43eb864d0af5 0x7860f0868c8fcb 0x7f43eb87e30af5 0x48c2ac81250252)) (q (w 0x1f5c22b857a8fcf 0xcec1ac47e98fce 0x4a420983fe8fd7 0x294185412b8256) (w 0x15dc1898009000a 0xcc2002c33b0fca 0x142bf47ed858a 0x26c23b847d0896))) (q (q (w 0x15943f081fd0492 0xc09487e70fd2 0x1f5c2bd81250012 0x1f2a001c1230ab2) (w 0x1592002c33b0216 0xc00280098fd2 0x199a23ec7e50aee 0x13642508565859e)) (q (w 0x42c30d87ed058a 0xcec3f080950256 0x15643eb856f0aba 0x15dc00183170246) (w 0xe004847d0fca 0x15fc0fe823b095d 0x15ec09281290006 0xe09185590fae)))) (q (q (q (w 0x1582004c10b0525 0x32c29340038006 0x48e22585688197 0x1a72092c4510d91) (w 0xe5434c4129872a 0x11ee1ca847a8257 0x1eaa1d6c2250759 0xe5438b447d8762)) (q (w 0xbde16082f68a4f 0xd6a2acc4510d6d 0x14c0a5455d8676 0x1586162870a8297) (w 0x15a61cc839b0bb9 0x15be2c980590a31 0x15de00180930dbd 0x8022bdc3950f19))) (q (q (w 0x10c0b8457f827e 0x1134220469d82a2 0x1b26228877a8d6f 0xc32202c2270809) (w 0x178416146df8142 0x1dee050830a8e17 0xd123d5c39b0b2d 0x16f42fd84ab09c6)) (q (w 0x138e189830a868b 0xdcc1b781a70789 0x1f8628b82c28faf 0x10e23f2c1070ec9) (w 0xa823f3c413067e 0xd0424247e98982 0xd623f7c003067e 0x117a162c35b058a))))) (q (q (q (q (w 0xc1fb445f8006 0x4de001813687ef 0x1172332c0030cc9 0xc230445d8006) (w 0x11b6001846c88c3 0x11a2231c00308c5 0xc25144698006 0x129600184a48947)) (q (w 0x119a24fc003093d 0xc24d44678006 0x636001818c8937 0x12d236bc0030dad) (w 0xc24244b58006 0x1c060018700890b 0x1b6a386c0030e19 0xc39246db8006))) (q (q (w 0x36001800c8e4b 0x1bea39bc0030e6d 0xc35f46fb8006 0x13440ed82ee8007) (w 0x1872268c4ab090a 0x12b426d461d88a6 0x128a35fc7ed095b 0xe943ed47ed88d2)) (q (w 0x127c24981528fb7 0x1fce2ea82c28fe3 0x1d0a3fac46d057d 0xc4c3334743820a) (w 0x38407580e28fef 0x128426c832e81d7 0x188e230862289b3 0x131a102c21f0409)))) (q (q (q (w 0xf423fcc339066a 0xee421547fb837a 0x1ffe19d86048ffb 0x200626384bd0541) (w 0x862401c0ad09a9 0x192a01bc217006e 0x1692402c2c1062e 0x11b43f44807813a)) (q (w 0x2026206841e8fd3 0x1b3a405c42f0bf1 0x45c06646cf8776 0x171c066c3130baa) (w 0x2014299817902ee 0xeec1cf838d101b 0x48410880c4901f 0xc4c02b85d5019a))) (q (q (w 0xe3440781ed0b8e 0x6541dd8193073e 0x3362fa88050a66 0xe240bb840b0ba9) (w 0x3341dd83a5071a 0x116418183ec82ef 0xe74108c3890baa 0x64c066817703da)) (q (w 0x3361dc81950776 0x5de1dc83bb0421 0x81a108c7950611 0x46410843898476) (w 0x7b418180cd0b8e 0x84614c81950326 0x844205c3bb0715 0xeec19986708423)))))) (q (q (q (q (q (w 0x2046055864e901f 0x74c3a083b9085d 0x7b440885330216 0xfb422d81950326) (w 0x17541dc83bb0602 0x64c0f681770422 0x203c1844177832a 0x102c0bb85c70532)) (q (w 0x1ff42fc40cd819a 0x74c149823b04a2 0x84611086c082ef 0x10a2066c39f0199) (w 0x92c405440b8772 0x202e14587418476 0x33606683a70d9d 0x1f4a409c1eb0a2d))) (q (q (w 0x41c40947d3844a 0xee43a048138526 0x74c3e985331026 0x74c1dc880b04d6) (w 0x1f4e10f82168e83 0x1f463a085a50fa2 0x16943e8823b05c9 0x6a41b847418e82)) (q (w 0xe542f041a5834a 0x202e22c85d48fa3 0x17542fc810b0cd5 0x16940e9845908a6) (w 0x88c29984031027 0xfb240ac4090452 0x37407848178602 0x169421e826b0416)))) (q (q (q (w 0x17841b0878d0666 0x1a403e8067028e 0x46426a80af009e 0xfb422b85f9081a) (w 0xee41dd85d50606 0xe640ca819303da 0x3342f587410b22 0xea033c8150bea)) (q (w 0x13540278069015e 0x64c0f687f70532 0x20542fa8741032a 0x872033c5c700ce) (w 0x3c6135807d813e 0xeec181845107d9 0xdac2f048158772 0xb1419086f90ec6))) (q (q (w 0xc64085835b06b2 0x3342f585b7075e 0x14cc055821c8ec7 0x9f422483330ec6) (w 0xc041f6844b0bf2 0x17ac1dc83bb0732 0x17540388591019a 0x7b403385fd102a)) (q (w 0x1c60ca81930e82 0x1c42fa844f102d 0x1d040f680670bfa 0xee40ca83bb0326) (w 0x1c6085829080cf 0xfa41dd827d0885 0xd3422343ed80ce 0x19a224c3bb04d6))))) (q (q (q (q (w 0x92c34a47418752 0xa2a34ac3b90476 0x74c10a826b0712 0xe2405784d48713) (w 0xcec1b385d48713 0xc5c04f830b0666 0x1814199836486cf 0x8ec2ea87fd0bf2)) (q (w 0xa4414580fb0216 0x74c1b3821d04d6 0x5fc1f583e903da 0x88429981950326) (w 0x17d403385c70712 0xd9e1f685fd0e82 0xa2a1c4c17f045d 0xe2410b826b0d2a))) (q (q (w 0x1d041b385a503a6 0x3121c4c06707d2 0xb041a880f900f6 0x9ac1b480fb07da) (w 0x74c14980fb0516 0x9ac10a817f03da 0xe2405586950516 0x6540c983e907d6)) (q (w 0x19c1b385a503a6 0x14cc090836880cf 0x171c18983170baa 0x7b4180874b07d2) (w 0x6540b180390326 0x19c4068067019a 0xbc0bc816280f7 0xa4c20e86da82f3)))) (q (q (q (w 0x42c002872b02ee 0x5de0e983af0676 0x17540bfc1190c49 0xf3c108853302ee) (w 0x1a6409a836f0b4a 0xfa42f0836b0af6 0x7b418081790562 0x171c0b180390326)) (q (w 0x19c0a6816f032a 0x17ac2c8839903a6 0xfa43a54177819a 0x5dc2fe827d0886) (w 0xe40c981ed0776 0x654066806702c6 0x4a414c81868073 0x19c0ca8179029a))) (q (q (w 0xe42f080cd0bd6 0xf4c25284fa82ef 0xa4411881a50386 0xebc28b810d0526) (w 0x1a6416b836b03a6 0x1f440bb85d50252 0x53406685eb0bc2 0x5de01c81eb00ce)) (q (w 0xfdc3798241051d 0x69c18d82c9086e 0xdcc1b7835d06b6 0x16dc08682b105d2) (w 0x1ec0ca817903a6 0x4a414c83cd06d6 0x1f4434c81eb0a2e 0x1784033814d02f6))))))) (q (q (q (q (q (q (w 0xe406685eb02ee 0x1ec0c385d480f7 0xe42f081290532 0x6540338179029a) (w 0xa4a01cc0cd0bd6 0xfa4204406783a6 0x204a03dc0390bea 0x1944299807b0446)) (q (w 0x1ee01c85f507d2 0x1ec01c84030be9 0xe601c85f50752 0xfba03dc40d0841) (w 0x33601c83b90776 0x14cc08583150ab9 0xfc417485fd0ca2 0xee41dd80390eb6))) (q (q (w 0x5e619083f682ef 0x171a0bdc13903f9 0x336066880b02ee 0x3320bbc1310405) (w 0xeac1f740cd8752 0xd6c19d85c683db 0xc0428b8109051f 0xee41dd83f305d2)) (q (w 0x3342fa83190072 0xd9e03484d48583 0x138a1b4c1ef03f9 0xf3421c4389813e) (w 0x1c0c00643e9867a 0x13a21f5c743029a 0x7640ba43ed88ce 0xc1c3d74443826a)))) (q (q (q (w 0x502274c36b08f6 0x11b41b9836f011e 0x2fc05d8015007e 0x123c24b85c709d2) (w 0xdac38c84c3057e 0xc8419387d10bc2 0x16dc1d7835d06b6 0x3342fa83190216)) (q (w 0x50436785ea8283 0xbf418085d50a2e 0x5941d583f105d2 0x50601c83b90776) (w 0xa44120814f04e1 0x774024829302e6 0x1c6c236448f8732 0x2fc060808508f6))) (q (q (w 0x3342fa83990b6e 0xd9c040449786d6 0x13a601c803d06cf 0x44427484970bc1) (w 0x12dc24785170602 0x171c19c84c3057e 0xc84193832b0a9a 0x16dc1d7835d06b6)) (q (w 0x17d418c84330216 0xfac157448f819a 0x11ec042857b101e 0x16dc05f80c1013e) (w 0x17d418c83990216 0x201a1f5c5e1019a 0xd6421183350496 0x12437c840f0642))))) (q (q (q (q (w 0xdac2b0871907d6 0xebc1cc848f0bc2 0x17d418c810b0b6e 0x203c1ad43eb819a) (w 0x17ac1cf83f105d2 0x42c18c845b07d6 0xe41dc83bb06a6 0x164406685f5082e)) (q (w 0x1c340b943eb8282 0x16dc1d784690cca 0x110c23d80850e36 0x3342fa80bf0182) (w 0x4641b3449786d6 0x125c01e80490a2e 0x17ac2c880390de2 0xdf40b943678a66))) (q (q (w 0xa141858309016e 0xd8419986050872 0x17542e380fb081a 0x54414e8128816f) (w 0x164405b8366896f 0x201429985eb0baa 0x17f41c9839f0bc2 0x175417e845107e2)) (q (w 0xee41dd814107d6 0x3342fa85330072 0x123c16085fc816f 0xe7c17e85eb0baa) (w 0xeec1f982e907de 0x16420a0c0390772 0x2dc1f781410756 0x14cc01c83b90776)))) (q (q (q (w 0x153408884e8816f 0x125c02485170e4e 0xcec002872b06b6 0xdac38c85b7075e) (w 0xe7c2f583190bc2 0xee41dd803907e2 0x171c08580cd0bea 0x175422585fd0b22)) (q (w 0x14cc05b85f908ae 0x6416587248283 0x1e40b980c1004a 0xcf40ee804900ee) (w 0xd741ad85170636 0xebc0a082e90602 0x112c2fe85910b6e 0x115c2ea83190216))) (q (q (w 0x3342fa80b70bf2 0x18d42e340198a66 0x641c983f105d2 0x17f401c83b90776) (w 0x115c2ea810b0896 0x3342fa80b70bf2 0x2dc2fc840b0a66 0xfc4174828e8033)) (q (w 0xe41dc83bb0756 0x17f406685f50632 0x115c2ea810b0896 0x2dc00c81ed0bf2) (w 0x14cc01c83b90776 0x960e084a48033 0x1de060804708d1 0x1e605080a308d9)))))) (q (q (q (q (q (w 0x2de20882430841 0x1e3a0a0c21f0431 0x203c2fe41c18216 0x9ac14641ed8676) (w 0x9bc13684a2851f 0x6411080c68583 0x145c081828c8597 0x17e422b840a867b)) (q (w 0x2ac08b82ca86cf 0xd9c2ea42cb8032 0xfae03280e286cf 0xebc1018133026d) (w 0x1341f543af8b6e 0xebc06a80c50a9a 0x64c149828b04de 0x3121d7c01d0032))) (q (q (w 0xebc0ee8517009a 0x2ac125860d09aa 0x164416585a5022e 0x2ac3df8019044a) (w 0x66420b82670032 0x17541b382cb0326 0x135402680a88597 0x640c980e300ca)) (q (w 0x11441818386809b 0x5cc0b181dd0a2e 0xee40ca803d005e 0xbe2c8814d0072) (w 0x86a032c44d0815 0x200c00c80c9005e 0x62017c0190442 0x88401788030f26)))) (q (q (q (w 0x45c00c402f8032 0x5ce1cf838c8153 0x1754165802f0bf9 0xc0c224833c805f) (w 0x1342a6845107e6 0x17e4133824b0152 0x6641dd819300ca 0x17f42ea80390772)) (q (w 0xbe01785a50596 0xe41dc83bb09ad 0xbe01783930baa 0x6405582210305) (w 0x186c0868516809b 0x3342fa82e90602 0x2a61f88065805e 0xe7c2f5857b0bc1))) (q (q (w 0xee41dd806507e2 0x3342fa80658072 0x16942fe802f0676 0xe02026c591009a) (w 0xeac054419387f2 0xe601c83b90776 0x17f4026802f0676 0xbc0f68064809b)) (q (w 0x16942c880cd0bea 0xe402680190d4a 0x1cf200cc02f03da 0x70c1c0402f864e) (w 0x642e34039837e 0x13608687a08033 0x19602180a30179 0xc32054c24d0581))))) (q (q (q (q (w 0x33603c846d053a 0x3e401a81cb02c5 0x44c157827d032b 0x72e15785528333) (w 0x7b609482d707a5 0x662133c31d07fd 0xb5c3a84199869a 0xb5e1a083090597)) (q (w 0x111a19ec34d0d91 0xf541a6827d08a2 0xe1e13e812286cf 0x5521d7c3c10841) (w 0xee60b881750372 0x5c21ddc04902e9 0xabc30143eb8056 0x111e20884208817))) (q (q (w 0x16aa224c37d0cd1 0x924101448f8c3e 0x7ca26ac139092f 0x4f410141f388d2) (w 0x93c1d744d7848e 0x13a602884fc875f 0x111a28bc2210c6d 0xadc24f45338482)) (q (w 0x15360b0838e856f 0x5d22aec0150e71 0x14da2bdc0150036 0xed41ff45918442) (w 0x91c10145a5876e 0x6a41e245b78266 0xf1609c868b0406 0x10f2034c0690075)))) (q (q (q (w 0xda220ac4150462 0x112c37e43698486 0xd601a81628b8f 0x5c20b1c02307d5) (w 0x58c1868027003e 0x58e22b859c804f 0x13f2030c06101b1 0xf8435b4171815a)) (q (w 0x35c06a828c87d7 0x66e00c819a81af 0x9720e4c0190391 0x6412c425d8032) (w 0x6be00c81ae84b3 0x96a13ac01904e9 0x64161425b8032 0x175600c86bc8587))) (q (q (w 0x1f222f0c0190eb1 0x643e145eb8032 0x17e600c87528beb 0x188a00cc0190f6d) (w 0x852042c0cb010a 0x1a942a945fd815e 0x7461ec81d08c6b 0x1dda332c15f03ca)) (q (w 0x1a2e12d827f84fe 0x7f234ac7130f5d 0x91c25146b787f6 0x94429e46bd847a) (w 0x1b3e05784f68d93 0x61a379c6b70845 0x41c282418780b6 0x1c4e09682088e07))))))))) (q (q (q (q (q (q (q (q (w 0x1c6e08781170a89 0x1a2e225868b095d 0x2fa393c2750ecd 0x2b43144739807e) (w 0x346068819a8c53 0x97407180df00c6 0x9e4139819a81bf 0x1cf61b587ae84e7)) (q (w 0x1a2c3a0c34f0585 0x1d4e1a787f28d17 0x1d6617e83ab07e9 0x1d6e123813d03f9) (w 0x1aba3b1c1590bf9 0x5141394767815e 0xa2a3bbc25b040a 0x1a423c7c43b0ff6))) (q (q (w 0x1bac145469188ae 0x1e8605587be8f27 0x11a23dbc0af0c65 0xf641c647bf8146) (w 0x8e611c819a8f87 0x1fba3e4c34b0d85 0xd3c36147d18782 0x1ff60fc83728ff7)) (q (w 0xbba3c9c26f0f25 0x2bc27e4803821a 0xfb61f683c2900b 0x87207ac27701e9) (w 0xd343d2427784f2 0x201e09e84848f4b 0x1fd614e829b0fe9 0x7fc10082470285)))) (q (q (q (w 0x20360eb82909017 0x19fa1f0c3e10ea9 0x9cc10e4755808a 0x204e00b8202901f) (w 0x1d5c40ac25d0859 0x119240bc5210eaf 0x4242aa48198212 0x206e11d82028aab)) (q (w 0x18ca40ec09f0615 0xe6c2e7481f80a2 0x179a411c5891043 0x16c31d47ab8f56) (w 0x20961cd852c8c77 0xfbe1e381ad07dd 0x1e02346c1e50d19 0xf742fa478187ae))) (q (q (w 0x1c5a1eec25d04ca 0x1fec37e4717872e 0x20a607f8544904f 0x10f421c826d07ed) (w 0x101e11484069057 0x20b6178834b06bd 0xd6a417c2730431 0x41c060483185d6)) (q (w 0x11a435e48338092 0x1bf63a986fc906b 0x2fa3a9c4c30581 0x182c1b148378086) (w 0x9de0af82769073 0x18a20fec13303f9 0x87c3224629844a 0x1e361cb878c9077))))) (q (q (q (q (w 0x1e0219ec1190679 0x68c37d4781873e 0x188e06586228df7 0x8e23f4c2950fd1) (w 0x112c1ee423984b2 0x1bf62ac86fc87bb 0x200241ec7130391 0xa543fa4801852a)) (q (w 0x205e22588168feb 0x1e7222fc72908bd 0xfac2f5483f88aa 0x4bc12d43eb888a) (w 0x9fe13f8814888b 0x11ba2f5c0510561 0x2ea1efc34f07be 0x42c28f484181fe))) (q (q (w 0x105436d4843820a 0x1c414681d503b2 0xdac2f648458216 0x44c3e48364908f) (w 0x2126229879c86cb 0x1632425c25b040d 0x21362b4858b072a 0x213e2c483990ba1)) (q (w 0x10aa412c8250a45 0xf5413a83c707de 0x1eb21f7c44b0246 0xe542f842f185e2) (w 0xe542d0442b8bce 0x18842e847ad8b3e 0x199c14c838e8c43 0xc2c014862290a3)))) (q (q (q (w 0xc22311c33b0cce 0xf742a4437986f2 0x2bc27f46678be2 0x14b41ca852e90a7) (w 0x215e1ca854690ab 0x15b242cc25b0859 0x160242dc56b072a 0x18ea37fc12f0dfe)) (q (w 0xd043f4485d8726 0x180433c840290bf 0x114c3c086c28cf3 0x2186387825d085a) (w 0x175a431c64d0a9d 0x13542f148658c9a 0x2142433c5a70b26 0x19e4216825d02be))) (q (q (w 0x219a1f7c41707de 0x10b233cc8630806 0x178c40dc1391036 0x219e41f85a70b26) (w 0x19361cf864d0af1 0xe7c32683ef0cf1 0xfbc433886487df 0x193443043ef873e)) (q (w 0x125c431464d873e 0x178c2c981390c9a 0xe7c1f784530b4e 0x125e22b840287df) (w 0x14442a286651029 0x8060f882008c9b 0x2ea332c0a10175 0x4fc00146798146)))))) (q (q (q (q (q (w 0xc22430c4d70406 0xc2a3eac4bf0faa 0x21963ea88638146 0x173a433c2c10519) (w 0x55224bc5e3092e 0x206c24b41558042 0xe7c42485d708ae 0x162224bc3ef062a)) (q (w 0x167240dc593107e 0x206c24b85a7107e 0x14d21f7c3ef062a 0xd821f7c3ef1092) (w 0x13c03442f985f2 0xf661ec83f4892f 0x5ae149816b0405 0x20bc1fac6c50851))) (q (q (w 0x206e11e870c8d8b 0x97441fc3c7085d 0x4bc10d4869905e 0xf1c397842e90d7) (w 0x21ac417821904d6 0x8bc18980bb013e 0x21a2397c3ef0802 0xa32436c82f031e)) (q (w 0xb3c3fb46278c4e 0x125a438c35b10df 0x1cba24bc161054e 0x195c101472f8216) (w 0x75416984b490e7 0x9ac148863f087e 0xcec30d82c50432 0x14c406583130a72)))) (q (q (q (w 0xfd413a48758b6e 0x112c29083f58246 0x21d6291887510ef 0x21e6031826501c5) (w 0x434417851f0a06 0x148443a80fb020a 0xc4c19d830a90eb 0x21ec43b853890f7)) (q (w 0x21f605786ac90ef 0x8bc43a809f10ed 0xfbc39784010a4a 0x176c0bf851c8e5f) (w 0x95c11d862682ff 0x8bc04f886b105e 0x112c2ed42578802 0x1c34148487588ae))) (q (q (w 0x5ac234823d0582 0x115c2e985af0b6e 0x28c050804710ea 0x5ae12b83170182) (w 0x95c0b584570b11 0x20e20b5c3ef0e5e 0x124285811902c6 0x5ac2c1859d0182)) (q (w 0x2ec1f783170e5e 0x1b120b5c3ef062e 0x1004117825790d6 0x20e643c882e8d8b) (w 0x8bc43585110a8a 0x21de07f84570802 0x1cbc36280fb020e 0x21e61f7809f02d6))))) (q (q (q (q (w 0x7c4185885f0619 0x5fc216823b03fe 0x1b143b383770ab2 0x11c02480650e5e) (w 0xfbc18b8879017a 0x1b16435882e82ff 0x20be02480fb10ed 0xbfc1b083330615)) (q (w 0x1d9c05780490a0e 0x3ec397817f105e 0xc5c43c80bd02d6 0x182c1b0417f87de) (w 0x5fc2ce850b05fe 0x1cbc43c80bd0092 0x5ac07d83ef062e 0x73c2ab8838817b))) (q (q (w 0x41c07f85090a7a 0xfbc200822f017a 0x3e205ec16b01f6 0x5fe1a5816b80da) (w 0x1b407c82df0101 0x1fa601187e887df 0x2f429188730a49 0x8ec22b842c905f)) (q (w 0x1cbc295882f1073 0xe9420240bd817a 0x87441f8272874b 0x15e40ad809f080b) (w 0x6360c684808e5f 0x1f6c085872f0175 0x872240c315017a 0x1cbe339828f851e)))) (q (q (q (w 0x1cba0e3c1c70335 0x8ec085831502b6 0x175a240c0bd0902 0x120605e84810c3a) (w 0x79a1d2c4550749 0x11560ad880f05fa 0x10b421481b5101d 0xe961d2857902b6)) (q (w 0x3b631280ed0c2d 0xc1405c43a5874a 0x120422b83a4860b 0x3c414643a5817a) (w 0x1d82078c0ff1082 0x120614980c103a6 0x41c326c5670c99 0x4c407884810216))) (q (q (w 0x203a397c15b0406 0x186c17481e70ce6 0x16742d5810b0676 0x56c18b872f0ab6) (w 0x79e216823b0da2 0x27c0ad85810809 0x56c08588510176 0x5dc2404673862e)) (q (w 0x56c3b3840482ef 0x3c2339c6730ace 0x112c33940f18492 0x9740f581d08ce7) (w 0x41c2b385450a22 0x80c09884810216 0xc5c07886730476 0x21442d541d182b6))))))) (q (q (q (q (q (q (w 0xc5c22581d10b3a 0x2f41d281e702b6 0x56c41c817683a3 0x2bc0084177862e) (w 0x120622b862483cf 0x5de0bb867381f6 0x3b422b855b08a9 0x2f41d2817708ae)) (q (w 0xe9c05e417783a2 0x8fc12684a283a3 0x5de0e88176874b 0x746226834d07d5) (w 0xa3413580ed0439 0x56c22b842d0476 0x14e21d3c0bd0ce6 0xe8442843eb8da2))) (q (q (w 0x7bc0ff445582b6 0xc4c22a83ea8ce7 0x5dc05e83a70a56 0xe9c30e8534874f) (w 0xa4a05ec0bd02ee 0x5de1238203033e 0x185a0e8c52103a1 0x1c3c40a43a78666)) (q (w 0x159c2a283eb8742 0x2f404a83a70c3b 0xf1c40e880e8e5f 0x153c29d83170852) (w 0x20be08986248ec3 0x2f404a815b0ec2 0x1cbc05e80950c3a 0x3bc0b082148c3b)))) (q (q (q (w 0x185c312801101da 0x57c40a40ef8a76 0x8bc41780ee8e5f 0x1b12077c0bd012a) (w 0x63c02481070cde 0x151418b88150c9a 0x3bc2eb85890ace 0x2f404a861d045e)) (q (w 0x63e0ad885081df 0x3bc30ec31508a9 0x27c13286c48c9b 0x21ea337c30b085a) (w 0x8ec149870d0f7e 0x42c2a0872b085a 0x1d8619d87290a7a 0xa32397c12f0e5d))) (q (q (w 0xc5433747bf8216 0x153a3b0c7610676 0x193411787610cde 0x2f40478097012a) (w 0x3be077833b062a 0x56c2028265101d 0x1aba132c5670ece 0x10162888767092e)) (q (w 0x2fc13780a31069 0x77408382910526 0x9942c484050092 0x16bc2e98545062e) (w 0x25c04a84570bae 0x3be07780bd011e 0xe3412e83e3085d 0x2d4185425d8f86))))) (q (q (q (q (w 0x1c205ac33b062a 0x11a40ce870d0582 0x2fc04f80a30d8a 0x14f408585410e56) (w 0x99619d8729062a 0x2fc1f1c09f10d1 0x99418a80b50216 0x2d4428812f02be)) (q (w 0x23c04b8095073e 0x1874117861d062a 0x203a05ac0bd01de 0x10b43b581b501da) (w 0x1daa076c55b02b6 0xc2c04f86c5078e 0xc5c076822f074e 0x1152076c0b50b4e))) (q (q (w 0x27c12b40ef862e 0xc5c077822f0616 0x3b42ce833b0b4e 0x28c41b40ed816a) (w 0x15dc0ce82c081df 0x27c05180d70d8a 0x1154117830b000a 0xc5c2cc85a3017a)) (q (w 0x3b40b1833b0b4e 0xc5c18541b5816a 0x85c0af83e30676 0x8bc2c1884504d6) (w 0xcec0da853f08aa 0x168c20b80ed02c6 0x2d42d383170ab6 0x12e400840b59092)))) (q (q (q (w 0xe8c15882a3054e 0xc4097801081db 0xe8c07682ad071e 0x58e136870c81db) (w 0x20520dac293051a 0x15642a2425787c2 0x95c2ed42658aa6 0x254132882f0ace)) (q (w 0x95e05a8875017a 0xc2c18683390fd1 0xab61bb80bf04cb 0xe840ad825d07d5) (w 0x21b212ec3870b02 0x8bc08582ad013e 0x9742c0808f012e 0x2f412b80950aa6))) (q (q (w 0x175a12bc0b5070e 0xc5c18a86010ab2 0x95e42480b504ae 0x16ac2ad844b07e9) (w 0xc2a12bc257016a 0xc434f425d867e 0x14ac2908011073e 0x26a156c2570063)) (q (w 0xe1e065845d08ee 0x1f5206fc11101bd 0xa4c0b686bd0082 0x1340ee835b04de) (w 0xddc06f8503021a 0x195c19d85310a42 0x57c0a684550a46 0x188a020c39f10a2)))))) (q (q (q (q (q (w 0x10428f80990122 0xab412b8525017a 0xc2020c2570a72 0x95c29a80410626) (w 0x106042830a8063 0x742018c8490061 0x147a042c03104ae 0x205c3f1826b0f72)) (q (w 0x214295844b0246 0x5ea042c03104ae 0xef409c80918d12 0x131204cc4290b9e) (w 0xeac0c240bd894a 0x7461cf86fe82bf 0x1ac1f7835101f1 0xf1c0d683f284af))) (q (q (w 0x1f8c04c42ad85be 0x17d415684408133 0xf6c2fa42ad87b6 0x45c2404351824e) (w 0x27c13b85f0871f 0xe9e1d3830a8747 0x16821f0c06f05cd 0x17d21f1c56d0d16)) (q (w 0x1d6c3f84127824e 0xfbe12487c487d7 0xa4a1f9c1d50521 0x130c38682910152) (w 0xe9414943f58db2 0x11063b780c4880b 0xafc37c804508d9 0x25406086650cf2)))) (q (q (q (w 0xcec1ad82c50db2 0x8ec1de809088ab 0xe6c09c842d0852 0x11de30784408123) (w 0x40629081010a75 0x9f424bc7970585 0x43c23b44c58b2e 0x18762c085530beb)) (q (w 0xb0a311c0910989 0x49a326c55b055a 0x59c34c83cb0972 0x48c3cb83e30e2e) (w 0xe6c146829304d6 0x193411d8429077a 0x18d428f4123885a 0x18b4091810b020a))) (q (q (w 0xc3a091c42d0c9a 0xb4c16786110746 0x1be41d28676824f 0xb1419181270986) (w 0x17ec1cd861b06b2 0x49e0db81050b7a 0x1c5c0b3c1670255 0x17c41cf83d88747)) (q (w 0x1bdc28e83010746 0xf4c14981d303ba 0x12ac26184f3074a 0xe8e0db85bd0bf6) (w 0x17c41ecc39f0e1d 0xd74163836f06d6 0xce419a83a30652 0x49e082839b024e))))) (q (q (q (q (w 0x13414980390749 0x41426186f903ba 0xe8c163836e8747 0x21621d1c39b06d6) (w 0x16ac3168553024e 0x188c26281230b02 0x1c644034123882e 0x139a093c36b0a4e)) (q (w 0xf8e1cf885102c2 0xf8c42681270b19 0xa34149826f0df6 0x1e1c20b82490db2) (w 0xcec162872b0e52 0x1bec0fc8526824f 0x149a0fcc29310c2 0x8ec0fb8431077a))) (q (q (w 0x138c1ff802903f2 0x1c6435f84130fee 0x1ca43c3841706d6 0xb141ac861b0e56) (w 0x1cbc42841f78676 0x7dc2c641f9873e 0x20540db81f9109a 0x49e2ab81270a7a)) (q (w 0x3ec08584770a45 0x102093c557024e 0x24409340418af6 0x49e12687e48123) (w 0x21bc0fbc6f9090a 0x8440db852307c7 0x1b6430d82c510b2 0x160c316853d020a)))) (q (q (q (w 0x1cac39487870aae 0x11c22144298676 0x131638081f30957 0x1524050836b07fe) (w 0x216410882770a3e 0x14ee04f853f0a76 0x224380813506e5 0x7e42d0836b07fe)) (q (w 0x9bc014853b0c5a 0x104c31f87f709c6 0xb1443783f50d7e 0x1e1c20b861b06b2) (w 0xe6c19d872b0e52 0x147a0fcc0910852 0x1492214c53f0422 0x10a4316855b08ee))) (q (q (w 0x7e407d810b020a 0x1c2a048c1230122 0x924146826b0f2e 0x1d5c2a341238122) (w 0x48e048856b0246 0x3ec08584770a59 0xd4438541f98ad6 0x7e4091859f0ad6)) (q (w 0x77437c41238122 0xd4612486d90526 0x144a29dc10f0881 0x8ec36e829303ba) (w 0x8bc10a842d038a 0x138c135809f0a76 0x151c35f88150c7e 0x186c162886f06a2)))))))) (q (q (q (q (q (q (q (w 0x100420b81f50f96 0x162c2d8856b0bbe 0xf8a0e2c33b03f2 0x1cac30d82c50db2) (w 0x14b40db83518676 0x15ac2ef88590422 0x7e431685470b62 0x48c2f381c50b3e)) (q (w 0x48e37e80918122 0x1de2bb866500ed 0x1da0e2c70d0809 0x1de39581c510c6) (w 0xa3421b816706e5 0x4a20b3c36b0526 0x304293830702d2 0x10c42bb83bd0176))) (q (q (w 0x12dc0b3823b074a 0xf642e8407780ee 0x6dc108852b00ee 0x167431688590a8a) (w 0x159c2e985af0132 0x176c2e788230b12 0xfca03bc0910246 0x11dc295412384de)) (q (w 0x1674316854501fe 0x59e07d85670132 0x71602b80ab0189 0x1624411816700ed) (w 0x8442ce40778122 0x322048c5890132 0x24429540998156 0x1dc1898823062e)))) (q (q (q (w 0x2460f2819a80ef 0x59e0ba815502dd 0xc220cdc0570105 0x21bc32e43d9852a) (w 0xa341ad82c50582 0xc4c14981d903ba 0x2ac0e443e38676 0x112c2cb41c98442)) (q (w 0x160a1f9c35300ee 0x76c37c44058422 0x924149828d0582 0x186c43784c3080a) (w 0xfcc19d86d9058a 0x414189858f0b0a 0xa4c054807087e7 0x1bb403840a9820a))) (q (q (w 0x165c341835104de 0x163c2c283130896 0x4c06c4405820a 0x862009c0930182) (w 0x10142914093813e 0xfce1a9807707e6 0x1016271809f0a75 0x112c341853d0aae)) (q (w 0x10c61f9835300ee 0x132c23487550569 0x18fc137810b0d7a 0x51a293c30b0142) (w 0x160c36d820b033a 0x163c2c2823b0a4e 0x9bc085861b0e56 0xc2c3fb80290c7e))))) (q (q (q (q (w 0x16320cec5230626 0x148c0fa80b50e3e 0x82c0988374816b 0x1bec05a858304c6) (w 0x1cac29e819d0526 0x21bc35f863f04de 0x163c08582c50c36 0x16142cb800507e6)) (q (w 0x1dc2258683082e 0x148c189858b06a6 0x1f5437740b58862 0x9bc01480b5072a) (w 0x18fc3f387f70616 0xb1430d886f0d7e 0x10c4291810b000a 0x105c22585970d06))) (q (q (w 0x163c2c2835300ee 0x2d61f983130b16 0x1c8c0cec4ad0661 0x10c640e844087e7) (w 0x1c92256c04700f1 0x1e405d80bf0086 0x14ee02386d48087 0x1842311c0470cfd)) (q (w 0xc4c438462d8536 0x4415385ea8c6b 0xc8c1d185f1073e 0x41430d82e90f96) (w 0x16042fd80b10196 0x195e16783088c9b 0xc4c082861b0c9a 0x1cac31a83f48c9b)))) (q (q (q (w 0xc4c08282c50e52 0x1dc225864c87eb 0x2c406583f506a6 0x84020464d816a) (w 0x4e41e2866902ea 0xd5c08686f88083 0xf1620b819d0f96 0x193405880cb0626)) (q (w 0xd6c07d84768cbb 0x15c4149466f8b02 0x14742f581dd07ce 0x10c407d811b0022) (w 0x154c2c0866f05d2 0xc4c18482990896 0x5bc24c815487cf 0xf4409a844309f6))) (q (q (w 0x4ec0f9415588be 0xdf41ff816f0112 0xa0c35d815506d6 0xc2c1848029050a) (w 0x11243ea408984de 0xe6c1f186bd0502 0x556189861b04de 0x7ce29f855b0be9)) (q (w 0x7ce0f985170851 0x18fc3f3808902aa 0xa41f3872b0826 0x1dc32e83090616) (w 0xc4c05a839b06a6 0xf9e32680b10196 0x11da214c7290bf5 0xb1407d844b0b02)))))) (q (q (q (q (q (w 0xfe41b5845e8887 0x1c8c1b78449826a 0x11241ba44778592 0x11dc1ab82c706de) (w 0x2d41cd83e70886 0xd4c03b844b0852 0x46c21843e78626 0x160433782eb0a3a)) (q (w 0x1040f942eb8aa6 0x136c26684ed0e1a 0xe6c20b83570662 0xacc21480b1016a) (w 0x112c175872b0576 0xf9c326835300ee 0xf9c175886f0626 0xc4c1a980770896))) (q (q (w 0x16040e440418c9a 0x1dc22583ef0b56 0x2d4020833b06a6 0xcec225861c83e7) (w 0xd4c03b804103e6 0x10e02182be8083 0x14e4191853b0cae 0xb143e5861b0852)) (q (w 0x41418983d907ea 0xd7440c82ee83e7 0xafc02184cf00f2 0x1e7a021c3130942) (w 0x82c213825b03ca 0x14741ba839f0262 0xba417682c70be2 0x10c194835d0746)))) (q (q (q (w 0x160429d83ef0b56 0xcd429c85bd0bf6 0x112c0f9833b0672 0xe6c1a98077082e) (w 0x4140208313016a 0x1f2c401835683e7 0xf640f983c485d7 0xd4c03b844b0852)) (q (w 0x1cac04442ed8626 0xc7429c8439087a 0xe6c1ad83570216 0x1962194c31307b2) (w 0x3ac07080e705ce 0x98c10586a701c6 0x1f9c1e581550a4a 0x7cc29c851f0c7e))) (q (q (w 0xc2c01482990852 0x112c19482e90612 0x2d4020835300ee 0x17c2073c2ed0626) (w 0x3ae0fa80310f1a 0x1474198c1dd0775 0x4c435380e30222 0x3ac2d582630416)) (q (w 0x219437740eb8aa6 0x13141ff836b0747 0x18fc3f3812302aa 0x39c05080eb0e56) (w 0x7cc1cd87cb063a 0xc2c014842907b2 0xbb419483130612 0x1041a980770896))))) (q (q (q (q (w 0x2243f340e7816a 0x14e439584130c7e 0xe6c17680e70216 0x1dc2258041016a) (w 0x22618983d906a6 0x186c43780eb0a71 0x7cc02080b50736 0x2241a980770896)) (q (w 0x3ae131872c81cf 0xc429783cd0c59 0x42c29c851f01d6 0xe6c04480e701f6) (w 0x112c0f98041016a 0x1ae2018c35300ee 0x3ac1ab8525058e 0x42c29c851f08ee))) (q (q (w 0xc415982c501f6 0x10418980b50736 0xd4c03b844b03e6 0x19d437b87208063) (w 0x16aa021c39b0086 0x22609881390e6a 0xfcc1ae82c706e9 0x154c08580430112)) (q (w 0xcd429c85bd0bf6 0x112c018833b0672 0xe6c1a98077082e 0x7cc0208313016a) (w 0x41412483e28063 0x104108859e8083 0x112c2f385df016a 0x106018835300ee)))) (q (q (q (w 0x179c19d856b0809 0x151c1a980770896 0x7da020c0310082 0x774148826d04de) (w 0xc4c36c861b0df2 0x18d2021c10b0676 0x42c02180898676 0x42c29383e28087)) (q (w 0xc4c19d830b0146 0x4c4198851281cf 0x98c075820b0222 0x186c0ce80e70b3e) (w 0x22419d84170f96 0x14b402185470216 0x1dc22585e70082 0x2d42ef85b106a6))) (q (q (w 0x58427b40e78062 0x38407480e5043a 0x98c075820b0d4e 0x151c073884d010a) (w 0x2d4020852d0086 0x112c2f385b10bbe 0x106018835300ee 0x10e12681d90525)) (q (w 0xcec02081f90589 0x1dc189844b0bce 0xfc2018c03106a6 0x70c1e840418796) (w 0xa440040b58872 0x292070c3090616 0xbd416140a583e2 0xcd419187ca81cb))))))) (q (q (q (q (q (q (w 0x3a60f2825681cf 0x57414681bb09a1 0xad20aac6d90492 0x126c26486bd0eca) (w 0x57623f848308d6 0x2620f9c60f0191 0xccc2e341f7844a 0x7de02d81f683f3)) (q (w 0x23c236424d8062 0x112c13f4257812e 0x12bc156865884ff 0xab612685210896) (w 0xa40ae80a507fd 0x138c184826f06f6 0x1afc18e863f0fce 0xd641ad80cb02aa))) (q (q (w 0xc4c3958635058a 0x21429782ad0a72 0x934298841703ea 0xc41c486c68053) (w 0x96a052c24d0a42 0x55610f82610e4e 0x296018821f0149 0x14920aec6391095)) (q (w 0xa61268029014a 0x29619d81f90a71 0x1d22014c24d0052 0xc2414c83ab00b2) (w 0x43428180310626 0x18da014c24d0052 0x29401442ad843e 0x9ac24b4029849a)))) (q (q (q (w 0x112c257823b0f7e 0x1143fa40a58052 0x25407380c10df2 0xdca159c29b0626) (w 0x13c43eb42ed827e 0xbd61b582ed08da 0x1d4160867f08d1 0x74c36e85130fca)) (q (w 0x151c31f85270526 0x10a41ad83d90bce 0x1afc05182f50626 0xf6427180a10566) (w 0xd641ad82c50852 0x105c14d83130052 0x2a203ac3130612 0x39c1a884c30dda))) (q (q (w 0x22418982c507b2 0x6943f282b48153 0xffc24e870109a6 0x18fc137859f06d6) (w 0xd6c05486bf063a 0x284395808906b2 0xf6416284170616 0x10a403a85ab0626)) (q (w 0xf4203ac029014a 0x2a631f87e704de 0x219422a84f90d7e 0x168405285f10112) (w 0xd6416280750bd2 0xc4c20b83d906b6 0x1d612680850052 0x1e400b86b50d29))))) (q (q (q (q (w 0x126405d80c1060e 0x25c04780cc802f 0x7e403a4017802e 0x5e00b82be814b) (w 0xb24159c71f0bcd 0x1d419d831306ba 0xad416382b2856b 0x2942fd85bd002e)) (q (w 0xce419d803102ca 0xc4c0148075066a 0x5c2e385aa802f 0x5e03a833b0666) (w 0xcec00b85c70be1 0x93404280750666 0x1d60aa84ae802f 0x9ac31c84450429))) (q (q (w 0xb9410f823b0f7e 0xc4271809f014b 0xdba0aac0170052 0xace1b5842f077a) (w 0x29215ac1f902a9 0x55419d82b510a6 0x42c00b80290062 0x2a407040178052)) (q (w 0xb1405187d509f2 0xcec189830b06b6 0xde43f340298112 0xb1422a819c814b) (w 0xcec189863506b2 0x38604a80f08153 0x216c1ee88570ccd 0x112c00b842d0866)))) (q (q (q (w 0x3c432180e081e3 0xc4c3d6885b0062 0x38600b824d10aa 0x1f9c052826f0745) (w 0x1e1c30d80a90c7e 0x10ac19d80890e52 0xc4c20b87ad01c2 0x5c12688550216)) (q (w 0x87c0ab884a8113 0x294367821a814b 0x17a401440a5843e 0x1d421580a5072a) (w 0x93442a810b0112 0x1d600b803110b6 0x89442e814b0021 0xc403a8017010a))) (q (q (w 0x29642e860e8113 0x1602054c1e71075 0x15cc08085210052 0xab441d80a50152) (w 0xddc00b8089043e 0x5e01880750da2 0x122422e85b508cd 0x7bc0f880a30286)) (q (w 0x2ec0bb82030376 0x254149828d03fe 0x204c06040298492 0x92404a80290063) (w 0x1d618b83a68053 0x16242ce878d0b9d 0x15dc0b14089802e 0x3fc060828d0526)))))) (q (q (q (q (w 0x2a609886e8814b 0x1514131820b0b9e 0x16242e985af014a 0x1dc295831710ea) (w 0x199423440a5802e 0x9b438680e18aee 0xc5c07f828d0526 0x151408880ea81e3)) (q (w 0x11c024851101e2 0x16242e985af014a 0x5c03b88750a56 0x5c25b85ce80ef) (w 0x8ec15985ce814b 0x5c2c480a500ee 0x174442780890422 0x20b41614077802e))) (q (q (w 0x20b432c408988ae 0x22403b40a588ae 0x3ae2bb83a480ef 0x872080c3fd0071) (w 0x7c4230414b815e 0x10d40a983ff0922 0x7dc29541558072 0xe3c0b1c01700ee)) (q (w 0x176a052c163014a 0x58e00b88750dfa 0x10e414e83fb07d5 0x9bc13686990c22) (w 0x9361be830883ef 0xbb4234808f0cc9 0x5640348511020e 0x1a63b385af0d5e)))) (q (q (q (w 0xab6160813d06e5 0xe0c14e829900d2 0x5942e981f7049a 0x135a034c36b062e) (w 0xa740aa87f1012e 0xdac21b86990c22 0x5720aac26f04da 0x5762b3821f0ece)) (q (w 0x55403480530d5d 0x16740b285af0ba6 0x1a600b826b02ba 0x1d6c23d80a10fd9) (w 0x1cac33e830b079e 0x15fa0aac317087e 0x55633e8155012e 0xa6401d806f0585))) (q (w 0xa9417983e08567 0xacc30883cb0fe6 0x14c0ac81550666 0x174c2d787670d5e) (w 0x34c069002e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,4686017983609626615833),(4,53330340872217),(6,19949194611137382822494212),(9,26598581784941819729223685),(11,139096341880919),(12,1843409),(18,15089936610131060293671),(19,3837319131930302906375),(20,247614607435079758419761274905),(23,4612122915974922108945),(24,26598581879519061104295941),(26,1035923583082487951),(27,1035932380249309352),(28,468430992672546863),(32,1062977069368344687),(33,24741763350557),(38,53330475032593),(48,44530679470490663348213389820904472580),(50,3247018792682128572423),(51,11878760480),(52,344402977135913399030330627591704041398297),(56,53330475089945),(58,9445746342181740945430),(59,1139537160837210199),(60,15089828501747556081668),(61,69827377856572),(62,12752044055),(63,936844940499099788),(66,1139537711398584407),(68,2072801),(72,837766849014022289),(73,12752191511),(76,12349284488),(78,815204864639705113),(82,1139537157682815000),(84,90716689457253),(90,110621398517228527652814911),(91,68726724976693),(94,33551602663459632861003820),(101,548888),(102,1012666085222314947994756202500),(104,783720904035377307),(107,51131451678741),(111,1139506374109274257),(112,8214593793222412439594065899601924),(114,1712273),(115,4464548965035184226333),(116,628941246813422564797955842184),(117,262463237855234218180017823750),(118,16711999696),(119,3247018792682598375431),(120,172883549119423825795374509357121922973700),(122,9408839379524223475862),(126,3246757575107312492552),(128,468430990323638319),(142,16980582553),(145,69822142816288),(146,17114603727),(147,24740957986833),(148,544992186539229222),(149,544996034964398118),(155,2150098844208105591415721020260358),(160,104465752727702),(161,10773348923201055662084),(163,11544101029),(164,12080971941),(165,12752044167),(169,1324083581899038726),(170,172883549119463450455987148936862530707481),(174,9335061412079316836448),(175,792726454291169416),(177,1139533859483754583),(179,88859885123836129285840932),(181,8191286718314249896081),(184,138548733993084),(185,15973802150),(187,29140078297108),(188,21104030009139818081447655068085469228),(189,454896551270432809),(191,8301967182756507205777),(193,101167217713302),(195,123708347064473),(198,4649056922773817245740),(199,70126220694588708470063191),(201,554003234286264358),(202,69521425837986203972141206),(204,9408875429212500238486),(205,7674638256168789745804),(206,307041169708493860410606764060),(210,468429893160902701),(213,98966516506685),(215,1153060059045757136),(218,14905541226988136898592),(224,563003283896442905),(226,10738671761),(227,860289795288826018),(228,12148031641),(229,747683310117830684),(230,16040525999),(231,11275526184),(232,15503483006),(240,7674633757517434462344),(243,1327255),(246,906210194384828244073138995238),(249,101165942644872),(251,172881721430971722681461672723793295351848),(252,17114832991),(254,270245118056177705),(256,29139474219027),(258,103366241099940),(264,12148080793),(278,136904768397465),(284,9408654724793481052317),(290,68725651234845),(294,4095641106808092418087),(299,15089733919008555704326),(300,851279847053607069),(301,1139514621721690274),(302,572007186361409558),(306,252569087712362013073206222852),(307,53882311630898),(313,12819202210),(314,140200551743650),(315,15503581334),(319,1148557008099885213),(327,91269531926560),(335,1468220762757849094),(336,1468229558850871302),(342,1000293939048538200114375155765),(343,17114120342),(347,32040297616812779986280454),(351,15053020595190753755202),(352,1819524075560099884),(353,206),(354,436900846807654432),(357,572025878461669447),(363,572025878059081807),(364,314470018906910242585411444806),(366,4612122917624928198688),(368,8191295734861366821014),(370,12617949353),(373,6815189237636387852392966971310156),(374,468429893160837125),(376,15101190304),(379,1148556459015676111),(380,1013431975841890449),(386,28715272128123324644622344),(414,17114603665),(418,76771438557433324471173196),(419,9150521906049991188600),(434,9445849982155896365176),(435,17114652897),(436,68723436593188),(438,4612176966318350024741),(451,1033125766064871882756),(456,127558852665510),(466,1819512527667970077),(470,16711491737),(471,68727664844845),(476,88859885123832280323784710),(481,1639370194458083372),(484,16913375404),(489,1648386740299874350),(492,51682952798275),(494,1148557005885292701),(495,1148544912465641617),(500,572024229798355023),(502,32947139744644019507281964),(507,314470321470415540720478142508),(515,17181909145),(517,1134998375629832316),(522,69825297096763),(524,563009334029361212),(533,1144040757646008425),(544,89071180521622),(547,68726724984891),(559,4686022489958167199788),(560,1769950938648330244),(561,1787965337157812228),(562,3246811622151467221009),(564,1823994134176776196),(565,3318039),(566,1842008532686258180),(567,1071978770998018193),(569,3318025),(572,3252501),(573,544992186538844167),(574,15053034108739421585474),(576,16980385952),(578,262470492037476332793191841836),(579,3318043),(581,3219749),(582,3252517),(583,828761297550032948),(585,3252519),(586,69822209974304),(589,1769972931565568044),(590,1787960941393371154),(591,1783483730447679532),(593,1819512527466643500),(594,1842030525603495980),(596,3350833),(597,3837377655635714449413),(598,123615875086324775648419849),(599,17114833084),(600,269902968788186869195566759980),(602,2576128491365168170659189658861612),(603,4464575992130506661895),(604,1687715),(606,3252551),(607,3318087),(609,14942340130748496445506),(611,14610298737421724516418),(613,3318097),(614,3318109),(618,454892702174257172),(619,55528894341140),(620,262472305979671133941301526556),(622,1097835),(624,1097795),(625,544988887534723094),(627,11275386920),(628,138548733878396),(635,1097828),(638,16912531580),(639,17046749310),(640,1097814),(643,9664774160),(665,8389492795),(669,3246811622151735681029),(678,127558852591751),(682,3579064689608527872017),(684,17114833121),(686,468396903785209861),(688,563007134804615245),(690,4685909892270431805519),(692,126451958226985),(695,1116968032187777040),(698,15436136550),(699,14942159953224739758086),(701,468400752277233669),(712,1135008823070654488),(722,876594),(731,29140078370836),(746,17114603743),(752,828761848916754589),(762,10872922265),(764,9408654726442077364369),(766,104465954029703),(770,69827377741886),(771,3579060181061098192904),(772,4612122919274195558432),(773,123710024876084),(774,69827377725500),(776,495453140528439366),(777,16711950520),(778,12950091770787864870978),(779,17181712606),(780,16711999672),(781,4464548966684452061216),(783,17114267798),(784,1035951067718557792),(785,3246865670295267778565),(786,17181712544),(787,101165136576544),(788,104464947290247),(789,57181383057444),(791,86321931665544),(792,101715093651496),(793,16644096120),(796,855785096015585430),(797,1044936279962443929),(798,1013396238090027144),(799,69825498669118),(800,140202833739929),(802,127005942423702),(803,10268893270),(804,4464548966684451979286),(805,1687638),(807,10268885137),(808,16712007833),(809,68725651243059),(810,136901614051380),(812,13825671192),(813,16712007861),(815,13540387581146570522690),(816,274854729019115366590001463342),(817,743151116342337574),(818,3247018787734326247443),(820,3837377660034230853670),(821,68723033899040),(822,88515182559248),(824,17114710238),(825,32989308690452),(826,3837377657284981891077),(827,32988100558865),(829,12349513901),(832,7674624745369370738828),(833,1144006670839177256),(834,1135012121807331484),(835,68722698199065),(838,936844940499099784),(839,846771848440160401),(840,1139534415682724000),(841,127006345199791),(843,936845490254913671),(845,140202632265839),(846,3837386660635610390535),(847,127008693616775),(848,69827377872958),(849,1135033560404377661),(850,17114243225),(851,11275640973),(852,139648245620862),(853,2039977),(854,10201645080),(855,15033483360),(856,12080693300),(857,10470080540),(859,67623992074276),(861,468429890610700329),(862,1819512527668027438),(864,12349513896),(865,16644685944),(866,12349440150),(867,101166412480662),(868,756690507694317608),(869,92369245626408),(870,98966315393076),(873,846769099996659869),(875,3173137230899041058820),(878,96767560523876),(879,396364600662237203),(880,17047339134),(881,16912310332),(882,8389484636),(883,68725651243067),(884,57181517684772),(885,69827176046639),(888,69827377455136),(889,563000534983155748),(890,16644710520),(892,32039854998555396720312336),(895,127558852305022),(896,32038858743756181790359570),(897,702640708921819161),(898,68725651120160),(899,8389361723),(900,1148547662855405744),(901,1687652),(902,1819512527466668073),(904,436900847076179993),(905,12349513891),(906,468430992873758767),(907,486445391383175204),(908,31435871780665638412476448),(909,88520954478620),(910,9445881511203122577584),(911,59380608065637),(916,8523702366),(917,8523595835),(920,4686022487208985485344),(921,119688342092277903713206338),(923,19949194611138482535448580),(924,3246771085906328821767),(925,140203236507838),(926,88859885128368867581952006),(927,1351814),(928,2089183),(929,563003286044213277),(930,68723637747741),(931,1044949476047986823),(933,127556637565063),(934,2039992),(935,2097401),(936,69827377872990),(937,314468809833471633322033012780),(940,1153052361591488681),(942,3837386693622704234528),(943,1468220762757849127),(945,104465954054279),(947,15033622624),(948,68727664902197),(950,16980582584),(951,10872889481),(952,62870636653085369849487496),(953,3246865665347264126998),(954,436897544044462100),(955,9334912788343341523106),(956,16980386014),(957,423386749323124755),(958,1139534415682338961),(959,2040033),(960,1892559),(961,140203303690447),(962,544991086826037284),(963,572010484896292931),(964,123709957988512),(965,1153061707440578750),(966,56631627259945),(967,110621398517228526578942012),(968,66524950208553),(969,69827176136751),(970,123709018079327),(972,562979093835128857),(973,2089209),(974,17181909223),(976,15101001881),(977,16712007905),(978,140754602959005),(979,15101313184),(980,34088887230489),(981,1144006672785547369),(983,88859885128367218314510342),(984,69827377520690),(985,1153061707440586897),(986,68723033915428),(987,16644235384),(989,87971199107207),(990,53329871110173),(991,53330475188249),(992,1648386740299874343),(995,563016480653221929),(996,136354543165560),(997,4464548966684787662880),(998,238713322386726929),(999,2039961),(1000,172884213794315999365151217887529065201710),(1001,104465752727718),(1004,572025879535558743),(1005,16711999657),(1006,101166815166614),(1007,101166815191190),(1008,13825605648),(1009,17181941821),(1010,32988368936977),(1011,69826371084375),(1013,4685909894469522219040),(1014,262463237744553761983627837444),(1015,2576128491667288936085707345477676),(1016,32038674249289998237229062),(1017,15034073184),(1018,262474421489161483201370275844),(1019,572023679639806022),(1020,119687567288493311217205314),(1021,140204377366648),(1022,3837377684773578104853),(1023,572025878663061566),(1024,32040297760945562395926534),(1026,16912670844),(1028,69827377856604),(1029,88255274419400942389723140),(1030,34088014839825),(1032,1253521),(1036,3579064689608527888401),(1037,14905446626656480796713),(1039,136349710622840),(1040,1008872844031688745),(1041,1008898683628757088),(1042,756688308402987032),(1043,140754603147384),(1044,1008892084880678937),(1045,314473646016437503046470615084),(1046,17181712591),(1048,3579091737048439324689),(1049,396339308874858513),(1053,127005741097110),(1054,12349513878),(1057,85772108308513),(1059,1117019159478968419),(1064,70126220681077909587951703),(1065,17046888574),(1066,1035911485299957784),(1068,1153060604975890594),(1069,126454776930409),(1072,262473816140686350512724017158),(1073,423386749323124743),(1075,14905541226988136923168),(1077,12349366422),(1086,10201784344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c0ae82790eed 0x574034859c82bb 0x1a600b85cf02c6 0x115c41685590dc1) (w 0x57603b80a500d2 0xc2c05084690559 0x7dc1268383053a 0xbb41b583170e52)) (q (w 0xc5c30b833307b2 0x1ca40aa416386d6 0x7de3f1828c82ab 0x41c3be86910fc1) (w 0x55419981f701f6 0xccc1ec415588ae 0x5520fbc2fd06be 0xc5c22b81f702c6))) (q (q (w 0x12e431c885882ab 0x27c305882d043e 0x9ac22b80750c2e 0xf2c0e9875880eb) (w 0xccc07d843f0522 0x55403a86170c4a 0x1dc034845702ca 0x1c2a03ac0a502ba)) (q (w 0x1d40aac457105a 0x1a6052807700d2 0x1a4310839502a9 0xa741874069802e) (w 0x3fc01440758146 0x28c4304029862e 0x2242e8407784de 0xb0a00bc069002e)))) (q (q (q (w 0x5e00b80a58f02 0x52a0aac23f0519 0x48c24f414b82c2 0x58e0ad87d282bb) (w 0xe020fbc7690b45 0x9361da83b30732 0x118c2638325070d 0x11642ec42ad8196)) (q (w 0xad61a582f88567 0xb861a582e106c1 0x1f32176c2d10611 0x5c2b142f58206) (w 0x2fc00a80ba85f3 0x93c12087ee802b 0x1c14383849e863b 0xc040f480828647))) (q (q (w 0xcc602b850a8653 0xafa0fec25303f9 0x1416283518642 0x9c420687310676) (w 0x42c252849b0966 0x8c1c1436f8632 0xde623d80bf0042 0x161a1bdc1070ced)) (q (w 0x5c2cd4387813a 0x1c5c0d1816e8713 0x2ac4354135826a 0x1484114c5790452) (w 0x92c105855a871f 0x13621d1c12d0476 0x18541a143a78592 0x108416487d0876b))))) (q (q (q (q (w 0x18343a8826d04de 0x13dc37f86a1081a 0x3c1cf85630746 0x18ea1ddc5730abe) (w 0xeec2b643c5844a 0xeec17c857c8777 0x4bc2b681730796 0x4e4108855a82e7)) (q (w 0xdac1b983ab09ce 0x8461c9800f09ee 0x5ca17cc2210411 0xf142ab42118422) (w 0xbe42ad43bb8272 0x216c1b583730776 0x5cc1bb812d09ee 0xe3c2908211001e))) (q (q (w 0x8461e683b4825b 0xdfa1b9c2d50909 0x156a1c7c3810ebe 0xcfc43143b58e26) (w 0x254047832f08d2 0x12e21ddc4cd012e 0x23c23043c5856a 0xe438a828887a3)) (q (w 0x11443d2428986d6 0xdac01c875c87b3 0xf8e086867687c3 0xa4c14681bb04e1) (w 0x16aa1f3c4110836 0x1d3430043eb8446 0x154a1f5c60107d6 0xfbe07d80ff0da6)))) (q (q (q (w 0xfc604a82550405 0x31a0a4c1f50291 0x13fa1f9c1170d52 0x214c113821b02b2) (w 0x52630083eb0292 0xee03782a50075 0x179c2f8842b0dd1 0x6a40d1829287d7)) (q (w 0x51c0d883ee8353 0xfd6252847c8363 0x18ac21588530c89 0x101609885ab043e) (w 0x129c051873903bd 0x6ec251849b08d2 0xd1220dc293051a 0xc2c18682d50636))) (q (q (w 0x25c20d810b0166 0x7c40f782030de6 0x17ec2cb84050496 0x5c30181310b7a) (w 0xefc3c285cd062e 0x5c30181310782 0xd161fe81490b9a 0xa2c148823b07dd)) (q (w 0x8cc0df818c87df 0x4c42fd816f07de 0xd142f343ef82ca 0x28404380ba868b) (w 0x754143849f093a 0x10143d583ee880b 0x9042d582e50b2e 0x10843b4823b049e)))))) (q (q (q (q (q (w 0x180c2fd83fb068a 0x5242e68317002e 0x178442987de868b 0x1d8c27f43ef843e) (w 0x8ec145826b080b 0xca2213c21f05ca 0xf4024851d0222 0x165c0d987ab02ea)) (q (w 0x109c0a343298262 0x1a1c2a984270652 0x16ac2e680170c06 0x180c09883450f6a) (w 0xca60a485cd002e 0xd741ac82d105dd 0x176c08f80e285df 0x6cc2f383bf05de))) (q (q (w 0x1c3426581470a3a 0xa1c172859703ba 0x17ec11d8241083a 0x4c41a287b50b56) (w 0x173400b83170c06 0x13fa071c3290292 0x147418081110d2e 0x6ce19481d303ba)) (q (w 0x6cc2cb816307d5 0x1ed42d5828d04d6 0x5c3018131068a 0x38e07181490b9a) (w 0x87c02c81e10bc1 0x3ec2c081b105fe 0x41c28e810b0bb6 0x6c62c083ee82c7)))) (q (q (q (w 0x1ed42d5816301c5 0x5c3018131068a 0x1b4a071c1490b9a 0x165c0ee851d0222) (w 0x58c1f341b38652 0x1084212849b0966 0x17ec0d9823b088e 0x4c41a287b50b56)) (q (w 0x5242e680170c06 0x165c0ec81d501c6 0x1ed42d581b10652 0x5c3018131068a) (w 0x1182071c1490b9a 0xf41dc4027804e 0x1a9c1ff808306d6 0x12442bb84ef0786))) (q (q (w 0x11d40308131004e 0x234045402788c6 0xc0c07780270142 0xcac2ed87ab0232) (w 0x104422382350592 0x14ec28e818d0e0e 0x17ec2cb81dd03b2 0xa340dd81d30b7a)) (q (w 0xc5c301825101fe 0x87c2024027802e 0x944146826b004e 0xca4071855301fe) (w 0x4c41a287b50b56 0x5242e680170c06 0x9ac31484fe804f 0x9440138539051a))))) (q (q (q (q (w 0x5242e680170c06 0x1474090819a80c3 0x1a9c14981d303ba 0x1be2041c59705fa) (w 0x1d0c1ae8339058e 0x108c0ee840f084a 0x176c189832b0526 0x165c2de85fb0106)) (q (w 0x18400b860304a2 0x5242e680270a72 0x7743d5817480c3 0x16c041c03d0b2e) (w 0x22e09880570a3a 0x43c071c6a90189 0x52401385390116 0x30a030c0610aa6))) (q (q (w 0x38a045c6a9044a 0x15c28e40c381f6 0x14e409880c30106 0x20e0308149004e) (w 0x176a045c0fb0115 0x15428e810d07e6 0x184041808b02fa 0xa4a013c0270a72)) (q (w 0x1c7202ac2510206 0x144358406188a2 0x22e229874e8107 0x1e6c2d340c38b52) (w 0x52617f87b281c7 0x105c06183890b4d 0x2d605a843c82c7 0x12120bec62f0a7d)))) (q (q (q (w 0x1d440e18415049e 0xa420cdc40d087a 0xde43f641a18342 0xf420d8c36b0e2a) (w 0xb3c17641b3812e 0xcec2b2835a83c3 0x8dc0d681c6846b 0x71e17882c2835b)) (q (w 0x153211bc0170b75 0x3fc3a242ed854e 0xbfe0ea818c85df 0x6f416d831b0cc1) (w 0x1b8c145843d0876 0x10343b482c9082e 0x14aa194c24b0c1a 0x1521a2c4590ffe))) (q (q (w 0x58414743b983ba 0x14407d80c482c3 0x92c0be416182c2 0x1440b0828f84a2) (w 0xf4612586b082c3 0x421f3c12d0021 0x4b405581c902c2 0xb1c24241618162)) (q (w 0xa3421281c98376 0xfae38287070526 0x118a07ec09501f9 0x197a1f7c53b01de) (w 0x1834210878f0592 0x1034211831b081a 0xb6e350860505b6 0x18421f9c3a30f7d))))))) (q (q (q (q (q (q (w 0x1082202c1290f82 0x1056127828b0346 0x109e30281c30ea1 0x1a20b9c1730451) (w 0x4640bf406986ee 0x2f61d980bc82ff 0x80209ac3970269 0x1b941914201811e)) (q (w 0xc8e1ca83788453 0xfaa0cdc7290335 0xe540d843798dca 0x17bc1ca85e48363) (w 0x18617e806087d7 0xd820fbc3b103ed 0x1f92214c3530e36 0xc6c211442b849e))) (q (q (w 0x67c1b8442d881e 0xb2e16a82ca8863 0xb4e16982d10ea1 0x1652034c0690aa1) (w 0x70c1c24435802e 0xacc3a741c3837e 0x164427480c88873 0x1c7a21ec1710162)) (q (w 0x12b40604443872a 0x93c14944458176 0x1b340be444783b2 0x58c2d4832b0893) (w 0x112222ac58300b6 0xb440e4444980b6 0x10b4146870506ba 0x4143a18293084a)))) (q (q (q (w 0x168c383844904a2 0xc4c0b185a90b32 0xa4a0e4c4550b06 0x414021874505fe) (w 0x2ac2d1817d051e 0xcc41e883e2851f 0x16a4383828f00a2 0xbf4320428f82c6)) (q (w 0x20e041817c8663 0x2ac0e4828f0656 0x10cc2cd81630b52 0x58e198859d01c6) (w 0x5f61e081a500f5 0x166a0d2c33b084d 0x9427d41c98626 0x11442ea8362804b))) (q (q (w 0xd8e2288616851f 0x16aa1e8c2a70e8d 0x73401b40e381c6 0x2460f48090806f) (w 0x73619d83150e21 0x1cc426182c10c09 0x16642d181cd0642 0xebc18a833b0c12)) (q (w 0x1dfc2ce810b081a 0x1004071859b0186 0x1f3c29240c38b3e 0x6a403d40c38186) (w 0xdbc190819b01c7 0x1cc43028359058a 0xc5c08586f1034a 0x16640cdc33b081a))))) (q (q (q (q (w 0x2c404285a90b46 0x7362d580c30b4e 0x2142d4831705ad 0xdbe06185a70162) (w 0x10ec135814b0d61 0x56c1d0838d0796 0x14fc0d587a88893 0x16a4206844888ab)) (q (w 0x1a02224c0b1010a 0xebc22f406380c6 0x44c1b0859f0666 0x117a22ec2fd081a) (w 0x108c136826f07ea 0x115407f804300f6 0x160c22e853f0356 0xddc2cc85a30892))) (q (q (w 0x2c404285a9081a 0x16ac0e6859d06de 0x5842d441ab8b36 0x149406185a70712) (w 0xf541c541ab8356 0x1ac20d5c1ab073e 0xffa0d5c1ab054e 0x115429241cd810e)) (q (w 0xccc1b081170226 0x169c1c485a90c0a 0x20c292436f8186 0x1d0c2d185990336) (w 0x16a40e4859b0676 0x66e06185a70712 0xd721c5c7ef1055 0xde6195825106f2)))) (q (q (q (w 0xa440dc81bd0709 0x18c436341c38386 0x142a1c2c55b0b06 0x1eec29f81210772) (w 0x160c36686b10c7a 0x156c14c81870ede 0x30c2d383890b52 0xa3c1b785aa830f)) (q (w 0x142c10e812104d6 0x14fc09483b9029a 0x156c3b7863d0b3e 0x16841c281870032) (w 0x169c1c485a90356 0xb9a0c3c6cd0186 0x1ac416183e50066 0xccc00c82b106be))) (q (q (w 0xc5c18682990616 0x166c04f81870a4a 0x1ac2019c0c30b4e 0xb0a019c033005a) (w 0xdbc2d5828f824a 0x8bc10c836f84d6 0x6401980c3030e 0x5641b7821c830f)) (q (w 0xcc3588019030e 0xce0ac86b08033 0x16aa0c3c0af0d61 0x16740c3819b055e) (w 0x123a019c0330032 0x27c041819b045e 0x16a42cd84e30e86 0x16740e480330712)))))) (q (q (q (q (q (w 0x20e06185a70032 0x19c401b8163045d 0xccc19d85ab04fa 0x30c2cd81ab0106) (w 0x6601980190b3a 0xc9c1ab82c7083d 0xde19086608067 0xd82041c10506f1)) (q (w 0xd2432540c38226 0x61e2ae800c82c7 0x44407b80dd00fd 0xcac329407f80d6) (w 0x20c206ec79904aa 0xffa0cdc2bf0ff2 0x95403d41ab83e2 0x69e0d382028393))) (q (q (w 0x67210cc43d0a6d 0x5c2e1419d858a 0xd2600b85be858f 0x3f21abc0170b81) (w 0xc9c0bc40fd8092 0x48c35e81b482f3 0xdbe1fd8768836b 0x7fa127c24f0949)) (q (w 0x9ec349436f86de 0xd6c17480ec870b 0x27604e801881db 0x14ac15981070cd5) (w 0x774328874f0116 0xe261ce83010a22 0x14421e8c3d10d5d 0xacc12583d106f6)))) (q (q (q (w 0x19443a7808b0a56 0x1622159c39d0712 0x1862159c2b30fb6 0xacc00c83898446) (w 0x14a2159c39d0f46 0xdec28743d18ca2 0x92c28082a70e96 0x114c2e583d10b0e)) (q (w 0x89c1c480190f3a 0x3b2113c39d0812 0x89c19d810b062a 0x52c35640ed8566) (w 0x3b429b834504d6 0x114c1ce8651044e 0xbb427f40ed8f3a 0x1e7422780ed073a))) (q (q (w 0x89e216837881db 0x62153c3350615 0xf2c3ec422d845a 0xbb615183de8567) (w 0x16fa1a2c6c90b29 0x8ac00c4379870e 0xe1e07f87028457 0x621c4c68306b1)) (q (w 0xd3c0b54207840e 0x155c365844082d7 0x38e07182c0873b 0xaac15480410c21) (w 0xe7c03040418532 0xa66166829e80c3 0x1b02154c3a90561 0x302155c0190446))))) (q (q (q (q (w 0x25c0bb42b18216 0xc9c24282bf00f2 0x704136826f0642 0x16141a785970712) (w 0xc5408582cd0b1e 0x11b400e84e68713 0x23c04b8327057e 0xe2416e80bb06b2)) (q (w 0x163c2c2810b062a 0xd621c4c2cd0666 0x1dbc15443d18642 0x148c16f82e30aae) (w 0x165415582c30712 0xacc17342a98b0e 0xa943cd82f30b2e 0xaa427382c300de))) (q (q (w 0x1092037c5950b0e 0x5c2fb42a5877e 0x3fc04a81768553 0x1da40cf86b68557) (w 0x67e12381a90526 0x6212fc25f0031 0x82400c4145828a 0x88e11180188413)) (q (w 0x62105c20b0031 0x87c00c420d841a 0x8861108018843f 0x62117c1f5045d) (w 0x98400c426384c6 0xace41e801884c3 0x6212cc2590031 0x19ec00c42df8d4a)))) (q (q (q (w 0xb9e342801885c7 0x6212dc25b0031 0x60c00c42f38bc2 0xe262fc80188307) (w 0x62172c2e50031 0x50400c4205840a 0xf7e41d80188283 0x21211cc2390031)) (q (w 0x7d40fb408583ea 0x7de17c801883eb 0x6217cc65b0031 0xde400c42198432) (w 0xde605785008033 0xf9612c868f0471 0x12d2127c241049d 0x23433243fb858a))) (q (q (w 0x107c2dc83ee883f 0x28c05c441f862a 0x17602e807308c6 0x36406d831f019d) (w 0x127c0f8848700ba 0x1a1c21581ff0946 0x17604a80ff04a2 0x842039c60d0431)) (q (w 0x18343508605064a 0x33c196860c819f 0x10b41d340cf84a2 0xf7a06cc60d00f6) (w 0x10543f7421183ce 0x10c21efc40d0c0a 0x68c03d44258346 0x4ce099825302de)))))))) (q (q (q (q (q (q (q (w 0x8b429484590031 0x6620484030456 0x172c115c24b0d75 0x3b42e1839708a6) (w 0x100c2e080190b0e 0x8b616483c28033 0xf0e12584230ed2 0xab200cc3a90031)) (q (w 0x7f40a8857b03e2 0x12d414281330b6e 0x6d408583550c0a 0xc843c983e90986) (w 0xe6403d860d0592 0x16b42e280190b92 0x66206824b0b0e 0x14a400c81610b85))) (q (q (w 0x54639884848267 0xc840ea81d904da 0x108c0048329064e 0x1724099810b0632) (w 0x171400c85c301da 0x103412585870b5a 0x172422c84068033 0x7661d685c88267)) (q (w 0x150a0fec79b0b91 0x143c0ee810f00aa 0xab60ec8587022a 0x17321d6c1dd0f79) (w 0xeb432a41fd83fa 0x150c09985bf0b92 0x161c08a850f021e 0xab42e5876d03b2)))) (q (q (q (w 0x4742e441158b92 0x172c00c81fc823b 0x76409985bf023a 0x45432380c68033) (w 0x662e480190caa 0xda405b81390459 0xce411341158316 0xd1429e87cb0626)) (q (w 0x30208ec5870b12 0xbc3fc4133862a 0x1114077825683b3 0x1bc08e859283fb) (w 0x14f408285850b2a 0x34c2ca832b0b12 0x9f439d411d86a6 0x163434d812a844f))) (q (q (w 0x8740a68593044e 0x1a1c26c422784fa 0x163c41581a30012 0x108c03d82c90b0a) (w 0x8b63a883cd081a 0xbf417780c30a79 0x1814199833b0b12 0xb0a156c4350187)) (q (w 0x16240e7811305c2 0x108c18f822c85c3 0x14f41a280ff0026 0xc5c21a840d082e) (w 0xb840bc80048027 0xebc16084690026 0x163c21b877b0b16 0xc5c21a840d0b0a))))) (q (q (q (q (w 0xab4136826b053a 0x8b608987a68027 0x1f642c487510666 0x6a41fa429d886a) (w 0xd1407f842300f6 0x105c2c2858f0a7a 0xa74136826f081a 0xa7621a87510682)) (q (w 0xa7421b80130611 0x4e21a80c3062e 0xd82061c0e30519 0x47c15a40e38232) (w 0xa7608c82b4823f 0x1d4a156c4510f15 0x165c306832d064a 0xa340ed826b055a))) (q (q (w 0x163c1a2810300aa 0x5c29e82cd0b0a 0xa742848587086a 0xd2c089878880ab) (w 0xda02ac2c300aa 0x163c16580050026 0xcc0d287d90b0a 0x1542c483130676)) (q (w 0x16243fb8435081a 0x1d04113401380aa 0x192401bc09f0b16 0x100419c835b059e) (w 0x4c08585970626 0x162a0edc0550b12 0x8c2364227844e 0xdc3248015017e)))) (q (q (q (w 0x1f2c1628321057e 0x10042c2858f0ef6 0x42c2cb8313086a 0x76c02a85890026) (w 0x10040e78226806f 0x4c01b85970666 0x148c087839c8027 0x5c08e853d0026)) (q (w 0x542009c0550b12 0xc9c19081a30de2 0x1da408587930526 0xde206824b0c1a) (w 0x1d0a02ac33707a1 0x103c1ae808305a2 0x161a041c32b0846 0x22c2c940138026))) (q (q (w 0x1d3c2c9411d8026 0x1bc2c484590026 0x4e0098593023a 0x19ca015c02b0fe1) (w 0x684146406f847a 0x1bac0dc8192823b 0x60e110818282a3 0x188c0c9c4690369)) (q (w 0x6e620e83748343 0xefc1ef828102cd 0x4c24981b91012 0x82c172849f0262) (w 0x10341d7823b0482 0xb2c3fb832e82cf 0x1fbc266845f0576 0xb6c1df826d0582)))))) (q (q (q (q (q (w 0x34c0b3860d00f6 0xebc1bb85310196 0x19620b3c40d0a5a 0xcb416084c3059a) (w 0x94430682db064a 0x14c406581670a3e 0x103429683af06ee 0xa4407d87a682cf)) (q (w 0x109c375852b0666 0x10340b3826f034a 0x59c108882482cf 0x2a410541678a42) (w 0xbc432c41b98476 0x1fbc3a881790a56 0xa4c14580fb04da 0x10343c985310196))) (q (q (w 0x44434b86ac839f 0x20ac08c879483b7 0x147c19583250a56 0x1034065830103b6) (w 0xc94378838a83b7 0x1d8a108c40d0206 0x147c17986ad04f2 0x774009821f0422)) (q (w 0x73c0e981db0a06 0x1cc03d8793077e 0x21541b5817d0372 0x14c429080cb0a5a) (w 0x1ce2978537081a 0xb4c1e6834105b1 0x14dc0b380728373 0x14a4039c0170a72)))) (q (q (q (w 0x108c0e7c24b02cf 0x21520edc40d0866 0x10cc0e7421186ee 0x77c26a8072839f) (w 0x136408180d7019e 0x11f425883550952 0xa3403d828b0592 0xf340ed831b039e)) (q (w 0x181435083cf082a 0x10cc13585310196 0xca40b34073881a 0x9ac03984330196) (w 0x33e26f832e80e7 0x1ce039827d0a71 0x68206bc0470181 0x402541038d3a))) (q (q (w 0x1bac24a4001814e 0x130c15f80c3049e 0x1034086802f00aa 0xe243b882388187) (w 0x6ec00141cf8d1a 0xa4c00f828d0556 0x25412480c10176 0x9f40b5865883b7)) (q (w 0x43416f850310fa 0x65410e422781f6 0xd3413e887d0282 0xb7c113852b01f6) (w 0x5040358034832b 0x72c1a6827d01f2 0x3fc21980fb070e 0x187a01ac199032a))))) (q (q (q (q (w 0x1fca01ac035043e 0x144413e80f982d6 0x42c08380fb006a 0xcf42834035832a) (w 0x42c01a8767015e 0xd9c01ac195020e 0x50408587668283 0xd413e814b0d5a)) (q (w 0x5cc1c282f2832b 0xd41bb81950442 0x210c414852a82e7 0x5040b982df032b) (w 0xd41b3819482e7 0x4341f285028333 0x144210ec0fb0a56 0x874083810b01f2))) (q (q (w 0x9f413b82af025e 0x5cc07d81990282 0x31a01ac2df006a 0x31e11080ab01f6) (w 0x3e61da81e70565 0x506281810b0a21 0x436083810d0a55 0x5ce2a780ff0a69)) (q (w 0x150a0ccc34b0585 0x11ba0f3c551002e 0xb0c1a582a307ae 0x31c2a48195070e) (w 0xefc221419581fe 0xf3418e80d8843b 0x103421d8605079e 0x19d43bd8462844f)))) (q (q (q (w 0xa1413687ef093e 0xebc10e822704de 0xc5c20680ff096e 0x6542a382278732) (w 0x210c10f80130a86 0x3fc2a9854b0a82 0x3e41118173006a 0x5cc07f81e7018e)) (q (w 0x59c06380f90446 0x88c063803502e6 0x59c29a419581f2 0xd406380f90446) (w 0x2bc0bf82c282cf 0x1a3c13940af8022 0x66403f40af815e 0xc0c12f825904e6))) (q (q (w 0x3dc10780f280ff 0x65403f80ae81e7 0x41c3f0407f81f6 0x3ec03f82f102ce) (w 0x141c08f84b880ff 0x41c0ca807f001e 0x89c2df407f82ce 0xb2419782bb017a)) (q (w 0xa0c266860d00f6 0x1d4430282c104de 0x87c009840d075e 0x174c2d7819501a6) (w 0x175c01a85db0e56 0x42c03f80f90446 0xd242ec40af82ce 0x3e411185d7015e))))))) (q (q (q (q (q (q (w 0x173c0b3810b00fe 0x2be0b3810b00fe 0x3de11183490bad 0x18c079868d01a1) (w 0x5d417d806d007a 0xa1c10581310fe6 0x16fc1a080d90476 0x2bc19980f70bb2)) (q (w 0x34c10f801301f6 0x31c0838141032a 0x176c2e985670b5e 0x42c07c807f006a) (w 0x1fc2eb882302ce 0x88c10f81670216 0x4641e2403581f2 0xe8c009837b0a0e))) (q (q (w 0x812031c011025a 0x141c359826900ba 0x3ec08c81130de2 0x64439f84e109ba) (w 0x105c0968501032e 0xbc425c405d8022 0x1034031879300ba 0x12e202ec0110746)) (q (w 0x15e2031c011024a 0x1742be80170116 0x44280806309fe 0x18e21683d080bb) (w 0xcec39880550969 0xf6c2374055881a 0x15d425c8041069e 0x141c02a858103a2)))) (q (q (q (w 0x74c0d181bb077e 0x2420c83e3051a 0x5c27e83c90746 0x13dc0c884e109ba) (w 0x1abc0858501062a 0x1061f3801100ba 0xea42ba878d05f1 0x44020857901da)) (q (w 0x4bc03e404189ee 0x2fc01e815e80ab 0x2413581d300aa 0x13f408583a307e6) (w 0x44097873f002e 0x17435783e7062a 0x15602080130a02 0x10403ec6ab0025))) (q (q (w 0x10600880550af2 0x1bfc42d879b0af1 0x1f202ac3930b02 0x13dc0768575072e) (w 0x63c009407f8082 0x18cc42d839b015f 0x1041c9805500fe 0x13dc28083e7062a)) (q (w 0x4602e86af0022 0x502020c3ab0025 0xedc0fa4055821a 0x1fe1d883ec80bb) (w 0x542063c3b10961 0x92c1b740d1837a 0x3ce1ca840481b3 0x6e207bc40d0f25))))) (q (q (q (q (w 0xdac19140f98536 0x4360a2801281f7 0x4a08cc3a10025 0x78c009411f83d6) (w 0x16602c8012824b 0x4a02dc05b0025 0x894009405380a6 0x4be10f8012825b)) (q (w 0x4a0a0c1570025 0x564009414582b6 0x55e0c0801282a3 0x4a0acc1890025) (w 0x5940a34013830a 0x56e0b2822e828f 0x219a0afc10b083d 0x6820b2c1070856))) (q (q (w 0xe5c35d416781de 0x1c3408a822882ff 0x4dc047846908c6 0x7f4077862309e2) (w 0xc9c0cd41158496 0x11b4253822903be 0x25c04781b308c6 0x42c125806310c2)) (q (w 0x6060e081bb062a 0x3ec1f084630451 0x62609585e4830b 0xe5c0c7c2010205) (w 0x4a0c8c5e50272 0x5620cac1450232 0xc40ed419780b6 0x42018c0950492)))) (q (q (q (w 0x3fc018419982a2 0x66e2dd85f70063 0x86a0d0c0170a6d 0x68e0a2830b013e) (w 0xda40ff801b0285 0x122c24d824303de 0x6f618b85be8373 0x175a0e8c0ad0021)) (q (w 0x4b406441db8f36 0x7ca064c05b0156 0x4b402d81e38ace 0x1f1c09681e283d7) (w 0x16fc2e780170bb2 0x78c110809883c7 0x2643e785d68133 0x78e1d482f88133))) (q (q (w 0x14ac0f181bd0bad 0x92c0bf41bd8132 0x22c2ec85cf03e7 0x1f407685d1037a) (w 0x14ac2df83170bae 0x22c2eb40998132 0x17642df8317037b 0x3b40bf85d083eb)) (q (w 0xc5c2eb81e30496 0x78e2e781f50b7e 0x14ac04c80510d5d 0x1f42eb405183c6) (w 0x1442df852b062e 0x14604c805100b6 0x2ac2e787c70305 0x1f3c2eb83490bb2)))))) (q (q (q (q (q (w 0x6ac04d405b83d6 0x51408c81588133 0x60e12186728137 0x6ae18682d50615) (w 0x1a820cbc041032d 0xdca0f1c26f079e 0x10ec30887510072 0xe6206836b07ee)) (q (w 0x4f61e0813d06e1 0x4a4308802501e5 0x984086820c804b 0x123427540f3825e) (w 0x1742fb41298286 0x14dc0cd85508287 0x4a609483c28337 0x362036c06d0585))) (q (q (w 0xda206cc18300fe 0x25c0c684110252 0x129c0ef802f01b2 0x2414681bb0372) (w 0x4a6125810b033e 0x60c0ff81010319 0x3ec14f87ae8203 0x41407341b986d6)) (q (w 0x84c0d6815681cf 0x24e04980ba82af 0xe320d6c05b0a55 0x7ae08c83d5028a) (w 0x7d6148881b0519 0x4520fec2430dcd 0x13c008411583aa 0x240cf8114809f)))) (q (q (q (w 0x94404141158216 0x3e00780108107 0x2da041c1050105 0x147a063c18b018e) (w 0x202082c0cb0106 0x47c036c11100da 0x47c072806c8317 0x15bc0c5851881cb)) (q (w 0x3c12c418b8dea 0x83e0078274840b 0xbca109c00f04b5 0x3c1c4421f801e) (w 0x89e0078272844b 0x37a114c00f07b9 0x3c2fa40df801e 0x2460078090845f))) (q (q (w 0x73a11cc00f04fd 0x3c0ab41cf801e 0x55e18a8850801f 0x8b619d822d0bad) (w 0x1f2407142418666 0x42c18a877281c7 0x93e18083468487 0x1462084c1090e71)) (q (w 0x182415f424f849e 0x96e225882684b3 0x1fec11c425f8c02 0x8a611484ae84c3) (w 0xd04263832d01b5 0x108206dc24b067e 0x9a6206860d074e 0x36a139c3050181))))) (q (q (q (q (w 0x17e23182bf00be 0x17a06dc0e30a31 0x17e1a0833f08da 0x18cc1ff869f108d) (w 0x11402f40e383e2 0x36c04a8273007e 0x103417e85e301c6 0x1de42ff8273007a)) (q (w 0x17cc199833b0bae 0x5cc2a780950b72 0x180202fc5c90a6a 0x175a071c05f03f2) (w 0x38c2ff80dd06c6 0x14d42a7805f0c02 0x8e4300405f8666 0xccc2e485ff0482))) (q (q (w 0xccc11685c881c7 0x118c0ec41f980be 0x2420ecc315008a 0x1464088834701ea) (w 0x27c05180a103b2 0x17cc2dc82730176 0x1bd408583150666 0x7e4300853501c6)) (q (w 0xa92048c5c900be 0x1e407ac2bf064e 0x92c2f985b9017e 0xce419a810b062a) (w 0x17c07185e30b92 0x76629a8091012e 0xfe01f825701e9 0xfc28c806700d9)))) (q (q (q (w 0x1bd404881d9007a 0x42c19a83390bc6 0x14d42e485f30b72 0x19e02f80e30496) (w 0x19c036c3d90bad 0x17e02f81f90c02 0xa34033c26f10c1 0x16e42f1825f0492)) (q (w 0x28c04a81730be6 0x14d42e4854f0486 0x2443a185fe8123 0x153c02f85c9062a) (w 0x1f243bc40918a6a 0x2e4011831081c7 0xa3413788610146 0x17c2f985b90c02))) (q (q (w 0x153c04a824902e6 0xa3c29a85c90bc6 0xa32011c0910bae 0x17cc2dc80bb00ee) (w 0x14d408583150bc6 0x42c09940778b92 0x2e608f83468123 0x24629a80910b91)) (q (w 0x203207ac04508d1 0x118c234849f0582 0xc0405c411f808a 0x28c08f818a8173) (w 0xc5433280910176 0x1dc11e82470216 0x172401185b90be6 0xe5c08140778a6a))))))))) (q (q (q (q (q (q (q (q (w 0x16e403b80918272 0x19942f185ed0be6 0x21429a810b062a 0x180203bc5c90bfe) (w 0x8c2ff80770452 0xbf422b836480ef 0x8c2ff80770bae 0x180403381c080ef)) (q (w 0x2ec05185f30b72 0x1724125810b062a 0x19e29a80770bc6 0x2ec05081830835) (w 0x114125810b062a 0x16e42f982b109ae 0x172418a80230316 0x1de29a80770bc6))) (q (q (w 0x19c03b815b0c3d 0xc5408580bb013e 0x592033c5350b92 0x1f241b0407788d2) (w 0x8c081c11305fa 0x1b0a033c0670bae 0x443db81510076 0x42c303803b807a)) (q (w 0xb0208fc5350b92 0x93a099c28d0fca 0x11a4149813303a6 0x17cc2dc811f0146) (w 0x8c085808f012e 0x14d403386010b92 0x37c0eb8518823f 0x127c16081b700e2)))) (q (q (q (w 0x181c051846308d2 0x47c123823d0076 0x23c04b85f30b72 0x172401180670216) (w 0x24201dc5350c02 0xec0858315011e 0x17cc2dc80850bda 0x172430080670bc6)) (q (w 0x5140ab403b8a6a 0x1fd418740858bda 0x25c2f980850123 0x180430483d1011e) (w 0x17c08585c9062a 0xec2ff853500ce 0x28c03b40858082 0x16e405c8519010a))) (q (q (w 0x92c04780970be6 0x180401d85ff0046 0x1de29a80670b92 0xebc16080ef08d1) (w 0x17fc20681c100ee 0x16e418a810b0076 0x178c04780970be6 0x1724300853500ce)) (q (w 0xec08185d68077 0x984011403b8046 0xb3436140778076 0x21401f80be810b) (w 0x17c1e885f30b72 0x178c2e483150216 0x62c03b85ff0496 0xfe011853500ce))))) (q (q (q (q (w 0x16e436182cd04b1 0x16e401f80790be6 0x42c02f83d1012e 0x1dc2ff85c9062a) (w 0x1b1201fc53500ce 0x1bd41a381e90f6e 0x17e01f815b0046 0xfc02f837b0a31)) (q (w 0x1dc2ff85350496 0x8e011803b00da 0x31201dc27901d1 0xfe08780ab103e) (w 0xeb402fc0c90045 0x19c327851880cf 0x153a033c0230156 0xfe0118067007e))) (q (q (w 0x17fa033c12d0f41 0x17c08b84810772 0x146401f85d70046 0xbf4214405f8a9e) (w 0x8c01f85d701a6 0xfc2eb805f0f92 0x172a011c0231022 0x6741ac403f8116)) (q (w 0x1b6029801080bf 0x20203bc07d0045 0x1702040c111009e 0x1dc07685c302fe) (w 0xfe011803f0496 0x242042c31500a1 0xf443ba8097011e 0x24619d87eb064e)))) (q (q (q (w 0xb04234801d0021 0x804311828d075e 0x103404285d10216 0x17bc22c81390496) (w 0x17a4045874f0bba 0x8c03b80ed0b66 0x3dc09b40ab807e 0x28405181928173)) (q (w 0xc5408580910c46 0x37e04580228123 0x2ac03b80910322 0x1ca401f83150216) (w 0xfc18a833b0f0e 0x2463bf85ce807f 0x2ac04881f300ed 0x8c01f80df0872))) (q (q (w 0x3b43cd85f0807f 0xe5c11586028157 0x2ac03b85e70116 0x8c3cd8023007e) (w 0xfc0458536807f 0x22e01187cf0046 0x3b4297817f0a59 0x1f3c011803f0496)) (q (w 0x8e03b80230116 0xe0201fc2c70bdd 0x85a015c37f0056 0x5c30140778282) (w 0x13d439980b48117 0xecc3ec85d28157 0xb041d785ce816b 0x17419480370776)))))) (q (q (q (q (q (w 0x1da4125860d0592 0x1e1c2d740df881a 0xc841b680c681d3 0x7bc1b480b703fa) (w 0x3441378070818f 0x34600b85d880e3 0x3b612981a706dd 0x12d424283550de1)) (q (w 0x40e20683e90642 0x302087c36b0279 0x1ff200fc0bb003e 0x7c000411787fa) (w 0x392000c0bb0182 0xe44161405980b2 0x1a7a072c119028a 0xfa08fc01100da))) (q (q (w 0x59a052c023014a 0xc5c19d810b0ef6 0xaa42e241378046 0xdac38c81b882af) (w 0x1140f8880b02cf 0x12342498001014e 0x127c239846b097e 0x2ec060801f0946)) (q (w 0x8c18c806f02ee 0x1af409940018216 0x11a423880bf0096 0x170407d81b30dae) (w 0x1c40008097011e 0x5c18c85ad0216 0xe542e040018046 0x29401180170002)))) (q (q (q (w 0x1732000c02302ae 0xc400b81e70452 0x16b4011831902ae 0x8c0008045802e) (w 0x8c1cc818e8003 0x12c09c83568097 0x8c18c81570216 0x1c611b85ac8097)) (q (w 0x405280230096 0xa7a000c023008a 0x12fc01587af079a 0xae24d84910946) (w 0xe3c1a184bd09c9 0xfe4209837f05aa 0xf3c137843b087e 0x1bc26b802a808b))) (q (q (w 0xa6439e402b86d6 0x6cc24884bb0586 0x4400e85c10056 0x3d200ec02302ae) (w 0x2ec060801f0142 0x5c00e401f862e 0x5c022401d8046 0x2940008023003a)) (q (w 0x741ca8356803b 0x8a00ec0a50046 0xd5c011402b80e2 0x294015801d0f1a) (w 0xbf40b1835e803b 0xd2400b85cd089a 0x6000801d0046 0x1f9c1e58041035d))))) (q (q (q (q (w 0x8d41ad805f05d2 0x1004085803108b6 0xd4c21985f70b76 0x418c85cb0676) (w 0x17dc09b401d8046 0x42e5801d0b76 0xae08981c6803b 0x17dc2dd80310aa2)) (q (w 0x8c2ec85cb062e 0x128a00ec001003a 0x179428d83e1003e 0xfac037817700b2) (w 0xc42a8810b06ee 0x17dc2dd85cb062e 0xf4c0c440458046 0x6cc24884f302a6))) (q (q (w 0xdac07d83e10e32 0x16ec08580450bca 0x172c18b837707d6 0x8c0528001003a) (w 0xc41ec8550808b 0x17dc2dd80450bb2 0x742e583170c06 0x1792022c0230002)) (q (w 0x1af413881ef02f6 0x7ec0b7404b8bee 0x12c0a781d50012 0x6cc23484b303ea) (w 0x3bc3118093011e 0x100413e810b02b6 0x180c1f585f70b76 0x294022831706ee)))) (q (q (q (w 0x4011801d0b96 0x17641ec819a808b 0x172c3018317008a 0x60118001003a) (w 0x17401b87870b59 0x7601183190002 0x742e181eb0b99 0x28c0848514808b)) (q (w 0x1524094818100b2 0x2402e80dd0b66 0xc64085819f0496 0x1b4009404b8046) (w 0x4c40258119028a 0x7040dd818d06d2 0x240e9810b033e 0x74022805d0496))) (q (q (w 0x1e0c16140138002 0xc642d68036803b 0x31a022c02300ba 0x17041ca836b0e32) (w 0x16b418c81fd064e 0xe540b3404b8046 0x126c25f84910252 0x6ec022804b0946)) (q (w 0x70402e8009033e 0x4c000824b0216 0xda022c0230632 0xc641a98787016a) (w 0xc9c1a840378046 0xce40f0835a8097 0x25c066804a80e3 0x8c18c8071011e))))))) (q (q (q (q (q (q (w 0xffa049c05d0216 0x7f42088093052e 0x6ec0c681ef0306 0x70402e8009033e) (w 0x11401b824b0216 0xa82004c0010026 0xcfc12e83090146 0xebc16040138576)) (q (w 0x15042a383290776 0xb24206805d0056 0xc5c125860d00f6 0x4c19740458046) (w 0x3b425284c109be 0x3dc02e804500de 0x92c306807b0592 0x37a009c023062e))) (q (q (w 0x117a049c023062e 0x24c07687ef05ae 0x1742d7832904da 0x1ec16480f7081a) (w 0x8c18b824b0c1a 0x30401e81948127 0x3fc0e985b30262 0x254343803107e2)) (q (w 0xc5c02e80930026 0x1842de40138046 0x1522030c1d30b66 0x24e015855306ce) (w 0x24c34380610061 0x186011831700ba 0x176a049c05900a9 0x4c03085d103d6)))) (q (q (q (w 0x99a009c0010012 0x9a41b58395022e 0x92c01585410a8e 0x18607c802300ba) (w 0x8c18b824b0c1a 0x1d400140a3812a 0x8c18b82bd067e 0x1fd400387ae8007)) (q (w 0x12441ca8003090a 0x1fc1fe81f1027e 0x3b40ff82030936 0x3e40f1805d00de) (w 0x92c306807b0592 0x1442001c023062e 0x16bc1dd816500b2 0xc04a80a30a8a))) (q (q (w 0x92c306807b0592 0xe011831700ba 0x154c003c2f70585 0x25403ac0410056) (w 0xe5401240a3882e 0xc401482950572 0x28c03780ed00ea 0x8c18b805d082e)) (q (w 0x99c16480ce804b 0x3ec0f780b704ae 0x16402a841b030a 0x15141258097011e) (w 0x4f402e85af0062 0x188418b85cf06d6 0x4c001802506ee 0xa601180010012))))) (q (q (q (q (w 0xa408080930519 0x18842e7836b027a 0x942d780310a8a 0x17400983770006) (w 0x92c0048023062e 0xac2a140038002 0xc07285c28027 0xcb41368038804b)) (q (w 0x1834146810f064a 0x1704011824b072a 0x3fc2e285ad004a 0x16fc00180010026) (w 0xd8a012c0030012 0x942df85cd02c6 0x1702001c0090006 0x400180230f8e))) (q (q (w 0x9618c80508013 0x2e2014c7c70045 0x3b406c406f8496 0x1d4030804480eb) (w 0x1da407b80310592 0x1034014824b0c1a 0xc60118353062e 0x8a022c02b0a8d)) (q (w 0xc602e80310f22 0xc5c03280ed00dd 0xb5c13440618046 0xeec0da80b304ba) (w 0x92c30687690592 0x2540118317081a 0xc018800080cb 0x2d403040318012)))) (q (q (q (w 0x18401b806480c3 0x8c18b80e9016a 0xc00080090062 0x151c07e85128063) (w 0x179c22883d90292 0x401183170052 0xc601880090006 0xc5c2e785b10229)) (q (w 0x4014824b0046 0x17401880090006 0xe29480018002 0x26000811f0a55) (w 0x8c0048313015d 0x14e2004c0030082 0x26000800903d6 0xe40c180d50de1))) (q (q (w 0x429880cb064a 0xc4015851e8063 0x92c3068769077e 0x684206836b027a) (w 0x84429680230002 0xc601180010a56 0x5c01880070a71 0x10400180230a56)) (q (w 0x1e00080090a5e 0x32c12581030c19 0x69401980010a62 0x6841b5840d02fa) (w 0x24297852d0422 0xcec01183130002 0x262018c0070006 0xda420884790036)))))) (q (q (q (q (q (w 0xbc080818d098e 0x1c414680630512 0x14c402c850300aa 0x14b41b5813d06a6) (w 0x414004852f0422 0x68406580830496 0x1c18980010062 0x14b2001c0230006)) (q (w 0x14a40d080030f8e 0x324000c0010046 0x2003c2f50007 0x20442874009845e) (w 0x40048543000e 0x8437482b68013 0x5d4123823d037e 0x7741f1804d0cd2))) (q (q (w 0x6e00181390286 0x46c02b81710189 0x16c2f2801b0a36 0x8c0f38009002e) (w 0x8c0f3802b0002 0xf8c01485128037 0x16c00d80030496 0x2b427b40218002)) (q (w 0xc0148057018a 0x8400d80010236 0xa601480028043 0x6c01480210a8d) (w 0x8c3e380448043 0x6e010801b0006 0x92404186bb0bc9 0xc00080b10196)))) (q (q (q (w 0x24189801b002e 0x86000805b0046 0x1c28d81210389 0x400d8009002e) (w 0x1fa003c0210046 0x1d406a80430de2 0x72430680f7065a 0x179a004c2550006)) (q (w 0x8435d80090662 0xc00d800704aa 0xe6c1ab40078002 0x260018023000e) (w 0x242f281610ad1 0x8c003839b0002 0x98c21740018006 0x98c10540038002))) (q (q (w 0x40c340078002 0xcb40d4807e8013 0x408881ce8037 0x8e00082088043) (w 0x832014c0010415 0x4159402f8002 0xde00082048063 0xb8a01cc00105bd)) (q (w 0x417340558002 0x166000821280af 0x1c0202dc0010939 0x4006405d8002) (w 0x1860008736801b 0x87a031c0010139 0x410340658002 0x1d6000822480df))))) (q (q (q (q (w 0xbe203fc00103ed 0x410c408f8002 0x25600082208127 0xd204bc0010445) (w 0x409740358002 0x276000810c8133 0xe0a000c00101e5 0xfea051c295052e)) (q (w 0x29619d823501ce 0x25402a81470191 0x16403740a780fe 0x411382150282) (w 0x44401d40598132 0x30c032850f00da 0x103404187310a86 0x2641bc80590b96))) (q (q (w 0x29c2948063004a 0x171421985ad0b92 0x1f401dc5bf006a 0x64031852880db) (w 0x1b42df803b0802 0xee00b80928033 0xec29a81d100b1 0x65a036c0190126)) (q (w 0x4b40328141024a 0x5e426582ea80df 0xf340be80330582 0x18143a8826d0766) (w 0x103419d839506d6 0x1bc29640ad8626 0x1d0c06580ad0a8e 0x85a056c3130676)))) (q (q (q (w 0x15240a2805780ae 0xcec3a1841700de 0x85a037c12d0626 0x14bc0a2809900e6) (w 0x14d2037c0ad00de 0x64036806f0192 0x2640a087dc80db 0x29409386f880df)) (q (w 0x1bc03281e701ce 0x1c41f082c50c36 0xfac2f2810b100a 0x26411b833b002e) (w 0x5442fe40a586ee 0x68c01f40ad8132 0xcec0ab8099014a 0x17fc3db8058814b))) (q (q (w 0x640368085014a 0x30c19086f880b3 0x2d439880050c36 0xcec085803301d2) (w 0x1b42068019010a 0x14c39f40a580b2 0x264011804102b2 0x10603281250282)) (q (w 0x2943a1854f0132 0xcec036808500b2 0x51a029c07d0032 0xe0018007078e) (w 0x24c00b80a70a69 0x4d402e40078032 0x1f9c133830906fa 0x1661b5833b0c7e)))))))) (q (q (q (q (q (q (w 0xb1402f83ef098d 0x12ac231405f8216 0x1f9c02c80ab017a 0x14162805f0826) (w 0x3bc3bd872b046a 0x17dc2dd839b0246 0x42c19d85ff0bca 0x1660858042800b)) (q (w 0x17e137826d093d 0x164085815502b9 0x17cc0af805900be 0x164001854e80b3) (w 0x640428005002e 0x51a001c053000e 0x14d404a807f00aa 0x1e00c8313000b))) (q (q (w 0x1cc43e583210969 0x103401981a5088e 0x2d401a80338676 0x1c00280cb0032) (w 0xca002c00300a6 0x1e00c80e9016a 0xce19d817906b1 0xcc2f6814b0021)) (q (w 0x42c1d785b90fb2 0x9ac136840d0bc6 0x21408580070ffe 0xc02980050032) (w 0x161d4808e8007 0x68429a40038006 0x178c1ab85e4800f 0x6406881bc8067)))) (q (q (q (w 0x189a029c0030bb2 0x1bc032854504a2 0x14c01a80990ece 0x16c1ff40558006) (w 0x2840e680ba80b3 0x127c0d6836b00b2 0x173c20683af0246 0x14401a86f10ba6)) (q (w 0xa8202dc0190006 0x3bc05086df0356 0x1b600480d680bf 0xadc02f83ef08d2) (w 0x128c24f84bf00b6 0x154410812301de 0x173c1d780350de2 0x174c2d78051035a))) (q (q (w 0x640018053081a 0x6400285d68033 0x24401940038006 0xa00cc00306a6) (w 0x6c03d405180ce 0xd437882510c1a 0x6412880f70032 0x172a00cc003008a)) (q (w 0xa00dc0030112 0x2b400840138026 0xa34029c26b008b 0xd4009825100ab) (w 0x16e01580028027 0x143c033c29d0585 0x4c02d85430772 0x26a009c0030036))))) (q (q (q (q (w 0x2fc148803d03a6 0x9ac10d809f006a 0x6e04c8145042e 0x1440d080730089) (w 0x14429a403d8026 0x2a4017403d807a 0x77a022c3950476 0x128c2538577003e)) (q (w 0xa4c13684250936 0x7e00c8013051a 0xf8407d836b008a 0x4c18b8395006a) (w 0x10403440458032 0x8dc00d803f008a 0xfe00983170552 0x1fbc24f877b00b1))) (q (q (w 0x28a022c54b0a82 0x944371801f0fe2 0x8740f180fb008a 0x10341d7841706d6) (w 0x6400983170de2 0x16cc02982da803f 0x10400f86a30bd2 0xc5c20b80350036)) (q (w 0x15200fc03f0026 0xd400d80410d46 0x4c18b801f072a 0x26401f84170032) (w 0x1edc018401b807a 0x4a00dc01b0132 0x19940d8401f8076 0x79c29d823f01d6)))) (q (q (q (w 0xa3408e82910056 0xd407782370552 0x384160403b862e 0xac0f380430a76) (w 0x8dc15480030076 0x48c00f831701de 0xee0098019006a 0xe9425f805f08d1)) (q (w 0x16c0f3853b01e2 0x3bc11b82a90076 0xd4091801f062e 0xa7432c401f8026) (w 0xac28f83b90a06 0x25401dc01f0006 0x1e8401d403d8036 0xee00d8003007a))) (q (q (w 0x3c4005805d0f61 0x944177853b0dc6 0x48c18b80ef082e 0x87401580448017) (w 0x103400c800306d6 0x118a01ec013062e 0xadc260805f00da 0xc5c07784a5093e)) (q (w 0xf4015854b0a82 0xd409186f10016 0xe6c20683af0006 0x7c01d80130032) (w 0xee406d400b8036 0xac2a780e30bfe 0x2c001801b05fa 0x4aa001c0030efe)))))) (q (q (q (q (q (w 0x20a005c00303da 0xce43a140138626 0x66410782168033 0x2642e585cd0002) (w 0x26401840018006 0x60008017100a 0x6e04c827b00ed 0xc04c80270045)) (q (w 0x440a88056803f 0x105c00f801b00ca 0xba000c0990002 0xb4107809d001e) (w 0x440a8821b042e 0xc00086010132 0xc30985da8003 0x603e8000801f))) (q (q (w 0xc29c802700fd 0x6e01c85288023 0x198a00fc0390021 0x8ec0c68029037e) (w 0x77402683e30462 0x82011c0030002 0x140c010c301009e 0x111c009851f0046)) (q (w 0x14c4003839b006a 0x6c00f85350a5a 0x400880cb035a 0xa3c0084007800a) (w 0xc040404007800e 0xdc28e806b03ca 0x111c2a980290046 0x5c30180130216)))) (q (q (q (w 0x16f42fd839b00c6 0x4600080030bce 0x1c00880050c01 0x1472002c003004e) (w 0xac2a983b900ce 0x400185cd0116 0x180404b800e8023 0xc00285db0022)) (q (w 0x7742bd8060800b 0x3e00085551032 0x46000810708c9 0xe6c00780210a35) (w 0x42c07784010066 0x4031801701a6 0xc1c0e184a28027 0x11c3e5870708d2))) (q (q (w 0x2422280c10096 0x3bc1cc824d00e2 0x18c050810b088e 0xe7c00e40098002) (w 0x3c01085148037 0x534004801b0ad2 0x42c077809f055e 0x1400980d300c6)) (q (w 0xd7200ec001000e 0x1214025801f8ac2 0xf841ff8411094a 0xe6c2d2844706d6) (w 0xc9c00f40278002 0x16941cd80271002 0x1d436e401f8002 0x1b7c0d5801f0a26))))) (q (q (q (q (w 0x206400a800d010e 0x4c00e82dd0176 0x18c08580ef000a 0x4e00080d3000e) (w 0x9f4336816b0a19 0x111c04f80230586 0x16c411b830d0736 0x34c00982950b6a)) (q (w 0x1c0858063000a 0xf8400540138002 0x17ba005c0010736 0x13ec0a6800b0036) (w 0x14ec04f80790816 0xcc00380630216 0x6e00180010802 0xe6c00581690dd1))) (q (q (w 0x15dc27c82650002 0x6c05d80bf011a 0x10042a880330a76 0x5c08580ef000a) (w 0x1c012801300c6 0xbb4161400b8002 0x72c0a680090a92 0x3c2828005013e)) (q (w 0x42c07785470736 0x1c03180830026 0x7a004c0030002 0x3404386df0356) (w 0x2405d82a7002a 0x3bc00580830a8e 0x9400980630216 0x1d12004c001000e)))) (q (q (w 0xcac122868705fe 0x16d411b8541088e 0x18c08580130012 0x40018007004a) (w 0x4433a80608013 0x84288883303ba 0x3bc2d7800501a6 0x16fc01a85cf1042)) (w 0x400380250012 0x17 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,40),(1,127),(2,254),(3,24),(4,15033376865),(5,15033671801),(12,4612122915975593582621),(16,17114046609),(26,33),(48,2435096331165020241924),(49,53332085645337),(66,123151275712537),(104,1008874494372872279),(119,3247018792682598375431),(198,4649056922773817245740),(237,140202765910112),(301,140204713115768),(327,2089185),(338,563005484933161020),(343,17114120342),(366,4612122917624928198688),(476,68722228437009),(503,8052334516393199116736534071681042),(547,68722496970784),(611,14610298737421724516418),(665,8389492795),(682,3579064689608527872017),(835,68722698199065),(900,1148547662855405744),(930,68723637747741),(973,2089209),(1036,3579064689608527888401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x1c242e8836b07fd 0x10441198533077a 0x7542888301031a 0x1d1434383b903a6) (w 0xd4223800b0a8a 0x173c2e985bf01a2 0xc00280070012 0x96c2ff40038002)) (q (w 0x5340b640098f36 0x27c03082af0276 0x178c07788190aaa 0x146402480d30b72) (w 0x774000879b0042 0x18c08580210a32 0x4002879b000e 0x6415284c68017))) (q (q (w 0xfbc12882dd0656 0x16e42f980a1001b 0x42c3cd80630bc6 0x234006400f8002) (w 0x16e42f9800f0176 0x1e6c08580630bc6 0x1e6c005854f0002 0x2140028009000e)) (q (w 0x4001800700c6 0x6002800303b6 0x828f0009 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h91 h96 h100 h106 h108 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R (R (R (R u106 (R Z2166 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2169 u74 74) 106) u108 108) u110 110) u122 122)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u41 := (R u105 Z2064 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z3052,Z4166⟩,⟨Z404,(R u32 Z1608 32),Z3425,Z404⟩,⟨Z790,(R u120 (R u100 Z2056 100) 120),Z3868,Z790⟩,⟨Z1036,(R (R Z2616 u59 59) u179 179),Z4016,Z1036⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1423 91),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z91 1)⟩,⟨Z516,(R Z1788 u36 36),Z3522,Z516⟩,⟨Z821,Z2332,Z3921,Z821⟩,⟨(R u21 Z1078 21),(R u120 Z2680 120),Z4043,(R u21 Z1078 21)⟩⟩,⟨⟨Z147,(R u32 Z1504 32),(R (R Z3258 u123 123) u125 125),Z147⟩,⟨(R (R Z591 u28 28) u140 140),(R u101 Z1896 101),Z3651,(R (R Z591 u28 28) u140 140)⟩,⟨Z904,Z2399,Z3947,Z904⟩,⟨(R u21 Z1142 21),Z2771,(R (R Z4125 u107 107) u114 114),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1544,Z3319,(R Z270 u5 5)⟩,⟨(R (R Z722 u74 74) u110 110),(R u101 Z1988 101),Z3750,(R (R Z722 u74 74) u110 110)⟩,⟨(R u91 Z982 91),(R (R Z2483 u108 108) u110 110),(R Z3997 u107 107),(R u91 Z982 91)⟩,⟨Z1214,Z2850,(R Z4143 u114 114),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z15 1)⟩,⟨(R u1 Z420 1),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z3488,(R u1 Z420 1)⟩,⟨Z795,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3900,Z795⟩,⟨Z1040,Z2630,Z4025,Z1040⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1430 91),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z103 1)⟩,⟨(R u79 Z543 79),(R u100 (R u98 Z1845 98) 100),Z3551,(R u79 Z543 79)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2344,(R Z3930 u107 107),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2690 100) 120),Z4048,(R u21 Z1085 21)⟩⟩,⟨⟨Z158,(R u32 Z1512 32),(R (R Z3263 u123 123) u125 125),Z158⟩,⟨(R (R Z615 u74 74) u108 108),(R u37 Z1913 37),Z3666,(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z933 u66 66) u114 114),Z2416,Z3954,(R (R Z933 u66 66) u114 114)⟩,⟨(R u85 Z1166 85),(R (R Z2804 u102 102) u114 114),(R Z4130 u107 107),(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1550 u96 96),Z3325,(R u79 Z331 79)⟩,⟨(R u79 Z753 79),Z2011,Z3810,(R u79 Z753 79)⟩,⟨Z992,(R (R Z2487 u108 108) u110 110),(R Z4001 u114 114),Z992⟩,⟨(R u120 Z1224 120),(R u120 Z2903 120),Z4148,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u91 Z1375 91),(R u57 Z3112 57),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z465,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3500,Z465⟩,⟨(R u79 Z805 79),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3909,(R u79 Z805 79)⟩,⟨(R u85 Z1061 85),(R Z2645 u123 123),Z4029,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R (R Z3210 u110 110) u122 122),(R u65 Z118 65)⟩,⟨Z565,(R (R u100 Z1869 100) u108 108),Z3602,Z565⟩,⟨Z883,(R Z2354 u42 42),Z3934,Z883⟩,⟨(R u85 Z1107 85),(R u37 (R u21 Z2710 21) 37),(R Z4087 u114 114),(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1516 32),(R u120 Z3298 120),(R u100 Z176 100)⟩,⟨(R u79 Z647 79),(R u37 Z1960 37),Z3690,(R u79 Z647 79)⟩,⟨Z946,(R (R Z2429 u107 107) u109 109),Z3959,Z946⟩,⟨Z1180,(R Z2829 u56 56),Z4134,Z1180⟩⟩,⟨⟨Z353,(R (R Z1579 u15 15) u27 27),Z3352,Z353⟩,⟨(R u79 Z771 79),(R u100 Z2042 100),Z3817,(R u79 Z771 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2563 u58 58) u178 178),Z4006,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u120 Z2908 120),Z4153,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z3166,(R u1 Z40 1)⟩,⟨Z476,Z1765,Z3506,Z476⟩,⟨(R u79 Z812 79),Z2242,Z3915,(R u79 Z812 79)⟩,⟨(R u85 Z1073 85),Z2656,Z4036,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u89 89) u125 125),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z130 65)⟩,⟨(R (R Z586 u28 28) u140 140),(R u37 Z1878 37),Z3613,(R (R Z586 u28 28) u140 140)⟩,⟨Z898,Z2387,Z3939,Z898⟩,⟨(R u21 Z1130 21),(R u101 (R u85 Z2736 85) 101),Z4097,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1532,(R u120 Z3307 120),(R u100 Z186 100)⟩,⟨(R Z692 u142 142),(R u37 Z1971 37),Z3742,(R Z692 u142 142)⟩,⟨(R u91 Z970 91),(R (R Z2458 u64 64) u176 176),Z3983,(R u91 Z970 91)⟩,⟨(R u32 Z1193 32),(R u120 Z2839 120),Z4139,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z379 u136 136),(R u91 (R u79 Z1596 79) 91),Z3415,(R Z379 u136 136)⟩,⟨(R u79 Z775 79),Z2046,Z3824,(R u79 Z775 79)⟩,⟨Z1021,Z2600,Z4012,Z1021⟩,⟨Z1296,(R u57 Z2923 57),Z4159,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4167⟩,⟨Z405,(R u32 Z1609 32),Z3427,Z405⟩,⟨(R u32 Z791 32),(R u120 Z2057 120),Z3895,(R u32 Z791 32)⟩,⟨Z1037,(R (R Z2618 u59 59) u179 179),Z4017,Z1037⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1424 91),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z92 1)⟩,⟨Z521,(R u100 Z1797 100),Z3524,Z521⟩,⟨Z830,Z2333,Z3922,Z830⟩,⟨(R u21 Z1080 21),(R u100 Z2681 100),Z4044,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,Z1507,(R (R Z3259 u123 123) u125 125),Z149⟩,⟨(R Z612 u74 74),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u109 109),Z3661,(R Z612 u74 74)⟩,⟨Z906,(R Z2404 u15 15),(R Z3951 u107 107),Z906⟩,⟨(R u21 Z1144 21),(R Z2776 u56 56),(R Z4126 u107 107),(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1545,Z3321,Z287⟩,⟨(R (R Z723 u74 74) u110 110),(R u101 Z1995 101),Z3752,(R (R Z723 u74 74) u110 110)⟩,⟨Z985,(R (R Z2484 u108 108) u110 110),(R Z3998 u107 107),Z985⟩,⟨(R u120 Z1215 120),(R u120 Z2887 120),(R Z4145 u114 114),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R Z3104 u108 108) u122 122),(R u1 Z16 1)⟩,⟨(R (R Z429 u41 41) u137 137),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3489,(R (R Z429 u41 41) u137 137)⟩,⟨(R u32 Z796 32),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3901,(R u32 Z796 32)⟩,⟨(R u21 Z1046 21),(R (R Z2641 u113 113) u123 123),(R Z4026 u114 114),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1435,(R (R Z3206 u122 122) u125 125),(R u1 Z104 1)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u100 (R u98 Z1847 98) 100),Z3557,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2345,Z3931,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1103 85),(R u120 (R u100 Z2692 100) 120),Z4049,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1513 32),(R u120 Z3292 120),(R Z164 u36 36)⟩,⟨(R Z616 u108 108),(R u37 Z1914 37),Z3668,(R Z616 u108 108)⟩,⟨(R (R Z934 u66 66) u114 114),(R u79 Z2417 79),Z3955,(R (R Z934 u66 66) u114 114)⟩,⟨(R u85 Z1167 85),Z2806,(R Z4131 u107 107),(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1553,Z3326,(R u79 Z334 79)⟩,⟨(R u79 Z754 79),Z2020,Z3813,(R u79 Z754 79)⟩,⟨Z1001,(R u57 Z2490 57),(R Z4002 u114 114),Z1001⟩,⟨(R u120 Z1227 120),(R u120 Z2904 120),Z4149,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u91 Z1384 91),(R u57 Z3117 57),(R u1 Z36 1)⟩,⟨Z470,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3501,Z470⟩,⟨(R u79 Z807 79),Z2229,(R Z3910 u114 114),(R u79 Z807 79)⟩,⟨(R u85 Z1064 85),Z2647,Z4031,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1458 21),Z3211,(R u65 Z125 65)⟩,⟨Z566,(R u37 Z1873 37),Z3608,Z566⟩,⟨Z894,Z2382,Z3935,Z894⟩,⟨(R u85 Z1108 85),(R u37 (R u21 Z2716 21) 37),Z4089,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1518,(R u120 Z3301 120),(R u100 Z177 100)⟩,⟨Z671,(R u37 Z1961 37),Z3691,Z671⟩,⟨(R Z957 u27 27),Z2435,Z3960,(R Z957 u27 27)⟩,⟨Z1182,(R Z2830 u56 56),Z4135,Z1182⟩⟩,⟨⟨Z365,(R u91 (R u79 Z1591 79) 91),Z3357,Z365⟩,⟨(R u79 Z772 79),(R u120 (R u100 Z2043 100) 120),Z3820,(R u79 Z772 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2565 u34 34) u58 58) u178 178),Z4007,(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1256 u27 27),(R u120 Z2909 120),Z4156,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z3168,(R u1 Z43 1)⟩,⟨(R Z481 u42 42),Z1782,Z3517,(R Z481 u42 42)⟩,⟨Z814,(R u37 Z2278 37),Z3916,Z814⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2662,(R Z4040 u107 107),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z139,Z1500,(R (R (R Z3233 u59 59) u64 64) u191 191),Z139⟩,⟨(R (R Z588 u28 28) u140 140),(R u37 Z1879 37),Z3644,(R (R Z588 u28 28) u140 140)⟩,⟨Z899,Z2388,Z3942,Z899⟩,⟨(R u21 Z1131 21),(R u101 (R u85 Z2742 85) 101),Z4099,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1533,(R Z3313 u96 96),(R u100 Z187 100)⟩,⟨(R Z697 u142 142),(R u37 Z1972 37),Z3746,(R Z697 u142 142)⟩,⟨(R u91 Z971 91),(R (R Z2460 u64 64) u176 176),Z3984,(R u91 Z971 91)⟩,⟨(R u32 Z1196 32),(R u120 Z2840 120),Z4140,(R u32 Z1196 32)⟩⟩,⟨⟨Z385,(R u91 Z1597 91),Z3417,Z385⟩,⟨Z777,(R u120 Z2047 120),Z3825,Z777⟩,⟨Z1022,Z2606,Z4013,Z1022⟩,⟨Z1305,(R u57 Z2925 57),Z4160,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1336 u89 89) u122 122),(R (R Z3100 u122 122) u123 123),(R u1 Z10 1)⟩,⟨(R u1 Z408 1),(R u32 Z1614 32),Z3428,(R u1 Z408 1)⟩,⟨(R u32 Z793 32),Z2177,Z3896,(R u32 Z793 32)⟩,⟨Z1038,(R (R Z2619 u59 59) u179 179),Z4020,Z1038⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1428 91),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z100 1)⟩,⟨(R (R Z533 u15 15) u27 27),(R u100 Z1798 100),Z3525,(R (R Z533 u15 15) u27 27)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2339,Z3923,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),Z2682,Z4045,(R u21 Z1081 21)⟩⟩,⟨⟨Z152,Z1510,(R (R Z3260 u123 123) u125 125),Z152⟩,⟨(R (R Z613 u74 74) u108 108),(R u37 Z1907 37),Z3663,(R (R Z613 u74 74) u108 108)⟩,⟨Z920,(R Z2406 u15 15),Z3952,Z920⟩,⟨(R u85 Z1156 85),(R Z2777 u56 56),(R Z4127 u107 107),(R u85 Z1156 85)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1546,Z3322,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R u79 Z751 79),(R u101 Z1998 101),Z3753,(R u79 Z751 79)⟩,⟨Z989,(R Z2485 u110 110),Z3999,Z989⟩,⟨(R u120 Z1218 120),(R u120 Z2890 120),(R Z4146 u114 114),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1340 u74 74) u122 122),(R u57 Z3106 57),(R (R u1 Z18 1) u5 5)⟩,⟨Z460,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3491,Z460⟩,⟨(R u32 Z797 32),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3904,(R u32 Z797 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2642 u113 113) u123 123),Z4027,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1436,(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z116 65)⟩,⟨(R u91 Z546 91),(R u100 (R u98 Z1848 98) 100),Z3560,(R u91 Z546 91)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2349,(R Z3932 u114 114),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),(R u100 Z2693 100),(R Z4083 u107 107),(R u85 Z1104 85)⟩⟩,⟨⟨Z172,(R u32 Z1514 32),Z3293,Z172⟩,⟨(R (R Z617 u74 74) u108 108),Z1958,Z3670,(R (R Z617 u74 74) u108 108)⟩,⟨Z936,(R u79 Z2418 79),Z3956,Z936⟩,⟨(R u85 Z1168 85),Z2823,(R Z4132 u107 107),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1557 32),Z3327,(R u79 Z335 79)⟩,⟨(R u79 Z757 79),Z2026,Z3814,(R u79 Z757 79)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2548,Z4004,(R (R Z1010 u28 28) u148 148)⟩,⟨(R Z1229 u96 96),(R u120 Z2906 120),Z4151,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 (R Z1388 u89 89) 91),(R u57 Z3118 57),(R u1 Z37 1)⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),Z3503,Z471⟩,⟨(R u79 Z808 79),Z2230,Z3911,(R u79 Z808 79)⟩,⟨(R u85 Z1068 85),Z2649,Z4032,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1461 21),Z3227,(R u65 Z126 65)⟩,⟨Z567,(R u37 Z1875 37),Z3610,Z567⟩,⟨Z896,Z2383,Z3937,Z896⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2719 21) 37),Z4091,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,Z1519,Z3302,Z184⟩,⟨Z684,(R u37 Z1969 37),Z3692,Z684⟩,⟨(R Z962 u27 27),Z2439,Z3981,(R Z962 u27 27)⟩,⟨(R u32 Z1187 32),(R u120 Z2837 120),Z4136,(R u32 Z1187 32)⟩⟩,⟨⟨Z372,(R u91 Z1592 91),Z3375,Z372⟩,⟨(R u79 Z773 79),(R u100 Z2044 100),Z3821,(R u79 Z773 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2567 u34 34) u58 58) u178 178),Z4008,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1288,(R u120 Z2910 120),Z4157,Z1288⟩⟩⟩,⟨⟨⟨Z88,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3178,Z88⟩,⟨(R Z484 u42 42),Z1785,Z3519,(R Z484 u42 42)⟩,⟨Z816,(R u37 Z2284 37),Z3917,Z816⟩,⟨Z1076,(R u120 Z2678 120),Z4041,Z1076⟩⟩,⟨⟨Z141,(R u32 Z1501 32),(R (R (R Z3234 u59 59) u64 64) u191 191),Z141⟩,⟨(R (R Z589 u28 28) u140 140),(R u37 Z1882 37),Z3645,(R (R Z589 u28 28) u140 140)⟩,⟨Z901,Z2390,Z3943,Z901⟩,⟨(R u21 Z1133 21),Z2753,Z4101,(R u21 Z1133 21)⟩⟩,⟨⟨Z258,Z1536,Z3317,Z258⟩,⟨Z705,(R Z1983 u167 167),Z3747,Z705⟩,⟨Z972,(R (R Z2461 u64 64) u176 176),Z3989,Z972⟩,⟨(R u32 Z1199 32),(R u120 Z2841 120),(R Z4141 u114 114),(R u32 Z1199 32)⟩⟩,⟨⟨Z401,(R u91 (R u79 Z1598 79) 91),Z3422,Z401⟩,⟨Z788,(R u120 (R u100 Z2054 100) 120),Z3854,Z788⟩,⟨Z1029,Z2613,Z4014,Z1029⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2927 57),Z4161,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z11 1)⟩,⟨(R u1 Z414 1),(R u32 Z1620 32),Z3447,(R u1 Z414 1)⟩,⟨(R u32 Z794 32),Z2188,Z3899,(R u32 Z794 32)⟩,⟨Z1039,Z2627,(R Z4024 u107 107),Z1039⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1429 91),Z3199,(R u1 Z102 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1801 100),Z3546,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2343,Z3926,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1083 21),(R u100 Z2683 100),Z4047,(R u21 Z1083 21)⟩⟩,⟨⟨Z155,(R u32 Z1511 32),(R Z3261 u125 125),Z155⟩,⟨(R (R Z614 u74 74) u108 108),(R u37 Z1908 37),Z3665,(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z932 u66 66) u114 114),(R Z2408 u15 15),(R Z3953 u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u85 Z1157 85),(R u120 Z2794 120),(R Z4128 u107 107),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R Z1548 u96 96),Z3323,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u79 Z752 79),Z2009,Z3756,(R u79 Z752 79)⟩,⟨Z990,(R Z2486 u108 108),Z4000,Z990⟩,⟨(R u120 Z1221 120),(R u120 Z2896 120),(R Z4147 u114 114),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1373 91),(R u57 Z3111 57),(R u65 Z26 65)⟩,⟨Z462,(R (R (R u32 Z1630 32) u64 64) u160 160),Z3495,Z462⟩,⟨(R u79 Z804 79),(R (R Z2195 u59 59) u171 171),(R Z3908 u107 107),(R u79 Z804 79)⟩,⟨(R u85 Z1060 85),(R (R Z2644 u113 113) u123 123),Z4028,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1446 u96 96),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z117 65)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 (R u98 Z1857 98) 100),Z3598,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2351 u42 42),Z3933,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),Z2700,Z4085,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1515 32),(R u120 Z3295 120),(R u100 Z174 100)⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1959 37),Z3689,(R (R Z644 u5 5) u15 15)⟩,⟨Z943,(R u79 Z2428 79),Z3958,Z943⟩,⟨(R u85 Z1170 85),Z2824,(R Z4133 u114 114),(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1562 32),Z3328,(R u79 Z344 79)⟩,⟨(R u79 Z760 79),(R (R Z2034 u36 36) u56 56),Z3816,(R u79 Z760 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2562 u34 34) u58 58) u178 178),Z4005,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u120 Z2907 120),Z4152,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z3158,(R u1 Z38 1)⟩,⟨Z473,(R u37 (R u1 Z1678 1) 37),Z3505,Z473⟩,⟨(R u79 Z810 79),Z2233,Z3913,(R u79 Z810 79)⟩,⟨(R u85 Z1069 85),Z2651,Z4033,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z3231,(R u65 Z128 65)⟩,⟨Z570,(R u37 Z1876 37),Z3611,Z570⟩,⟨Z897,Z2385,Z3938,Z897⟩,⟨Z1129,(R u37 (R u21 Z2720 21) 37),Z4092,Z1129⟩⟩,⟨⟨(R u100 Z185 100),Z1525,(R u120 Z3304 120),(R u100 Z185 100)⟩,⟨Z690,(R u37 Z1970 37),Z3694,Z690⟩,⟨(R u91 Z967 91),(R (R Z2456 u64 64) u176 176),Z3982,(R u91 Z967 91)⟩,⟨(R u32 Z1190 32),(R u120 Z2838 120),Z4138,(R u32 Z1190 32)⟩⟩,⟨⟨(R Z378 u136 136),(R u79 Z1595 79),Z3412,(R Z378 u136 136)⟩,⟨(R u79 Z774 79),(R u120 Z2045 120),Z3823,(R u79 Z774 79)⟩,⟨Z1020,Z2594,Z4011,Z1020⟩,⟨Z1293,(R u120 Z2911 120),Z4158,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u91 Z1422 91),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z90 1)⟩,⟨Z512,(R Z1787 u36 36),Z3521,Z512⟩,⟨Z818,(R u37 Z2285 37),Z3918,Z818⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2679 100) 120),(R Z4042 u114 114),(R u21 Z1077 21)⟩⟩,⟨⟨Z146,(R u32 Z1503 32),(R (R (R Z3236 u59 59) u64 64) u191 191),Z146⟩,⟨(R (R Z590 u28 28) u140 140),(R u37 (R Z1888 u5 5) 37),Z3649,(R (R Z590 u28 28) u140 140)⟩,⟨Z903,Z2394,Z3944,Z903⟩,⟨(R u21 Z1140 21),Z2770,(R Z4124 u107 107),(R u21 Z1140 21)⟩⟩,⟨⟨Z262,Z1543,Z3318,Z262⟩,⟨(R (R Z720 u74 74) u110 110),(R u101 Z1986 101),Z3749,(R (R Z720 u74 74) u110 110)⟩,⟨(R u91 Z980 91),(R (R Z2482 u108 108) u110 110),Z3991,(R u91 Z980 91)⟩,⟨(R Z1205 u56 56),Z2849,(R Z4142 u114 114),(R Z1205 u56 56)⟩⟩,⟨⟨Z403,(R u79 Z1599 79),Z3424,Z403⟩,⟨(R u32 Z789 32),(R u100 Z2055 100),Z3866,(R u32 Z789 32)⟩,⟨Z1033,(R (R Z2615 u59 59) u179 179),Z4015,Z1033⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4165,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
