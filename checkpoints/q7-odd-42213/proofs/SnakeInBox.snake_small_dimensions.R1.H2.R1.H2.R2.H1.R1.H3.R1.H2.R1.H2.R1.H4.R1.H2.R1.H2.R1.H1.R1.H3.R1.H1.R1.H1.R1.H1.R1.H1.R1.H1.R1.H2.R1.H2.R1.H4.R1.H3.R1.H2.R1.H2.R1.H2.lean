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
private def s2727957 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 15101206673) (lf 69827243532351)) (node (lf 6198790635083801870468) (lf 29140413874196) (lf 53332690001999) (lf 3178821)) (node (lf 101715094462601) (lf 1135011022429847708) (lf 136904835916005) (lf 10201423896)) (node (lf 29139809902597) (lf 127556637982856) (lf 1071986469257216176) (lf 12080472116))) (node (node (lf 873787397950718084) (lf 11879686285) (lf 52232775721031) (lf 17249067257)) (node (lf 6493974569610265067656) (lf 1107986675349635222) (lf 14967070935) (lf 3211601)) (node (lf 270233571774595084) (lf 4094042145) (lf 16712016041) (lf 15771861020)) (node (lf 125906229436549) (lf 1925327) (lf 2056403) (lf 1925315))) (node (node (lf 2617434119) (lf 12819243183) (lf 66526963769431) (lf 3178761)) (node (lf 29138736029701) (lf 8254906427) (lf 15504023779) (lf 3309935)) (node (lf 1318945) (lf 1459208065340948484) (lf 16980484325) (lf 15301640227)) (node (lf 15503515783) (lf 7449747535) (lf 2039929) (lf 126458870415456))) (node (node (lf 22541666230281) (lf 11879653521) (lf 1794205) (lf 3244331)) (node (lf 118207768879239) (lf 8389107765) (lf 495453140528414758) (lf 126453501706256)) (node (lf 88521223381137) (lf 13893165191) (lf 17114718383) (lf 13087604776)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 17114816699) (lf 139653412798566)))) (node (node (node (lf 286727) (lf 1532067) (lf 6107619411) (lf 69827176415294)) (node (lf 112710479126669) (lf 103366442524850) (lf 69825364418639) (lf 3342661)) (node (lf 101165808427158) (lf 8523341871) (lf 1908967) (lf 139648178307096)) (node (lf 55528894275589) (lf 745549) (lf 1007715) (lf 139650057355316))) (node (node (lf 4630585349) (lf 15906218149) (lf 423386749323591750) (lf 17249050849)) (node (lf 7674638256168252833928) (lf 12416622745) (lf 17114587351) (lf 3342673)) (node (lf 846764701413228684) (lf 4161142816) (lf 893035) (lf 11274616867)) (node (lf 8412526040113556504708) (lf 1679437) (lf 1728691) (lf 16913031292))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 1549291054346977304) (lf 3277077)) (node (lf 1237015) (lf 16845889723) (lf 486445941139456036) (lf 3219847)) (node (lf 2214830097) (lf 1876165) (lf 15906480301) (lf 876579)) (node (lf 22542605918217) (lf 7449862223) (lf 136905708339384) (lf 138553498501216))) (node (node (lf 92919001325703) (lf 3557187603) (lf 1843357) (lf 3178801)) (node (lf 14429642899) (lf 68723570810925) (lf 128108608413863) (lf 139647641436176)) (node (lf 1335331) (lf 127008023109831) (lf 140203773255855) (lf 126455112319016)) (node (lf 6789194545579406164104) (lf 15101206735) (lf 68727732019261) (lf 16913358972)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 1794259) (lf 9445881521099734106334)) (node (lf 13892722831) (lf 12416606375) (lf 15101321435) (lf 3293511)) (node (lf 10537361555) (lf 17114325179) (lf 15638257833) (lf 98966515908636)) (node (lf 95119098552453) (lf 876623) (lf 811059) (lf 15033983072))) (node (node (lf 11074084997) (lf 1433647) (lf 423386199232135190) (lf 3187075)) (node (lf 3422740499) (lf 16711622809) (lf 53332622901328) (lf 3318163)) (node (lf 12819030159) (lf 581699) (lf 1941739) (lf 548899)) (node (lf 10846892702916925472774) (lf 7315497029) (lf 16712130775) (lf 125358687682646))) (node (node (lf 13355901063) (lf 3288703017) (lf 2056411) (lf 3178789)) (node (lf 1252047976952643590) (lf 1548349) (lf 1062977070778040516) (lf 10939924496)) (node (lf 6509830169) (lf 15369543813) (lf 69826438291535) (lf 16643981347)) (node (lf 468396903785332744) (lf 14966989007) (lf 8389615707) (lf 15772450916))) (node (node (lf 9731907717) (lf 12550840499) (lf 2072781) (lf 3227955)) (node (lf 14429642887) (lf 139100906021045) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 811043) (lf 15637995717) (lf 17248936169) (lf 138549740404776)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 8389492796) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 14698569875) (lf 9445881518900173848766)) (node (lf 88520417992845) (lf 12819161239) (lf 140202833862863) (lf 3244363)) (node (lf 14698111123) (lf 17114325167) (lf 16712016101) (lf 123155772080156)) (node (lf 125905424130181) (lf 1679555) (lf 2023651) (lf 15436636262))) (node (node (lf 882795696314450053) (lf 4228243495) (lf 1108007568553951382) (lf 3260675)) (node (lf 29138736029715) (lf 1116994424494424216) (lf 53332220182560) (lf 3342701)) (node (lf 999903581619568790) (lf 1630403) (lf 1941613) (lf 14362001443)) (node (lf 11342766215) (lf 1679501) (lf 2089207) (lf 136353804124246))) (node (node (lf 13745036271623) (lf 11879702697) (lf 1843419) (lf 3309863)) (node (lf 10268893319) (lf 68723570860085) (lf 1062977070777794724) (lf 13087408144)) (node (lf 15100813469) (lf 12027664488512300269574) (lf 17114718439) (lf 17046683683)) (node (lf 101716168335525) (lf 13893165199) (lf 17114833147) (lf 15435915366))) (node (node (lf 92919001391241) (lf 1482805) (lf 1135030266031079580) (lf 3277117)) (node (lf 396334361072549908) (lf 139100905971869) (lf 57731273498665) (lf 117657945423896)) (node (lf 1859747) (lf 15637979273) (lf 17248886961) (lf 117659824472116)) (node (lf 876603) (lf 15101206733) (lf 17249050813) (lf 876603))))) (node (node (node (node (lf 155653) (lf 1925293) (lf 1712273) (lf 69826438225983)) (node (lf 42333143965709) (lf 32988905898004) (lf 69825498701911) (lf 3195205)) (node (lf 101715631349897) (lf 1135011022027194524) (lf 15638257893) (lf 15771828248)) (node (lf 55528894308389) (lf 127557309087880) (lf 1153052362329948336) (lf 15772057652))) (node (node (lf 1089541) (lf 15906250925) (lf 52232775720983) (lf 17249067233)) (node (lf 7674566190327676371080) (lf 1107989974287171734) (lf 17114587355) (lf 3244369)) (node (lf 10537361549) (lf 34088887386144) (lf 1908905) (lf 136349911810076)) (node (lf 6641602578041397330052) (lf 1794243) (lf 2056371) (lf 16643981379))) (node (node (lf 4764917767) (lf 12819226791) (lf 53332287348761) (lf 3326217)) (node (lf 29139004465157) (lf 12819341499) (lf 8634112179769926238370) (lf 3342703)) (node (lf 18143888220177) (lf 1679557) (lf 15906676941) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 140754200477928) (lf 15033262176))) (node (node (lf 9739988966106397196292) (lf 797232803100295312) (lf 16980336797) (lf 3260715)) (node (lf 14429659287) (lf 4094009373) (lf 468430992672604198) (lf 15771762704)) (node (lf 123705863938201) (lf 15503909063) (lf 16040714415) (lf 117659019165736)) (node (lf 101716168319113) (lf 1712209) (lf 16846119099) (lf 16643981419)))) (node (node (node (lf 548883) (lf 1925307) (lf 5839151123) (lf 69826371108926)) (node (lf 918828892453707908) (lf 101167217918116) (lf 12913288357382577635406) (lf 3162439)) (node (lf 101165338640520) (lf 1432213954964701230) (lf 15638257833) (lf 10469269532)) (node (lf 88253503491431971867082756) (lf 876621) (lf 1007699) (lf 14362001475))) (node (node (lf 2483200005) (lf 12684992653) (lf 423386749323591702) (lf 17249018081)) (node (lf 1204243) (lf 16711622837) (lf 17114587343) (lf 3195219)) (node (lf 12819112091) (lf 4026925088) (lf 909419) (lf 11275624488)) (node (lf 1368103) (lf 5436448837) (lf 1126035161941164210) (lf 17046683715))) (node (node (lf 13355786375) (lf 1450033) (lf 8255168603) (lf 3326229)) (node (lf 47830433718291) (lf 12550824091) (lf 468429893160960036) (lf 83572547584016)) (node (lf 6509830173) (lf 1613957) (lf 139104127590573) (lf 1925155)) (node (lf 26940786647049) (lf 7449731087) (lf 140754200363192) (lf 139653010145376))) (node (node (lf 10268778631) (lf 3959840787) (lf 16980385997) (lf 3211569)) (node (lf 1237127) (lf 68723570810909) (lf 127008828350631) (lf 85772107743256)) (node (lf 303139) (lf 127008023044231) (lf 9372022478413690945710) (lf 11275165736)) (node (lf 8560118009301034123428) (lf 1712335) (lf 8389607532) (lf 17046683755)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 1728659) (lf 9445881521099734106302)) (node (lf 13892968591) (lf 12819308695) (lf 123710025162959) (lf 3342663)) (node (lf 12550643867) (lf 1564847) (lf 16712016101) (lf 10469531676)) (node (lf 125905692598437) (lf 876635) (lf 679987) (lf 15301640259))) (node (node (lf 13221568645) (lf 3288719399) (lf 122609976533143) (lf 3195139)) (node (lf 12013723795) (lf 101716973658265) (lf 53332622901280) (lf 3178861)) (node (lf 14966841495) (lf 680003) (lf 1958123) (lf 1597475)) (node (lf 10847144907794593103878) (lf 1712333) (lf 2040055) (lf 126458199326806))) (node (node (lf 13356032135) (lf 3288702993) (lf 1794203) (lf 3227941)) (node (lf 10268893331) (lf 4094124085) (lf 1062977070778040484) (lf 92368640737296)) (node (lf 6509830161) (lf 1630279) (lf 69826438291503) (lf 16644333688)) (node (lf 468400752277372936) (lf 16040730831) (lf 8389615675) (lf 136354743648356))) (node (node (lf 92919001325701) (lf 12148170899) (lf 1679517) (lf 3277107)) (node (lf 1253401) (lf 139100906021021) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 1351843) (lf 13356277897) (lf 16040927441) (lf 139649252048936)) (node (lf 368675) (lf 14027448465) (lf 17249050875) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 1720516) (lf 9408965512754617893054)) (node (lf 97316511015049) (lf 855785096216887446) (lf 15101321423) (lf 3293515)) (node (lf 981886983818403986) (lf 4228358193) (lf 136904835899561) (lf 125354795368476)) (node (lf 99517413499013) (lf 1925325) (lf 2023635) (lf 876611))) (node (node (lf 1543577607) (lf 7449468967) (lf 1108003719927611542) (lf 3293443)) (node (lf 29139004465171) (lf 4228358203) (lf 1153045214564843680) (lf 3162479)) (node (lf 999903581619568782) (lf 1728707) (lf 68726792429645) (lf 14362632278)) (node (lf 15503532199) (lf 1695823) (lf 16577781975) (lf 138552827412566))) (node (node (lf 22541666164743) (lf 11879702673) (lf 16980386011) (lf 3326247)) (node (lf 1253527) (lf 68723570860061) (lf 1892455) (lf 117657408552976)) (node (lf 10805780625) (lf 12027736546106338197510) (lf 16040911055) (lf 17046986878)) (node (lf 128104447402149) (lf 16040845519) (lf 16980599003) (lf 15772467302))) (node (node (lf 10268844169) (lf 33538661720085) (lf 1826911) (lf 3211583)) (node (lf 396334361072549896) (lf 139100905906333) (lf 66527500754985) (lf 123155503644696)) (node (lf 1351717) (lf 127557309087940) (lf 15638077617) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 16980484285) (lf 10994736881380318609442))))) (node (node (node (node (lf 286725) (lf 1532079) (lf 15101206673) (lf 69827176546398)) (node (lf 86321394720901) (lf 103916265447589) (lf 69825498701903) (lf 3227973)) (node (lf 828750302635278472) (lf 1564735) (lf 128108608659625) (lf 136349643374616)) (node (lf 55528088969221) (lf 127557309071496) (lf 1153052362061512880) (lf 136351522422836))) (node (node (lf 1409359877) (lf 12684992677) (lf 52232641470535) (lf 17249050873)) (node (lf 7674638256168252850316) (lf 1107989973884518550) (lf 140202699579599) (lf 3260753)) (node (lf 12684861595) (lf 4161241136) (lf 16712016041) (lf 138548935098396)) (node (lf 8412490009117514285188) (lf 1925339) (lf 1859795) (lf 16644595832))) (node (node (lf 4765048839) (lf 11745419407) (lf 66526426882073) (lf 3178773)) (node (lf 10182728842672787832836) (lf 12685107355) (lf 1876069) (lf 3252619)) (node (lf 2214830105) (lf 15369609413) (lf 15906676909) (lf 15435874339)) (node (lf 1384489) (lf 7449731143) (lf 1153058410315186360) (lf 15772418144))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 1843405) (lf 3309867)) (node (lf 1237139) (lf 8389107757) (lf 495453140528185382) (lf 136349106503696)) (node (lf 123705863905425) (lf 14430036103) (lf 140203773452495) (lf 123156577386536)) (node (lf 128105521160357) (lf 53331750395921) (lf 9372081034554964132026) (lf 16644923512)))) (node (node (node (lf 9518817198302440767492) (lf 1053944579064430754) (lf 12470404365078690807826) (lf 141304358985919)) (node (lf 9731956871) (lf 103366241173668) (lf 123710025195735) (lf 3211591)) (node (lf 828750302635278472) (lf 1564859) (lf 16712016103) (lf 10940022812)) (node (lf 88255274378863047984037892) (lf 647235) (lf 1007667) (lf 14362894422))) (node (node (lf 4630683653) (lf 15906349229) (lf 396364601467912214) (lf 1157564759124410592)) (node (lf 1543675923) (lf 12416524441) (lf 9371954918371161194702) (lf 3293529)) (node (lf 12819112079) (lf 1597507) (lf 876643) (lf 12080021539)) (node (lf 56628003282983) (lf 7315529805) (lf 17114800375) (lf 17047249022))) (node (node (lf 11208351879) (lf 3288719401) (lf 6376087579) (lf 3211543)) (node (lf 47830433718279) (lf 16845856923) (lf 486445941139210276) (lf 85771570872336)) (node (lf 2214797329) (lf 15369543813) (lf 9298226494919463764140) (lf 1335403)) (node (lf 216195324652584968) (lf 4058707078566841466894) (lf 2056315) (lf 126459138850916))) (node (node (lf 11342520455) (lf 11289668610479358230546) (lf 15101173917) (lf 3244337)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 9076870068535266394310) (lf 10200834072)) (node (lf 319523) (lf 8486466157489704943750) (lf 17248936173) (lf 15771959336)) (node (lf 8560081976655523119240) (lf 14027448465) (lf 68727664902204) (lf 17047576702)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 14698602707) (lf 9445881521099733975230)) (node (lf 1187857) (lf 12416508055) (lf 140202833862871) (lf 3162443)) (node (lf 14698127515) (lf 17114325167) (lf 1908965) (lf 13087506460)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 67076786634802) (lf 15302418532))) (node (node (lf 11074117765) (lf 4228259887) (lf 1108007568553951430) (lf 3227907)) (node (lf 945853788618670227) (lf 136901614280857) (lf 53332622835744) (lf 3195245)) (node (lf 855771900466610318) (lf 811075) (lf 1925347) (lf 1335363)) (node (lf 11745435815) (lf 1679557) (lf 17114783975) (lf 14362173526))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 16846151899) (lf 3211559)) (node (lf 10268893331) (lf 4094124061) (lf 1044961022799544484) (lf 98965710602256)) (node (lf 10805813401) (lf 56630687948871) (lf 13503516619794991923246) (lf 16912449571)) (node (lf 468400752277356552) (lf 14966972615) (lf 8523833435) (lf 138553766936676))) (node (node (lf 10268778629) (lf 1532083) (lf 2072733) (lf 3309875)) (node (lf 18143619768341) (lf 103915996946589) (lf 1908841) (lf 10201096216)) (node (lf 1368227) (lf 14027382921) (lf 17248936145) (lf 12080144436)) (node (lf 385059) (lf 1712333) (lf 17249050861) (lf 385059)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 1761367) (lf 17249067261)) (node (lf 97317584773263) (lf 1107989974287270054) (lf 17114603743) (lf 3342667)) (node (lf 1286173) (lf 4228358177) (lf 15638241449) (lf 126454307012636)) (node (lf 125906229502117) (lf 1695939) (lf 2023603) (lf 1925187))) (node (node (lf 2617319431) (lf 7449600047) (lf 1108007568553853078) (lf 3326211)) (node (lf 15944596496389) (lf 8254890043) (lf 1859683) (lf 3211631)) (node (lf 999903581619536014) (lf 1859779) (lf 68726792429613) (lf 15033172003)) (node (lf 127004935774343) (lf 5436465223) (lf 2023655) (lf 139652339056726))) (node (node (lf 13745036271621) (lf 11879686313) (lf 15101288605) (lf 3162411)) (node (lf 14429659287) (lf 4094074925) (lf 61029808136231) (lf 123154966773776)) (node (lf 15100813465) (lf 14430101703) (lf 16040911023) (lf 98967321215016)) (node (lf 101716705222823) (lf 14966972559) (lf 16980598971) (lf 136354877866086))) (node (node (lf 11342585993) (lf 32988906012708) (lf 53332690034775) (lf 3277119)) (node (lf 396334361072533512) (lf 851282596235411612) (lf 66527500738601) (lf 125354526933016)) (node (lf 29140078370853) (lf 114362498449544) (lf 1153052362330144976) (lf 125356405981236)) (node (lf 1433773) (lf 14027432081) (lf 1153060609606910140) (lf 1433773))))) (node (node (node (node (lf 155655) (lf 1925295) (lf 1728595) (lf 69827176546366)) (node (lf 95118293082253) (lf 846777897163571364) (lf 69825364451415) (lf 3293509)) (node (lf 87971199107208) (lf 8523341883) (lf 16712016103) (lf 138548666662936)) (node (lf 55528894341157) (lf 647245) (lf 1153051262549885104) (lf 138550545711156))) (node (node (lf 2483101701) (lf 11611185293) (lf 52232641372183) (lf 141304224751841)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 14967038159) (lf 3293521)) (node (lf 12684894365) (lf 4161241120) (lf 1925227) (lf 139648446742556)) (node (lf 8412526037914533249156) (lf 1053962173398220994) (lf 1859763) (lf 16912449603))) (node (node (lf 10134560903) (lf 16040452263) (lf 66526963769369) (lf 3227925)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 486445941139456068) (lf 3187075)) (node (lf 53328528777241) (lf 13758931077) (lf 16980484269) (lf 15436374118)) (node (lf 26940786663461) (lf 5302181903) (lf 140754200477880) (lf 136354475212896))) (node (node (lf 9731907719) (lf 3959857203) (lf 2072801) (lf 3326251)) (node (lf 14429642899) (lf 8389107741) (lf 131407277777063) (lf 138548129792016)) (node (lf 1008894837687255184) (lf 15503777927) (lf 140203773452463) (lf 125355600674856)) (node (lf 128105521225897) (lf 1513254010252525584) (lf 2072701) (lf 16912449643)))) (node (node (node (lf 1106053) (lf 1417261) (lf 1761491) (lf 141304358756543)) (node (lf 11745239183) (lf 103366442524836) (lf 140202833862875) (lf 3227975)) (node (lf 101165808427144) (lf 17114325179) (lf 136904835915945) (lf 92369446043676)) (node (lf 99517413531813) (lf 745551) (lf 811091) (lf 15033172035))) (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 423386749323493398) (lf 3162371)) (node (lf 3422724115) (lf 16711622825) (lf 1843297) (lf 3162463)) (node (lf 10403111055) (lf 565315) (lf 1007723) (lf 12080930868)) (node (lf 56627600613383) (lf 5436448781) (lf 16712130791) (lf 123159664394326))) (node (node (lf 11208417415) (lf 3288719377) (lf 1827035) (lf 3227927)) (node (lf 1252013892092182534) (lf 9224227824150620029082) (lf 128108474179749) (lf 9663963152)) (node (lf 53328528744465) (lf 15369609413) (lf 1957999) (lf 1925283)) (node (lf 468400752277372964) (lf 14027448519) (lf 8523849851) (lf 15301697636))) (node (node (lf 84122371432581) (lf 1482931) (lf 16980385949) (lf 3195187)) (node (lf 1761431) (lf 103916399665309) (lf 9076870068535266394278) (lf 10939990040)) (node (lf 417827) (lf 14027382981) (lf 16040960209) (lf 136350717116456)) (node (lf 8560118005452542083208) (lf 15101206735) (lf 8389607484) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 14430134419) (lf 9445881521099197104318)) (node (lf 44533509398537) (lf 16577405079) (lf 15101321431) (lf 3195211)) (node (lf 12550627475) (lf 2089151) (lf 15638241449) (lf 117658213859356)) (node (lf 125906229469349) (lf 1695949) (lf 2056439) (lf 15435874371))) (node (node (lf 13221798021) (lf 7449485359) (lf 999917328870719638) (lf 3252619)) (node (lf 15944596496403) (lf 136901614182553) (lf 436900846807679008) (lf 3309933)) (node (lf 999887088542466190) (lf 1614019) (lf 2056427) (lf 1597603)) (node (lf 127005338443943) (lf 1941709) (lf 17114783959) (lf 15772336214))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 14967070875) (lf 3227943)) (node (lf 118207768879251) (lf 8389107771) (lf 1062975421309026468) (lf 9664225296)) (node (lf 10805813393) (lf 56630687883271) (lf 13503584176538449985582) (lf 16912769148)) (node (lf 97318121824421) (lf 16040714439) (lf 8523833403) (lf 139653278580836))) (node (node (lf 11342520453) (lf 1466515) (lf 16980222109) (lf 3178813)) (node (lf 144128933447761928) (lf 139100905971885) (lf 66527500755045) (lf 13087473688)) (node (lf 1466531) (lf 15637995657) (lf 17248886993) (lf 13087703092)) (node (lf 876591) (lf 14027432081) (lf 141304224653501) (lf 876591)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 52232775721043) (lf 141304359002337)) (node (lf 97316510998665) (lf 1107989974287270038) (lf 140202699612375) (lf 3178833)) (node (lf 270233571774644244) (lf 4228259873) (lf 2040041) (lf 10469859356)) (node (lf 125905692565637) (lf 1794255) (lf 2056419) (lf 1597547))) (node (node (lf 4764803079) (lf 11879702695) (lf 9076798001593970114710) (lf 3350935)) (node (lf 29139004497941) (lf 4228341811) (lf 6913040483) (lf 3285391)) (node (lf 999903581216882830) (lf 1613893) (lf 13429788191944845393964) (lf 15033720928)) (node (lf 15503581351) (lf 6376005711) (lf 2023639) (lf 125359358771296))) (node (node (lf 22541666164741) (lf 11879686289) (lf 2072795) (lf 3195179)) (node (lf 10268893319) (lf 4094074909) (lf 495453140528414790) (lf 125353990062096)) (node (lf 15100813457) (lf 15503843527) (lf 17114718415) (lf 11274838056)) (node (lf 97318121824393) (lf 16040714383) (lf 17114816731) (lf 138553901154406))) (node (node (lf 11342651529) (lf 32988906012692) (lf 69825498701915) (lf 3350935)) (node (lf 101715631349911) (lf 1135011022429913244) (lf 15638257893) (lf 126454038577176)) (node (lf 55528357437477) (lf 1044949476048404616) (lf 1153052362330144944) (lf 126455917625396)) (node (lf 1417379) (lf 1843409) (lf 2089087) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd61aa84810851 0xb7c3fbc4750e45 0xa6c2ce82a28ff3 0x66c17a828e8537) (w 0x1fee137829e8547 0x18223fec195051d 0x162c30447ff8b9e 0x16dc25284349003)) (q (w 0x16c02f800c9007 0x16742d384ee900b 0x20262c9842a900f 0x374405c5b70871) (w 0x203e2e785ee901b 0x204606980d90041 0x10de21b859b0879 0x106a14bc2970511))) (q (q (w 0x2fc13f48138696 0x46a40ac59305be 0x43240bc27704ea 0x12fc26f410d82ba) (w 0x206e28f85ca9033 0x207628685af0b91 0x207e15982b50edd 0x832410c441096d)) (q (w 0xc5c14d48238632 0x209e29285ca904b 0x20a62dc8317053d 0x20ae1a4854109a1) (w 0x1812416c3630875 0x20c6214882f8b16 0x207c3ae82b70f09 0x207e2ec85fc856f)))) (q (q (q (w 0x16dc25483650879 0x65c3e8820c887b 0x10da419c173031e 0x13dc3df483586ca) (w 0x33e32680ce906f 0x1722326c59d0511 0x149629288398b66 0xe5433286b10d35)) (q (w 0x16c42e3483b83f6 0x20fe1398288907b 0xf1e1e383cb1061 0x199a1e5c3650041) (w 0xa7a333c1fb0c7e 0x6e414d48318b72 0x210e2c884ca9083 0x41a406c4a91019))) (q (q (w 0x1b14327484582aa 0x118423983a68c9f 0x21261378288908f 0x212e15482ad0eb9) (w 0x82426c21d0419 0x1daa3d2c7530f4a 0xd9421d484f855a 0x214e13b802090a3)) (q (w 0x6ec42ac5bd09e5 0x216617c828890af 0x83242dc1b50535 0xce41e5485d861e) (w 0x5cc0ba81ee8797 0x21862ea860890bf 0x218e2cd85a90541 0x7ea432c5b90541))))) (q (q (q (q (w 0x127425d46658cca 0x7c2434c15d10cf 0xa82435c511037a 0x6ec2de836710a6) (w 0x1cec3c6881090a7 0x16fc150486d81ba 0x21c60ba817710df 0x17ba408c7ad1021)) (q (w 0x60c141487385d6 0x21de0dd876310eb 0x106c20883b7074d 0x21dc3d8834909a2) (w 0x1edc3bc80bf05be 0x21e622885aa90ef 0x16bc2e482ab10ed 0x21ec423871690f7))) (q (q (w 0xce41af83630f6e 0xe1243dc4eb09d2 0x21fe1a1887d8766 0x1722440c07b020d) (w 0x13a42d788838562 0xd8c43d86f9110b 0xf8c02b838490f7 0xac415586f2910f)) (q (w 0x222e22b84ac9113 0xf5609e813507aa 0x1bf4446c34909a9 0x1baa447c17b0306) (w 0x224638182df108e 0x170c31285ef0e0d 0x224413e858d1122 0xce415786f1111e)))) (q (q (q (w 0x13a42d785c909d6 0x21ec221888506be 0x13a42d785c91112 0x9f243dc87b0886) (w 0x1894383888f05d6 0x22462c685ee911f 0xb7c3128707111e 0x172437982af0de2)) (q (w 0xaac2e4488f8b86 0x211c375888f1127 0x13a42d7833906be 0x73a447c70309d6) (w 0x1764308489582f6 0x22663628634912f 0x83244dc00d0cc2 0x1a6244ec2f105ee))) (q (q (w 0x55c40b48999132 0x227e14f813d027e 0x17ba450c5a30c35 0x22641ca48a385ce) (w 0x22962c484c89133 0x10a2453c26f0515 0xbec10648a98906 0x18fc31e42f385e6)) (q (w 0x18f613980b485f7 0xa2418682250419 0x18fe13787fb0516 0xe12455c2750b55) (w 0x60c0e748ad80e2 0x22c613a820c915f 0xe9a2edc5db0b55 0x16142bf83cf0a92)))))) (q (q (q (q (q (w 0x88c2be48b38672 0x15f42a688b58b0a 0x22e62f0820c916f 0x1c4a45dc2e10655) (w 0x170a45ec6d702ae 0x230627488bf8b5e 0x32461c3e30971 0x4e231ac6370c6a)) (q (w 0x18407d46378226 0x231e33386c2918b 0xa7a464c3b10bd5 0x22c60ba81bf1162) (w 0x1e0a465c26f050d 0x6dc10648cd84de 0x226e44d81fa919f 0x229a468c5390bd5))) (q (q (w 0x19840fd48d38556 0x23562c484c68cc3 0x83234cc6990729 0x1fb246bc2f505de) (w 0x18943f948d98c42 0x89414448db8c42 0x237e15588ca91bb 0x1822470c2ab0ff5)) (q (w 0x18bc00648e38b1a 0x51c259462f8c62 0x2396064842e8c63 0x186a45cc5371171) (w 0x184a473c5df0946 0xc1c46348e98bb2 0x1814304823d0aaa 0x23ae2f388da918f)))) (q (q (q (w 0x23b627485af1125 0x1352477c6251181 0xc5c30d48f186a2 0x23d606080fc91e7) (w 0x292423c339108d 0x224413f48f7810e 0x23ee132827e91f3 0x23f620885df0b56)) (q (w 0x21ca47fc6210e4d 0x99414f48738b9e 0x240e12f80a49203 0xe141a488750fa9) (w 0x15c03086e70806 0x2fc16f815101fa 0x13a41af88470e4a 0x1dc43f4888f10f6))) (q (q (w 0x17ba482c8ef0376 0x241e48282e10b9a 0x24263b184830ee5 0x242e20982770b55) (w 0x9dc486c1110169 0xc4430d490f8826 0x244e31087889223 0x1de40a884b30906)) (q (w 0x170c476888f10f6 0x245627485af06c6 0x1d643d588991009 0xe9c47e89090fd6) (w 0xf8c24083850686 0x15c065844d075e 0x47c09084b90966 0x21dc43980fd01f2))))) (q (q (q (q (w 0x21ec2758339017e 0x544157836311da 0x17241af82e1111e 0x47e48a84e90b5e) (w 0x16ac20388a911fd 0x211c08f89070e2e 0xd8c43d84eb06a6 0x17241af85c30522)) (q (w 0x47e48a84e90b5e 0x16ac20388a911b1 0xd4c08f85370f6e 0xd8c2e1887b09d6) (w 0x13a42d785c90522 0x47c4828786823f 0x28a08fc8ef11da 0x221408f43af80de))) (q (q (w 0x113631285c2823f 0xf9a275c141021d 0x10e2402c6b10d4e 0xb2c2d54847881e) (w 0x2141d742cb859a 0xebe2f08910859b 0x20a243bc2550655 0x21ee06d83171142)) (q (w 0xc02442c0f31111 0x8041814889844a 0x18ac3e542ff85fe 0x106a181c8c1023e) (w 0x514195488f881e 0x1884181489985ce 0x9bc14b43039182 0x228604780a6852f)))) (q (q (q (w 0x10d2460c4930869 0x10ea246c415091a 0x23662df80e9082e 0x23b62c184e70b0d) (w 0x1a84341c6c90d05 0x14402982a091df 0x23fe26084ee91fb 0x46a482c2430385)) (q (w 0x23f4482490788a6 0x38c21d82a1053e 0x43c018828a920b 0x24561f784ba9223) (w 0x21c248bc4970975 0x2416482887181c6 0xa8248cc075021d 0x13a6071843b09d2))) (q (q (w 0x172e31585070b95 0xa2c14482c31111 0x92604782489113 0xb3a48dc1bf0539) (w 0xc414742cf8226 0x247e2a085fc923b 0x2132490c5fd0fd1 0xbec006484d8482)) (q (w 0x248e2da84ee85f7 0x130427f85bb09e1 0x249e047813c924b 0x70a494c08d014d) (w 0x184c14e85610ab2 0xc5442e492b8b72 0x24b6102830090bb 0xa72497c1a10515))))))) (q (q (q (q (q (q (w 0x176418a8613048e 0x90c15042478b72 0x1382498c26f0ff6 0x16f448d4933897e) (w 0x24d62de87fa9237 0x202a46ec8dd0515 0x21743fd4937892a 0x24ee25f84e29273)) (q (w 0x24e231fc9310c7d 0x2441f049398b72 0x9bc123889c927b 0x106c1a481a4927f) (w 0x14241c149418516 0xd14268494387fe 0xcc20d49458a86 0x25262e78606928f))) (q (q (w 0x22e24a1c3671285 0x252e30c86150ac2 0x25363ef82e70e39 0x253e13780db1051) (w 0x15641d788231295 0xc4430a48238b6a 0x18624a5c8b9041a 0x69230bc6170b2e)) (q (w 0x89e0b98035044e 0x15aa2f2c5370bc9 0xce41b6456b8a66 0x130e19e84c286db) (w 0x15320e1c1750385 0x5cc0d2454d8a62 0x68e0b981a2834b 0x6a20d3c173034d)))) (q (q (q (w 0x16cc47041a982e6 0x23862d885c28c33 0x253a4a8c5b10b91 0x5cc426494f8552) (w 0x254e315881a909b 0x6c229fc5290a7d 0x5b40d941b182da 0x9b60b7826c8367)) (q (w 0xd62206c3330819 0xcc41ad43598662 0x62e0b5818a86b7 0xd022abc52b0aad) (w 0x14ac2aa4341865e 0x6360b5818c8aab 0x21aa21ec0ed0879 0x1d6c408486b80da))) (q (q (w 0xb360b082cc9023 0x22c24aac2af0a49 0x80c45948b18b7a 0x214e19c88529167) (w 0x13a21e3c489078d 0x18ec00644e98b76 0x18ce319800c8c77 0x7ea006c6390019)) (q (w 0x197c0fd46398cba 0x7ee33181fa8cbb 0x9b232fc67104d9 0x19bc13646638ce6) (w 0x9b633a826c8cdf 0xe52338c6950729 0x1a6c1ca46738d2e 0xe5634e83948ceb))))) (q (q (q (q (w 0x1a2a206c6ab0819 0x1b1c357468b8d8e 0x1a5e36386ba8d2b 0x19c231cc6c70c71) (w 0x1b2435a46718d8e 0x18ce36486328d37 0x19ba32ec6c90cb9 0x1b24339466f8d92)) (q (w 0x1036364840c8ce7 0x194a323c6c50c8d 0x1b1432b46538d8a 0x1a1636286848caf) (w 0x197a347c6c50d1d 0x1afc352465f8d8a 0x3635f800c8d3b 0x1a1a0fdc6bf03f5))) (q (q (w 0x1ac434846878d62 0x1a9635886a68d23 0x18ea353c6b10d59 0x1ac433a463b8d62) (w 0x196e33f865a8ceb 0x192a321c67f0c85 0x1e84010464b8cfe 0xe761ce80208cff)) (q (w 0x8219dc33b0041 0x1ccc0104337866e 0x1ab63cf80208d57 0x82196c32d0041) (w 0xcf401043398672 0xe661cc8020867b 0x821d1c3a30041 0x1e5401046af8ec2)))) (q (q (q (w 0x1ad63d480208d63 0x8235dc7ad0041 0x1e6401046bf8f1a 0x1b1e37b80208d8b) (w 0x82364c7910041 0x1b6401046f78eee 0x8638a80208db3 0xe9a00fc01f074d)) (q (w 0x541d347158e6e 0x6e00d83a6802b 0x19fa1d3c74f0e29 0x5e4261467f8e9e) (w 0x1aae0b486aa8987 0xcb2356c74d0d59 0x5e419e432d8e6a 0x1abe39586ae867b))) (q (q (w 0x1ad2358c7430d61 0x1d6c35d46b58eae 0x1afe39d86be8d77 0x1b1a362c7470d89) (w 0x1cfc36446c78dde 0x1bde39786f68d93 0x82368c6d10db1 0x22c414d40218e1a)) (q (w 0x1c562df89048db3 0x135a399c5910501 0x106c2d285f10a72 0x60c421827c8e6f) (w 0x1dde03589428ec3 0x1e3616f82e10e49 0x1e4613482671135 0x606141827f0302)))))) (q (q (q (q (q (w 0x1e5628a83490709 0xc40d2479987fe 0x1e923cfc28b11ba 0x1f9400a801b003e) (w 0xffc1a683848f43 0x35419b47a98a2a 0x16f427847ad81be 0x15f2458c1bb1087)) (q (w 0x6a482c54307f2 0x6a24abc48f0932 0x144443581ef043a 0xc0414441bd837a) (w 0x21ae2d185e111ba 0xcaa418c85d1061 0x148c1c1495985be 0xec441d495b87fe))) (q (q (w 0x13242658529042a 0x1eb419c838092bb 0xa2a4afc0d501be 0x258e1378961832a) (w 0x259617082e70e21 0x259e2ac850b100d 0x25a606f80d50d5d 0x25ae06f80d50ded)) (q (w 0x15644b6c1bb09dd 0x13242c485ea92df 0x25ce0bd84ca92e3 0x226e0d681af1135) (w 0xa224bac5d90c29 0x11fc430497784e2 0x25e605e80fc90c3 0x73a167c271059d)))) (q (q (q (w 0x2d24bdc16d02d6 0x444139841701ce 0x25fe23f84b292fb 0x19e24c0c5b712e9) (w 0x19224c1c2ed03f6 0x6141a0400d801a 0x260a324c4c70992 0xed43d049858436)) (q (w 0x200e1ae8802930f 0x10e425384a10f41 0x103c23885bf01de 0x262e05b863a9313) (w 0x1fb400a801b0d75 0x21403880a8931b 0x24a60338928931f 0x5ac0b884c90e81))) (q (q (w 0x264e07886ba9323 0x1f9a41ac0ed1069 0x2656294852f0bda 0x21424cbc52f0bd5) (w 0x17c1a0485181da 0x266e25384369333 0xb6c4cec5d30bdd 0x263c49487a485b7)) (q (w 0x39c07687a4933f 0x8d411b86069343 0x26962a785829347 0x14fa4d3c26f0519) (w 0xeb44d4c6710d66 0x26a24d5c529042a 0x26b610a89a98a52 0x1332334c6390cd1))))) (q (q (q (q (w 0x19c434f49af805a 0xcd432449b187ce 0xf9c35086830ce6 0x16ec1b184349367) (w 0x26de10a853e936b 0xb41a082fb0d11 0x14b432449b9865e 0x1a0c34d89b71366)) (q (w 0x922324c3e70d42 0x16fc42342498626 0x1a6e30e88968d07 0x211a4d9c31712e9) (w 0x11ec4ddc5bf01de 0x111c0a884b3137b 0x270629684c8937f 0x270e15f865f0cc1))) (q (q (w 0x265a4e2c18503a1 0x269430349978a52 0x179c125831b0c5a 0x17ac29c85cf0bfe) (w 0xf8c25785cf101e 0x17c24d2c4470972 0xb5c4ce49c78426 0x19be3378594933b)) (q (w 0x14ec1d588d50bd5 0x265c40286649393 0x267425c89c9077e 0x23bc1f34805888e) (w 0x3600680c691df 0x12ca4e5c17b134d 0x10c27149cd82a2 0x8dc1198932939f)))) (q (q (q (w 0x274e25f84c893a3 0xf261e183c909bd 0x273a4eac6890681 0xb426549cf8082) (w 0x18d433649d7830a 0x27661d583408cdb 0x131a4edc5590b09 0x6144d749dd897e)) (q (w 0xe3c1c483e6935f 0x26dc33386b88713 0x14ac302438f8a52 0x175c30449b78a5e) (w 0x100c2c045d7860e 0xd8c27649df8a12 0x278e2ac850913c3 0xdfa4f2c4bf139d))) (q (q (w 0xf0430249e78806 0x2702242c485096e 0x84c2f649c18a52 0xc1c19349e98a7a) (w 0x235646a85ec93d7 0xcda4f6c0ad0019 0x22944f449ef806e 0xac0e848a58a7a)) (q (w 0x7c00d86b093d3 0x8544e349f1802a 0x27ce2ac861a938f 0x73a4fac4a9108d) (w 0x7524fbc2391396 0x13ca4fcc18500be 0x7524fdc5b70ab2 0x5cc4f749fd9396)))))))) (q (q (q (q (q (q (q (w 0x27fe12f858293df 0x8e4330864f01a1 0x265c4bd8329133a 0x3f405681d30082) (w 0x111c0ea817f01f6 0x27641d588ee81a3 0x133411c89848c9f 0xaec4bd81cf1382)) (q (w 0xe2c184898291df 0x1a741c483e70916 0xbb433b86790d2a 0xefc4bd88ef02fe) (w 0x195c0d942ed8576 0x8e433084bf0713 0x25ec0e789c10996 0xbb417189cb0652))) (q (q (w 0x27f402d80610c9e 0xcac19482d10576 0x12cc1df89f904f2 0x11e2176c4470972) (w 0x207a245c41b076a 0x27fa327c2f70a8e 0x25dc10646778a9e 0x2441f980a48cf3)) (q (w 0x1b3423a86e68d2b 0x23be00f83388d3b 0x100c4c789290d61 0x944402497782ae) (w 0x13f42598255049a 0x27dc4024985888e 0x34416882e500c2 0x3464c2832b0652)))) (q (q (q (w 0x1992402c2d713d5 0x20ea4c2c24d04a2 0x272e19482e50612 0xca24ecc2f9134d) (w 0x26944e549eb8612 0x1ce4407899d1392 0x12e41df87b50f16 0x1ec427e84b308fe)) (q (w 0x13ba4d2c447137e 0x3424e5c55d037e 0x111c27e84b30e72 0x1edc42e897481a3) (w 0x193c2dc861d0e76 0x11ec06887bb0c3a 0x111c4df87b10966 0x25d630e864e81a3))) (q (q (w 0x269c2fd85f90b0d 0x5ec25f87b30a12 0x19241d584cd098e 0x1e2c12582551356) (w 0x11fc25c83e3077e 0x1eec22384fd0966 0x1ef44d284fd05da 0x3464df87b101a2)) (q (w 0x7c00a801b0d7d 0x54406842ed8f6e 0x19260ab899e81a3 0x13b233ec67d0615) (w 0xd8c2ac843f0b4a 0x167c30d499f8a12 0x267c2768299134b 0xd8c2dd855913f6))))) (q (q (q (q (w 0x16fc4d08438933f 0x9cc46e89409343 0x16fc42849419026 0x115c1ae89869357) (w 0x3a405a88d90836 0x9bc4d089ab0f4a 0x3443dc840f1026 0x193c42e861481a3)) (q (w 0x20ea4c3c5d90c3a 0x227433c49a18bae 0x26fe25f84ca8cf3 0x106a4cfc509133d) (w 0x103c4da49f78686 0x14241b18382936b 0xfac1fa87a093f7 0x11e40ab80a293fb))) (q (q (w 0x27fe1cf809107e6 0x13ca2eec5dd0bf9 0x6c4f74a018aba 0x18442cf84ec9407) (w 0x1fb400f898c940b 0x281e31088e0931b 0x12e2504c5cf1145 0x5cc1434a0b87ca)) (q (w 0xd94477428782ee 0xb9c19348ef86ba 0x283e2078812941b 0x10d21a3c3470709) (w 0xe0a508c35d094e 0x1c41c14a1380ce 0x100c1c14a158806 0x130a50cc067142f)))) (q (q (q (w 0xcc1bd44c38a6a 0x147c2e440338706 0x103c1b8841a9437 0x287e28f85c2943b) (w 0x1812510c4510bc9 0x157c45b4a238b9e 0x96c04780a4944b 0x158418c8612944f)) (q (w 0x28ae46b82889453 0x344516c2ab1071 0x170a517c0d10a3e 0xca2518c5ad0c42) (w 0xf2425b4a3393a2 0x19a633482568793 0x28d61e083bd09bd 0xbc05243c98792))) (q (q (w 0x127c21a4a37814e 0x278e2db89e29473 0x13824b7c50b12dd 0xc0c2774a3b8a9e) (w 0xc0e2d685ff09da 0x179251ec2e10bd9 0x692164c60d0592 0xbc045460d8692)) (q (w 0x2452017c0a5014e 0x16e447449158936 0x290623d8428947f 0x42a521c03111e1) (w 0x25a2522c2a10092 0x18942e34a4780de 0x292e431843a9493 0x692526c06b0675)))))) (q (q (q (q (q (w 0x42a267c037099e 0x11c0874a4f81c2 0xd2c3064a518212 0xa2c46e81a48c1b) (w 0x295604380a894a7 0x295e2a2819d09a5 0x47e276811f09dd 0x296607280eb0d5d)) (q (w 0x70a52dc40f0875 0xf1c1e64a5d809e 0xf3611f81c2878f 0x12ca52fc0f114b5) (w 0x271c1954a6188fa 0x9cc4f749c785ca 0x3e2531c28f0512 0x299e0a38a65817e))) (q (q (w 0x1652534c3490f25 0x16d44f94a6b8b9e 0x29b61af84ec93e7 0x132a537c5b50aca) (w 0x15643084a7189fa 0xcc44544a738b6a 0x103c4064a758666 0x27862dd89e0901b)) (q (w 0x29de2af84990c2d 0x29e600f80150659 0x26fa53dc62310d1 0x16ec21d4a7d8306) (w 0xcbc0c18a7094ff 0xd2420d4a71866a 0x2a0e53887929503 0x1cda542c2290345)))) (q (q (q (w 0x137c3cb47378692 0x2a2603f810a950f 0x1e5a416c5bb1059 0x12ac30b4a8b9276) (w 0xbac13f4a8d8abe 0xd7421d4a8f817e 0x2a4e2d884389523 0xc9a54ac15b1101)) (q (w 0x147c5184a9785be 0x2a6e28688be9533 0xca254ec55d0b01 0x140445f4a9f84aa) (w 0x2a860af84ba917f 0x103c21a80510871 0x16c42264aa38b62 0x2a9e31585c2954b))) (q (q (w 0x10ea554c54109a5 0xd24268404f809e 0x16a42fc82889557 0x103c4164aad8836) (w 0x29e600d8a78955f 0x29e22eec5410bb9 0xacc0874a798f3a 0x1d43d44ab180fe)) (q (w 0x2ad62098a809567 0x185a55bc5230ebd 0xdea55cc3d107a6 0xccc5354abb86be) (w 0x12745504a6b866a 0x2af6170827c9543 0x2a0255fc4171059 0x1fc3cf4ac1881e))))) (q (q (q (q (w 0xff404480a89587 0x2b1e1f58584958b 0x19a63cd87310cd1 0xfac28a834906f5) (w 0x16945404ac986ba 0xd7c1c14acb89a2 0x2b3e0a58326959b 0x1ac1ce4ad1860a)) (q (w 0x2b56209863c95a7 0x200a55ccab90b05 0x2b4c1c04ad7881e 0x1cd44778a7911b2) (w 0x9dc05a4ad38f3a 0x10e44d58457065a 0x38c2df8ad3082a 0x105c540445790fa))) (q (q (w 0x115e22b806b065a 0x10e243ec4150871 0x16fc569c4150942 0x2b641fa8a7895b3) (w 0x1d41c28381079e 0xcb222bc45701c6 0x9dc02484d50062 0x2b6614f829b0b4e)) (q (w 0x169426a8a8509a1 0x1ac55a832c950b 0xffc1c24adb80ea 0x2b7e0a5895895bb) (w 0x11043c783e90709 0x1e9c3c685f087d3 0x11e2570c46708d2 0x21740aa86150bea)))) (q (q (q (w 0x2b843c788a90f56 0x10a4064847b020e 0xedc53c83e9085a 0x1354268819f0a72) (w 0x16842d28411150a 0x1e8c56d841b0b36 0xaa415882ad0eea 0xccc3ce87350662)) (q (w 0x42a1f4c4570f16 0x1eac2dc831715b2 0xcc421688a90192 0x1e2c22083e90666) (w 0xcb222bc78f08ae 0x43406f80d50f52 0x422086c45707d2 0xfa422b8ad982ba))) (q (q (w 0x35403a832c88af 0x4360868457008e 0x1e8a22bc1bb03dd 0x4361f4810d1072) (w 0x4321f4c0df1489 0x16fc152410d8a2a 0x2b6e11d8556948b 0x2a2e0d581bb1515)) (q (w 0x120c3d5855910f5 0x1e5c21485bd08f6 0x21ee22083330662 0x1eac06481ab1049) (w 0xcc4454842d1276 0x21ec27b84410666 0x21ee2d98a1a904b 0x1e4c4128ae18f46))))))) (q (q (q (q (q (q (w 0x29c43af4ae3821a 0xab43ba87a315cb 0x2b8c573c2a90562 0x1e2a571c10d0f26) (w 0x1d7a571cae3111e 0x13dc27e87970376 0x2b8c4a9878e95d3 0x1fc1c24aeb8562)) (q (w 0x13f43af83ff15db 0x2b8c3c7810d0f26 0x2b92577caeb0f46 0x1e4c57587a300fe) (w 0x1e3c56e8ae5821a 0x95455b4af195c6 0x58c36b871312b2 0x2b94087814102ca))) (q (q (w 0x2ade5788ae30f1e 0x1d7c17084fd0ec1 0xcbc55b82ad15cb 0x4343c98aeb0f46) (w 0x2bae27a8aee956f 0x1e9c57184670f1d 0x6ec1504ab7956e 0x2bac4b9828a95c7)) (q (w 0x2adc3ba826f0552 0xcd4197810d0f26 0x119c40787a6821b 0xb443d689390f56) (w 0xa2c46e8289006e 0x9bc086879d0e6a 0x2ade12a895892e7 0x58c36b875f0e26)))) (q (q (q (w 0x42403d807f0282 0x1dd41a587ad0216 0x2bae086873512e6 0x1d7c08683491505) (w 0x2bac1548775055a 0xdcc573810a9507 0x103c1a4843b0f26 0x11043c585bf01c6)) (q (w 0x2a0e0868a830f1e 0x1e8c573c2b110f5 0x16cc4414a839506 0x1dd457287a295d7) (w 0xcbc15482b1055a 0x2b945388ae095cb 0x2a2e1988a8a94e3 0x2b86182824b0649))) (q (q (w 0x5ec545829b03d6 0xcbe19a832f0996 0x16f445885a70541 0x13dc3cb834b10a6) (w 0x1e8c291832f15d2 0x1cd4538875f0a4a 0x1e3a197cae5021a 0x1e8c3c5882512e6)) (q (w 0x69431f85250b7e 0x9bc14588dd006e 0x1e7439a832f0eea 0xcbe57284c5021a) (w 0xb4417088490ee9 0x4345348ae5065e 0xcbc23387a6865f 0x153c2b28a86904b))))) (q (q (q (q (w 0xc9c23d83050c36 0x1c4c0a582df0966 0x11c422f847514f2 0xcd419885b90bb2) (w 0xcbc3d388250f1e 0xd0c53c432f9506 0x103c21c84a1094e 0x1eac454878b0b7e)) (q (w 0x4341998331065e 0xcbe54188250f1e 0x18fc45485bf0f15 0xaa446e89390f56) (w 0x1e3c197877504de 0x1e7439a8331104a 0x2922197ca830666 0x13c2412c5b30562))) (q (q (w 0x1e5c3af85a710a6 0x2ba427b84fd0542 0x1e8c1a4834b0f26 0x13d408687350b92) (w 0x13dc5344849865e 0x16cc2de87a30f2e 0x2126197810d1092 0x1e8c3af84fd14d1)) (q (w 0xcbc42482b1055a 0xd2c3d6432f821a 0x4360868735065e 0xcbe2d985191105) (w 0x23ca424cac30215 0xc5c15248838b72 0xa9c14449398b72 0xa9c0cb88a692e7)))) (q (q (q (w 0x144403b81ee914f 0x29c6170832694d3 0x289253cc07106f9 0x2896311839707de) (w 0x235c167c311059d 0x97c12d820d1172 0x2a1e2de829c9507 0x22aa545c5b509d9)) (q (w 0x16d427948ab8b7a 0xdc0d144f38ab2 0x138c11d81b09587 0xabc4134ae589be) (w 0x2bbe26088b095d3 0x1b1a49ec3ed1279 0x1c0c00a801b003e 0x28fe42e8a3e95e3))) (q (q (w 0xa6a579c4410965 0x1e4413f4af581b6 0x16dc20a8a388f23 0x28e62828aee882b) (w 0x1b3a577c3bd06b5 0x95402b8353142e 0x285e4bd81d109c6 0x2af257bc15b0209)) (q (w 0x2be6396816b02de 0x13dc39488a70e81 0xaac43d48a789f6 0x76c274871490f7) (w 0x38c150828b081e 0x13a615485bf04de 0x1544338840906b1 0x1a2c3a284e109c6)))))) (q (q (q (q (q (w 0x14ec1a086810a12 0x16543a089910996 0x140b7816d0a2a 0x1cc40b8816b0012) (w 0x262e784f50e92 0xd5434086970aad 0x14ec49d89330682 0x1d044c887450996)) (q (w 0x140b685150a12 0x13d40fa817102d6 0x7d650e88d8800b 0x103c0fa89ab0d55) (w 0x7d600480050e72 0x283c39c80090009 0x3bc150400583ea 0x1bb427487388013))) (q (q (w 0x21ec3a884470882 0x13a624184b283eb 0x52c267888f0e72 0x7d4145870b11ba) (w 0x143aa826f10b2 0x7d637682a90a46 0x1874123864f0cf1 0x1d64137874b02d2)) (q (w 0x1d5437682a903ea 0x28ec3a241f5800a 0x1874284864f147e 0x5c43a5816902da) (w 0x91e002875509ea 0x1d1435283c907cd 0x208429f85090d6e 0x1840f9817102a2)))) (q (q (q (w 0x5ac0b6844703a2 0x132424183b109ea 0x14543a080d10996 0x1ca40fa82470eb2) (w 0x1d440b8816b0a46 0x34600284f510f6 0x14e43a28a3b0b05 0x14543a084c90a12)) (q (w 0x13d40b8816b02da 0x92c12a86cf080a 0x1d5427a862912f6 0x16068873d000a) (w 0x1600285230e51 0x1aaa068c2a712c5 0x3ac35541f392c2 0x91e189829a83eb))) (q (q (w 0x203c3aa44cf836a 0xb443a58169113a 0xa6c07281f48c9f 0x65432781b50626) (w 0xa9c13782890516 0x39407581f283eb 0x9bc0fa87591052 0xffc2c041f3854e)) (q (w 0x193e0df88fe83eb 0x132233cc44501f1 0x193c2c087410a72 0x954367855d0806) (w 0x5c40b5897b0496 0x157432746978b7a 0x16f434b84fd0e82 0xd8c49246978e8a))))) (q (q (q (q (w 0x285a35bc4fd0e82 0x229c0b8816b02da 0x1d440f98729000a 0x21ec3a8869710f6) (w 0x1a5e0f98729000a 0x7a38ac82b0ea9 0x27bc1a284170bb6 0x176e2a084d309a2)) (q (w 0x1814203847b0869 0x176c3aa85cf0b2a 0x13b43ac854f0ab6 0x1adc1b189e30382) (w 0x16f40b8874b02de 0x1d1427e87410982 0x234426845db89f6 0x15643ac85cf0692))) (q (q (w 0x178c00f47318982 0x6742a186ab041a 0xd2444684d10342 0x70434b874b02d2) (w 0x1304276835f09de 0x16f400284fd0e82 0x21ec3a884fb0e8a 0x1d620b4c1f30e52)) (q (w 0x10a42e7847b11e6 0x5a42d584070b2a 0x5bc39884ed06a6 0x1d1426085bd02e2) (w 0x1d042ed873909f6 0x140f9872909fa 0x1c54137887b0ea2 0x13f43a084c1000a)))) (q (q (q (w 0x7cc39484fb0e8a 0x1aaa0b4c87b0ea2 0xaa455983e9156a 0x1d0413784450dda) (w 0x13ec3a285bd09fa 0x7cc394887b0ea2 0x236401986aa8bb7 0x1ce435b83630382)) (q (w 0x1d1400283ff0bb6 0x1ca443d875109f6 0x38c55745db83e6 0x110422387390dda) (w 0x13ec3a285db0e7a 0x7cc394887b0ea2 0x15c085416982d2 0x5a40b5816d03a2))) (q (q (w 0x36c15481f30e52 0x1a5e417842a8bb7 0xcfc1a484cb0e81 0x100c0b8816b070a) (w 0x1843678057000a 0x5b40e885db0dda 0x7cc394816902d6 0x5a603080fc800b)) (q (w 0xa2a0b6c6271035 0x16d447441718b52 0x18ac50f41f38ab2 0x189e23d86168bb7) (w 0x1aae2e784830c09 0x25020dbc1b71401 0x50c07e46b78826 0x1bb60028af88d9f))))))))) (q (q (q (q (q (q (q (q (w 0xc0a38ac55f158d 0x9d414e43038ab2 0x16cc15785c88e53 0xb7c23a870a8e63) (w 0x1ce62d985c28e17 0x1d54002870b0e59 0x5ac0b7827d0dda 0x2bca002c0050e5a)) (q (w 0x5be241816b82a2 0x12141de858b1151 0x193e2de864e8ddb 0xcaa385c3e31041) (w 0x141c181472d82a2 0x1cf606b8abe8607 0x15fc2c383d30ad5 0x1d161568a888e83))) (q (q (w 0x2a4a086c10d0de9 0x18740f946f5881e 0x1d2627b893a83e7 0x27923a5c4f71265) (w 0x16bc08f475189ee 0x1d562da896e823f 0x14923acc5bf14bd 0x142c0db4525855a)) (q (w 0x21662ec886a836f 0x1ada435c4f713a5 0xe8451246b7803a 0x6f600781bc90f7) (w 0x2292453c5b9130d 0xe5c4ff48a58422 0x6f603681bc91a3 0x1f3627d84fd0f99)))) (q (q (q (w 0x2f600280bd1315 0x29f2474c01f1405 0xec41a048ff89ee 0x16c0e849258052) (w 0x97c2c3493b835e 0xaac40d49418a8e 0x102c065842c9037 0x258e2dc89b292c3)) (q (w 0x1412b86690cd9 0x19b63e889f08cd3 0xcac19383071309 0x3f405e828d05a2) (w 0x16aa4b7c005028a 0xa224bdc5d90b72 0x2b44dc49878566 0x262e00280fd01f6))) (q (q (w 0x7ba4c8c0cb0855 0x1dca034c0690372 0x16a440949b389fa 0x36406a86c893c7) (w 0x131c10c853e93cb 0x25ca4f8c58f0996 0xd8c24649ff84de 0xd2c53c448d8b76)) (q (w 0x175424386049403 0x285e349835a9407 0x1424384891075 0xfec1f88014944b) (w 0x297e30f89629477 0x602463c005118d 0x1444d4181800a 0x2576002895c9137))))) (q (q (q (q (w 0x18ca317c0050c5d 0x1417d4633800a 0x18d6002863485f7 0x199231dc0050c75) (w 0x143334665800a 0x198600286608ccf 0x197231cc0050c71 0x140fd465d800a)) (q (w 0x268600289a083f7 0x270a41dc0051075 0x144c249c3800a 0x260e0028982930b) (w 0x324dcc0051371 0x144f6400d800a 0xe3e002838e93db 0x161a002c0050f21))) (q (q (w 0x1cc23c8c24b07c6 0x94c1f3451b8a36 0x1a86339883b0d42 0xe0253cc62515d1) (w 0x14544464a938696 0x2b1e31d8664957f 0x1d8a57cc50f0e61 0x190257dc7b10306)) (q (w 0x195c0d846418c5e 0x6c3644afd8cc2 0x2bfe3e2801f002a 0x2c0623b846315e1) (w 0x22a2581c14b0965 0x3a421c4b058882 0x2c2620b85bf160f 0x233a585c1830501)))) (q (q (q (w 0xaa449848cf82ea 0x2c3e0718682961b 0x232a067c633019d 0x11f434c48cb854e) (w 0x8dc2aa4b118902 0x2c5642e861a9627 0x2922571c5bd15c5 0xffc2be4a498b66)) (q (w 0x17f258bc5310a66 0x2aaa58cc5310a6e 0x2c6e29a85310a06 0x1a0258ec4830ffd) (w 0x16f44b64b1f8c72 0x1a64347835a92db 0x2c8e07182a09643 0x2c9606a80df0cfd))) (q (q (w 0x2c9e29a85311555 0x26e2594c3530e91 0x297414f4b2b8172 0x16fc2d54a5d853a) (w 0x9bc29a8537081e 0xbb428489e0965b 0xe841cd8533088a 0x1e0a176c535074a)) (q (w 0xbec50b4b2f945e 0x2cc62e785ea942f 0x2396152835311c9 0x2cce3f484750e41) (w 0x2b0e2698ac309a1 0x2cd629a85310406 0x43a59bc40b0b29 0x11043e28b3982ba)))))) (q (q (q (q (q (w 0x2cf606b810a9677 0x2cec59fc3630f6d 0xbb438181df03ba 0x14cc28484ed09de) (w 0xa540834b418a6a 0x1ec3e28b3b02ca 0x98c1b187b70882 0x142427784ed1682)) (q (w 0x14d410385330406 0x1f942de82ed0e06 0x7742e587c485db 0x14cc28784ef023e) (w 0x143e17685af0a6a 0x1f1431584050af9 0x98c28385cb823e 0x14cc10182ed0a1e))) (q (q (w 0xbb629a8531040e 0x14d429885330b95 0x14dc20385aa8a1f 0x11a439045cb8a6a) (w 0x1fb440782e71677 0x15f431487e90c46 0x98c2998531080a 0xa225a0c2070406)) (q (w 0xb842f74b4385a2 0x14d42de84ec968b 0x11ec4794b478a66 0x172a479c5330a6e) (w 0x46a2e5c78304de 0x4fe09e813f02ae 0x2a525a4c363168d 0x5ac3814b4b81b6)))) (q (q (q (w 0x98c24187e51696 0x2d243db82070406 0x143c5a087c50fda 0x2d06103820304c6) (w 0x13f40e781830b95 0x23cc2148b1b0fa2 0x6ac1a9850f0fca 0x14cc29a85b509de)) (q (w 0x92c5a38b41167e 0x80c131876d05da 0x2c643f442ed840e 0x92c19582d105ce) (w 0x9bc1548a528a1f 0xbb628482ec8b97 0x81c3e8883309a5 0x20ce29a85310416))) (q (q (w 0x25b629a853312d9 0xb7c3f4846f0e41 0x2c661928a5385c2 0x10e2529ca530f05) (w 0x14444b6486390c6 0x98437142ed85da 0x2c6e3e2815312db 0x2cfe3f482e10f05)) (q (w 0x1c84381846f130e 0xb442ce8149029a 0x2bca4c3c24b0652 0x1f1458d8b418906) (w 0xc942df87b7130e 0x2bd24c3c24b12da 0x5344b64af5855a 0xc1457a870312db))))) (q (q (q (q (w 0x1f125a3c24b0656 0x1fa42378b4982de 0x2d3616f82e10e42 0xb445a689730f05) (w 0xc1457a8703168e 0x16742df87b7130e 0x25b64b6832a92e7 0x261e16f82e11665)) (q (w 0x25ce4b985b90fd9 0x2cce0a88af50e05 0x2bd4381898712d9 0x92c58c83050496) (w 0x92c4c3832492db 0x261c599832a9633 0x25b43e28b19060a 0x9bc14e496d8496))) (q (q (w 0x25cc57082a71633 0x27fa4b9c96d0f06 0x25b43c1897305a2 0x85c10d84c892db) (w 0xcac16888ca842f 0x51459d49738496 0x132c0bd897315c3 0x1edc3e2888f067e)) (q (w 0x13dc25f8445088e 0x20ce41982ed0fb6 0x25ce59e8a4f0cfd 0x1f42527ca930cfd) (w 0xa6a549c4f7164e 0x1cc43f24b3381de 0x9a444d496d92da 0x54445d4b3d84ce)))) (q (q (q (w 0x18ac31287c50fd2 0x170c5a3c7830496 0x16cc15882ab0e06 0x15f25a6c5b30b92) (w 0x286419b4b4f8806 0x28561bd8a1511b2 0x19fa5a8c4971611 0x19fc45683650696)) (q (w 0x1d3c50a836516a2 0x81c1018263080a 0xdfa3a7c96d0f8a 0x3c038836d0696) (w 0x1c8250ac2ed0742 0x1e0c56a896f0222 0x111459387d114fa 0x75438181af02f6))) (q (q (w 0xe0c02b807b03a6 0x92c3ce8527067e 0xdec17687db09f6 0xdb433f80e504ee) (w 0x285417687b70742 0x28c234808a92df 0x25bc033808d16a3 0x10143a7815f142a)) (q (w 0x80c131839b0f8a 0x1f944b6876d040e 0x102c44d474f969a 0x1e742938b050e92) (w 0x234075805492df 0x154c3304a1580ce 0x2ac44d86351266 0xd4c50a83570cfe))))))) (q (q (q (q (q (q (w 0x132c0bf818512de 0x2c9c1a587d1097e 0x80c131879d0a4e 0x13ec24185d7040e) (w 0x25b417687db0eda 0xcfc3a78b4d0fca 0x98c201837a92df 0x25bc4b682070406)) (q (w 0xc1409f496f8f6e 0x2c1400b808d1002 0x25bc1a9836d00a2 0x82c3db84ad0906) (w 0x80c13183a50742 0xbb44b685ff040e 0x1d3c2578b4d0fca 0x25644668a4480a3))) (q (q (w 0x55c1948721060a 0x4fe077824b0282 0x233613788810571 0x1c0a4b7ca450536) (w 0xc1419481511102 0x92c077813f12de 0x25b4131874f169a 0x14602882070406)) (q (w 0xa923a7c1830fa1 0x1d3a4b7c3050192 0xa6c1548783166a 0x188c2be474f8eda) (w 0x28562988533080a 0x1d3a031c64100c5 0x111c4e6464181b6 0x99455e87828e9f)))) (q (q (q (w 0x190414d82a50552 0x11ec3a7870301b6 0x1fa42dc83170c36 0x14dc201857d0c3a) (w 0x28543e285310a66 0x25b413180510fda 0x2d3a320c2070406 0x1fb432087e50c42)) (q (w 0x80c4b6826300a2 0x14629882070a66 0x184a320c1510651 0x14cc29b85b9062e) (w 0x25b602885790e9f 0x194e0c586530cc1 0x14cc182849d0c2d 0x92c5708328942b))) (q (q (w 0x21a43814b35942a 0x142434c57b166a 0xc145994b358a3e 0xaa42fe8b3e9667) (w 0x16fc298853710c6 0x1ffc490486385a2 0x544381886308f6 0x14dc07789170f8a)) (q (w 0x1442bd85790a62 0xc9416883290282 0x218e4b687ed0496 0x14dc16882e11241) (w 0x233415249178a62 0xc1459980ef027e 0x81c101826310c6 0x2c6a09fc5bf166a))))) (q (q (q (q (w 0xc94004826f14a6 0x4fc0f38b330652 0x4fe2df80510496 0xa6c1828b430649) (w 0xdc1be48638496 0x19fc145857b0062 0xe8407580e506da 0x218c09f805105da)) (q (w 0x218e04280a28af7 0x143a466c4690f89 0x15e459d850f828a 0x1c0c5a4870300a2) (w 0x2cd43f2857b0552 0x4fc3db896d0fda 0xcac0a888cc8af7 0x1c843c1824b122e))) (q (q (w 0x1442bc87030a1e 0x26c083450f8af6 0xe941d084ad027a 0x4fe0a0896d027e) (w 0x4fc233880f0fd1 0x92c1958325060a 0x79c131896d0fda 0x245c19283050536)) (q (w 0x80c2bc850f01b6 0x15ec3c1824b040e 0x14543e8413f80a2 0x1c8450487e883cf) (w 0xe963e2846908ce 0x60c0f344ad8882 0x9bc3c1891704fa 0x994028876d0af2)))) (q (q (q (w 0x1460288523027e 0x1e0c0a689870655 0x78413088330dc6 0x70a09fc0510496) (w 0x1edc207813f1356 0x1441768207088a 0x12b43ac87b6827f 0xbb410381c300a6)) (q (w 0x204c4b941e780a2 0x14c1b644ad881e 0x1edc22087c512b6 0x79c0ef82ed0742) (w 0x77c0ee84ad00a2 0x14409f870303ce 0x1240ef81c2827f 0x70c029875883bf))) (q (q (w 0x13e029804e83cf 0x13c59488d9149d 0x79c0f08b270fa2 0x6ac3ed85b7081e) (w 0x81c176805103be 0x2c5a027c13f0fda 0x11043e2862310d2 0x4fc3f6804f0f6e)) (q (w 0x7840eb84d2809f 0x4fe02885350a62 0x5bc3e2815f16a1 0x23fc3c185cb0e06) (w 0xdf419f83490fa2 0x98c20181df0736 0x134029800f0406 0x81c0f387b70386)))))) (q (q (q (q (q (w 0xbb43ed876d00a2 0x184c2bc8a1883af 0x75c3f685b9062e 0x80c13185330a6e) (w 0xbb402881c300a6 0x199c3614053840e 0x54c461838283af 0xd4c027820703be)) (q (w 0x78413086e30e92 0x4fc3e880510356 0x13e02982ed0fb6 0xd4c027895b0f89) (w 0x14c09f87d10e92 0x81c02881df0356 0x26a2027c2ed0fb6 0x92c19540518f3a))) (q (q (w 0x1f942bc883880a7 0xaac5a3413f809e 0x15e45758703027e 0x1f9209fc04f0fca) (w 0x147c09f804f0e72 0x17b2027c04f0fca 0x14cc2bf413f8b9e 0x77e312804f0a62)) (q (w 0x203a0f0c18304f9 0x28b43c182ed85c2 0x28c40ef87ed0fd2 0x12b60bd828283bf) (w 0x15fa0efc51f03bd 0xffc3e2450f8a46 0x15e6133827c8a6f 0x322bdc02d13d9)))) (q (q (q (w 0x184e58181ab138a 0x1ce60bf825103a9 0x111c419c1510971 0x23360ef87e510d3) (w 0x245e1f183ff0f8a 0x14c429985230b02 0x262c47f4921809e 0x111c0a880fb0ea2)) (q (w 0x23cc309893892b7 0x256c3c185b904de 0x3f40648751015a 0x13ec0a8879d01f6) (w 0x1f440ef87e5088e 0x11f41708b2e8c27 0x26c42e884b30bde 0x27241e4861300c2))) (q (q (w 0x160428a87d1097e 0x14cc27d88cd07c6 0x13c3ce85310a4e 0x77c3f2844702a2) (w 0xf8c47984b68c27 0x1f6c2da85090b02 0x544223862d0c26 0x13c2988533095e)) (q (w 0x1db40ef87e50bce 0x26140e946139242 0x1e74293863b1136 0x1ce43a880ad13ae) (w 0x77c3f280fb01fa 0x2ccc1934527897e 0x1e0c15c82e11137 0x77c10381e7165a))))) (q (q (q (q (w 0x9dc072890c919b 0x19fc045890d8826 0xdb41cd82031402 0x57c05480a7011a) (w 0x15c03086e3119a 0x13c1d088050a4e 0xe6e38187db0eda 0x1d221d0cae10f89)) (q (w 0xe6a0d7c1af06ae 0xe6e38187c50742 0x11143db8ae11199 0x145428487d10736) (w 0x188c2c087ed09ea 0x248430987c507fe 0x1c0c02785310a66 0x1b8a1cdc1df0fca))) (q (q (w 0x5440a687c5080a 0x14cc48b85828743 0x14da293c04f0a62 0x14de0ef87e5088e) (w 0xe6e381839b0a4d 0x149e0ef816f0fc9 0xae40f389871135 0x149c3db8a2f0f06)) (q (w 0x14cc2c085150a12 0x1db40278531040e 0x1f140a8861d0fda 0x77c1cd87e90c52) (w 0x111c0a888c30e06 0xe6c3f486290f8a 0x149e38181df0fca 0x14cc29383ff0b05)))) (q (q (q (w 0x1f12309c04f0a62 0xe8429b86130972 0x14cc293858307c6 0xe86381804f0a62) (w 0x14cc29188c30b01 0x1f94223804f0a62 0x18a43e2815103be 0xe6c1d0850f0fd2)) (q (w 0x1c0c02785310a66 0xe8611d86668737 0x18ea287c1ab0539 0xbea293c0fd00be) (w 0x1fea29bc0cb019a 0x1d3c3f64613854e 0x1d3e0a88a708e07 0x120c3f685b911e5))) (q (q (w 0xc2418386649137 0x23ce1548108919b 0x245e3718149064d 0xdde1bb837309b1) (w 0x1b8c311840511d9 0x1240e981c304aa 0x13c298820700ae 0x42c150876d0356)) (q (w 0xc02476c5b90736 0xa24488892182c6 0x82c10188ed164a 0x9bc1cd82a908ce) (w 0x256e544839a91db 0x6540878921051d 0x23b44ad8b2500e6 0xe6c10582030552)))))))) (q (q (q (q (q (q (q (w 0x1f141d287ed08ce 0x101450a89168407 0x11a439086230b06 0x14cc23387e905c2) (w 0x1fb43e2804f0a62 0x80e1018783074a 0x13c298853303e9 0x7d610184f50f8a)) (q (w 0x9bc15485151091 0x1b8a101c39b01b6 0xf8c201882102a6 0x82e0fa81df0fca) (w 0x160a1d2c79f0209 0x82c2c047218416 0x14c429982030f8b 0x7d43f68483009e))) (q (q (w 0x9a401680628407 0xc7c13e828303aa 0x3cc3ce8153063a 0xe3a031c1f50736) (w 0x18c4c3832b04a2 0xec40d785d70612 0x1f4447f818310d6 0x160428487db0a2a)) (q (w 0x14cc02784830416 0x77c3f281f50a62 0x9f416e805080c7 0x200447188610fea) (w 0x23fc43583b100c6 0x14543ed87d10306 0x14cc10585810a12 0x1f94220804f0a62)))) (q (q (q (w 0x179c0fa848303be 0x1db410187830fda 0x144316872080a3 0x12bc02785310a66) (w 0x77c0fa87ed0906 0x18e2c484e080a3 0x14c429985230f89 0x7d42418203809e)) (q (w 0x312028c7ed00a2 0x33a390c6610c8e 0xa0c1348809005a 0x6bc0c188ff04fa) (w 0x142428a87db0fa2 0x14c4299820b0b02 0xe6c079804f0f3a 0x1f940fa889b0882))) (q (q (w 0x18743f482e103be 0x1e0c2ff87030eda 0x80c028839b129e 0x277a028c1f51136) (w 0x80e02785310a66 0x1382105c3050c4d 0x19fa313c239047a 0x79a33fc2771026)) (q (w 0x19fc14f82a5055a 0xc14557840f1356 0x16fc1cd80e3040e 0x1b8a0f3c0510f6e) (w 0xc9c12a81411102 0xe6c071876d064a 0x1d140f380510f6e 0x1443db839b01c6))))) (q (q (q (q (w 0x81e06e8a9483cf 0x1e0c0288b2d0f6d 0x2a7a028c1e7130e 0x54c25c41e782a6) (w 0x160410183e30dc6 0x1f6c02785310a66 0x110402884f51526 0x1edc0ef87e503ea)) (q (w 0x13d454987db13c2 0x14d40ef87e500a2 0x1140e9404f8a66 0x297a028c35b007e) (w 0xd5c21641d3893a 0x70a0efc53705f6 0x7d609e804d048a 0x5660ac8939062e))) (q (q (w 0x1652101c9390e4d 0xf142ab439b8cc6 0x12740ac45318e92 0xf64046836c82b3) (w 0x10a2299c37f014e 0xf0c028453595de 0x188c30b4051885a 0x198e2ac849d062e)) (q (w 0x17b233fc31703e5 0x1140e846e38a7a 0x1fcc13789388e07 0x1db62e985ec8e8b) (w 0x1f823c1c8290f11 0x1e7615085bd0b72 0x60c3dbc2df0505 0x9b631d826c8f8b)))) (q (q (q (w 0x1f4616e81870505 0xdea371c2e50dc5 0x1f9628487db87fe 0x161a3f4c06b0d69) (w 0xaa443247ed8a2a 0x1db616b876c8feb 0x13c21c4c3890cc1 0x944f448658382)) (q (w 0x9401581d49103 0x23b615487069137 0x16523fac26f0fe9 0x13ca47fc52f0a5a) (w 0x8540ea44f38a12 0x24860468054922f 0x13fc2ac84c11515 0x25b62dc82a492b7))) (q (q (w 0x25ce2a0851509b1 0x17aa2bcc2d90af1 0x99c4c249878b1a 0x271630e89629317) (w 0x1c0a4ebc04d0385 0xec0e84703807e 0x106381842d0082 0x1c0e0bb81750539)) (q (w 0x1dea453c8a70fd5 0x37c35a49df8c52 0x13c3a688a693c3 0x27a64a786fa914f) (w 0x68a27fc4ff09a1 0x130427f454b8a96 0x836027820c89ff 0x18fa36cc04f0db1)))))) (q (q (q (q (q (w 0x13c179463f809e 0x235e02788d685e7 0x208a45bc04f116d 0x13c4264823809e) (w 0x2176027885c909b 0x252a44ec04f1139 0x13c49f494b809e 0x20c60278830927f)) (q (w 0x6a00ac04f0029 0x13c00f401b809e 0x255e0278956803f 0x23ba500c04f1455) (w 0x13c51f48ef809e 0x28ae0278a82942b 0x23a2516c04f1475 0x13c58a48e9809e))) (q (q (w 0x13e02788ce9477 0x33a467c9970fcd 0x1ad251fc10d015a 0x27a43e54a4f81a6) (w 0x5437b49e98ef6 0x297e075829a94a7 0x29c600f801b14a5 0x145c0c9854509a5)) (q (w 0x5400f86ae9507 0x24fe49f89fe9527 0x9f24e7c9cf15c9 0xb743324a9f8b1a) (w 0xb9c3874ae185a6 0x2bbe54f85ee95cb 0xa2a58ac14d0d99 0x1c3a58bc17702e6)))) (q (q (q (w 0x1d43574b1b82aa 0x210606f8840964b 0x2c9e12c825d0419 0x832594c52303da) (w 0x65c4654b2d8226 0xc4c186820c965f 0x7c00d80209667 0x12ac57f4b35802a)) (q (w 0x61c13e4b3b8946 0x9dc5714b3f85ba 0x156412e857e9687 0x6c549457f8a16) (w 0x2d1e1378ae29527 0x144457185a71161 0x297e0dc8a5e9693 0x2d3607280eb0d91))) (q (q (w 0x2cca57acb3315e9 0x232e44e88cb031e 0x2d3e59986370419 0x2d225a8c9a30649) (w 0xc34426485390a6 0x6ec27087d8861b 0x2d26296852b0356 0x1e9256cc0db15b1)) (q (w 0x2ba25a9c0eb01ca 0x22744444ae98c56 0x15742774b558512 0xfc41fd87a096af) (w 0x83445c82ce96b3 0x2d6e24d87a0859f 0x134a5aec4a30f41 0x1ac25afc5410a2e))))) (q (q (q (q (w 0x63c1064b6181a6 0x9c6144828f04e2 0x11b622e846d003d 0x2d725b1c4c116bd) (w 0x11ac5384b5d8956 0xc245a8445b88b6 0x293e06c8a4e88d7 0xe041c283cf06d9)) (q (w 0x6641a684d896a3 0x54c1f344d98a3a 0x23f647e833896cb 0x2d9e07280eb0d69) (w 0xdf25b4c50508ad 0xc4431b43d987b2 0x18de18982a48623 0x29a5b5c1911665))) (q (q (w 0x144422b4b6d8122 0x2d5e5ab820c96df 0x2d25b8c0270505 0x12ac4a54b738b3a) (w 0xbcc2fe8b010a8e 0xbce37785d91452 0x1322514c17316bd 0x53c4624b018306)) (q (w 0x5a60a7816896bf 0x21525bac54f023d 0x156c2c24b778ab6 0x13442a584d496f3) (w 0x2dee03587a48a97 0xd361a681a109a9 0x2df63b284fd0f7d 0x1cac27e8aa90e85)))) (q (q (q (w 0x2aa627a817302f2 0x217a4d9c9b30fad 0x159c277485f80fe 0x2e0627e86fc96ff) (w 0x2e0e3be84fd0eb9 0x2dda5b1c19716c5 0x151c2bf4b7786be 0x8340278b7e8aff)) (q (w 0xfac5bc404f8b6a 0x2dfe1f5857c96f3 0x2e162ac855b1319 0x2dea450c25b1141) (w 0x156c5364b7b80ea 0x2e1e1f58a7094db 0x15f24e9c4f913a5 0x2d744b14b898ac6))) (q (q (w 0x2e2e0a2871896bb 0x2e362d982b10b8d 0x3f25c7cb330db1 0x258a5c8c061029a) (w 0x128c5494b3b9676 0x2e5602d80fa9727 0xbf222dc91508b5 0x6fc31b49158586)) (q (w 0x159e2b3864e8c6f 0x18da327c075020d 0xab442046378b7a 0x2d1e1538b469083) (w 0x1a25bbc50916ed 0x13e453e4069855a 0x28a60bc8a2894fb 0x29b24e5c5bd1395))))))) (q (q (q (q (q (q (w 0x8541c74a6d8a12 0x28ee2dc8a3a871f 0x285a067c10d019d 0x235c1674a178662) (w 0x9c61438270859f 0x18fa0e9c1d31675 0xcc45904287962e 0x24fe153893e9643)) (q (w 0xbca59dcb1716a9 0x26dc46342f38c3a 0x2d560ba889c918f 0xa925cbc5190fad) (w 0x2d6a5ccc5970b46 0x24f41314b5b8922 0xd7c5bc88b504c7 0x2ccc4938b4e9737))) (q (q (w 0x12ac2b2893c924f 0x2e7e0a280f8973b 0x1baa5d0c1150271 0xdfa5d1c14b02a2) (w 0xe925d2c0fb00ae 0xe96154826f01b6 0x2a6a5d3c4bf0fb9 0x7c5294ba98c4a)) (q (w 0x126624c848f12ae 0x227459381b503e1 0x9c24abc9ff05e2 0x13ec3e04271913a) (w 0x2e043784a538eca 0x1dcc27d87e09703 0x16642d3829e9757 0x7cc2bf885c975b)))) (q (q (q (w 0x5e43aa457f8c3a 0x13dc3f0457f8afe 0x13dc3bf4baf8fae 0x20dc3e04bb18efa) (w 0xa94182860a906f 0x13c442a85a70a9e 0x22a421583530192 0x33a305c4830b7a)) (q (w 0x120c454842b0086 0xab43d688529153 0x214e07586ba8f5b 0x2ece37e84f70dfd) (w 0x2ed63a184f70e8d 0x5e43ad85591245 0x13d442f492382ea 0x7c00a833c976f))) (q (q (w 0x9d40274bb98036 0x21745438bbb8b4e 0x11343914bbd8376 0x1dbc3e287d2889b) (w 0x11d422685c30f0a 0x11325dfc5090b7a 0x1dbc0c184750f6e 0x2efc31287850fa6)) (q (w 0xe3a226c5090b7a 0x11d438c438f85a6 0x2f061348280977f 0x125e1c0cb01f1) (w 0x6263e882830312 0x6ca5e2c0e50ded 0x119c3e341b3807a 0x1304281882a978f))))) (q (q (q (q (w 0x1612226c44d1057 0x248c5c7455d8aba 0x11c45c28509116a 0x5bc25c83e308be) (w 0x72c14145858882 0x3242c24b8f8656 0x258a2c2c44101f2 0xae42c24bc988f6)) (q (w 0x1c322c2c44d0b82 0x5442c24bcb88ea 0xc5c2b2861a8b0b 0x5bc579872708f6) (w 0x4e25e6c5bd166a 0x32423d829f102e 0x152a40bc0f90966 0x23a430d81a709ce))) (q (q (w 0x244117898d002a 0x59c44f8099013a 0x12bc40b8bad0536 0x11ec07c80c90b7a) (w 0x2a5c3c440998966 0x1b6204ec305062e 0x120c5e6809d0132 0x12cc238847508be)) (q (w 0xae42fc85f30bea 0x11042e080f90192 0x27616989848133 0x59e0bb81750541) (w 0x26622680990b09 0xc9c13f83051201 0x152e13282a489cf 0x1c2204cc1510131)))) (q (q (q (w 0x11ec57945859682 0x1baa2f9c5d914e6 0x18742f945f588ea 0x52c2fa45858b0a) (w 0x33a2c2c5850be7 0x2642c240cf8082 0xb7c5c74099889a 0x3f423384750e32)) (q (w 0x119c3b24585888a 0x18743e545858b0a 0x1612314c6290db3 0x116a2c2c44d0132) (w 0x18436a815f13be 0x16143ae877b01fa 0x113622684450132 0x51422dc467177d))) (q (q (w 0x4f2226c44d0132 0x205e24d85858122 0x227e26085031119 0x24409e83d1014d) (w 0x240601f8a1691d3 0x2644efc4670df5 0xc142a54099889a 0x2be43fc827f064e)) (q (w 0x54406481bb0b7a 0x1136221815101f2 0x2622a5c1fb0cf9 0x11c43d0444d889a) (w 0x904106467d88be 0x113453c87c68ff3 0x29e43c2444d8132 0x3da226c099089a)))))) (q (q (q (q (q (w 0x119c22644238846 0x117c2388b34889b 0x2f365bb8475171f 0x11d438c816f0e4d) (w 0x6ec16f8bcc979f 0x2f4e0a884e897a3 0x2f56222877b0f12 0x5145cf896f064d)) (q (w 0x9fc1328bcd12df 0x16f42228bd517a2 0x25ba5e6c57f0376 0x23c247dc2df11f6) (w 0x11320ccc4c10332 0x2392226c099179a 0xc142a78855100e 0x182c2c588010c0a))) (q (q (w 0x22c22c5c5bd0906 0x115a305c33d0672 0x182c1498b330322 0x113222bc0eb01ca) (w 0xc740c4444d88ce 0xb8c33248018612 0x15fc384480785aa 0x6ec285858a90ab)) (q (w 0x2396133827e9163 0x1bec22088b110a9 0x2156226809908ce 0x113442a8a790e09) (w 0x84419540998132 0x1bf2226c2dd0506 0x1f45b64855913e 0x25be16f85f491e3)))) (q (q (q (w 0x116e04c80bf08b5 0xe9c00d801f066d 0x162a1a7c351069e 0x17fc5e743518376) (w 0x5441934b6d895e 0x2fc5b687f6979b 0x285a22dc45b0132 0x1a5c1e280fb00b6)) (q (w 0x5bc3c243c5885e 0x116c233877b0d2f 0x285e0668b9488b7 0x261222dcba908b5) (w 0x2db61958327060e 0x10ac21684811201 0x2e5623a87269203 0x116c33f8099017e))) (q (q (w 0x2f462388a708cff 0x187453984a30956 0x19fc22d87890bb2 0x19fe22f8bd088b7) (w 0x277a5e8c4090855 0x19140624bd588b6 0x21525ebc10d0c5e 0x9f242ac17b0306)) (q (w 0x2ec16f88a90b26 0x215423a86eb0186 0x1bcc04c88b10de2 0x116c3848bd508b6) (w 0x26422089de8133 0x10aa04cc45b0e0a 0x2ee5eb8a3f0816 0x1baa04ccba90131))))) (q (q (q (q (w 0xbcc4b78305159e 0x1bcc23386fb03e6 0x26604c85b508b6 0x30e15680d51685) (w 0x622179c08d0145 0x2c043df445b85be 0x2b2a42ac5390a82 0x22a62a083490a2a)) (q (w 0x22c614182691371 0x25be5548a291769 0x248a0f6c52303d9 0x222c09e49b98a12) (w 0x222e04788e9026a 0x160a474c5150af9 0x277e1e88547043e 0x12f43e085bd14d9))) (q (q (w 0x60c29c885513a6 0x74e23881d290ab 0x16e450a89df112d 0x123c53948978abe) (w 0x25d42af8a14891f 0x160c1f986dc92eb 0xe0a4efc24b04aa 0x20dc1af807f07d6)) (q (w 0x11c457f4a1589ea 0xe9c19d4a3f88be 0x2614020863a9553 0x164c1338269005a) (w 0x27040f087610506 0x2bf2565c4fd0306 0x2c062c98acf967e 0x2cfe16f8acb12b1)))) (q (q (q (w 0x96c0174b438296 0xca25ebc1fd17ab 0x56c1d24bd9849a 0x2f6e403832a874b) (w 0xc5c4b18a8d1725 0x1c9a5eec77308e2 0x2e3c39384ab12c6 0x25d45c7496388ea)) (q (w 0x2f245794bdf8e1a 0x1d2a5e4c9630296 0x2f864e981c7838e 0x2f843f085090ab9) (w 0x9544d686e90806 0x201c2ab832b0496 0x1fac33986750d7a 0x272a2aec2310f56))) (q (q (w 0x12f425f87e10a12 0x12e41d583ad098e 0x2c0c240847d0aba 0x201a25ec14b09fa) (w 0x9540f3832b0c4e 0x15760a586751362 0x15741d583ad098d 0x2e6a2aec4fd097e)) (q (w 0x15743f08509170a 0x11ec240847d07c6 0x11c457984b9131a 0x1c9c0a584bd08be) (w 0x2f243f587ab08ea 0x1c3a25ec5e717ba 0x120c23a8af30296 0x2b2e1908aca9397)))))))))) (q (q (q (q (q (w 0x238a05dc89b0175 0xf405d8b0b1002 0x54456588af03aa 0x13f40c18b430966) (w 0x120c4db8a751396 0x1c441d286ea8177 0x52c0a984750d3a 0x12f405d84e902a2)) (q (w 0x117c33640bb8bce 0xb7c1938305151a 0x1c6a1d2c4710176 0x2ec1d284bd88ea) (w 0x20060a584bc874b 0x1df422f89750cd9 0x20043a18471074a 0x13a43eb43a58176))) (q (q (w 0x2ee05d8801074a 0x2f0c29343a583a6 0x26145ed4527817a 0x6bc06683c49003) (w 0x200429380070002 0x71c4ae40018bae 0xcac19383070c06 0xaa442441c7897e)) (q (w 0x2f621e2c26f01b6 0x109c07c45278612 0x20060d78819017a 0xd7c45a81bf04c5) (w 0x14242ad8b7916ee 0x72c4ae426387d6 0x2f430180fd0652 0x71c16a88071002)))) (q (q (q (w 0x98c3e084bf035e 0x149c000847b090e 0x2cfc3bd83c50df6 0x11d451f87190776) (w 0x2df43b287c30f1e 0x2ec1d287cb0f7e 0x1ec06d8106838f 0x1bec1d2c6dd04c7)) (q (w 0x11d438c81450292 0x2ee05d81c70282 0x56c54a8a371699 0x9542c186dd07be) (w 0xfac4ac88550496 0xeee06d810a838f 0x172c15483c580ea 0x28fc38c81c70ef6))) (q (q (w 0x111437d876508ea 0x2ec22087bf16fa 0x1c640a483a4838f 0x1bec0e3814108ea) (w 0x2ee05d8441088a 0xba0e3c3e311d1 0x4d2017c0a50456 0x97c17e8915058a)) (q (w 0x1812115c0db005e 0x17742e6820d0cee 0x1c2c2c142fd923e 0x1fb21d2c32b0496) (w 0xcac25c824b07c6 0x52c168844107bf 0xf7a2e5c54112c6 0x207c393814b05be))))) (w 0x110423a85410b96 0x7bf 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11602018585695060000630910828750236613058909937689),(2,2150098844208105591415719610859524),(4,1108003718182617254),(6,19949194611137382822494212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(23,515044718533180521813973803150),(25,127557309087877),(32,31435318328795581733175303),(39,631419546256495266526410383522),(40,54168150451402584844006466966539018262),(41,11878760480),(49,554003234286264358),(52,1044928033289609351),(76,1139537711398584407),(78,14905446626656480796713),(93,77380587534781435832377431),(94,14942159953224739758086),(97,127004935659667),(103,17281749012675379022500223698738495492),(104,12148088965),(134,548888),(143,9187550532977523703905),(159,69827377856572),(172,77077507516114300250071190),(179,135252279582870),(180,3579064689608527872017),(181,544988887534723097),(182,139104932864184),(183,572023679639805977),(184,116010826244260),(192,2150098844208105591415721020260358),(196,262473816140686350512724017158),(197,10773132750418941878276),(198,10773348923201055662084),(204,1044962122512277637),(209,810742502202318980),(210,1026915284316102788),(211,1026919682362613892),(212,1026919682631049348),(215,4464575992130506661895),(216,1324083581899038726),(217,1324114368627269641),(219,1108012515215138985),(222,8523422683936004055175),(225,1035923583082487942),(227,1153052362330120273),(233,140754603188320),(235,1652879341253935148),(239,8295760570141204126053177307054084),(240,454896551270432809),(243,53330475032593),(246,792726454291169416),(249,140204712976574),(250,69521425837986203972141206),(253,1806001728584532012),(257,6567788573550718205980),(259,14429659281),(261,1153061708312076351),(262,102266259734690),(267,468429893160902701),(275,125355601207437),(277,4219246334223962408652663608713358),(291,101166815166614),(292,1071953480082833553),(305,10738671761),(310,19949416080169151068422148),(312,9334881263145949929634),(323,135252279730326),(331,135802303979671),(333,104465954029718),(337,828761848849604741),(347,833250051756556328),(356,1157563659545428159),(357,1108009767241474203),(358,7674552683927042113669),(359,9408654724793481052317),(365,8389091357),(374,8523849781),(377,7674566190327542120583),(381,1842008532686258180),(382,348491185349623390421842484573704329093214),(383,138551150149788),(385,140204444541154),(390,12819243173),(392,9408839379524223475862),(406,80273342496835),(407,16711983257),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(416,178125984538628),(419,1044949476517675141),(422,1044961022799421573),(423,125908712800453),(424,70126220694588708470063191),(428,1468220762757849094),(429,1468229558850871302),(438,1035945575865442438),(443,1062975419496824969),(452,32040297616812779986280454),(455,37480722140568683440119854),(458,15053020595190753755202),(460,923326993851793540),(461,120897083408414749952999442),(462,932334193106534532),(464,15089936610131060293671),(465,986377388634980484),(466,5192886189324615375771154071912480),(467,119860593524899),(471,1148553160883421371),(477,12349284488),(482,12349284485),(483,314470018906910242585411444806),(484,31435871780665638412476448),(485,968383332164452484),(486,1035925232349929606),(490,628941247698974383220416757902),(492,936862535101046920),(495,633901773121381631882638843957),(500,1107986675349528711),(518,1769964137351897106),(522,140202431144134),(529,28715272128123324644622344),(539,122060220711062),(542,17114521735),(550,29140078297108),(555,70126220793690994378989704),(557,262473816140654821465900875782),(565,69827176136751),(566,123708883837075),(578,4686022487208985485344),(581,1135030266031128732),(582,127008694296791),(583,9445881521098727366875),(588,9408852910117267865652),(598,90713736257556),(606,139103522553884),(609,15436906723),(615,101166815191190),(620,129757741392005),(627,74355726983691752370864148),(628,572010484896292896),(629,101165338525729),(633,140203236311206),(639,129757876101316),(647,1107989974287269927),(653,16711983273),(658,16711491737),(659,69822142816288),(664,906210194384828244073138995238),(665,4706088545150464891001834642219144),(666,807167736690852362737047707654),(667,15089828501747556081668),(671,1639378441399271468),(677,4649056922773817245740),(678,1135037413527748780),(682,1648378493358686254),(683,1648386740299874350),(686,164714279950016648835418890345101440393245),(691,1148545463832322223),(693,1144045712428351662),(700,68723436593188),(701,20856405592772658254225414),(703,140204712976553),(706,8191286718314249896081),(709,70126220681077909587951703),(747,8523595835),(749,16712122593),(750,1153060608197230779),(754,1144052860663316666),(761,1139494275118276632),(762,139098421690392),(773,70126220694607953212260484),(774,108313439436965),(777,1107989974085869718),(779,1153061708313116862),(780,136901949825174),(787,468430992672546863),(788,141304223744096),(791,1751936540138848260),(792,436900846807261209),(793,1769950938648330244),(794,1787965337157812228),(795,127005539819670),(796,1751958533056086060),(797,1823994134176776196),(798,945855437886111891),(799,1107986675550929046),(800,53330475089945),(801,3350793),(803,3252501),(804,74961075454361527884324984),(805,3350805),(806,135802304004277),(807,87971199107205),(809,262460819671553603842240454660),(811,3252519),(813,3350823),(814,1769972931565568044),(815,1787960941393371154),(816,1783483730447679532),(817,17114652897),(818,1819512527466643500),(819,1842030525603495980),(820,1176501089039917271056484411686916),(822,1026940575633997924),(823,118781463224089148897263634),(824,14352044320389790793794),(825,14499618272979467206722),(826,14942340130748496445506),(828,4464503896599156670484),(830,139104865599608),(831,139102046814260),(833,14899929238),(834,3252549),(835,3318085),(837,3187015),(839,3252551),(840,3318087),(842,932341890627543180),(843,74960042215984029099261977),(844,14610298737421724516418),(845,1148557009711120606),(846,79173158928400),(848,2150158271677774314969489413120046),(850,3318097),(851,3318105),(853,572025879535558743),(854,80273342496875),(855,756685010740740136),(856,1026900988382969956),(858,1134987379439861884),(859,101167217836179),(861,1143994578694602878),(863,963850593599782998),(866,1035908187637710950),(867,684627416702812184),(868,1008886589873487968),(871,3246757575107312492552),(872,657604719426961424),(876,1157564207488548960),(881,68727664844845),(886,38386973837479377350811680),(890,136904097587350),(891,810728206269186100),(897,135252682408099),(906,1153061707910340784),(912,2150079032935904534211003999731716),(916,1107989974488645798),(918,53330340872217),(920,16712007849),(921,54429382639636),(923,125905088258108),(924,468429889603969032),(926,127008022667411),(928,77380624464302782478155950),(930,9297974255951700541564),(932,544992186539229222),(933,544996034964398118),(935,563003283896442905),(936,544992186538844167),(938,140203236540585),(940,14430027911),(944,3837377668281373466665),(950,8389492795),(955,127008693756039),(961,6789212564924643917876),(966,138548934582325),(968,1153051262548844593),(970,15369633928),(972,15369773192),(974,6789203551128319410278),(975,8412544059460740776073),(976,1117012568181407864),(978,1116972980930379896),(980,125909181988997),(982,8523283064100010270852),(987,29139474292756),(994,454892702174257172),(998,1035953266741813289),(1000,55528894341140),(1005,127558449938628),(1010,127008694124740),(1012,9297848144166145523836),(1014,1153051262348558512),(1018,1148517421923115158),(1019,139104864895004),(1020,860289795288826018),(1021,1107989974287294614),(1022,846777897163497605),(1023,69827377741886),(1025,140202162667727),(1026,69827377455136),(1027,1819512527667970077),(1028,423386749323337750),(1029,1148539965200285846),(1030,17114521753),(1031,8523849788),(1032,1143998428126150782),(1033,1720453),(1034,45633289560089),(1035,8301967182756507205777),(1036,495453140528439366),(1037,17181909173),(1038,16711999672),(1039,1153061709319864508),(1040,4464548966684452061216),(1041,9445881510652762488994),(1042,16980582553),(1043,140754199969961),(1044,140200082030742),(1045,16980435173),(1046,127008023134358),(1047,69826371108947),(1048,9408668237791386419350),(1049,53332220182553),(1050,14899929223),(1051,8486529217774857560160),(1052,16712007864),(1053,262470492037476332793191841836),(1054,140754200223928),(1055,103366442524819),(1056,104464947290247),(1057,1044962122311188646),(1058,86321931665544),(1059,135254830145686),(1060,8412544059460740653206),(1061,101715093651496),(1062,105015844151461),(1063,101715094102056),(1064,135254360342663),(1065,1143997328278978686),(1067,1071984270166769833),(1068,1148555906038276252),(1069,855785096015585430),(1070,140200551743650),(1071,1044936279962443929),(1072,69825498669118),(1073,62870046285209169761992837),(1074,9076843046387410583687),(1075,1153061707440586912),(1076,66526963695641),(1077,544994935452770340),(1078,84122774044758),(1079,968375086901149846),(1080,118209849352345),(1081,69827377405981),(1082,454896551270359060),(1083,32988100558865),(1084,1108009767845642418),(1085,9408974512256620175567),(1086,1108007568822427798),(1087,15570935944),(1088,468396903785209861),(1089,140204511707358),(1090,136901614051380),(1091,127556502822921),(1092,9298019301845659697308),(1093,42207532655818064223487422742362464392),(1094,127558718603428),(1095,1761476),(1096,8389099571),(1097,136905708339381),(1098,743151116342337574),(1099,9445881522746383900834),(1100,68722698199065),(1101,468400752277233669),(1102,1139514621721690274),(1103,15504023716),(1104,936844940499099784),(1105,8389607453),(1106,563007134804353069),(1107,1139532763663155307),(1108,2072805),(1109,1126026915603955899),(1110,1044949475913769093),(1111,3837377660034230853670),(1112,22972136493605244360753158),(1113,77380034150470326601253037),(1114,1153052362061512877),(1115,77380550686333686760734924),(1116,1148555905367113890),(1117,68723033899040),(1118,88515182559248),(1119,140754200355045),(1120,9076811512392852299974),(1121,114905475383328),(1122,3246811622151467221009),(1123,4686022489958167199788),(1124,68727664648261),(1125,9334912788343341523106),(1126,1819524075560099884),(1127,2064491),(1128,9298167933275330412680),(1129,16711590052),(1130,4612172464368527114300),(1131,851279847053607069),(1132,14430027923),(1133,141303955308668),(1134,101167217918125),(1135,136901815607460),(1136,140754200363223),(1138,32989308690452),(1139,1148553160883396798),(1141,141304224751742),(1142,1135008823070654488),(1143,8043748802220791185540),(1144,7674777876554405118097),(1145,99516540985494),(1146,3246865665346995552261),(1147,62870636653085369849487502),(1148,68723503702036),(1149,74355062621678072028667924),(1150,74356280539201229489848452),(1151,7181320242),(1152,2069045966539669881313882647109636),(1153,7674624745369370738828),(1154,9445804950009323200717),(1155,102265051635858),(1156,9371909852130196578344),(1157,137455464104083),(1158,1286291),(1159,10537320595),(1160,6789217068524942598277),(1161,1157562005512503348),(1163,4021858607171692167176),(1164,101165808427141),(1165,1040435979876712623),(1166,846777897163235461),(1167,1153060609606852796),(1168,7305658333200229924999),(1169,127558852305022),(1170,178128199131145),(1171,67101729398244386383511697),(1172,936845490254913671),(1173,5192928283519737489893227177984134),(1174,1135011021691650204),(1175,1031425481885761669),(1176,1107986675551035542),(1177,495453140528439334),(1178,1040435979876737174),(1179,1148541614467727510),(1180,140199679279254),(1181,3837386660635610390535),(1182,1071978770998018193),(1183,9445881522744638906530),(1184,9445872504002324045969),(1185,127008693616775),(1186,127558718603469),(1187,14093983877),(1188,69827377872958),(1189,77380661402821424854696098),(1190,1135033560404377661),(1191,17114243225),(1192,136904768676024),(1193,16711950520),(1194,2039977),(1195,76473118208637345113325704),(1196,29140279623709),(1197,140203236565190),(1198,17282012711237326575327518455906025508),(1199,8560018917463640047748),(1200,396364600662237203),(1201,140754467930140),(1202,98966516506685),(1203,1148544910586355878),(1204,756688860172288040),(1205,810732055700734004),(1206,1148522370530853014),(1207,1139537160501665897),(1208,563009334029361188),(1209,139103590449316),(1211,8412508017467434606692),(1212,3246771088105553330181),(1213,1148557008368713906),(1214,118209647976595),(1215,572010485097627680),(1216,9445881522747390746814),(1217,307041168527758110209454997532),(1218,1819512527466668073),(1219,8389492787),(1220,139104865673336),(1221,14905446622258300067881),(1222,1144034165945630846),(1223,7674638256169058181253),(1224,3468384250458863247379),(1225,9371914346387263750270),(1226,16912310332),(1227,1024107),(1228,11953832471271372431369),(1229,118211393142934),(1230,1024059),(1231,140203236507863),(1232,2576128491365168170659189658861612),(1233,69827176046639),(1234,9408947493957323702462),(1235,12617949348),(1236,37480722203628425615786028),(1237,14430126215),(1238,37480722203628425615786033),(1239,3984965149810598518789),(1240,32039854998555396720312336),(1241,9371972902526926135401),(1242,15503966423),(1243,8523702366),(1244,15503483006),(1245,1818839),(1246,1761375),(1247,468430992873914404),(1248,58830852235300),(1249,32038858743756181790359570),(1250,17114833118),(1251,8388976672),(1252,563007134804615245),(1254,53332622901273),(1255,88859885128367218314510359),(1256,468430992873758767),(1257,486445391383175204),(1258,224305472905220),(1259,1035923583082487951),(1260,139100368961693),(1261,9445881511203122577584),(1262,486445941273698372),(1263,633897239908253894097582301225),(1264,9297848146915528573052),(1265,1466501),(1266,1008890439305035872),(1267,1044943978355630216),(1268,1008875592206417944),(1269,69822209974304),(1270,19949194611138482535448580),(1271,108312969494662),(1272,110016824845891427021455428),(1273,1148555359436914878),(1274,140204243083414),(1275,1720525),(1276,3837377657284981891077),(1277,127008023117960),(1278,136354073288824),(1279,12617949353),(1280,6789217068525882196125),(1281,69826371084375),(1282,633902378211985201893505482950),(1283,140204444549335),(1284,8523849757),(1285,436897547534204945),(1286,68723637747741),(1287,1761413),(1288,135254360342735),(1289,1044949476047986823),(1290,564568365397745063561324732512),(1291,3247018792682598375431),(1292,127556637565063),(1293,16712122552),(1294,15638126791),(1295,17181909238),(1296,139654890217658),(1297,69827377872990),(1298,2576128491667288936085707345477676),(1299,936844940499099788),(1300,139103590228131),(1301,9408654726442077364369),(1302,1013429776952729733),(1303,8412530502476195242009),(1304,17114800360),(1305,3837386693622704234528),(1306,468430992672694351),(1307,7674638256168252850309),(1308,127008962560169),(1309,9408965508355497230498),(1310,68727664902197),(1311,139103254986848),(1312,1004351101254385734),(1313,1044961022799061125),(1314,968378385436033174),(1315,6198795142532256833576),(1316,16980582584),(1317,9076766467048984592534),(1318,7785255666367503343748),(1319,1134991228871409788),(1320,101165808427143),(1321,8486511172590022500448),(1322,62870636653085369849487496),(1323,1044961022799421613),(1324,92369111253032),(1325,135254360244374),(1326,74357424264358696855126184),(1327,104465954054279),(1328,436899197540294688),(1329,887312493034512518),(1330,3246865665347264126998),(1331,3579064696205866115094),(1332,8523224517305122979973),(1333,69827377520690),(1334,135255434215631),(1335,1148545463832297679),(1336,981897982156111924),(1337,1153061709118496990),(1339,1153061707440578750),(1340,16980582569),(1341,140202833739929),(1342,463926291520200745),(1343,1040449725517054102),(1344,1876178),(1345,125909249401001),(1346,70126147096801536703266948),(1347,1040435979876712614),(1348,101166412406934),(1349,9408911461862038323398),(1350,140754602811582),(1351,562979093835128857),(1352,1108003719927685270),(1353,981897982156013608),(1354,10268885137),(1355,34088417493021),(1356,2089209),(1357,17181909223),(1358,8707908164912011411631),(1359,67623992074276),(1360,1153061707440586897),(1361,136904097587335),(1362,139104932921559),(1363,136905708339425),(1364,65894242622850078675615876),(1365,129757943210210),(1366,1157564205609975989),(1367,15503909014),(1368,99517145022617),(1369,125909182128261),(1370,1876115),(1371,238713322386726929),(1372,77380661366800326631866544),(1373,1044962121103302852),(1374,68723033915428),(1375,15369781412),(1376,1876183),(1377,71335183677961894102401192),(1378,7563957791726800871560),(1379,262463237744553761983627837444),(1380,15369691343),(1382,1044962121103302792),(1383,2150185499406392676243147325759494),(1384,105009870503965),(1385,135254628819094),(1386,99516138307731),(1387,17114521807),(1388,15101001881),(1389,1648386740299874343),(1390,127558449922184),(1391,53329871110173),(1392,1819512527668027438),(1393,1040432680939102358),(1394,756690507694317608),(1395,2039961),(1396,16711950505),(1397,16712007833),(1398,1044949475913965721),(1399,68723503702052),(1400,981897982155882520),(1401,544988887534723104),(1402,774712055781671065),(1403,828746454143213704),(1404,16711999657),(1405,8412679160296561352741),(1406,32038674249289998237229062),(1407,1008926177124515936),(1408,2150185506962363529786115645300742),(1409,53332622901277),(1410,4686017983609291030598),(1411,1108007568553951379),(1412,14899929235),(1413,454892702778335252),(1414,1107985025880760470),(1415,14899929241),(1416,119687567288493311217205314),(1417,1648378493358686257),(1418,702640708921819161),(1419,12349513891),(1420,1107989974287294630),(1421,756693258352263196),(1422,572025878663061566),(1423,1463728156904374316),(1424,32040297760945562395926534),(1425,9076766459352000544921),(1426,6198795139782940868648),(1427,102266461036706),(1428,6862949995027451101320),(1429,2804215876716876439558),(1430,783720904035377307),(1431,125906699329705),(1432,8523849836),(1433,12819202210),(1434,981897982155915292),(1435,549493036447842323),(1436,123707407409288),(1437,7047484998006234005660),(1438,2150190453584401461496005454520324),(1440,572023679639805984),(1441,2454421655249485912574332418465821),(1442,8389607477),(1443,127005741097110),(1444,92919940604008),(1445,1253521),(1446,123155436830816),(1447,67101803230257777208434838),(1448,8560325195776425787526),(1449,136349576364152),(1450,1139514621721690279),(1451,609136625549358421578226122914),(1452,9150598490336890331256),(1453,1117016417612955768),(1454,9445881522749135487096),(1455,3579064689608527888401),(1456,8412404431376664789092),(1457,1139537714687156393),(1458,12396648911232129663009),(1459,138548599619708),(1460,8523427187534893187208),(1461,860280448634601605),(1462,14905541226988136898592),(1463,1040432680335081608),(1464,270245116042616837),(1465,1112504567017422995),(1466,9187523510829667180641),(1467,15503843494),(1469,1116976830026424440),(1470,8412724196295184293984),(1471,1153052362330144975),(1472,8412471985919958523928),(1473,8412526037911579992116),(1475,981899631423553588),(1476,9445795942808659026095),(1477,1008892084880678937),(1478,17181909145),(1479,139102046617628),(1480,396339308874858513),(1481,9408843893572164190248),(1482,139654956302364),(1483,1144051210187161700),(1484,138001461330070),(1486,1148544912465641617),(1487,396332711805108244),(1488,8191340761509778399382),(1489,85772108308513),(1490,574467049676829815366884728854),(1491,1117019159478968419),(1492,16980582631),(1493,9371981909726180876393),(1494,124807321944214),(1495,9371981942711529709673),(1496,8486529193585601749044),(1497,8486529178192438960152),(1498,1035953269560516713),(1499,828755251108716649),(1500,124809201172684),(1501,77077581330112742876848290),(1502,77077581330115491655917730),(1503,139103254085660),(1504,29139474219027),(1505,3247018787734326247443),(1506,810730955048255540),(1507,139104864895072),(1509,16979877916),(1510,53330475188249),(1511,76776124606903092450131993),(1512,423388398658183190),(1513,572010484896292889),(1514,515044718016653673351596875918),(1515,62871669679760696772010126),(1519,9445881522744638799900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5c17e82790455 0x2e3c375869d0122 0x5040a581531796 0x5bc2588af307c6) (w 0x15042f383df0906 0xbf623884750882 0xc9c12583051571 0x1e24538855f0656)) (q (w 0xe921efc2d10a82 0x22742b083270416 0xb442a0898d074e 0x157c3ad889c8417) (w 0x230c2c143a58ac6 0x82c1d2832b0496 0x11c422f854107be 0x82e22082fd05a2))) (q (q (w 0x52c3938bdf0e21 0x71c25c43a588ea 0x67410685630882 0x1d6c4c68789051a) (w 0x247c2ee881f0b46 0x117c2a083a50416 0xba0e3c2fd08e2 0x227404983f304b6)) (q (w 0x1c445e58b8f0d3a 0x2d040a0814b02a6 0xbe23884750bce 0x2440ce8bd70419) (w 0x2e3c34e828d07e6 0x52c0a987111796 0x17742d18b410282 0xbf40e3802f123e)))) (q (q (q (w 0x2ec2f3847508e2 0x71e12d820c805f 0x92c4ef83d30fd9 0xbf638c89590417) (w 0x1bec1f980910455 0x5040a481450dba 0x1d942a0877b05fa 0x13d45bf422b8e32)) (q (w 0x1b741f98bd685fb 0x24c19581410292 0x8ac44e856313be 0x11d42388a3f0e32) (w 0x1cfc05d854105a2 0xcaa115c02f0eca 0x156c17e420b8416 0x14544a042fd94a6))) (q (q (w 0xfcc0488bd7041a 0x82c0a081490dba 0x1c6439f854105be 0xc145a682a48417) (w 0x1b741f98bd4874b 0xe9419481410292 0x277c0e781ab0126 0x6840ce820d0ac6)) (q (w 0x82c3bd828d02f6 0x11c451f871905fa 0x17742cb85a308ea 0x1cfc3b2822b123e) (w 0xbe05d8541005e 0x2ee0ea81b3039d 0x202407a802d019d 0x784141859304d2))))) (q (q (q (q (w 0x2a2067c7610306 0x24409d40f580f6 0xaa406d863e8417 0x2bcc30e89088457) (w 0x52c257802f083a 0xbf423a870e85fb 0x263c49486ae85fb 0x22c43b043a582ae)) (q (w 0x14da1e9c18303c2 0x17c4bc43df80be 0x158e02f88f48ac3 0x26c22c1c14b15e5) (w 0x110457984b102a6 0x2e522e5c0f3021a 0x196c0d945dd8c3a 0x5fc39c86c3039e))) (q (q (w 0x9b231fc8c70aaa 0x16540e780b1030a 0x33c31f84bf09ba 0x10a4021831f063a) (w 0x280c57983090856 0x17742eb85d510c2 0x12bc01785cb0812 0x43422082fd09fa)) (q (w 0x1faa021c58301e6 0x12fc46340b1936e 0x131c266817f0b12 0x177425883ad0756) (w 0x160c17e84fd0086 0x12bc017861d0162 0x110425840438882 0xf044178b04819f)))) (q (q (q (w 0x10c5ca80cf077a 0x160c257802f0c3a 0x1f842de822a8087 0x1e243ad87eb0aba) (w 0x1104079810d1686 0x12bc017861d0972 0x10c23e84810906 0x33e17e84410296)) (q (w 0x10c06784830bb9 0xf9a021c4af005e 0x1a7c29b84b916be 0x33e2208671072a) (w 0x17dc44e825b1539 0x1334284817b134e 0xeb41d587e10dd2 0x12e42ae83e307ca))) (q (q (w 0x15845a18789019e 0x1c243d587eb0eb6 0x160c241848108fa 0x13f4257802f0c3a) (w 0x52c021844105fa 0x2bcc5b284b082ff 0x2bcc0a885f4898f 0x26ba2aec17f0086)) (q (w 0x17c4fc80fd135a 0x33e22084fd019e 0x5ec0c189d90f11 0xeb41d584cc8b07) (w 0x54406785830972 0x1c243d587eb0e4e 0x1574241848108fa 0x12bc01785e70c3a)))))) (q (q (q (q (q (w 0x10c22082fd09fa 0x52c5a0404382fe 0xbc30e87d7019f 0x10c25e8043095e) (w 0xb8c128832a8087 0xbf62a7858082ff 0x12f6302823d0aa9 0x13361fb83ed1525)) (q (w 0x2bca2aac98b04f9 0x22a4021455d88fa 0x1560e080548087 0x160e1a984271749) (w 0x1f622e5c25b1115 0x2bb20f9c7eb03e6 0xcaa2eac5170692 0x247c16884b90f22))) (q (q (w 0x17762a085d90c3a 0xeea2fac3ed1599 0x11ec4e2463f855a 0x18fe03f863e8cef) (w 0x2e417d469d8086 0x282c588469f8182 0x14741a4837e8e17 0x1ce642d827086ff)) (q (w 0x1e462c7842509bd 0x2bcc24186770e11 0x17ce34e85f30d3a 0x273a3f6c08d0d75) (w 0x109c29b80270e66 0x1cce32d80f901fa 0x1ccc06080b903bd 0x1cce33b8af283bf)))) (q (q (q (w 0x33404b80270cd1 0x113411a82bf04d2 0xa0c13f80f901fa 0x256416f80bf179a) (w 0x2b6c27140278882 0x77c2c784250f22 0x25e33983950d7a 0x14ca0efc4410971)) (q (w 0x1f40ab87d70692 0x1ba44ee852304c2 0xf941d683ab0e4e 0x25c0ef83e3004e) (w 0x107439987eb0f56 0x1a7404c8043038a 0x2bcc23e84810906 0x1e22013c4410be6))) (q (q (w 0x120c23d8027138a 0x27143f0402795e6 0x2bcc23d8483004e 0xa6a013c69d0132) (w 0x2f34182885b16aa 0x25e4ff82a705a2 0x25c0efc0e510a5 0x2bcc241873301a2)) (q (w 0x54401385f30086 0xd244b940278be6 0xdb4238801a812f 0x175422f8381079e) (w 0x2621d5c34900fe 0x2d8c51484d10f5a 0x6662a084c10332 0x1c5420880150675))))) (q (q (q (q (w 0x6e414881dd12f6 0x11c42dc85d91216 0x2fc47d42918c3a 0x18742ff896287cb) (w 0xa4406484e6884b 0x2fc16f83e501f2 0x13d402185b9084a 0x2ec40a88bb50986)) (q (w 0x9c34e8bb30882 0xf960b78bae8523 0x9c34e8bb30522 0xf9430e893e8523) (w 0x2ed434e8bb30522 0xcf2148c0270086 0x117c44b801f0036 0x150430e881f08e2))) (q (q (w 0x1e2405f87b687cb 0x33e0bd80cf0e12 0x12bc23a8bcf0dd5 0x25cc26883e5019e) (w 0x10741a483ab09b2 0x28a42a0802709ea 0x7aa067c0430522 0xbc444e8b27036a)) (q (w 0x33c1538197165e 0x13d402182911452 0x64457a40cf804e 0x6f403f860b16de) (w 0x26415680c3176e 0x33c0dd802709ea 0x37c30542918086 0xbc627a80c3176e)))) (q (q (q (w 0xf965a380eb0c15 0x9c40db83730835 0x16f41f2841312ae 0x1d6a0dbc0d1054e) (w 0xbc40db86ef02de 0xa4415380d1168e 0x33c2bf802709ea 0x10c06781990086)) (q (w 0x18e2013c02709ea 0x634328862f0f36 0x8d41338269019a 0x9fc07c844d0506) (w 0xb7c05f832b064e 0x33e5b880fc8087 0x10e16f80bf0086 0xf4c0c6c2df177d))) (q (q (w 0x29f40d789d30762 0x1efa0ccc0270306 0x1d943bd81991152 0x23743064199804e) (w 0x9bc154828b155a 0x2f45e1863a84e3 0xcac18389850523 0xbc62228145064e)) (q (w 0x24ec3df817b012d 0x201a04bc027035e 0x158429382f10522 0x111404b8bcf028a) (w 0x18a40cc82710df6 0xbc3b28a530c3a 0x9c3c787c30f82 0x2f4403409788ce))))))) (q (q (q (q (q (q (w 0x9c62c886268333 0xb4417c8b8b0655 0xe14025837a85f3 0xf9607582a48097) (w 0x165432a82690c65 0x109631386010362 0x1bea0a1c1430db9 0x119c01380970c7e)) (q (w 0x18a40e987ca89b3 0x163456741d3804e 0x24cc40c860506ae 0x2c02273c309060e) (w 0x137421784290ea2 0x2bf406087d089bb 0x20643c88357084a 0xc1c25f86031266))) (q (q (w 0x2d3439c44258612 0x14ce39f82a701a2 0xd5c5e780bf08b5 0x109427384dd09c6) (w 0xc1c18485330ef6 0x1f0c3c781c5060a 0x9c22285ff097e 0xfac1fa8014884b)) (q (w 0x13760a28a9688b7 0x1cfc29983131195 0x1dec26e8bce89cf 0x74c2ff842509ce) (w 0x136423380270f7e 0x119c41b41d3812e 0x10ba0e9c02703a6 0x26421abc0cd06ae)))) (q (q (q (w 0x51402144258816 0x14741d54043888a 0x25c013841d0df6 0x2efa1d5c46703a6) (w 0x9c26281c50086 0x1364273877a89b3 0x74c1d58467004e 0x119c3e04097812e)) (q (w 0xba0e9c097004e 0x2aea1d5c0270db2 0x1d8451f833f07d6 0x63428487650f7e) (w 0x8ac0e980270ef6 0x9c39f81d30b7a 0x136616a8326831b 0x195c05d44dd860e))) (q (q (w 0xb8c4d3866102f6 0x1d943e1832b05f2 0x2272171c6fb028a 0xbc217cc5f7153a) (w 0x181c18d858f0082 0x269c0bd895d0b12 0x1af42018b1305f2 0x94412a865d0dba)) (q (w 0x1cfc26d82e30496 0x121c24485610132 0x1e3c3e185270002 0x11140a284dd0eca) (w 0xeac01785090df6 0x9c3df818d03a6 0x28fa000c027177e 0x6f44f7838106be))))) (q (q (q (q (w 0x144415680c316de 0x40e9809900fe 0x139c000402f804e 0x28fa000c02f004e) (w 0x262017cb7d142a 0x13d45be802f036e 0x74c013873f0002 0x7041f2400188ce)) (q (w 0xbe2938660804f 0x6ec15385bd1631 0x441581d2831b 0xc5c0f988ce8003) (w 0x60c4e041b78fd6 0x1a0a0f9c7cf03a7 0x12544da42e3892a 0x1f8c3108a1e85f3))) (q (q (w 0xeae3da85bf088e 0x18640e1860f1069 0x74c3c087f5161a 0x25543b584f9107a) (w 0x136c2df832f0f9e 0x42a0e9c2b101c6 0x13ec26f432f80ea 0x14b4295884f07cb)) (q (w 0x14b429583e489bb 0x16fc071843b06a6 0x139c544876a89cf 0x103c21d835309ba) (w 0x1c0407181d30fc6 0x1fac3da85bf0756 0x204c35641d3836e 0x1254584840f106a)))) (q (q (q (w 0x1fac3da81d30f86 0x103c077893683a7 0x137627a85dc8757 0x9bc15081ab0e95) (w 0xd4c52544e78a56 0x60c3b588191692 0x13dc273878110d6 0x139e2df852b0a52)) (q (w 0x13841a981ab1495 0x233c0a884dd09be 0x14b429584e70f9e 0x1f0c07787eb0b7e) (w 0x6dc3f587b50756 0x188441e43ab83a6 0x1ed41d587e30fd6 0x13d428c81f28757))) (q (q (w 0x1dac3c0862111c2 0x1e020f9c2af0556 0x30433744dd947a 0x5a40568633081a) (w 0xe4c0fc852f16be 0xae2056c79b0a5a 0xf9c25b847b114e 0x1a8c0d881c5015a)) (q (w 0x1a34349868f0cb6 0x137c270804506b2 0x14ac1c581f70722 0x1fac0f988cf0a5a) (w 0xeac0e981b70f6a 0x17743e740458e02 0x233c02284f509ee 0x1ed43f581f30fc6)))))) (q (q (q (q (q (w 0x1c041d581d3036e 0x1daa022c70102a2 0xaac15387e307ca 0x1f0a056c52d0a56) (w 0x2b426e41d385c6 0x2b6297852906a6 0x2b40f9c40f0869 0x2602056c4950b7e)) (q (w 0xa4c05687e70c3e 0x1143e1849503a6 0x1fac3da87010756 0x1ed43f5880d036e) (w 0x14ac27d84e0808b 0x26f405840ad8a5a 0x2c63da80450bfe 0x1044268854308f1))) (q (q (w 0x6de1a48a810b4a 0x1f220e9c5391479 0x38c15241f98c56 0xefc2c7842886b3) (w 0x52455b438b946a 0x5dc0bc85aa8723 0xeae000873a8727 0xcda031c0630c0d)) (q (w 0x3e21f2c0f101d2 0x2892012c0fb004a 0x1982206c2e505ae 0x160a214c9c7133a) (w 0x1b5224ac3490a2a 0x16a44fb44df80f6 0x44408b830089c3 0xc02069c0d315aa)))) (q (q (q (w 0x4960928301858a 0x197433d816f0615 0xf401f84e289cf 0x26c228cc75101f6) (w 0x21dc368451d849e 0x14ce0a688768a5b 0x7bc03480730c15 0x1a606182ad0376)) (q (w 0xd8c0ba817909e1 0x29c2061c73b0b76 0x1de2278c4a5093e 0x18ac54d457f8002) (w 0x171628985c48b1f 0x16cc15880db02cd 0x177637785d58ea6 0xe4a2f9c2ad10e1))) (q (q (w 0x259440745f7881e 0xb84146872e8c03 0x180e0b9817705a2 0x248a2ecc5d90bed) (w 0x17de2848603101e 0x1d1a307c2ad10bd 0x142406145f78bee 0x17dc3ab80010c33)) (q (w 0x148c39545f78e8e 0x18a6154828a8c3f 0x187a31fc17302ee 0x1bdc39b86b103c2) (w 0x180c2f7858d0c7e 0x74000875702e6 0x1bda30fc0190026 0x17bc2c6863f03c2))))) (q (q (q (q (w 0x10745a8807f0d5e 0x5cc44686b10c06 0x1d5c2fb84db02f2 0x4c00e80190002) (w 0x60c307872a8c7f 0x196e314872e8c1f 0x18fc19f84cb0c1e 0x22343588bb5097e)) (q (w 0x136c0bc817302ee 0x64009801d0bee 0x183e2ee86ef0c3e 0x22943a4802d1679) (w 0xc941a98a7d03c2 0x17cc182843b0d5e 0x5dc2df835901c6 0x103c3a6873502ea))) (q (q (w 0x4c35f84f70c06 0x1caa1acc019003a 0xd6414181830be6 0x7400986bf0c06) (w 0x21b44cd43598032 0x11c422f83a706ba 0x4c00e80190d7e 0xd662fb83590eae)) (q (w 0x1d0a2ecc5b70bb1 0x5e40b98359157e 0xd660b981770cb6 0x17ce24f84a5074d) (w 0x5e40b9854109ad 0x1774307835889af 0x5cc55f43598dde 0x2c5c397417982f2)))) (q (q (q (w 0x119422c83a68bbb 0x187e07789268c1f 0x15ee07d857b01f9 0xc8a319c0b90c65) (w 0xc8e25f862713a2 0x25740e582110ca5 0xc8c19583270582 0x72e25f80030016)) (q (w 0x62c0e485571265 0x18e42e786c30ca2 0xaf400189830cce 0x12fc3138a328317) (w 0x62c2f484c88583 0xaf410b82c11306 0x165447f844b0396 0x3ec07c80b9015e))) (q (q (w 0x22440f0418b897e 0xaf60a988768397 0xfee1f883fb1319 0x112e25f84f90791) (w 0x286a2f4c64d1435 0xdc313c41b0b36 0x19464aa87f08c7f 0x894142860d0c4d)) (q (w 0x77c15042858fe2 0x87411487408c1b 0xaac3c4462783fa 0x1e242f487f08ca7) (w 0x196e2628b968bd3 0x194414286530bd1 0x1c9a142c7f10f12 0xa0a2f4c14508d2)))))))) (q (q (q (q (q (q (q (w 0x12b2328c0bf05d6 0x1c2439380bf05be 0x194e1708aee895b 0x5ec25684750fe6) (w 0x2a041a48a84895b 0x18fc32d81a68cd3 0x1664555465b84f2 0x68c114865b0b92)) (q (w 0xac413c863f034e 0x196e22d83848c7f 0x12b63f8863f0959 0x43a31fc8110211) (w 0x18fe0ae863f0062 0x19be25685250fe1 0xdc54086270351 0x189e2cd82790836))) (q (q (w 0x189a341c4611319 0x7962d7882703ca 0xa72313c5210b85 0x18363ad860d16d6) (w 0x2b4a0f2c1e50c4d 0x39c4c9462781ce 0x103c01b841a8d1b 0x1a7648786ba8d1f)) (q (w 0xb7c15087270372 0xa06140828304ca 0x9f40dc82650c19 0x1fcc48782e10d76) (w 0xa0405f88eb0e4e 0x77c0bd85b3055e 0xb7c5ca87f28503 0x76c2e4460d85c2)))) (q (q (q (w 0x183413e8265053a 0x6442d982af1666 0x7940bd875b0502 0xa14256866f0e12) (w 0x5ec57741db8fe2 0x11cc230801483cb 0x16ec1b488c08503 0xace1598a88850b)) (q (w 0xda63f08baf137d 0x1f5c207817b105a 0xdc34644ad867e 0xda43eb4037895a) (w 0x2b0401b81da86d3 0x8541954037911e 0x104c20d44ad8436 0x19be23487ca8c1b))) (q (q (w 0x2b74036860d0d75 0xb9c39346a38a46 0x92c12c832b1402 0x230c2c346d98eb6) (w 0x1f2c31681510db2 0x1fcc2e085230d46 0xa9c3de84450002 0x132c2c3c33f0f12)) (q (w 0x2b8a316c59104ca 0x6543168baf03be 0x9940bd8789054e 0x5ec3b98653098a) (w 0x18b63de80010fe6 0x1a8e27e82e107a5 0xd0411c82bf163d 0x1b660e7832513f2))))) (q (q (q (q (w 0x1a0431c826b0c5d 0x17a43e5426b8682 0x270c07e8bcd0bd3 0x9ac001805f005a) (w 0x111402087ab0fd6 0x76c0bd80370f7a 0x1fac36c824d0b26 0x10435185910996)) (q (w 0x1fcc222859309fa 0x76c01b87bd0002 0x1a1c4cc400382f6 0xb619089850af6) (w 0x32c212868b00a1 0x9ac1368681035a 0xb40e789f90682 0x1a8c00182d705ce))) (q (q (w 0x18b427e84cb0082 0x1eac3f5853d0a76 0x111400087f302f6 0x16440ed80370f7a) (w 0xca2001c5390b26 0x152a016c6410bd2 0xb415f80518472 0x9ae0bd87eb039e)) (q (w 0x7145d5834909fd 0x10942c1842c84db 0xd2420185150196 0x198417083210cbe) (w 0x934374899d0bde 0x1fcc3f5826b04aa 0xdc3de84450002 0x1f5c13685930b1a)))) (q (q (q (w 0x9ae0ed85390006 0x54402b87990f95 0x9ac12884ad03aa 0x14e40ed817b04da) (w 0x1e22135c0030fae 0x9ac3b981970ca6 0x1fcc0bd80030fae 0x76c01b87bd0002)) (q (w 0x1ef400087f3130e 0x1fca001c1db006e 0xdc3de80010bd6 0x26cc264426b83b6) (w 0x14401642bf8fae 0x1dcc0bd87eb039e 0x29b42a1868280a3 0x2eac13685bd0982))) (q (q (w 0x9ac2c482bf00a2 0xb9c39389ff0ee6 0x1e2416882e505ae 0x1fcc0bd8003157a) (w 0x76c01b87bd0002 0x28040ef84ce80a3 0x17c2135c2a7032a 0x1ef400087f300a2)) (q (w 0x1a72028c1db006e 0xc143938a5f03be 0xb441958325028a 0xafe153819513fe) (w 0x26ca265c1510cdd 0x139a136c77304da 0x12b419587cb05ae 0x8e43f584cb08d2)))))) (q (q (q (q (q (w 0xb429c826d039e 0x1fcc15f817b0ee6 0x1fcc44c87270002 0x1e2402887bd0002) (w 0x1fcc0bd8003157a 0x76c01b87bd0002 0x12cc1df83e6805b 0x12e41d680518972)) (q (w 0x261435284690f96 0xc844ff877304aa 0x1e243f582d105ae 0x1fcc0bd8003157a) (w 0xdc3de8001088a 0x1aea136c02d03b6 0x55c487898f1252 0xafe22280fb0192))) (q (q (w 0x243c4c787ed014d 0x2a21f3c0c902ae 0x10b424a822702ae 0x3e400684250816) (w 0x15c02d805f07ce 0x9543748403057e 0xc55e87ab038a 0x1fcc016824b02f6)) (q (w 0xdc3de84450002 0xda202dc11d03b6 0x65c0ca818d0b0e 0xc9c182805b0ee6) (w 0xc55e878904de 0x1ef400087f302f6 0x9b429c81db006e 0x9bc3ad826a80b7)))) (q (q (q (w 0x16e265805a8153 0x132c23484b30f95 0x11143ad892708f6 0x55c0ed80370f7a) (w 0xb43b982550dd2 0x1f5c4d98970832f 0x6860bd81a104d7 0x65c0bd819d04d5)) (q (w 0x2af43c481a103be 0x43f9817b0006 0x16c0ed80370f7a 0xc55e87890152) (w 0x1ef400087f302f6 0x152a02dc1db006e 0x1fac3b98251133a 0xb9c0a28327046a))) (q (q (w 0x2b52054c0010fe6 0x77c35d89ff0602 0xa9c0c7819514be 0xb9c19383050152) (w 0xb402d8727028a 0x5ec0018abd0f12 0xdc3de80010fe6 0x34c35d400383b6)) (q (w 0x1e240c7819513fe 0x76c01b87bd0002 0x17b2016c0030e12 0x99c2c6854b095a) (w 0x5ec3f5802d157a 0xc14420832b046a 0x1ef400087f3064e 0xc38481db006e))))) (q (q (q (q (w 0x1ef400087f305ce 0x1aea016c1db006e 0x2acc3cc805b80d6 0x59407a40a9956a) (w 0xcac12582550dd2 0x1dcc1ff80a9044e 0x12041d689b08153 0x17442f88b030972)) (q (w 0x110419585ef04aa 0x1eac3f580a90f96 0x43f982e70ee6 0x1ef40018709005a) (w 0x16a016c1db006e 0x9540ea89b3156a 0x1fc02dc0570ee6 0x5ec018807b0dd2))) (q (q (w 0x34e40881068153 0xa0a07ac0a902aa 0x9a4129824f0e42 0xb8455e832b04ce) (w 0x3d401181950f12 0x1c243f9817b0fd6 0xdc3de80010006 0x3d6016872703b6)) (q (w 0x6543c482e103c9 0xdc3de80010fe6 0xab4082419783b6 0x5840cb81059022) (w 0x1c9c05480f50dd2 0x76c0018709005a 0x65e220866e81eb 0x20ec0518a0b0dd1)))) (q (q (q (w 0x1eac3f582310126 0x77e17081ca8343 0x66c0cf87890fae 0xbbc5778788833f) (w 0x834089812905a2 0x12041f181a1033e 0x267425c898d08fa 0x11cc23084b3138e)) (q (w 0x43f9817b0eb6 0x554069866f006a 0x2a407a8773032e 0xc384802d0e4e) (w 0xb60ed80370f7a 0x26340a988d10dd1 0x11a423984610f96 0x2a60008031006a))) (q (q (w 0x1ef4054814101a5 0x16c03d86e881a7 0x1c240bd80a901a6 0x76c01b87bd0006) (w 0xd4045405b805a 0x24405380a3043a 0x119422c898d07f6 0x1ba43e5807b0153)) (q (w 0x16c39381490296 0xb40a080030e12 0x1f2c03c80a880b7 0x1c9c0a4814b0dd2) (w 0xd446840a98282 0x26340a981050dd2 0x11a423984610f96 0xd605481410002))))))) (q (q (q (q (q (q (w 0x1ba40a9863f0f95 0x16c01a81e300f2 0xdc3de81db005a 0xcaa001c0030e12) (w 0xd6173802d8292 0x21da01bc81111e5 0x59439386e905ce 0x1fcc3b9814102c6)) (q (w 0xc39b405b8002 0x1e2400087f305c2 0x1f5a03cc05b006e 0xb8403c80a98396) (w 0x1fcc3b980370f12 0x2c3a01bc00100b6 0x103c4fb898d0926 0xde01b87bd08b2))) (q (q (w 0x106a02dc3630fc9 0x104420d40798b4a 0x222c11f892081a7 0x42207ac08d07aa) (w 0x147c55241058562 0x65e31189da82c7 0x11e20cfc06b0ded 0x520d0c397073e)) (q (w 0x29c20edc8ef06ba 0x78e22783d10766 0xfbc0f2c45914e1 0x38406b86f6843b) (w 0xfb41ec82cc81af 0x76c21d40e180ea 0x103c23888470942 0x9b63128a1e84d7)))) (q (q (q (w 0x9b2135c0ef04d5 0xbbe3c382bf8b66 0xc061f783f914e1 0x3c41b4c0e90ded) (w 0xf6654c878487ab 0xf9e38889650059 0x16c246834314e1 0x79202dc40f050a)) (q (w 0x2ec456481e588ca 0x11542d5405b80b6 0xfb62a184fe850b 0x1b54223814f01f5) (w 0x15c03f807d0de6 0x103c41680c913f6 0xf442508a70829f 0x2e0c4da814f07ea))) (q (q (w 0x1dea0a7cac11762 0x202a02dc14f00b6 0x16fc21f414f89e2 0xecc10e43ef81de) (w 0x1d541a88788843b 0x11840a5871087f3 0xfcc0a986d487f7 0xf8c25c83fb14e2)) (q (w 0xdbc20d43fb8766 0x204c06b443f881e 0x1de4207843f086e 0x78c22384410de6) (w 0x115610e877a887f 0x8743bd83fb087e 0x18442b985c2843b 0x78c10e87850b5a))))) (q (q (q (q (w 0x11844b243fb88a2 0xfec3c4843f901e 0xfee10e878505de 0x2e1a0f9c5b103e5) (w 0x13fa1fdc3b307f6 0x110c25c448d8a8a 0x115622a815107c6 0x1154379857715d5)) (q (w 0x11561fd821d0f0a 0xbba1e7c3cf03e5 0x29c41fd8913087e 0x11543bc83b3079e) (w 0x78e0f1821d0f0a 0x29c210ec52315d9 0x2a821e7c4a1094e 0x1d452643fb8802))) (q (q (w 0x11562db869a887f 0x1e142bf835d0cfd 0xda2265c5e705de 0x15fa1b4c437106a) (w 0x179c177878507de 0x1e142bf84a70996 0xfbe33f85e705de 0x11562af84a508a9)) (q (w 0x1e142bf840f07dd 0x18221f7c5e705de 0x55c30f44a5897a 0x78e0f184ba897b) (w 0xa821b5c36b14fd 0x132e2df827701d2 0xdfe036836106fd 0xd9421b89f7079d)))) (q (q (q (w 0xf9a273c0ed081e 0x113c0ed847304aa 0x1e1c3ae8b0f11b2 0xfbc03f80750dee) (w 0xf9e39784e709be 0x197206bca0f01ad 0x17ac10d84ff933a 0x1af433985d10bde)) (q (w 0x86e3c087750aae 0x50410d83c10969 0xfbc3c383a9020e 0xf9c40c87490476) (w 0x1dec2ff814f00b6 0xd4c405847b126e 0x103c06b85b70876 0x53c1b1877e829f))) (q (q (w 0x35c20785b70876 0x1df41a7841a829f 0x127c2db8a91029e 0x53e06b840f1016) (w 0x282410dc8450e21 0x35c1f7878707ce 0x286a06bc14f0f12 0x35c3c285b1110a)) (q (w 0x11cc451871081af 0x53e1e782ef0b9e 0x103c4fb872f03b5 0xd2c05986f68477) (w 0x106c11d84510b56 0x7cc26185b1081e 0x53e0a786f51546 0x53a11dc51f0709)))))) (q (q (q (q (q (w 0xf3c4da414f9582 0x53e207814f13ee 0x111c23986310e21 0x1e1406b86f3079e) (w 0x29c20a7c47b029e 0x53c3bd849308ca 0x114c5b9414f889e 0xda41ea81db0872)) (q (w 0x1cbc273834b0dee 0x103c20d814f081e 0xca20a7c40f13ee 0x12b441d42138426) (w 0x1e22177c9dd0582 0x2aba1b4c14f1532 0x1521e7c34b07ca 0x2b1a02ac06b06ce))) (q (q (w 0xf9e25f89d10a32 0xe2a21dc0c10c65 0x1bb425b438b877a 0x87c3fc43bd8906) (w 0x2fc38b42c38586 0xa41a044518df2 0x124e05f87c48053 0x219225ac0010f4d)) (q (w 0x21e2273c5bd06ce 0xa5431e44198832 0x7a14ac26f0512 0x210c27783d7128a) (w 0x9bc20985ab0bc6 0xb1c14a85bd0982 0x16f420985ab0596 0x83214ac26f0982)))) (q (q (q (w 0x7426081bf14ae 0x8b414642cb852a 0xb2c5ab819d09a6 0x13042de801d052a) (w 0xd3419c419d84de 0x13bc27681750382 0x8b60ce84c10b7a 0xce4268856f06f5)) (q (w 0x8b4273834d0692 0x140c0ce84c102f2 0x8b60a28a0c833b 0x9a14ac24d0a95) (w 0xd3c26840278b7a 0xa6c13782b88597 0x1434575434f854a 0x11642328a9289a7))) (q (q (w 0x17bc2e9854a89df 0x13bc3b2844109d2 0xd4193824f04a6 0x1dac54a86d30292) (w 0x94e000877105ce 0x1c3c083890f1649 0x94e129850d9636 0x1d943b984410b15)) (q (w 0xd9c284877709e6 0x134c3b78aaf0ec6 0x1d8c3b78b7704a6 0x15be3788aaf09a6) (w 0xa6c0f882751099 0x1a4156807f15c6 0x2c7437d40698a22 0x1e408f45738c56))))) (q (q (q (q (w 0x1e6284837b0aea 0xa6a2bac2550069 0x70402a8a51025a 0x56c43b86e480ab) (w 0xa7a096c2e10282 0x104c13b80b50256 0x56c170852c8257 0x8ac0848a710282)) (q (w 0x16f41ce83a30732 0x4ac084432f865e 0x4ac02a832e8257 0x169c27340558b7a) (w 0xc9c1828509054a 0x41a095c1c10b7a 0x4ae095806b0282 0xcbe17382e10435))) (q (q (w 0x1232095c06b0256 0x1d4368448d8692 0x139e4878107152a 0xcbc48780750ded) (w 0x1f922bbc2e112ca 0x1d419c86c9066e 0x243c273810702a6 0x524368457b8282)) (q (w 0x60c0ea45878042 0x52438d871109fa 0x72c26f458984aa 0x161c55a85890dbe) (w 0xaa402b807500f6 0x15ee0a0857b020e 0xce419b85090701 0xe14069845a8b0f)))) (q (q (q (w 0x1e122c4c34b0a12 0x574245412d825a 0x9dc05a81070232 0x179c2c485870826) (w 0x161e079835901b6 0x8ac2bb857b0655 0x36c07983590b7a 0xee41db822f0496)) (q (w 0x2ad40d3806b0212 0xbfc0838075038a 0x179c2de822b121e 0x104c05a8117041a) (w 0xd6406d82770c6e 0x203c01b42ff81e6 0xfac45a848b0c46 0x142417f801f0ab6))) (q (q (w 0x83402a85870206 0x15dc31b8119022e 0x104c13b80b5121e 0x8ac2f38011002e) (w 0xd642de80db038a 0x1d42c4403781e6 0x15dc2bd80370a5a 0x16f402a822b0256)) (q (w 0xde079835901b6 0x1ec0ad84e70b0d 0x8ac0958037012a 0x3cc1ac85bd01b6) (w 0x193c0aa81b6806f 0x8a40d180750f52 0x140c44f834909a2 0xb439140558982))))))))) (q (q (q (q (q (q (q (q (w 0x1d412a87a5121e 0xb8454a81070dca 0xdc3c2812d0256 0x16f411584d301b6) (w 0x1a2016c0f306b2 0x203c3b940378376 0x122c04ac62300d3 0x47428485a5116e)) (q (w 0xe7c536855b07d6 0xb84129850d072e 0x1d743b1876f0382 0xb401b856f00aa) (w 0x16f455784d30456 0x3cc1ac80db0bce 0x8d41d6883a805b 0xcac19385f1006f))) (q (q (w 0x1b3a02ac9c7133a 0x285c31a4103817e 0x178402741178ac2 0x200c307404f8b3e) (w 0x180c5e6412b881e 0x1d5c095873f025b 0x504433412b8bb2 0x180c3118305064e)) (q (w 0x1d5c096873f07fe 0xc14095873b0002 0x2b6c40c412b86b2 0x90445c41b78e92) (w 0x17b2129c19714e6 0xbfe1728325042a 0xe5e3ff823d1445 0xee622c84650f41)))) (q (q (q (w 0x28fa269c5f70ba9 0x136c04b44e788ce 0x143624b89ba812f 0x249a296c15f102d) (w 0x2e45e0456f82ae 0x7de0fb851c8af7 0x1a82210c4210b05 0x265c21441f783ee)) (q (w 0x146627b85188853 0xf9a02ac99700a9 0x13dc3ea43e789ee 0xffc0cb451d8fbe) (w 0x137629484dc832f 0x123a1f6c34507d9 0x1ca2247c6230bbe 0x984478452990ba))) (q (q (w 0x7f60fe892c8b07 0x161e3df8a7d0f81 0x13222c4c5d10bdd 0xefc511458b8422) (w 0x2a0c10643c18782 0x4ea2e1c5a704ea 0x175608881290586 0x1dc204bc0970e49)) (q (w 0x8f427245e38002 0xad42e3423d8472 0x12bc0fc8a1e8b8f 0x56c08745e98b66) (w 0xb444f182888bdb 0x17b437382550656 0x9e427587870ee2 0x1b9c16882bc89d7))))) (q (q (q (q (w 0x1dc4275806f123a 0x110450787ba80df 0x17b603a87e889d7 0x17de2ef84a30c29) (w 0xace15980d1149d 0x293c4a385a91221 0x246452886b48c13 0x104454046118d6e)) (q (w 0x18b607988ec8c3f 0x57459c86090211 0x18420aec62d0f92 0x44424546099562) (w 0x17b4209863d0232 0x4660ae84af020e 0xd4c308c45b06f9 0x1eec2038411085a))) (q (q (w 0x374275834b1026 0x4640648101149e 0x182415a87ef02ba 0x2a2435b85ec8203) (w 0xacc03741198216 0x4040ae80ff149e 0x251c018817080df 0x3cc476811881ff)) (q (w 0x9bc437406f80de 0x46627b89dc8203 0x16fc259847b108d 0x5763c2844702a2) (w 0x5c607c83df01f9 0x94612882e50655 0xf643bc814f0f11 0x75a159c4470886)))) (q (q (q (w 0x2b043be81b70582 0x26d421a877f06a6 0x2674259847b077e 0x16dc02d8869138e) (w 0x103c0a7878907b2 0x16e15981510f02 0x1df45d8833f05dd 0x19424a84211416)) (q (w 0x94063800712c2 0x148c3c080f901f6 0xb9c1f1899d0eba 0x12cc1df847d00aa) (w 0x54415984b90eea 0x1e325864309b6 0x153c3be8bb11031 0x24e45cc861b0b86))) (q (q (w 0x243418b86f70372 0x14dc21380230b72 0x199c11880070192 0x271c3ae87810e5e) (w 0x1544b2847b133a 0x1dd425983bf08fa 0x136c0a882b30972 0x1b540ab8582800f)) (q (w 0x1961d48a0b14e2 0xc144f9859f07f1 0x7dc00386410efe 0x25942308065072a) (w 0xefc23e83e300aa 0x267425984b908f6 0xacc0a887750f02 0x16c3bc875d0a46)))))) (q (q (q (q (q (w 0xd2c22d821c800f 0x1c4410d846112d6 0xefc01b405b80fe 0x162419389c70972) (w 0x52c581832b0be2 0x1e044ce805b05ce 0x11041f787870eea 0xa5419540378eba)) (q (w 0xcbc0a5817f141a 0x16e06d87810436 0x1ac26f85770579 0x1e1c06d899d00b6) (w 0xffc53d405b87de 0x1de402d803680cb 0x1dec1ec85ff01ae 0x85c09f403780ca))) (q (q (w 0x120c1cb405b8a7a 0x1bcc06b877883af 0x1b0a0fbc4470882 0x12640f142178742) (w 0x94a0f1c62308ca 0x123c30b8301116a 0x876311872f0ab2 0x1e22118c3671425)) (q (w 0x16cc50f425387b2 0x71a15ac62b0567 0x290c54241c784be 0x110c4e642ef8b4a) (w 0xad43bd83018906 0x170412983690ef2 0xcbe22184b284a7 0x94e1298ae70de5)))) (q (q (q (w 0x29a21b4c0c90f05 0x12b409f43978322 0x1e241298696827f 0x158450b82f08743) (w 0x1e043888965028a 0x94c3c284450eea 0xf7e043890287b3 0xd7c42b83d90eb9)) (q (w 0x3cc04c87870a12 0x1dec0f284690ab6 0x1de20f2c7890742 0x7963c481e5029e) (w 0xe862bf802d0f0d 0x1bcc129878501ae 0x259c3ce41e583ca 0x6ec0f284db0bfe))) (q (q (w 0x2da4111837687b3 0x14145de819303d6 0x2f120c9c1bb1472 0x14440de8bbd072e) (w 0x79439783d90326 0x39449c41938376 0x6f60dd81e504ee 0x7940dd836709e5)) (q (w 0x1dec17c87788447 0x94c3c28447088a 0x64403b8b2885f3 0x8040de82230dee) (w 0x1de20c8c1bb0e5e 0x11ec2198353085e 0x1bcc17c8a3b10ae 0x13c0e281931096))))) (q (q (q (q (w 0x14445dd896d0192 0x1cbc0c8885d0376 0x13e0f2855903ca 0x285c33c80250019) (w 0x1dec21281511606 0x186c1b4862308f6 0x7042cf85a71256 0x1dd439784f31516)) (q (w 0x111415c85590bfe 0x1e143bc86f30a12 0x1d742de81e504a6 0x8743bd4191809e) (w 0x285c217815108f6 0x94c3c28445019a 0x11842398a708327 0x14e43b641bd8e22))) (q (q (w 0x92c4c284030b02 0x6f42ba88990daa 0x15643ba87810c76 0x1e142bf87870a12) (w 0x13c3ae81e504a6 0x74413b850e837b 0x8c02f81850dee 0xd9c4b08193037a)) (q (w 0x14240c8835306be 0x16f437982b9088a 0x1de43ae84fd03ca 0x13e02782530f0a) (w 0x13c12983a10f09 0x101c520861a809f 0x241453841918b42 0x64e2ac848f0c46)))) (q (q (q (w 0x123410688b91155 0x64428185670982 0x64c1a9877b03ee 0x140c537855912b6) (w 0x1de40f285bd0e5e 0x1df426082530f0a 0xfd4019404f809e 0x267c284836309e2)) (q (w 0x1dea0c8c04f03ca 0x35c17186f302ba 0x94c027819107aa 0x13e0f2831703ca) (w 0x180206bc0af0b29 0x1e142bf878708d2 0x67a0aec14f04a6 0x1c440aa821b0c9e))) (q (q (w 0x1c440b786f3121a 0x7dc3bc84831606 0x6461298785029e 0x6443bd84690e21) (w 0x53c2bf87871412 0x1bca0c8c2530f0a 0x5743bd816f01b6 0x1e140a787790322)) (q (w 0xdc3c4414f84a6 0x27d201bc6f3029e 0x1df20aec5b901de 0x157c2b8874b0596) (w 0x220c30a854f0ada 0x1e0c5d681ab0b46 0x1c0e282b9069e 0x20cc02a896508c2))))))) (q (q (q (q (q (q (w 0x54407985b90eea 0x13c3bf83ef0f0e 0xc5c129878503ee 0x5743bc847d0902) (w 0x53c01b877b0f12 0x1e140fb81510966 0x1e3bd803704a6 0x94c3c281f70965)) (q (w 0xdc0a8800708f6 0x2ec40c540078ef6 0x258422d84950efa 0x1c4406384610816) (w 0x1e143bf80f9004a 0x15425c40c784a6 0x218a0c5c2e700ab 0x29c436a809102ae))) (q (q (w 0x116c33883a91416 0x1c4406384610c8a 0x1dd43c084810316 0x54407d805714c2) (w 0x1e140fb83ef0f0e 0x2c0c00640c784a6 0x1bdc063842506ae 0x3ac072802501f2)) (q (w 0x5743bc80070192 0x1e24027877f0eea 0x94c3c281f7029e 0x1e3bd803702a2) (w 0xca4119823709c9 0x5040f14037847a 0xc143118614809f 0x17bc02785cd064e)))) (q (q (q (w 0x13e3c3846912ca 0x13a063c50d000d 0x1c0a787890b72 0x94c3c280c70afe) (w 0x1c0a78789093a 0x12c41d685ea800f 0x31e0a5818a809f 0x2d820a7c8810019)) (q (w 0x3ac35840d981b2 0x12ac3364191921a 0x126c336419388c2 0x39c358419f8922) (w 0x128433641bd81da 0x6f409b41e3894e 0x2240ab81e30246 0x4da0dec08f010a))) (q (q (w 0x2140ab81230322 0x64407a4123811e 0x3d604281570482 0x27e04f80490491) (w 0x23c04f80f5014d 0xf6c0cf8193037a 0x55c230866d07a2 0x1ac204fc1230112)) (q (w 0x27e042809f121a 0x4d207ac7431665 0x83408980f50322 0x2140438743013e) (w 0x55c230866d0122 0x1184336409f8112 0x19b207ac09108e6 0x113c05283b307a2))))) (q (q (q (q (w 0x4dc3a181290586 0x44404f815701ea 0x44e1f8846c81eb 0x1efc221815101f5) (w 0x28405280570226 0x39c37e85d50f62 0x32406c81310266 0x27c0ab874301ea)) (q (w 0x113c239866c813f 0x44409a80910272 0x27e04f80e502ae 0x2961b183cf0701) (w 0x18a206cc859000d 0x127c43e40f584de 0xd841bd41138b6e 0x2a3c17588908247))) (q (q (w 0x4e41ee81348263 0x4d61348b368267 0x64628483630065 0x64e02480470535) (w 0x1c1a0cfc2190505 0x43d9406f80de 0x78e00087ae837b 0x1ec20f2c5bf04d5)) (q (w 0x18408141f78002 0x21ac49289be8207 0x149c5708b6c8437 0x22fc2b68aaa843b) (w 0x47e28084c1023e 0x28f2111c4a31741 0x17a43e442338b1a 0x13040e98ac2846f)))) (q (q (q (w 0x2aaa0e9c19d000e 0x1f2c2e781d30a8a 0x2ea411b84c10606 0x146c08f858f0a02) (w 0x87c11281ea823f 0x3b6076836a83a7 0xac40828a47021d 0x87e1728666820b)) (q (w 0x246a119c23304fd 0x28bc003423d862a 0x7e40a688ba8483 0x2bac50f826d0df6) (w 0x16bc20186dd04aa 0xd2c45642538a0e 0x1b72118c2310d92 0x1c6448682310a66))) (q (q (w 0x1bec0fc82e10926 0x94c5758a1f04da 0x47c3df85070b5e 0x7e457c876483f3) (w 0x8c6155881c83f3 0x16bc55381f9000e 0x1aac37c41f98a0e 0x29b414042538562)) (q (w 0x1be2135c8130b4a 0xf3c03c428395d6 0x7e420e83630c32 0x14cc36d40799536) (w 0x9ac35f83671432 0xb843288717121a 0x1eec141876315f6 0x1c54d8625023e)))))) (q (q (q (q (q (w 0x141c2e482af0462 0xc04135c0790b5e 0x2dd4129428383f2 0x1e40fc841b0b4a) (w 0xa0c54d86250e0e 0x141c57585af0b92 0x2d4229848a80f3 0x1b1c20980e5121a)) (q (w 0x99401380790696 0xb842b9830503c2 0xa0c38386fd0de2 0x172457582af04d6) (w 0x47c2d78231000e 0x18940fc84af0a0e 0x47c05440799536 0x1c17087310ee6))) (q (q (w 0x141c2d785c90556 0x2a6c310807911b6 0x2a62c4818a80f3 0x2bc205ac47d17a1) (w 0x3744cd411f88e6 0x7e61af8b9c8317 0x4ea118c8b510b9 0xb3a129c08f0632)) (q (w 0x4a61298129010e 0x1dc2132c0151551 0x1694409426b95ca 0x28c110808a8507) (w 0x6c132408b814e 0x99620b8b068443 0x2d42171c1451629 0x71c51b42e58696)))) (q (q (q (w 0xb1e16385e485f3 0x2a4c35781110265 0x41c239864f00d6 0x4462558b9280d7) (w 0x1612099c289000d 0xd740c543038956 0x10dc07386ae8317 0x233218cca0f106a)) (q (w 0xbf440c413f827e 0xbf61a9837106de 0x1aba0cbc509032d 0xd0c50788510c1a) (w 0x1c3a1abc5b1081e 0x110c318835d88e6 0x188430a43678ec6 0x9ac42c8327060a))) (q (q (w 0x24240a884730b5a 0xd5c003836708f6 0x29721abc0070556 0x11cc444836783fa) (w 0x13844fb82890b36 0x17041ab86f1056e 0x23e2144c00700f2 0xd5e170835d017e)) (q (w 0x104c21f83b30475 0x1bc41a1872b13ee 0x8ee3b8828906ae 0xa2654685f71525) (w 0xd5e22784a71525 0x1abc0ed80b30831 0x1cac37a8aa303e6 0xd2c26183570b62))))) (q (q (q (q (w 0x8ec03c888f1582 0x7ce13980068167 0x1bc2139c2b107d1 0x1b4c0a08151020a) (w 0x1184549410582a6 0xd7629d85f08563 0xfac28f82311519 0x8c63b9855f0c42)) (q (w 0x43c08480ff12d1 0x2a3207fc007056e 0x203c11842b78c42 0x1cac58d80ff05c2) (w 0xada07fc11d0b82 0x110c2748773062e 0x8ec15880ff0de2 0x2cc3b18771020a))) (q (q (w 0x1884568828881ff 0x2bac37842318b5a 0x1dcc274851f0886 0x9ac38787630462) (w 0x8ec059810501fe 0x3fe16f88f88167 0x1f9a082c3170bed 0x2fc22642318002)) (q (w 0x84454f423b828a 0xb74256832b147a 0xade17a80068423 0x1a0cdc19b000d) (w 0xa2c003418f831e 0xa8e15180068517 0x1a17ac7fb000d 0xa3400342ab8556)))) (q (q (q (w 0xa3e1478006851b 0x1a1b4c7fd000d 0xa9c0034195832a 0xaa61548006854f) (w 0xae2137c26f000d 0x9e40d142b984f2 0x69e13c81a68347 0x1a0d4c2790351)) (q (w 0x237c00342f785ee 0xa1e143800686d7 0x1a1b7c8d7000d 0xa5c003437191a6) (w 0xdde48e8006852f 0x1a1cbc94f000d 0x222400343a191ba 0xf5644e800687a3))) (q (q (w 0x1a1ecc931000d 0x24bc00343db9222 0xfbe4be800687bb 0x1a1fcc79f000d) (w 0x28040034417934e 0x10be53180068843 0x1a219c849000d 0x9e4542445395aa)) (q (w 0x11b6515800688b7 0x1a246c9ff000d 0x193400340d181a2 0x124e30980068923) (w 0x1a24ac745000d 0x24d400344998fea 0x128e5a38006893f 0x1a167c2cf000d)))))))) (q (q (q (q (q (q (w 0x20fc00344ad9676 0xd361a680068963 0x1a0c6c18d000d 0x9e404c44c19036) (w 0x137613c84dc8133 0x1a115c22b000d 0x404003419d833a 0xbbe13c82ee8203)) (q (w 0x1a07ac0f5000d 0x1bc00344df9126 0x9e613c866880df 0x1a270c5c7000d) (w 0x39435f40078252 0xb5c10f412981d6 0x1c129836e843f 0x139605b8bc2800f))) (q (q (w 0x110c27287a3022d 0x13ae407806e89cb 0x115c30581d306ed 0x63407280eb1666) (w 0x6360dd82a70946 0x173c3ff82ff1449 0xbfe10a858a83a7 0x1eea22bc2d1101d)) (q (w 0x13c63e484a38a1a 0x13420bec17d122d 0xd161a285430a2a 0x196a279c59b0835) (w 0x18ac5c645018a2a 0x14943dc45038f72 0x141e54c87b88a0b 0x9540aa80350e2d)))) (q (q (q (w 0x14143b1815b0db6 0x143e12a8ade806b 0x2212283c5070f79 0x140c3d787b90a1e) (w 0x56c36d81550e2e 0x1eec52485050ec6 0x1ee201ac7b9006a 0xbb4283415b904a)) (q (w 0x13820adc15b0f76 0x246443644e18c42 0x56c44280350212 0x120405440358f72) (w 0x9ac3878af30882 0x1e52054c7630eca 0x56e55a8179087e 0x882281c3b308f1))) (q (q (w 0x10440ad83b307d6 0x3fc3f7415b956a 0x56e0ad8a8081ff 0x11e45dc85410595) (w 0x104640787ca8597 0xffc1f5861f0595 0x14541a4837b0766 0xfb430f84788767)) (q (w 0x107400081a106da 0x3f21f6c4af0766 0x51c22384b9110e 0x2b0422887170df2) (w 0x14540ad834907da 0x114623381e287db 0xdb444f817b0ca1 0x1f2438c86fb0342))))) (q (q (q (q (w 0xfb422883b302b6 0x141655a833887db 0xd2403b82ef1501 0xfb43cc850505df) (w 0x2b041d9851502f2 0x56c328870487db 0xfb43f7817b0e46 0x4c43f745059152)) (q (w 0x1c8c28289730a0f 0xfb40ad83490e0a 0x18ac2798a1e87db 0x18942be44f38692) (w 0xf5c27981a10a82 0x1e45a8836d06ea 0xd241d98ac107da 0x1e6423c41a18a2a))) (q (q (w 0x9e42d2806d068a 0x3c0698a811152 0x34e28a83490342 0x116c19d83eb06fd) (w 0xd240bc84130442 0xfac09141a18a2a 0x68454041238036 0x686069847308c2)) (q (w 0x11840d082ef0a01 0x34e28a834901a6 0x884091834d0739 0x11cc54084610b4a) (w 0x34c306851502f2 0xffc16541a18692 0xce41cc839d06f6 0xd24306851502f2)))) (q (q (q (w 0xfd402541798342 0xa0c1a6404b8246 0xd2402581788247 0x187c28a80d30246) (w 0xebc049820c8097 0x24e2af84ab07c2 0x48e25585991349 0x5e62fc8b8907a9)) (q (w 0x68608b80b702e1 0x1dc445d824b0749 0x2cc054876e8443 0x1c3c0a5875f0ee2) (w 0x2a6257811d0eca 0xc5c31184650511 0x66c20b42798b72 0x168c41482b906de))) (q (q (w 0x7044f988b90d5e 0x1c3c486872b037e 0x1dbc3b180010152 0xc5c1a782790eca) (w 0x13fc35e41bf8b72 0x186c2e686e30aae 0x1d2c16083c90a9e 0x1dac0df8769097e)) (q (w 0x1dbc3b184410bc6 0x9e43b286f102a2 0x16e418b834f0356 0x1da43b784f70bfe) (w 0x12c3b341bf837e 0x9e623487648383 0x173c2f3826b0bdd 0x5bc13c42838bc6)))))) (q (q (q (q (q (w 0x4fc19342798506 0x12ec1358094827f 0xfc4234815f0936 0x14343b185e30002) (w 0xa0e3118a76812b 0x524193830500d2 0x178c000870f04d6 0x254369850d0ec6)) (q (w 0x1d92034c4ef08d2 0xe9204ac06902d6 0x1334486822108da 0x54439580590da6) (w 0x1074054870f08c2 0x1dcc00080690eca 0xf8c049416b84f2 0x54422082810972))) (q (q (w 0x1c3c3b9872b0b72 0x420e82790152 0xa32049c0690eca 0x24c15b82218336) (w 0x1d9420e80a90e1e 0x24e137800100d2 0x29640dfc1bf0381 0x344b083530126)) (q (w 0x11ec07985c10ebe 0x3ec0b580f9004a 0x2543b981510882 0x1d9420e82790152) (w 0x10a2049c00100d2 0x2e411a81c18c6a 0x1d7c049874f1176 0x5ac01280f90bc6)))) (q (q (q (w 0x1d940a8844101f6 0x3240df409380d2 0x1dcc04a847b0126 0x10742e080f304f2) (w 0x2a458d81088127 0x107403487650002 0x36c04986f11096 0x1a5204ac0930de2)) (q (w 0x1aa0b5c46d010a 0x54c193830501b6 0x1bc40aa80690eca 0x25417084610126) (w 0x71c47b406b8bc6 0x25a4181831110ba 0x44404883f3059a 0x1ac36984731526))) (q (q (w 0x24c37881550e56 0x1dca035c70f08c2 0x2542f1806b05da 0x1d9420e80010152) (w 0x2034378406b80d2 0x1dcc03587630262 0x200c23982b08127 0x1c3c0358763081e)) (q (w 0x24e17687730126 0x16fc15480e3050d 0x24e049806b0ec6 0x11cc1ab81db0631) (w 0x118403587630e56 0x31c1df8b02812b 0x2a62f785d10972 0x54404a870f04d6))))) (q (q (q (w 0x1d7c04986f1088e 0x1a62f380690eca 0x1a43b8872b03c9 0x1dba034c06b0ec6) (w 0x1dba035c069057e 0x1d9431580690566 0x1a43b7806b0166 0x1ae2d984de80d3)) (q (w 0xc9a049c2d311c9 0xaa421940958426 0xbec4ea40b384de 0x1d4c2678420818f) (w 0x2d4a088c2a704de 0x2ea088c11101a2 0x2cc429d81d30636 0x19840bd80690cae))) (q (q (w 0xb4416b828d091a 0x203c2e786e304de 0x1bf426d8701021a 0x282437540bb833a) (w 0xb9c23486ea837f 0x2ec0eb846b0df6 0x6345c040bb8b9e 0x1bbc0ce80bb09ea)) (q (w 0x93418d81d28177 0x87c344418d85ae 0x7540e78029035a 0x1a44df88c9031a) (w 0xb44146848d02f6 0x173c1378701021a 0x12c37e8bb309d6 0x14c6ff0e0e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,17047003262),(2,2150098844208105591415719610859524),(3,631416521395998294262022283316),(4,1108003718182617254),(6,19949194611137382822494212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,396334361072549893),(19,127006345150599),(20,623991298642841721813376335896),(22,15503401085),(23,119688342092256459813625888),(25,127557309087877),(26,117658012811350),(27,468430990793367584),(32,31435318328795581733175303),(33,36573695783999581769146393),(34,8456593494),(37,229),(39,4612235510914550005837),(40,12396648915080285782032),(41,11878760480),(42,309514329593281016402578735136),(45,4686036001857030864941),(49,4685968447862754230310),(50,17114603673),(52,1376296),(53,16712007732),(55,138546787024920),(60,2040039),(69,515044717463179285298995593348),(73,3959857172),(74,4161118240),(75,5755942663878540451868),(76,1139537709519003701),(78,14905446626656480796713),(79,8412422443576889213028),(82,1044962121572696200),(84,37782510927660516481695773),(86,544994385696464934),(88,876630),(89,125354594451508),(90,436899197540294678),(93,571974242017027054113974026264),(94,14942159953224739758086),(97,127558852304982),(99,2804215883863232135172),(103,26598581879519061104295941),(104,11342487604),(105,1876021),(107,549493036112060435),(108,1148555906038071348),(112,7637834838364650610821),(118,127008023134343),(122,11007107124),(127,9298275971831456571412),(128,968375086095712308),(129,3246865670295066451985),(130,140754603131099),(134,548888),(136,1116985626857504820),(137,140202431144086),(139,8052334516393199116736534071681042),(140,544994935452770372),(143,981897979001765912),(145,1148548762098589886),(146,138551150084251),(148,117657878691926),(149,140200551669881),(150,734155465248194585),(152,68723033743385),(153,103366442500148),(154,549493036447866899),(159,14905541237436584525856),(161,8264789916146993438745),(167,2109534022582507853443204684857350),(172,77077507516114300250071190),(173,1876121),(174,2089175),(177,16980582615),(179,135252279582870),(180,3579064689608527872017),(181,631411987924174739402013057076),(182,139104932864184),(183,572023679639805977),(184,1012661551713503315652331642900),(188,626468995061985794956127911988),(190,4021858611570007154696),(191,24741763350557),(192,2150098844208105591415721020260358),(196,262473816140686350512724017158),(197,14430101657),(199,95119098552372),(200,127008023117957),(201,104465953792135),(202,92919806599220),(203,140203236532400),(204,262463237855234218180017823750),(205,95118829854772),(206,15504023604),(207,490925348289355796),(208,8296488478884303857583480528674841),(209,774711505958502453),(210,1026915284316102788),(211,1026913085091250229),(212,1026915284114505781),(215,4464575992130506661895),(216,1324083581899038726),(217,1324114368627269641),(219,906210194384796718875747663942),(222,1139537163924217958),(223,702645113277358104),(224,37781367040358067623477252),(225,1035923583082487942),(227,102266460979345),(229,563005482785480745),(237,981902929958592674),(239,68726255165481),(240,454896551270432809),(241,1139533865389334624),(242,16980304034),(243,53330475032593),(246,792726454291169416),(249,12013690932),(250,69521425837986203972141206),(251,1139536064412590180),(252,140203236384913),(253,1806001728584532012),(254,138551150108828),(257,6567788573550718205980),(259,14429659281),(261,8191286718314249928849),(262,102266259734690),(264,68723033874464),(267,13540410107939457957927),(269,97927455969281793736343561),(270,14905541226987667136544),(271,1842040974185308206),(272,846774598091448372),(273,9408825870374608806038),(275,125355601207437),(277,135250803105844),(278,68723637723161),(280,68177841971287),(281,563009331076177940),(283,138555176222816),(285,29140078272537),(286,1148544910921973935),(288,8412152194057900466201),(291,101166815166614),(292,1071953480082833553),(296,68722496970784),(297,9408839372927153684625),(305,10738671761),(306,135254830145683),(310,16980582646),(311,1466420),(312,468430990323638319),(313,1121531559092101255),(320,13825712261),(321,140202833731774),(322,9076816020391130185906),(323,135252279476276),(325,101167016476724),(326,103366039732276),(327,103366442385460),(328,8214593793222412439594065899601924),(330,38085074311363111078428713),(331,135802303733812),(333,104465954029718),(337,828757449729155124),(339,12416524340),(340,12416393268),(341,16711622708),(346,2040033),(347,103915459944500),(348,1116994423688986677),(350,53330340814865),(351,2072825),(352,468430992873742368),(353,105016045478050),(355,1144052860663316669),(356,1157563659545428159),(359,9408623198495906701364),(365,8389091357),(369,85771570913305),(370,8560325195772399239301),(374,8523849781),(376,172883549119423825795374509357121922973700),(377,7674566190327542120583),(378,1107989974287040564),(379,139100905906228),(380,62871005538427247334113413),(381,1842008532686258180),(382,71333966048710348304605285),(383,468429893160804397),(384,69825498636313),(385,9408771827179080302737),(390,12819243173),(392,9408839379524223475862),(401,3837386693622570016800),(406,80273342496835),(407,436900846740176921),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(416,178125984538628),(419,1044949476517675141),(424,70126220694588708470063191),(428,1335320),(429,1468229558850871302),(430,68726255362108),(435,5111776356139794595800641457946780),(436,846777896357896244),(437,136901815468084),(438,1035945575865442438),(439,851275997957562420),(440,16711450676),(443,846777894210412596),(452,32040297616812779986280454),(453,3837386686477556654159),(455,37480722140568683440119854),(456,29139809837073),(457,137455463973027),(458,15053020595190753755202),(459,17114013748),(460,923326993851793540),(461,120897083408414749952999442),(462,932334193106534532),(464,101167016550452),(465,986377388634980484),(467,119860593524899),(469,139102583545977),(471,1148553160883421371),(476,136354543026296),(477,12349284488),(478,4685909892270431789088),(480,69827377635407),(482,12349284485),(483,314470018906910242585411444806),(484,31435871780665638412476448),(485,968383332164452484),(486,1035925232349929606),(487,127008023027874),(488,9298019301845458190388),(489,31435797894589808457883654),(490,1139514621251829812),(492,1107986675148177460),(493,6789203547829985910836),(494,1031425481684066356),(495,7674624745370176069774),(498,968382232652865668),(499,11053788212023593901830770188056120536301184368644),(500,1107986675349528711),(503,118208037281844),(508,8412544057810801991732),(509,140754602958993),(518,2576175536713622981926657091674158),(520,1144037459043811388),(522,140202431144134),(523,12617809972),(524,1108009767845380243),(528,6789203555527171481652),(529,28715272128123324644622344),(530,423386749323124755),(535,887312493034127412),(539,122060220711062),(541,14499438108649850052614),(542,17114521735),(543,950348592085876873),(549,31133566534277138246606880),(550,29140078297108),(552,139102583201888),(553,84672462872628),(554,140204712845519),(555,12684615805),(566,9408636703796895031348),(578,4686022487208985485344),(581,1135030266031128732),(583,140203236532443),(584,135802304004148),(585,1107989973280407604),(586,9297906693159586332724),(588,1148509174713466932),(591,1040435979876483124),(593,138553565610070),(594,13503588686185123004494),(598,7047484996356697980980),(600,103366442246196),(602,68177841807427),(606,8191322737215798485137),(608,17181909044),(609,15436906723),(611,831932279984910624313722912844),(613,118209849376915),(617,10939998310),(619,139103590449315),(620,34088820146205),(622,68727664894005),(623,136905708339252),(624,1148554810687168564),(626,8052730667180552355548293337686041),(627,16980230240),(628,572010484896292896),(632,138546787385430),(641,1135030266031120540),(643,9298275971831456571417),(646,1843415),(647,436878303664775185),(652,299612623073600807260307791879),(654,9298194966416557285481),(659,69822142816288),(660,77078097640791171919036578),(662,1013423728363749521),(664,906210194384828244073138995238),(666,807167736690852362737047707654),(667,15089828501747556081668),(671,1639378441399271468),(677,4649056922773817245740),(678,1135037413527748780),(682,122105418761066291059302436),(683,1648386740299874350),(686,544988887333396512),(688,3246811622151735681029),(689,3246865670295267778565),(693,1144045712428351662),(695,8191129076933927813265),(698,68722228437009),(700,68723436593188),(701,29139474259987),(707,69521647351997886754103337),(708,8389353532),(738,1153058410315161784),(741,5152286701149666038394332898271368),(747,8523595835),(748,140204712845475),(749,16712122593),(750,12349366324),(754,1144052860663316666),(761,1148540514956050595),(762,1044962121035686024),(769,10939768893),(774,1605779),(775,15101182115),(776,981893583572369541),(780,15503482966),(787,135254628819091),(794,1787965337157812228),(796,1751958533056086060),(797,1823994134176776196),(803,3252501),(804,74961075454361527884324984),(814,1769972931565568044),(815,1787960941393371154),(816,1783483730447679532),(817,17114652897),(818,1819512527466643500),(819,1842030525603495980),(825,14499618272979467206722),(826,14942340130748496445506),(827,17114832991),(830,139104865599608),(834,3252549),(835,3318085),(838,1144032512986611838),(839,14429757573),(840,3318087),(842,932341890627543180),(844,14610298737421724516418),(847,15089733919008555704326),(850,3318097),(851,3318105),(854,80273342496875),(856,1026900988382969956),(858,1134987379439861884),(861,1143994578694602878),(863,963850593599782998),(866,1035908187637710950),(867,684627416702812184),(868,1008886589873487968),(872,657604719426961424),(881,68727664844845),(897,135252682408099),(901,8032096675654346391894752818888721),(918,53330340872217),(926,127008022667411),(932,544992186539229222),(933,544996034964398118),(935,563003283896442905),(940,14430027911),(966,138548934582325),(974,6789203551128319410278),(976,1117012568181407864),(978,1116972980930379896),(994,454892702174257172),(998,1035953266741813289),(1005,127558449938628),(1010,127008694124740),(1019,139104864895004),(1023,69827377741886),(1025,140202162667727),(1026,69827377455136),(1027,1819512527667970077),(1031,8523849788),(1033,1720453),(1034,45633289560089),(1036,495453140528439366),(1040,4464548966684452061216),(1041,9445881510652762488994),(1044,140200082030742),(1046,127008023134358),(1048,9408668237791386419350),(1050,14899929223),(1051,8486529217774857560160),(1052,16712007864),(1053,262470492037476332793191841836),(1059,135254830145686),(1061,101715093651496),(1064,135254360342663),(1070,140200551743650),(1078,84122774044758),(1081,69827377405981),(1082,454896551270359060),(1085,9408974512256620175567),(1087,15570935944),(1093,42207532655818064223487422742362464392),(1095,1761476),(1098,743151116342337574),(1100,68722698199065),(1101,468400752277233669),(1104,936844940499099784),(1111,3837377660034230853670),(1113,77380034150470326601253037),(1117,68723033899040),(1118,88515182559248),(1122,3246811622151467221009),(1124,68727664648261),(1126,1819524075560099884),(1130,4612172464368527114300),(1132,14430027923),(1138,32989308690452),(1139,1148553160883396798),(1150,74356280539201229489848452),(1151,7181320242),(1152,2069045966539669881313882647109636),(1155,102265051635858),(1157,137455464104083),(1158,1286291),(1164,101165808427141),(1169,127558852305022),(1180,140199679279254),(1181,3837386660635610390535),(1182,1071978770998018193),(1185,127008693616775),(1188,69827377872958),(1189,77380661402821424854696098),(1190,1135033560404377661),(1192,136904768676024),(1193,16711950520),(1194,2039977),(1196,29140279623709),(1198,17282012711237326575327518455906025508),(1199,8560018917463640047748),(1200,396364600662237203),(1206,1148522370530853014),(1207,1139537160501665897),(1211,8412508017467434606692),(1215,572010485097627680),(1220,139104865673336),(1223,7674638256169058181253),(1226,16912310332),(1230,1024059),(1232,2576128491365168170659189658861612),(1233,69827176046639),(1236,37480722203628425615786028),(1237,14430126215),(1242,15503966423),(1244,15503483006),(1247,468430992873914404),(1249,32038858743756181790359570),(1252,563007134804615245),(1257,486445391383175204),(1259,1035923583082487951),(1262,486445941273698372),(1264,9297848146915528573052),(1266,1008890439305035872),(1267,1044943978355630216),(1268,1008875592206417944),(1269,69822209974304),(1270,19949194611138482535448580),(1271,108312969494662),(1272,110016824845891427021455428),(1273,1148555359436914878),(1275,1720525),(1276,3837377657284981891077),(1277,127008023117960),(1278,136354073288824),(1282,633902378211985201893505482950),(1283,140204444549335),(1284,8523849757),(1285,436897547534204945),(1286,68723637747741),(1287,1761413),(1288,135254360342735),(1291,3247018792682598375431),(1293,16712122552),(1294,15638126791),(1295,17181909238),(1296,139654890217658),(1297,69827377872990),(1298,2576128491667288936085707345477676),(1299,936844940499099788),(1302,1013429776952729733),(1304,17114800360),(1307,7674638256168252850309),(1314,968378385436033174),(1316,16980582584),(1321,8486511172590022500448),(1322,62870636653085369849487496),(1325,135254360244374),(1328,436899197540294688),(1330,3246865665347264126998),(1331,3579064696205866115094),(1333,69827377520690),(1334,135255434215631),(1335,1148545463832297679),(1340,16980582569),(1342,463926291520200745),(1347,1040435979876712614),(1352,1108003719927685270),(1354,10268885137),(1356,2089209),(1360,1153061707440586897),(1367,15503909014),(1374,68723033915428),(1378,7563957791726800871560),(1385,135254628819094),(1387,17114521807),(1388,15101001881),(1390,127558449922184),(1392,1819512527668027438),(1395,2039961),(1396,16711950505),(1397,16712007833),(1400,981897982155882520),(1401,544988887534723104),(1403,828746454143213704),(1406,32038674249289998237229062),(1407,1008926177124515936),(1409,53332622901277),(1413,454892702778335252),(1416,119687567288493311217205314),(1424,32040297760945562395926534),(1425,9076766459352000544921),(1429,2804215876716876439558),(1430,783720904035377307),(1433,12819202210),(1434,981897982155915292),(1438,2150190453584401461496005454520324),(1442,8389607477),(1445,1253521),(1446,123155436830816),(1447,67101803230257777208434838),(1448,8560325195776425787526),(1449,136349576364152),(1452,9150598490336890331256),(1453,1117016417612955768),(1454,9445881522749135487096),(1455,3579064689608527888401),(1459,138548599619708),(1467,15503843494),(1469,1116976830026424440),(1470,8412724196295184293984),(1477,1008892084880678937),(1480,396339308874858513),(1487,396332711805108244),(1489,85772108308513),(1491,1117019159478968419),(1497,8486529178192438960152),(1498,1035953269560516713),(1505,3247018787734326247443),(1507,139104864895072),(1510,53330475188249),(1513,572010484896292889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf042a88489078d 0x1c1c05d8028831b 0x2eca014c0010e12 0x76c46c40bb8096) (w 0x27dc1a5833708be 0x1be420786ef111e 0x103c4d541d38052 0x74e01486f903a6)) (q (w 0x16fc23d8293108d 0xa437c87ff0266 0x17bc16882e104de 0x75e2e785ff060a) (w 0x1c2205dc4db0175 0x3f20ebc1d7062e 0x268c4f5421380be 0x19d41ca813f043e))) (q (q (w 0x173c0a98a0b12fe 0x11b452a82ce827f 0x7bc034421f9142 0x9ae02587be83df) (w 0x2bfa13cc04b106d 0x76a144c4a70942 0x12158c47108be 0xec193823b046a)) (q (w 0xb7c07e80f90656 0x6d41b74005817e 0xa9c1378703053a 0xace181811e8477) (w 0xa02165c3170446 0xa02124c2490ad2 0x5ac14042cd8956 0x3ac07286c705af)))) (q (q (q (w 0xe5c3658ba30596 0xb2e1ac814102a6 0xbbe13783670265 0x188c22c8a2d1541) (w 0x11a437581490d96 0x1bec07580e50d8e 0x7d415241498596 0x127418b81490926)) (q (w 0x1bec2dc814104de 0x275a0a4c3970596 0xc5c09e8493011e 0x9bc1718203093a) (w 0x5142dc85ff0282 0x9bc0ac41f58292 0xa9c414415983ea 0x2bfa0acc26f02b2))) (q (q (w 0xb2e18181f588e6 0x1c6436e83170446 0x5440a6814102b2 0x2820acc149028a) (w 0xf340e1808f00e2 0xc665a6808501d6 0x882124c46d0491 0xc6412482cf06de)) (q (w 0x9265a6873f04de 0x924153823b06d1 0x1c6436e8b4d062e 0x564234823b8b72) (w 0x5240a68151028a 0x188c4a542498282 0xb3e24e870d0b72 0x116459a811b0415))))) (q (q (q (q (w 0x94a08dc20108ca 0xb3a100c205120e 0xc5c24e82010236 0x8ec12482e301ca) (w 0x5340a8814502b2 0x198c08dc1410292 0xbe41fe8afe8293 0x1c2f0812f02d6)) (q (w 0x2d3423082cd13e6 0x5340a886dd0e7e 0x46c0a483170282 0x54c16b86ca800f) (w 0x1c1ac86c713d2 0x9bc18b802701ca 0x52408d85ff0282 0x134c11e8420800f))) (q (q (w 0x136c13780070552 0x2e2c37d40078236 0x1c1cb80279746 0x198c01340078292) (w 0xacc365411b8236 0x50411186fb02a6 0x54416586dc825f 0xc5c111812f029a)) (q (w 0x1c0a0811b0292 0x5040844007872e 0x46e2d982868213 0x42615480db0211) (w 0xbca014c0290df1 0x54436e40498092 0x54c37d412f8d96 0xf642104149829a)))) (q (q (q (w 0x16fc077816702a7 0x9bc0a9415984de 0xfe405041538e7e 0x1084068808f047e) (w 0xa8c0428b33053a 0x54c5a680a187ba 0xa5a0a9c73f04de 0x8fc445416b88ae)) (q (w 0x2ccc1b783f90536 0xf74151849101a2 0x64c44540d184de 0x243412d83130d92) (w 0x5ac068826f0842 0x1f2c0a981e30f92 0x56401481510e7e 0x11a40848149025e))) (q (q (w 0x1f1a068c141000e 0x46c38241538236 0x3440a9815102b3 0x16cc05041538212) (w 0xd6438286c70143 0x2845a6416b84de 0x5ac0a8873f0f8e 0x4bc0a980eb01ca)) (q (w 0x4240a0826f0292 0x100451b40a181a2 0x254c5a94153811e 0x28a0a9c23f02a6) (w 0x4441ee808507f2 0x16cc22e8b5316b2 0xc4c0478153053a 0x9bc210408584de)))))) (q (q (q (q (q (w 0x28c4a987528147 0x3440a080a1010a 0x4244a98704810b 0x1b92051c0a101a2) (w 0x214051814d12a6 0x1b92042c0a101a2 0x214068814d0236 0x214068810902b2)) (q (w 0x70c11380488147 0x10143158ae90b8a 0xa841ec836f06d6 0x9bc03c85b302ce) (w 0x28c04280a10282 0x2d6c04482f28093 0xf7c599856f0326 0x2362028753011a))) (q (q (w 0x117451380890f41 0xa6c29681110386 0x2260468405093e 0xdbc15184b10f49) (w 0x23404483131666 0x21405180490ea6 0x1260a080d10142 0x21639181450e09)) (q (w 0x4ca044c50d0051 0x514393826f08ae 0x1c5a046c0070092 0x3bc17a40a18002) (w 0x23439280a10b7e 0xf42046c1450092 0x514046850d0142 0x424024802704de)))) (q (q (q (w 0x12401380070112 0xf44177408d8212 0x16cc03c826f02da 0x234042802715d2) (w 0x9a024c1090092 0x24f2046c1090a1a 0x2cd424d835f0ab6 0x9c171845908ca)) (q (w 0x28e0a281090e3a 0x34629d88c90231 0x1ffc2a9840d101d 0x18d2088c5cf0c0e) (w 0x289433089f9084a 0x444184831f060e 0x173c0d786e301a2 0x1c6a088c4fb088a))) (q (q (w 0x1c5c05181110096 0x1c4c1538069011a 0x1c0a287270e3e 0x42402482ab010a) (w 0x1c9428680a0811b 0x2140138145011a 0x22408480490556 0x4240038027010a)) (q (w 0x2d3a013c0490556 0x914363836f0442 0xfbc24b813d009a 0x226077826f148a) (w 0xed4117809b0071 0x1b1c578819b076e 0x24408a82b7010e 0x4f409c84bd009a))))) (q (q (q (q (w 0x3bc1378a4507de 0x1284253811e8073 0x2240a4812f0072 0xa41ac814103ae) (w 0x42402482ab0e0a 0x1ba014c027000e 0x1c382802903a6 0xa602482ab0212)) (q (w 0xe609d8293026d 0x203a026c469004d 0x1c3e587ff063a 0x2260148151009a) (w 0x2243e481e503c5 0x1cfc02482ab0f8e 0x2260148151009a 0x97c34a847715fd))) (q (q (w 0x78c23184bd010e 0x21e39f82ab0f8e 0xf7c01c88a11659 0x7541f9809100ae) (w 0x11cc230817b15fe 0x203c1688321082e 0x22423d80870f92 0x9c15380690282)) (q (w 0x1cfc084814d025e 0x12402680070f96 0x294a003c02902a2 0x1f1c0038b7d033a) (w 0xa9c0148151009a 0x1f2a003c0490556 0x6841ca40278a1a 0x12cc1d684811622)))) (q (q (q (w 0x12e42f785d10be2 0x902014c14700d2 0x4ac141403994fa 0xcdc301880e8093) (w 0xa0c09587a4809b 0x21e19b860f1532 0x1aec02684670ead 0x18e2026c337010e)) (q (w 0x26a4359847f0bae 0xeb425c40878a7e 0x54416083c9010e 0x86425f832d0d5a) (w 0x1b1408c8447137e 0x176435d86b1067e 0x1d5c02686c90d7e 0x21e19b8619066e))) (q (q (w 0x21c27a80c312dd 0x2ed2043c3370eae 0xcda044c4f50186 0x1624339408d8c32) (w 0x180c19582570cd6 0x10d204dc1510582 0xbf43ad85b70be6 0xcac04d824b027e)) (q (w 0xd0c0a886030792 0x277410c85390a76 0x1b1425f89bf0072 0x111c0438089011a) (w 0xcdc19f832d0d5a 0x103c358804d0d92 0x28c451040878d7e 0x103c1c982090a42))))))) (q (q (q (q (q (q (w 0x2262f383370b62 0xcfc044803900d1 0x1b14358804d0d92 0x1afc043875300f2) (w 0x58c3ab4039866e 0xcdc04387530072 0xe619b83590d7e 0x2682043c359066d)) (q (w 0x173c241848512fe 0x12ac2af893c8113 0x118436283a705fa 0x1b44044875b1372) (w 0x92c10a82350a76 0x235415e83270042 0x153430180290e5a 0xcb435680010d6a))) (q (q (w 0x110c35881ff067e 0x5441a181c50072 0x21c19b804d0d92 0x16cc53e84de8053) (w 0x1d4c03c851f0d8a 0x1ac419b833f0052 0x5dc064896c8053 0x15c0f6408d82ea)) (q (w 0x2243ad808d01f6 0x92c10a82350a76 0x4b439688d5060a 0x435a81510c06) (w 0x27bc19f832d0d5a 0x110c358833702ea 0xe402686c9010e 0x1a2044c02900d2)))) (q (q (q (w 0x1d4c014809b92aa 0x1d4a014c3370112 0x1d6c4918bb51532 0x13e404d408989ea) (w 0xa435880790d8a 0x30e1a880688147 0x28c3d28bb509fa 0x110c01484f50112)) (q (w 0xcdc3588039010e 0xa61a4804d0d92 0x58c15c85bf0011 0x107423386c90482) (w 0xd64079817502ee 0x2601484d700d2 0x1aec23383010d91 0xeac3a9851f1462))) (q (q (w 0x1ad400483590d7e 0xe6014888e8013 0xe41d58a790ea5 0x106a004c6b50012) (w 0x24026c33b0052 0x21e29180688013 0x412044c0ef0251 0x125c14440a38b72)) (q (w 0x4260a4812e820b 0x27a088c52f09b9 0x16cc13940118022 0x460088976813f) (w 0x6da08ac15b0165 0x17ec0bc411989ee 0x47e1aa818c8237 0x1a2094c4bf0a31))))) (q (q (q (q (w 0x974034412d8a42 0x4de0c78068825f 0x1a209cc51700d1 0xabc034413b8a16) (w 0x51e1308068827b 0x1a20a4c25900d1 0x1f4034415383ba 0x1fe03f806880fb)) (q (w 0x1a2039c07300d1 0x654034406d80da 0x59e156806882b3 0x1a20b5c2a700d1) (w 0x6ec034416d836a 0x1de03b806882eb 0x1a20bbc1d900d1 0x7ac03441798372))) (q (q (w 0x63e0f48068831b 0x70a034c1f100d1 0x7140d24193838a 0x66e0e281a2832b) (w 0x2020d0c1c5034d 0x71415c4081838a 0x6960a884e48347 0x134426a82290335)) (q (w 0x21c03e89e68337 0x6be2dc8002834f 0x20e209cc13909a9 0x5de3d2812d02ee) (w 0x152a0dac33b0835 0x1cb45e6824f04ce 0x83c0d386d1157a 0x2bc402581a90342)))) (q (q (q (w 0xce40bd80290d5a 0x5cc1ce83a30732 0x2417085ff0d92 0x9bc154813282e7) (w 0xa41ac81b48343 0x16b427041a781e6 0x66e289819a8353 0x1564491833909d9)) (q (w 0x4ec0dac6bb067a 0x240988020836f 0x8623481a70d8e 0x9f41e985930081) (w 0x66c0e586b08083 0xb8419e80290136 0x2e40e041318012 0x285c2b181810337))) (q (q (w 0x3040cd418185c2 0x8d40a882e10312 0x16d40db419b8e9e 0x1ac40cd81290d8a) (w 0x84411a81810272 0x22ec35d81730e9e 0x54409887a505da 0xa400486ad065a)) (q (w 0x843648443067a 0xe435f81a70d8e 0x5da098c4c10043 0xa74102836b0326) (w 0x16ac16485e5058e 0x18842ee833b0746 0x9bc2d982ab0262 0x1e400485e7067a)))))) (q (q (q (q (q (w 0x702098c0210f4a 0x13209cc1290582 0x5ce010816b0bba 0x5de43d836d0fb5) (w 0x112c301858900a9 0x1c0bb86c9009a 0x842f38029065a 0x240d386c7088a)) (q (w 0x5cc09880390d7e 0x1aec2dc81b50d8a 0x2d402a41778d62 0x112c095808d0c06) (w 0x111419686c9009a 0x1afc00481a70d8e 0x1360b981310072 0x4c419c804906d9))) (q (q (w 0xfec04040498072 0xffc311804906fa 0x14243628007009a 0x8401486bb02ee) (w 0x1263588173034e 0x289420484250735 0x12fc08f80d10cea 0x7ec33285cf088a)) (q (w 0x1f943078338809b 0xef425240298052 0x29b401486c90906 0x1b0c02686c50b7a) (w 0x149c40286e30cce 0xcf4356832d000e 0x69c36384450042 0x5cc09880390d7e)))) (q (q (q (w 0x1ac402480090b9e 0xe840ca40098096 0xa63a587d48043 0x1a2024c1670789) (w 0x59c591404d80fe 0x33c00240558b7e 0x22002c0bf05be 0x514002408182f2)) (q (w 0x2363d387e7000b 0x33e09781490419 0xe0a095c00f05c9 0x1c1a0a2c07f010e) (w 0x119457841738002 0x2cac585417788b2 0x15c0be81d1167a 0x274c19f83b106fa))) (q (q (w 0x1f0c3c7893b0b0e 0x1efc0c188370f82 0x8c0c88033010e 0x8e46c80f10012) (w 0xce27e89f9018d 0x1b22063c41515fd 0x76a0beca0f0c1a 0x296c2618277050a)) (q (w 0xf941e784390d92 0x16fc39f834b0686 0x5f20c8c40f1356 0x111c22287af06ca) (w 0xe04036817c8337 0x21c22287af0336 0x11840fa419b888e 0x11143d78ad7034f))))) (q (q (q (q (w 0x118456b8afe836b 0x37c06a8008836f 0x5544f281068373 0xd7c5a841bb80fe) (w 0x3c1a58611010e 0x77c1cf807f0376 0x78c3e4815b0f7e 0x3e0d38473036e)) (q (w 0x43c1b08127085d 0x212c0438145070a 0xf6a087c3eb00fe 0x9bc1128195024e) (w 0x43c07a82a90342 0x1bec00781a702b6 0x38c089400f836a 0x51654c87c6821f))) (q (q (w 0x56c3df400f801e 0x6d60ef87be834f 0x6de0f181df0f91 0x6ee3e4815b0369) (w 0x2b5c27341c183c6 0x6ee0e081bb0387 0x16a4209809f0261 0x6ee0dd8144813f)) (q (w 0x103c2458a1d0829 0x7f40c9829c8383 0x9bc0d083e907a2 0x14240e2c5b90552) (w 0x3c0d487c703c6 0x70c0e041d18376 0x122a0e0c00f03a2 0x43e0e1840f021e)))) (q (q (q (w 0x1f1c08781e30389 0xc144f941c58352 0x92c2ef844f064a 0x15642fa858115fe) (w 0xd0c46a8539038a 0x1ec2018385067e 0x1efc27e85750dba 0x78c3e4815b05ce)) (q (w 0x6a43e381c1021e 0x43e00787190376 0x36c0d4c1670215 0x43e08781bb80fe) (w 0x42e095895f0215 0x4ae0b3807f0e7e 0xdf2052c13b0149 0x2bfc23883430a06))) (q (q (w 0x10620e0cad7082a 0x7cc24583630986 0x7041e5804b09ce 0x103c2db873f1026) (w 0xdcc06341c195ae 0x296a063cad70686 0x7160be8365008e 0x1bec02581910335)) (q (w 0x66e54c87c7021e 0x16dc0e080c70389 0x1f2402581b4818f 0x66c06381c3036b) (w 0x11140a2400f801e 0x43c37d800f0f5e 0x31e0c8817c801f 0x76c1f580231521)))))))) (q (q (q (q (q (q (q (w 0x8e2df873f15fe 0x1f2c00082ed0f91 0x9d4067410f801e 0x1560b3805500d2) (w 0x43c3d780e30351 0x874353844882fb 0x1f0c0be81070282 0x43c3d780e301e6)) (q (w 0xeea071c00f0f96 0x1f1a071c0e30552 0xa3a071c0e315ce 0x1d64098410f82b2) (w 0x1a3c1b8414191fa 0x64628f806a82fb 0x31a0cdc12d0b91 0x31e20789ab0096))) (q (q (w 0x1f1c22281a98f5e 0x70607186fb0322 0x704170800f0821 0x117c011400f8f92) (w 0x1f1c20784710096 0x70407186fb02c6 0x66e09e819a8047 0x6d2007c023001d)) (q (w 0x16cc0cd81c104da 0x3c3d784450f8e 0x64a007c0e30df6 0x3a4265829f0486) (w 0xafc3e3402384ee 0x1f2406387af088a 0x1f1c0ef819081c7 0x38c06387af088a)))) (q (q (q (w 0x56c37d40e384d6 0x106a0c8c7bf01c6 0x2bac03a8379013e 0x1ebc00780010f8e) (w 0x27e07186fb018e 0x9bc154802101e9 0x1bec00781df00ea 0x1f240c884c501c6)) (q (w 0x26c3e34021813e 0x31c3d786fb088a 0x3c010807f0042 0xa6c0b6820c801f) (w 0x86418885d04ea 0x1d606f80d50261 0x56c3df81df0165 0x1f1c0f187c901b6))) (q (q (w 0x4aa04fc41d15ce 0x27c20e84db010e 0x16f439f822a813f 0x10204fc09f0f82) (w 0x4d406240418306 0x1f24176809e8167 0x107457387c703c6 0x5d409d8068818b)) (q (w 0x38e16c88e4818f 0x4ae21683c30855 0x1fc04380c70215 0x42e0b3841d0e7e) (w 0x82026c0870099 0x1f2c39f815301b6 0x16e42944021818a 0x33c01080c50f96))))) (q (q (q (q (w 0x59c085812f0e7e 0x2b9c0db87c68043 0x8601081a7083a 0x13ec3df819d0f81) (w 0x8404f40c589fa 0xa74161818c8043 0xc242a98948813f 0x14f40c384c88217)) (q (w 0x4d602587d48263 0x14720a9c1370319 0x12c3eb41878096 0x206410b8118831b) (w 0x5400441198e92 0xa3a00ac01f0036 0x3c4080401b826e 0x6a00fc16b02f2))) (q (q (w 0x1eba00dc16b05ee 0x4443f340f18042 0x1c1c04687248203 0x6460488014811b) (w 0x62c06e81130029 0x152c2e98b448227 0x8443968327046a 0x152a0c9c2e102a2)) (q (w 0x38e071827f04e2 0x63a0cdc14b0ab9 0x1bea0c7c2990586 0x394152419d81e2) (w 0x69e2da8a0481cb 0x208c0d380cf1165 0x15642da849d075e 0x69e311848f0276)))) (q (q (q (w 0xc3c42e80cf02a5 0x9bc0b58175150e 0x27419340cf8276 0x8e40d9409d8652) (w 0x54e0c188af03aa 0x220c0c24d0301 0x8440c041b380ce 0x520c0c1510e5a)) (q (w 0xb9c05441b588be 0x4c00c80088153 0x52c0544013803a 0x7608686eb0033) (w 0x55c5628191014d 0x6461f980148153 0x55c0a38ac50152 0x118423987a0828f))) (q (q (w 0xa7a0dbc40f1006 0x4c599820d04ea 0x70e23787c08383 0x16c403c80170045) (w 0x11cc2308014802f 0x71622a867c80f3 0x1c8c05f898901fd 0xa0400440ff8e0a)) (q (w 0x16fc48689ab1422 0x11d43f741d1881e 0x7663f882ed03a7 0x83207fc0ff036e) (w 0x4c1b741b78026 0x776009885c83b7 0x10820f1c01307a9 0x4c23641e98026)))))) (q (q (q (q (q (w 0x7b60098b3283d7 0x71a0f8c013087d 0x4c0f241c78026 0x46e009811a83cb) (w 0xac20f9c013043d 0x4c0a041f58026 0x15600980548283 0x2920c7c013031d)) (q (w 0x4c04f40a58026 0x69e00981a6813f 0x1602009c013019d 0x7042b58549025e) (w 0x1fc0b3805502da 0x16fc0c580dd010e 0x1f4c0e587ee80ab 0xb7c0258989019f))) (q (q (w 0x27f43d080550e46 0x3740c585bf15a6 0xd1c3d2405581fe 0x10f4089826507ea) (w 0x1fc04385b70952 0x33a03fc05501fe 0x1c8c16f804b038a 0x27ea02ac05500fe)) (q (w 0x2b4c41689fd03e2 0x15439e85bb01ba 0x5202ac1d101fe 0x744392407f88ca) (w 0x37628687be819f 0x1e423c86270011 0x284444789f70696 0x12bc0b185b110a2)))) (q (q (q (w 0x143420840ff881e 0x3fc0b1823705c2 0x15428f8a0700aa 0x3fe23487c680ab) (w 0x11c45ae41138906 0xb84090412f8c3a 0x58e21180fc8243 0x20e1ca80830241)) (q (w 0x1224243805d0a6e 0xee2090c0bf02c6 0x1b940af808b0122 0x21fc1a581210117) (w 0x15c1ff8b9f15ba 0x1f1c23387ef02c6 0x2fc3d187e30906 0x1ee438280850e46))) (q (q (w 0xbec041409180aa 0x2e9a041c489090e 0x9a43d285951286 0x17404140ab8156) (w 0x22c05f816300b2 0xd0c1a587d30156 0x24420f8add0692 0x58c02b85cf07fe)) (q (w 0x120c3e384670fde 0x1c8c05f87a30fc6 0x1543dc8705010a 0x21c43a87d28107) (w 0x2fc16f80830a2a 0x1fc2041c7050e46 0x21a041c0830cee 0x20c283408b8f8a))))) (q (q (q (q (w 0x1ee2041c7050e46 0x24602a80830226 0x110c02e86350e15 0x192418881c68157) (w 0x32c05586e502ae 0x58c07c80c9019a 0x11ec3f187a3121a 0x11844fe81510886)) (q (w 0x20c04887f10e0a 0xe52048c0550f72 0x3ec29b80ab86ba 0x110c17087e30f46) (w 0x1ee4240847d02a2 0x20c0e9804b0fa6 0x1c1404880c100aa 0x16434f80aa8227))) (q (q (w 0x1b9402980a880b3 0x244089805700b2 0x12c23087d313fa 0x1e8c0a8847d0902) (w 0xb8438287b90fc6 0x3fc02a808303a6 0x110c58140538106 0x1c8c02980550f72)) (q (w 0x20e5e380598e0a 0x33407b803f0861 0xc9c18488150312 0x14c3f187a30fe2) (w 0x1c8c05f82df010a 0x1543dc804b0fa6 0x22c43d403f8e0a 0x1f4c0418723017e)))) (q (q (q (w 0x1f1c01f87050096 0x1643e383b900b2 0x16602e863a807f 0x54402a832f0f71) (w 0xfc07f870500a6 0x14e18985ca807f 0x36c4868b7b020d 0x6ec01f405d82aa)) (q (w 0x1b92042c50f0107 0xfc06d8085152a 0x21402e8722810b 0x59c56c405d807e) (w 0x119c2ba87ee810b 0x1b9402e87c70106 0xfc5a581d90e46 0xfc02e87c700ca))) (q (q (w 0x1c1c0ad87d4807f 0x20e15f87ba80bb 0x1de03b806d0011 0xfa045c0eb0011) (w 0x12c3d840918136 0x29a055c0550153 0x29e0ab898f0366 0xb8404881cb0155)) (q (w 0x15602a803f0106 0x8da055c443001d 0xafc01f40cd9492 0x156180805481d7) (w 0x3de02585db0f7d 0x16cc07b81df0121 0xfc02a80eb046e 0x9b40ef87f280ab))))))) (q (q (q (q (q (q (w 0x16cc02a8091031a 0x15601f8a99007e 0x1c1a075c04b0df9 0x2b9c01f8055057e) (w 0x72c07540f7807e 0x3dc573805505c2 0x1f7a01fc091007e 0x2843924055837a)) (q (w 0x2860b6829c8123 0x1eea07bc0010fe5 0x1f2a07fc7f302ba 0x1f22089c7af02ba) (w 0x67c11941218002 0x11c40da415585d2 0x1f7c0e1871c82bf 0x3e401d80fc82c7))) (q (q (w 0x1f5c0ae87b08077 0x1f603e81468313 0x51e4da84710209 0x1402a81d10e39) (w 0x11ec259418b807e 0x11d438b418d936a 0x62c0c687bb033f 0x1f220c5c00502a2)) (q (w 0x1eba0a3c1470a1a 0x58c0a387bb08ce 0x3a0a3c0050316 0xfc0b1c44708ce) (w 0x51c223800f0946 0x11ec4da4147807e 0x1f643da80450c0a 0x51e0a3852f0a56)))) (q (q (q (w 0xd8c46c80770149 0x2960a387970f16 0x48e53785650245 0x51e0ba8b7700f1) (w 0x12d402a80050122 0x29420e84450462 0x128c00740a5807e 0xfdc0c8418b888e)) (q (w 0xa045338724831b 0x32407387c90012 0x2abc28680ed1422 0x1f7c0c585bb081e) (w 0x3b601f841d03ca 0x1e2c3da8005033d 0xfc07680550132 0x4820b1c03f02c6))) (q (q (w 0xc6c2aa418b88d2 0x18ec32c809d02a6 0x1f540c184fd0af6 0x54450b85630096) (w 0x11143f387a7014a 0xfc07681630f76 0x111400280910316 0x58c3d387e70f76)) (q (w 0x2c2052c03f01da 0x8c43da40ed8462 0x1423a809082a7 0x1e2c01f844702a6) (w 0x54e01f81e50002 0x29920b1c04b03ed 0x117c38c818d0286 0xe41a5847506fa))))) (q (q (q (q (w 0x10dc06480e700ee 0x11c408281f5106a 0x18a01cc50d001e 0x13ec2a981ad0612) (w 0xe60a9803880c7 0x162073c451007d 0x3e407e803b0196 0xe4073403b888a)) (q (w 0x14343c5403982a6 0x16601f84b50f1e 0x26ac40980230011 0x58c26d840f0b7e) (w 0xe3c0194023807e 0x15ec4e983b107a6 0x8c0c18a7d1276 0xfc27d806300b2))) (q (q (w 0x54c2e080390346 0x9a011c03f014a 0x8c01f845102ba 0x14067402382a6) (w 0xfc22387e70f4e 0x2f4c3dd40278046 0xfc0118447004e 0x142348724804f)) (q (w 0x11143f387a70067 0xfc3e4850d0f76 0x166234808c8073 0x9e01180270071) (w 0x1b9c160803b0cc9 0x1134025807d0faa 0x54426d81870126 0x1114002872508c2)))) (q (q (q (w 0xfc3f387a701fe 0x6c42ab80288073 0xf2421d86550d7a 0x1f5425f81290582) (w 0x1e9c0a880390096 0x3fc22284db030e 0xfc0528023004e 0xa401987c88053)) (q (w 0x3fc22287e70f4e 0xa601f8023004e 0x3240ab830300f1 0xce0b480f90dce) (w 0xc2c13381e10269 0x73a01cc7e715c2 0x6b4126872d04f6 0x18ec33d809d0072))) (q (q (w 0x158c01980b90876 0xc5c0a8808d142e 0x1fcc0c387e70f4e 0x294014844509b6) (w 0x8c01f802701fe 0xa402c87c88053 0x8c01380ff088a 0x9e1768023807e)) (q (w 0x8c01381110325 0x12041c584b68053 0x1e5c0cb87aa8067 0x69c38e40398496) (w 0x1202cc4690e4e 0x44402c88990072 0x42201cc03f088a 0x51c38c405980fa)))))) (q (q (q (q (q (w 0xe43e0878f000a 0xfc222811105da 0x5201cc0230052 0x11a4393887b08b2) (w 0x18e23280870096 0x462046c5e7017e 0x10c198838d09ee 0x24c0aa8063000a)) (q (w 0x111408885e7011a 0x42409c4043807e 0x30405c846100fa 0x4443c780050e32) (w 0x9e4222804b0f7e 0xe4176804309b6 0x18e01f80230052 0x38c193846100b1))) (q (q (w 0x1efc25f813100c6 0x14025871904f2 0x136c17680430f1e 0xfc22281110072) (w 0x1601182e10052 0xe628684690e2d 0x12c43d845900fd 0x14343de8043810e)) (q (w 0x1401381130bce 0x2a2002c0230052 0x14286802983be 0x111c00740598046) (w 0x1fe234871a80c7 0xc5c23282830029 0xa52046c6230146 0x5443a7872d0422)))) (q (q (q (w 0x6240c1857905c2 0x16408980450096 0x11601380050046 0xfec38d81030dbd) (w 0x12c3eb862308d2 0x8c01f844503be 0x9e0138045000a 0x11143df87930301)) (q (w 0x77c02582e1007e 0x9c02280050046 0x1c22002c0230222 0xb84002815d101e) (w 0x1c1a011c0050df2 0x1437c802303ca 0x9e13b80e48047 0x2b744a1834b0011))) (q (q (w 0x9a022c08700ee 0x1142de817503ae 0xfc01180990e0e 0x9e00286fb000a) (w 0xfc01384410185 0x72013c023010e 0x1bec2208707028e 0xfc0028099034e)) (q (w 0x1401387090046 0x141768172804f 0x10c3844045807e 0xfc37d8001008a) (w 0x8a021c0050046 0xac0594045808a 0x1a642bc85d30c8e 0xc8c50580e30a96))))) (q (q (q (q (w 0x42401983270b12 0x1c04230807d0d96 0x3ac25f8131095e 0x7401386ff0176) (w 0x5cc086801905c2 0x10c2208005008a 0x5ca00ec03f0046 0x74011800503be)) (q (w 0x1600280eb007e 0xc34034401d8376 0x1b9a011c29b03de 0x1e3415e86df03be) (w 0x56c0f281d1040e 0x13c2013c005003a 0x56c0f280dd03be 0x9c20e801d000a))) (q (q (w 0xae4fb8014804f 0x7da019c3910039 0x56c03f404382b6 0x1660ad87d6808b) (w 0x1c5c0198b4b0db5 0x9c3dd800508ea 0xd2c070828080d3 0x9c014801c80fb)) (q (w 0x131402e402980d2 0xfc014800101e6 0x1a1410d4069800a 0x8e401e86610712) (w 0x22bc0ea82dd05a6 0x40412a82bd03ce 0xf600e8183007e 0x41c06a807d13c1)))) (q (q (q (w 0xf4373816100f6 0x407880690faa 0xfc01380910052 0x9c0488469000a) (w 0x77c36f403d807e 0xb8415e800502b6 0x9c078803d003a 0x1f43584069800a)) (q (w 0x1ec08380d501be 0x140b0801d03be 0x1a6034803d01a6 0x1c6a03dc1df0039) (w 0xf403d806901a6 0x140ef804480d3 0xf6034803d003a 0xe1c2c8826712b9))) (q (q (w 0x9340c1804103c2 0x52c00c895900ba 0x3cc086819b05be 0xf4000801d000a) (w 0x3c401f80290882 0x98a020c005004e 0x401986e702ca 0xfc002803d0052)) (q (w 0x19402c40298082 0xbac02081cb10e6 0x1400e803d0052 0x9c02180048053) (w 0x7401f802909fa 0x34c01687cc804f 0x14079802700ba 0x7401f802909fa))))))))) (q (q (q (q (q (q (q (w 0x7ca00ec14f000b 0x22013c00502ae 0xa2a014c06700e2 0x14146402d800a) (w 0xf6002826e8067 0xa1a01fc005051d 0x140ed4041800a 0x11600283768087)) (q (w 0xe8202cc005072d 0x141e8405d800a 0x19e00281e280cb 0x197a034c00501b1) (w 0x144e14071800a 0x36002800c80f7 0x90203ec00513d9 0x140f44093800a))) (q (q (w 0x27600281328133 0x7aa051c00508a5 0x1424a40a5800a 0x2ce00284988153) (w 0x124205cc0050959 0x1425840bb800a 0x30600280f4817f 0x1ba035c00500d5)) (q (w 0x14154406f800a 0x33e00282aa8187 0x562069c0050235 0x1400340d5800a) (w 0x366002816a800f 0x4da06ec0050229 0x140d040df800a 0x38e002810e81c3)))) (q (q (q (w 0x7a00dc0050035 0x140be401f800a 0x31600280c481cb 0x1fba002c0050025) (w 0x840894013846e 0xcd427140218df6 0x74424540e78662 0x3bc2df8ad303ca)) (q (w 0x35401640eb881e 0x36c57b86da81df 0x654195803104aa 0x30c02e82d10376) (w 0x1c01e80c101c2 0x19c04e40318096 0x6c0f6829b02da 0x14a04ec0d9007a))) (q (q (w 0x26436d807702ae 0x121438b813f121a 0x2743dd85cf0032 0x18c06c80ef0112) (w 0x1ee401886f90126 0xf42ff80eb0f16 0xc602580070162 0x3bc00480e90081)) (q (w 0x16fc01e80d9003e 0xc601881a8803f 0x14e05f80e30011 0xc4096813d12a1) (w 0x172422b80ba80ef 0xc40968083027a 0x3940a0407780ee 0x5c2d885c1007a))))) (q (q (q (q (w 0x5e0188077019e 0x170401a80930df1 0x5c03b87af0062 0x282439140178096) (w 0xd6000806e8063 0x1c1402480750139 0x1de00b806f006a 0x2640b681490099)) (q (w 0x131a041c167007a 0x16c02788cd0d4a 0x1ffc511852b0aa2 0x173c24184f7097e) (w 0x20c37e404f8882 0x120c581804f0e36 0x132027c04b0882 0x1360b6814902ce))) (q (q (w 0xf40ba8065150d 0x2c0c2f380830e3a 0x16e0b384410906 0xf406c81d70539) (w 0x16c37f81750b7a 0x28c040404f809e 0x26405c82c50536 0x17403a804d036e)) (q (w 0xf40b3804901c2 0x5c03b804f0e0a 0x3640b682468093 0x5e40338052809b) (w 0x2f4a027c0d902da 0x5c024805b8156 0x151c0ca40498136 0x1c1406d80dc80cf)))) (q (q (q (w 0x1d600b806f0002 0x5fa03bc16f0fdd 0xc1c330408182a2 0x136401740838612) (w 0x204041808102a2 0x43fb87e3034a 0x12403a801700ee 0x6540938918805f)) (q (w 0x30c07080c100ba 0x1c14018804b007a 0x13a2018c0170882 0x12400b8031000e) (w 0x16c00b402f805e 0x19c019402f805e 0x57c1f580d30bfa 0x166c2ce804b1026))) (q (q (w 0x147c03540318b2e 0x1c12017c02f0093 0x7dc3ea405b82e6 0x4f2033c04b0fa6) (w 0x33450f851f0062 0x5c09087c70c4a 0x1c62018c02f0f92 0x2d3402680991412)) (q (w 0xc401e80d901de 0x10244ae406b805e 0x1c40c289f90b2a 0x35c07c40758c76) (w 0x47c03a80cb0816 0x285c062878f097e 0x1984332841d033a 0x1efc2e786e30a4e)))))) (q (q (q (q (q (w 0x3c00388050f86 0x1d60258017005e 0x102c4b0812b06b5 0x84a03bca170196) (w 0x45c31d8081803a 0x1a4403a838900ee 0x149c50b86650cc2 0x1c402806b018a)) (q (w 0x10740ce87bf0dc6 0x173c3e1878f001e 0x12c00b802f0062 0x3c02487c6801f) (w 0x5e286800f805e 0x12c00784670fa9 0xc6042800e805f 0x132017ca09005d))) (q (q (w 0x3bc04c890d0116 0xbc03f404d807a 0x1eea017c04b001e 0x5e00b800f08ce) (w 0xe65048039001d 0x5a035c469001d 0x92c06340178072 0x1c07d832900ae)) (q (w 0xa7418282a10192 0xf406c85bd02ea 0x15e03581be8073 0x1d600b803102e6) (w 0xc603a80310e09 0x1a1c07e817b0435 0xb444038199007e 0x95a03ac4f7000e)))) (q (q (q (w 0x199433580bd0076 0xcac18382ff0cba 0xee0178017064e 0xb0409484bf00ea) (w 0x5c22284f7000e 0x13404b4075805e 0x12d401c805500ea 0x5c222841d0462)) (q (w 0x1094038859480ab 0x20ec51286610812 0x39a038c71f0e26 0xb9c4ca803b15fa) (w 0x42c08f812900e2 0x1b8c2f384bf01a2 0x5c22288050b9e 0x2534407403b805e))) (q (q (w 0xe4026803b00eb 0x5c22285e7000e 0x13403a403b80aa 0x111401d84f70072) (w 0x1542f3802f002e 0x4a018c03101b2 0x4e00784af08ce 0x2402e81250145)) (q (w 0x8a01dc0ef00a6 0x21c01d817900da 0xf40778b53007a 0xc406c80130bce) (w 0x8e01a80168027 0xb540cc8bc307cd 0xca423480910ac2 0x8c420e8327012a))))) (q (q (q (q (w 0x11140038a17096a 0x158414888cc8063 0xc4234809102fe 0x12d4118841d001e) (w 0x149c0118445142e 0xc600b802f000e 0x201c34880770c75 0x1ac048856105e2)) (q (w 0x12d4118841d0062 0x149c0118445142e 0x15c011c017000e 0xd600980c30063) (w 0x3c01a8ad90061 0x1ec53540318026 0x15844ca82f10016 0x285c2f382e7045a))) (q (q (w 0x1c2005c527088a 0x12fc068811f08d2 0x11142e7802f001e 0x20431a4035802e) (w 0x19841c4869300ee 0x1c4c2228a170cce 0x2c01a84690e3e 0x3c0038527100a)) (q (w 0xbc27e85cf0dc6 0x4c0118031002e 0x119c50487ee8017 0x2c00784690e46) (w 0x63a005c00f056a 0x574384400f81aa 0x14c43a540138df2 0x2c00940178016)))) (q (q (q (w 0x8e22080188027 0x2ca017c4811605 0x13c07787bd10da 0x2c06c803d003e) (w 0x1bc000806f0026 0x24034890a8063 0x5b40bc80990013 0x75c38485b9053a)) (q (w 0x2c01e80d901de 0x6e40d78040806b 0xf407780350182 0xa7201ac00b01b2) (w 0x6c02785b903ba 0x36401e80ff0f7a 0x364020401b8016 0x2d9c00587f30b72))) (q (q (w 0x3bc00f801b0002 0x28200dc03d01b2 0x16e406c803d062a 0xf4001802c803f) (w 0x22016c00b01b2 0x19414e40098b72 0x7c04c800902f2 0x6c2f3802d0b72)) (q (w 0xf426d84c301de 0xfa00dc04b01b2 0x11c0ee80df031e 0x240bc82a1053a) (w 0x36401e80ef0132 0x1fc4004c01f0b72 0x2c26d84c30036 0x130c01a401b8096))))))) (q (q (q (q (q (q (w 0x3c071401f8096 0x2a1c0eb81b900e6 0xc400f81750f3a 0x3e00580d9007a) (w 0x2c26180090fc1 0x27c02240098096 0x36401e80d503de 0xe200fc1750b7a)) (q (w 0x7c34687bd088a 0x1e7400580050276 0x2406c803d02ea 0x26005801b001e) (w 0x243f880050fb9 0x1f2a002c00b0036 0x12004c00b12a6 0xc06040058136))) (q (q (w 0x4a007c00b0e12 0x164007401380b2 0xcc11c88948037 0xaf415d82d10a96) (w 0x2c002825503ce 0x100c0148026803f 0x243400f86cb004f 0x1c12880230dd6)) (q (w 0x1bf4380805b09fa 0x84009801b0e0a 0x14007803d021a 0x286a009c00b0096) (w 0x3c2dc8013019e 0x75c14181768027 0x2a6437c870500b6 0x4c007801b0a1a)))) (q (q (q (w 0x96c20180a6801f 0x7c02186e9011e 0x944393890d0066 0x43f9802302a2) (w 0x1eac3f584fd0126 0x14005803d0fae 0x1243f840138096 0x2c001800f0026)) (q (w 0x8d416d854a8007 0x11a43938a0d1132 0x1fac07b800704a2 0x14005850d0f7a) (w 0x1fc406780088027 0x3c00187cb0026 0x226c03e40038016 0x140b48b5f04aa))) (q (q (w 0x140a688c48013 0x2401386e68027 0x170403384fd121a 0x4740a88a1702ba) (w 0x12c00280930002 0x109c01b86648037 0x17c579899d0c76 0x13ec056801d01fa)) (q (w 0x32c0a88251142e 0x8602580050126 0xc5c284812300f1 0x2401386e08047) (w 0x6ac01080230f9a 0xf4064890d1272 0x4740498151142e 0x1400780030036))))) (q (q (q (q (w 0x272425c40238096 0x16542e9883b0053 0x23fc12884bf0582 0x2c82016c00509fa) (w 0x23fc27e802d0052 0x2940084029800a 0x258409580290dbe 0x94006840b015e)) (q (w 0x8c53080f916be 0x54450b80030036 0x12c08e800f0126 0xc0c36b4011800a) (w 0x7c00a8317117a 0x118423982510192 0x1e4c25a842d09fa 0x4419883330f36))) (q (q (w 0x24c01e8003023a 0x12c002800f02a2 0x13f416080168023 0x27c429a4017800a) (w 0xea458883411042 0x14244738123002a 0x6ac00b87df0ab2 0x1a2434986b90d86)) (q (w 0x14dc0548117062e 0x285c2dc80c90196 0x24c0a8856101da 0x57403384fd001e) (w 0x12c00580050b82 0x5c0e4821a8037 0xaa00bc00509fa 0x15640fc840711ce)))) (q (q (q (w 0xc5c00b87df1202 0x1b9c17d86c10d12 0x3ec5af80b7017a 0x19c2b0801b01f2) (w 0x5742e085b90e4a 0x40a88a170006 0x3c03180110126 0x142000c04b000a)) (q (w 0x1aa447380150752 0x1c740b8855903f2 0x80c0d58021003a 0x16e401e80c90196) (w 0x243668003062e 0x54450b871b09fa 0x3c04980190022 0x26025800b000a))) (q (q (w 0x2bc4b0812b0051 0x2d4012800d0816 0x6438d800901f2 0x24c0a88a170002) (w 0x12c00780630022 0xa545064001800a 0x944004c2db1132 0x43cd84b50e26)) (q (w 0x18c04981510022 0x12c002800b001e 0x4c4fc807c8003 0x9c36e8b9104aa) (w 0x1e3c001811d121a 0x1c3df80c5142e 0x3c03180010226 0x36025800b000a)))))) (q (q (q (w 0x94400680090e31 0x1f0c0898121000e 0x14005800f0002 0x2a6409787ee8003) (w 0x6140d581cc800f 0x5a4064807d1272 0x1f4c01e8a1716be 0x1b94030811d0f46)) (q (w 0x1454c890d004e 0x9c37282550096 0x3c0498151121a 0x12c00280031532) (w 0xbc1ae86988013 0x2e08b82e714c2 0x1f4c3d187e30196 0x140a88a990126))) (q (q (w 0x2dc005400d8096 0x1e8c3f1800d01f2 0x2a640a880930fa6 0x24391804b000a) (w 0xc003800f1532 0x400780930156 0x40a2804b000a 0x23400140018006)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u100 Z2055 100),Z3227⟩,⟨Z188,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3632⟩,⟨Z599,(R Z1550 u96 96),Z2675,Z3934⟩,⟨Z897,(R (R u100 Z1868 100) u108 108),(R u120 Z2908 120),Z4044⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1105 85),Z2175,(R u120 Z3295 120)⟩,⟨Z400,(R u91 Z1391 91),(R u79 Z2421 79),Z3690⟩,⟨(R (R Z697 u46 46) u142 142),(R u32 Z1620 32),(R u120 Z2691 120),Z3956⟩,⟨Z929,(R u101 Z1896 101),(R u121 Z2940 121),Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),Z2229,Z3351⟩,⟨Z473,(R u21 Z1462 21),(R u121 Z2516 121),Z3824⟩,⟨Z777,(R (R Z1734 u36 36) u42 42),(R u120 Z2790 120),Z4001⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),Z3052,Z4134⟩⟩,⟨⟨Z158,(R u120 Z1227 120),(R u110 (R u106 Z2362 106) 110),Z3521⟩,⟨Z547,(R u32 Z1513 32),(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨Z814,(R u100 Z1798 100),(R u120 Z2841 120),Z4021⟩,⟨Z1022,Z2009,(R u121 Z3144 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1069 85),(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z288,(R (R Z1337 u74 74) u122 122),Z2399,Z3641⟩,⟨(R (R Z614 u74 74) u108 108),(R u32 Z1562 32),(R u120 (R u100 Z2679 100) 120),Z3939⟩,⟨Z903,(R u37 Z1875 37),(R u57 Z2923 57),Z4049⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1109 85),(R (R Z2191 u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z405,(R u91 Z1423 91),(R u79 Z2427 79),Z3696⟩,⟨(R Z718 u74 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3981⟩,⟨Z934,Z1905,(R u121 Z2944 121),Z4100⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R (R Z2245 u36 36) u42 42),Z3417⟩,⟨Z512,(R u85 Z1488 85),(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨(R u32 Z791 32),(R u106 (R u100 Z1752 100) 106),(R u120 Z2795 120),Z4005⟩,⟨Z992,(R u37 Z1972 37),(R (R Z3102 u108 108) u122 122),Z4139⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R u110 (R u106 Z2368 106) 110),Z3545⟩,⟨(R u91 Z554 91),Z1518,Z2630,Z3917⟩,⟨Z830,Z1808,Z2852,Z4027⟩,⟨Z1036,(R u100 Z2042 100),Z3167,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R u121 (R u106 Z2096 106) 121),Z3258⟩,⟨(R u79 Z335 79),(R u91 Z1369 91),(R u79 Z2412 79),Z3649⟩,⟨(R u79 Z645 79),(R u79 Z1595 79),(R u100 Z2683 100),Z3944⟩,⟨Z921,(R u37 Z1880 37),(R u57 Z2927 57),Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R (R Z2196 u59 59) u171 171),Z3318⟩,⟨(R u1 Z420 1),(R u91 Z1430 91),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3756⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3989⟩,⟨(R Z957 u27 27),(R u37 Z1911 37),(R u121 Z3028 121),Z4125⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R u110 (R u101 Z2310 101) 110),Z3488⟩,⟨(R (R Z538 u15 15) u27 27),Z1500,(R Z2588 u122 122),Z3899⟩,⟨(R u32 Z796 32),(R u106 Z1758 106),Z2823,Z4011⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1986 101),(R u57 Z3111 57),Z4143⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1268 121),(R u110 (R u106 Z2372 106) 110),Z3557⟩,⟨(R u91 Z558 91),Z1533,Z2644,Z3922⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1847 100),(R u120 Z2890 120),Z4032⟩,⟨Z1040,Z2046,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),(R u121 Z2109 121),Z3262⟩,⟨Z381,(R u91 Z1384 91),Z2416,Z3665⟩,⟨(R u79 Z657 79),(R u79 Z1599 79),(R u100 Z2687 100),Z3952⟩,⟨Z925,(R u101 Z1890 101),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1140 21),(R Z2219 u108 108),Z3323⟩,⟨Z462,(R Z1446 u96 96),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3817⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1698 65) 101),Z2753,Z3997⟩,⟨(R u91 Z970 91),(R u110 (R u101 Z1940 101) 110),(R u121 (R u91 Z3038 91) 121),Z4130⟩⟩,⟨⟨Z146,(R u120 Z1215 120),(R u110 (R u106 Z2356 106) 110),Z3505⟩,⟨(R u79 Z543 79),Z1507,(R Z2593 u122 122),Z3905⟩,⟨(R u79 Z807 79),(R Z1787 u36 36),(R u120 Z2837 120),Z4015⟩,⟨Z1017,(R u101 Z1997 101),(R u121 Z3132 121),Z4148⟩⟩,⟨⟨Z184,Z1288,(R u110 Z2379 110),Z3602⟩,⟨(R (R Z588 u28 28) u140 140),Z1545,Z2651,Z3930⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1860 100),(R u120 Z2903 120),Z4040⟩,⟨(R u21 Z1057 21),(R u120 Z2051 120),(R u110 Z3200 110),(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1064 85),(R u120 (R u100 Z2056 100) 120),Z3231⟩,⟨Z262,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2388,Z3633⟩,⟨Z608,(R Z1552 u96 96),(R u100 Z2676 100),Z3935⟩,⟨Z898,(R (R u100 Z1869 100) u108 108),(R u120 Z2909 120),Z4045⟩⟩,⟨⟨Z35,(R u85 Z1106 85),Z2177,(R u120 Z3298 120)⟩,⟨Z401,(R u91 Z1392 91),(R u79 Z2424 79),Z3691⟩,⟨(R u110 Z706 110),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u120 (R u100 Z2692 100) 120),Z3958⟩,⟨Z930,(R u101 Z1898 101),(R u121 Z2941 121),Z4097⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),Z2230,Z3359⟩,⟨Z476,(R u85 Z1475 85),Z2537,Z3825⟩,⟨Z788,(R u106 (R u100 Z1749 100) 106),(R u120 Z2791 120),Z4002⟩,⟨Z985,(R u37 Z1969 37),(R (R Z3099 u108 108) u122 122),Z4135⟩⟩,⟨⟨(R Z163 u36 36),(R Z1229 u96 96),(R u110 Z2365 110),Z3522⟩,⟨(R u91 Z548 91),(R u32 Z1514 32),(R (R Z2618 u59 59) u179 179),Z3913⟩,⟨Z816,(R u100 Z1799 100),(R u120 Z2842 120),Z4024⟩,⟨Z1029,Z2011,(R u121 Z3150 121),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1073 85),(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R (R Z1338 u74 74) u122 122),(R Z2408 u15 15),Z3642⟩,⟨(R (R Z615 u74 74) u108 108),(R (R Z1579 u15 15) u27 27),(R u120 Z2680 120),Z3941⟩,⟨Z904,(R u37 Z1876 37),(R u57 Z2924 57),Z4083⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1110 85),(R (R Z2193 u59 59) u171 171),(R u120 Z3307 120)⟩,⟨Z406,(R u91 Z1424 91),(R u79 Z2428 79),Z3699⟩,⟨(R u79 Z753 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3982⟩,⟨Z936,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),Z4101⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u37 Z2290 37),Z3420⟩,⟨Z516,(R u85 Z1490 85),(R (R Z2565 u58 58) u178 178),Z3895⟩,⟨(R u32 Z793 32),(R u106 (R u100 Z1753 100) 106),Z2797,Z4006⟩,⟨Z1001,(R u37 Z1974 37),(R (R Z3104 u108 108) u122 122),Z4140⟩⟩,⟨⟨(R u100 Z176 100),(R u57 Z1254 57),(R u110 Z2369 110),Z3546⟩,⟨(R u91 (R u79 Z555 79) 91),Z1519,Z2636,Z3918⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2858,Z4028⟩,⟨Z1037,(R u120 (R u100 Z2043 100) 120),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R u121 (R u106 Z2100 106) 121),Z3259⟩,⟨(R u79 Z346 79),(R u91 Z1373 91),Z2413,Z3651⟩,⟨(R u79 Z647 79),(R u91 (R u79 Z1596 79) 91),(R u120 Z2684 120),Z3947⟩,⟨Z922,(R u37 Z1885 37),(R u57 Z2928 57),Z4087⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),Z2214,Z3319⟩,⟨(R u65 Z446 65),Z1434,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3810⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨(R Z962 u27 27),(R u110 (R u101 Z1933 101) 110),(R u121 (R u91 Z3029 91) 121),Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),(R u110 (R u101 Z2311 101) 110),Z3491⟩,⟨(R u79 Z539 79),(R u32 Z1501 32),(R Z2589 u122 122),Z3900⟩,⟨(R u32 Z797 32),Z1765,Z2824,Z4012⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),(R u57 Z3112 57),Z4145⟩⟩,⟨⟨Z181,(R u121 Z1271 121),(R u110 (R u106 Z2373 106) 110),Z3559⟩,⟨Z565,Z1536,Z2645,Z3923⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1848 100),(R u120 Z2891 120),Z4033⟩,⟨(R u21 Z1045 21),(R u120 Z2047 120),(R u110 Z3187 110),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3263⟩,⟨Z385,(R u91 Z1388 91),(R u79 Z2417 79),Z3668⟩,⟨(R Z669 u69 69),(R u32 Z1608 32),Z2688,Z3953⟩,⟨Z926,(R u101 Z1892 101),(R u121 Z2937 121),Z4091⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R Z2220 u108 108),Z3325⟩,⟨Z465,(R u21 Z1449 21),(R Z2486 u108 108),Z3818⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1703 65) 101),Z2770,Z3998⟩,⟨(R u91 Z971 91),Z1958,(R u121 Z3039 121),Z4131⟩⟩,⟨⟨Z149,(R u120 Z1218 120),(R u110 Z2358 110),Z3506⟩,⟨(R u91 (R u79 Z544 79) 91),Z1510,Z2594,Z3908⟩,⟨(R u79 Z808 79),(R Z1788 u36 36),(R u120 Z2838 120),Z4016⟩,⟨Z1019,(R u101 Z1998 101),(R u121 Z3137 121),Z4149⟩⟩,⟨⟨(R u100 Z185 100),Z1305,Z2382,Z3608⟩,⟨(R (R Z590 u28 28) u140 140),Z1546,Z2656,Z3931⟩,⟨Z883,(R (R u100 Z1865 100) u108 108),(R u120 Z2904 120),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R u110 Z3204 110),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1066 85),(R u120 Z2057 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z284,Z1325,Z2390,Z3635⟩,⟨(R Z612 u74 74),Z1553,Z2677,Z3937⟩,⟨Z899,(R (R u100 Z1870 100) u108 108),(R u120 Z2910 120),Z4047⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1107 85),Z2181,(R u120 Z3301 120)⟩,⟨Z403,(R u91 Z1393 91),Z2425,Z3692⟩,⟨(R u110 Z707 110),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u100 Z2693 100),Z3959⟩,⟨Z932,(R u101 Z1901 101),(R u121 Z2942 121),Z4098⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2233,Z3412⟩,⟨(R Z481 u42 42),(R u85 Z1481 85),Z2541,Z3854⟩,⟨(R u32 Z789 32),(R u100 Z1750 100),(R u120 Z2792 120),Z4003⟩,⟨Z989,(R u37 Z1970 37),(R Z3100 u122 122),Z4136⟩⟩,⟨⟨(R Z164 u36 36),Z1235,(R u110 (R u106 Z2366 106) 110),Z3524⟩,⟨(R u91 (R u79 Z550 79) 91),(R u32 Z1515 32),(R (R Z2619 u59 59) u179 179),Z3915⟩,⟨Z821,(R u100 Z1800 100),Z2849,Z4025⟩,⟨Z1030,Z2026,Z3155,Z4157⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 (R Z1075 u69 69) 85),(R Z2086 u42 42),Z3241⟩,⟨(R u79 Z331 79),(R (R Z1339 u74 74) u122 122),Z2409,Z3644⟩,⟨(R Z616 u108 108),(R u91 (R u79 Z1591 79) 91),(R u100 Z2681 100),Z3942⟩,⟨Z906,(R u37 Z1878 37),(R u57 Z2925 57),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1111 85),(R (R Z2194 u59 59) u171 171),(R Z3313 u96 96)⟩,⟨(R u1 Z408 1),(R u91 Z1428 91),Z2429,Z3730⟩,⟨(R u79 Z758 79),Z1659,(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨Z943,(R u37 Z1908 37),(R u121 Z3026 121),Z4102⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),(R u37 Z2291 37),Z3424⟩,⟨Z521,(R u85 Z1493 85),(R (R Z2567 u58 58) u178 178),Z3896⟩,⟨(R u32 Z794 32),(R u100 Z1754 100),Z2804,Z4007⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1983 u167 167),Z3105,Z4141⟩⟩,⟨⟨(R u100 Z177 100),(R Z1256 u27 27),(R u110 Z2370 110),Z3547⟩,⟨(R u79 Z556 79),Z1525,Z2641,Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u120 Z2887 120),Z4029⟩,⟨Z1038,(R u100 Z2044 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),(R u121 Z2102 121),Z3260⟩,⟨Z353,(R u91 Z1375 91),Z2414,Z3661⟩,⟨(R u79 Z648 79),(R u91 Z1597 91),(R u120 (R u100 Z2685 100) 120),Z3948⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4088⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R Z2217 u108 108),Z3321⟩,⟨(R Z455 u74 74),Z1436,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3811⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨(R u91 Z967 91),(R u110 (R u101 Z1936 101) 110),(R u121 Z3036 121),Z4127⟩⟩,⟨⟨Z139,(R u32 Z1199 32),(R u101 Z2316 101),Z3500⟩,⟨(R u91 Z541 91),(R u32 Z1503 32),(R Z2591 u122 122),Z3901⟩,⟨(R u79 Z804 79),Z1782,(R Z2829 u56 56),Z4013⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),(R u57 Z3117 57),Z4146⟩⟩,⟨⟨(R u100 Z182 100),(R u121 (R u91 Z1274 91) 121),(R u110 (R u106 Z2374 106) 110),Z3560⟩,⟨Z566,Z1543,Z2647,Z3926⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1851 100),(R u120 Z2893 120),Z4036⟩,⟨(R u21 Z1049 21),(R u120 (R u100 Z2049 100) 120),(R u110 Z3198 110),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),Z2170,(R u120 Z3292 120)⟩,⟨Z387,(R u91 Z1389 91),(R u79 Z2418 79),Z3670⟩,⟨Z671,(R u32 Z1609 32),(R u100 Z2689 100),Z3954⟩,⟨Z927,(R u101 Z1894 101),(R u121 Z2938 121),Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R Z2221 u108 108),Z3327⟩,⟨Z470,(R u21 Z1456 21),Z2488,Z3820⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1704 65) 101),Z2771,Z3999⟩,⟨Z972,(R u37 Z1959 37),(R u121 (R u91 Z3040 91) 121),Z4132⟩⟩,⟨⟨Z152,(R u120 Z1221 120),(R u110 Z2359 110),Z3517⟩,⟨(R u79 Z545 79),(R u32 Z1511 32),Z2613,Z3909⟩,⟨(R u79 Z810 79),(R u100 Z1796 100),(R u120 Z2839 120),Z4017⟩,⟨Z1020,(R u101 Z1999 101),(R u121 Z3138 121),Z4151⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3610⟩,⟨(R (R Z591 u28 28) u140 140),(R Z1547 u96 96),Z2662,Z3932⟩,⟨Z894,(R (R u100 Z1866 100) u108 108),(R u120 Z2906 120),Z4042⟩,⟨(R u85 Z1060 85),(R u120 Z2053 120),(R Z3206 u122 122),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1068 85),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z287,(R Z1336 u122 122),Z2394,Z3639⟩,⟨(R (R Z613 u74 74) u108 108),(R u32 Z1557 32),(R u120 Z2678 120),Z3938⟩,⟨Z901,(R u37 Z1873 37),(R u120 Z2911 120),Z4048⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1108 85),Z2188,Z3302⟩,⟨Z404,(R u91 Z1422 91),(R u79 Z2426 79),Z3694⟩,⟨(R u110 Z713 110),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2700,Z3960⟩,⟨Z933,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2242,Z3415⟩,⟨(R Z484 u42 42),(R u85 Z1482 85),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨Z790,(R u100 Z1751 100),(R u120 Z2794 120),Z4004⟩,⟨Z990,(R u37 Z1971 37),(R (R Z3101 u108 108) u122 122),Z4138⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1242 57),(R u110 (R u106 Z2367 106) 110),Z3525⟩,⟨(R u79 Z551 79),(R u32 Z1516 32),Z2627,Z3916⟩,⟨(R Z829 u96 96),(R u100 Z1801 100),Z2850,Z4026⟩,⟨Z1033,(R (R Z2034 u36 36) u56 56),Z3158,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1076,(R u121 (R u106 Z2093 106) 121),Z3247⟩,⟨(R u79 Z334 79),(R (R Z1340 u74 74) u122 122),Z2411,Z3645⟩,⟨(R (R Z617 u74 74) u108 108),(R u91 Z1592 91),Z2682,Z3943⟩,⟨Z920,(R u37 Z1879 37),(R u57 Z2926 57),Z4085⟩⟩,⟨⟨(R u65 Z62 65),Z1128,(R (R Z2195 u59 59) u171 171),Z3317⟩,⟨(R u1 Z414 1),(R u91 Z1429 91),Z2435,Z3750⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨Z946,(R u37 Z1909 37),(R u121 Z3027 121),Z4124⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1190 32),(R u110 (R u101 Z2304 101) 110),Z3425⟩,⟨(R (R Z533 u15 15) u27 27),Z1496,Z2583,Z3898⟩,⟨Z795,(R u106 Z1755 106),Z2806,Z4008⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1985 101),(R u57 Z3106 57),Z4142⟩⟩,⟨⟨Z178,(R u121 (R u91 Z1265 91) 121),(R u110 Z2371 110),Z3555⟩,⟨(R u91 (R u79 Z557 79) 91),Z1532,Z2642,Z3921⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R u120 Z2888 120),Z4031⟩,⟨Z1039,(R u120 Z2045 120),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R u121 Z2106 121),Z3261⟩,⟨Z372,(R u91 Z1377 91),(R u79 Z2415 79),Z3663⟩,⟨(R u79 Z656 79),(R u91 (R u79 Z1598 79) 91),(R u120 Z2686 120),Z3951⟩,⟨Z924,(R u101 Z1889 101),(R u121 Z2935 121),Z4089⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R Z2218 u108 108),Z3322⟩,⟨Z460,Z1440,(R (R Z2460 u64 64) u176 176),Z3816⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3992⟩,⟨Z969,(R u110 (R u101 Z1939 101) 110),(R u121 Z3037 121),Z4128⟩⟩,⟨⟨Z141,(R Z1205 u56 56),(R u101 Z2317 101),Z3501⟩,⟨Z542,(R u32 Z1504 32),(R Z2592 u122 122),Z3904⟩,⟨(R u79 Z805 79),Z1785,(R Z2830 u56 56),Z4014⟩,⟨Z1016,(R u101 Z1996 101),(R u57 Z3118 57),Z4147⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u91 Z1277 91) 121),(R u110 Z2375 110),Z3598⟩,⟨(R (R Z586 u28 28) u140 140),Z1544,Z2649,Z3927⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1854 100),(R u120 Z2902 120),Z4037⟩,⟨(R u21 Z1052 21),(R u100 Z2050 100),Z3199,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),Z2171,Z3293⟩,⟨Z391,(R u91 Z1390 91),Z2420,Z3689⟩,⟨(R (R Z694 u46 46) u142 142),(R u32 Z1614 32),(R u120 (R u100 Z2690 100) 120),Z3955⟩,⟨Z928,(R u101 Z1895 101),(R u121 Z2939 121),Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2222,Z3328⟩,⟨Z471,(R u21 Z1458 21),(R u57 Z2490 57),Z3823⟩,⟨(R u79 Z776 79),Z1712,(R Z2777 u56 56),Z4000⟩,⟨(R u91 Z980 91),(R u37 Z1960 37),(R u121 (R u91 Z3041 91) 121),Z4133⟩⟩,⟨⟨Z155,(R u120 Z1224 120),(R u110 (R u106 Z2361 106) 110),Z3519⟩,⟨(R u91 Z546 91),(R u32 Z1512 32),(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R u79 Z812 79),(R u100 Z1797 100),(R u120 Z2840 120),Z4020⟩,⟨Z1021,(R u101 Z2000 101),(R u121 Z3143 121),Z4152⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3613⟩,⟨Z597,(R Z1549 u96 96),(R u120 Z2674 120),Z3933⟩,⟨Z896,(R u100 Z1867 100),(R u120 Z2907 120),Z4043⟩,⟨(R u85 Z1061 85),(R u120 (R u100 Z2054 100) 120),Z3211,(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
